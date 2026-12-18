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
import Seq.B000.C031
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C049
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
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A377700: Number of ways of placing n nonattacking rooks on a toroidal board of 2n^2 equilateral triangular spaces.

The programs for A377700, there is no canonical definition to state claims against.
-/

/-! ## A377700.P11021946744434498426

`A277906(A001003(n+2)+n)`
-/

namespace A377700.P11021946744434498426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277906 (A001003 (n + 2) + (n : ℤ)).toNat

end

end A377700.P11021946744434498426

/-! ## A377700.P9109570345313707879

`(n+1)*A285713(A002552(n+1))`
-/

namespace A377700.P9109570345313707879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A285713 (A002552 (n + 1)).toNat

end

end A377700.P9109570345313707879

/-!
# A377701: Number of non-perfect-powers x in the range 2^n < x < 2^(n+1).

The programs for A377701, there is no canonical definition to state claims against.
-/

/-! ## A377701.P3462497863306116949

`2^n-1-A377467(n)`
-/

namespace A377701.P3462497863306116949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1 - A377467 n

end

end A377701.P3462497863306116949

/-! ## A377701.P9102975402632154430

`2^n-(A377467(n)+1)`
-/

namespace A377701.P9102975402632154430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (A377467 n + 1)

end

end A377701.P9102975402632154430

/-! ## A377701.P13471741481886992288

`xor(A000225(n), A377467(n))`
-/

namespace A377701.P13471741481886992288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000225 n) (A377467 n)

end

end A377701.P13471741481886992288

/-! ## A377701.P518084839528026284

`2^n-(A377435(n)-A060576(n)+1)`
-/

namespace A377701.P518084839528026284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (A377435 n - A060576 n + 1)

end

end A377701.P518084839528026284

/-! ## A377701.P5831019807379265265

`A114562(A011782(n))-A377435(n)`
-/

namespace A377701.P5831019807379265265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114562 (A011782 n).toNat - A377435 n

end

end A377701.P5831019807379265265

/-!
# A377702: Perfect-powers except for powers of 2.

The programs for A377702, there is no canonical definition to state claims against.
-/

/-! ## A377702.P10430236681254972078

`A001597(comp[A188951(n)]+1)`
-/

namespace A377702.P10430236681254972078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188951 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A377702.P10430236681254972078

/-! ## A377702.P10979489871963948744

`filter[A001597(1+n), A202238(#)]`
-/

namespace A377702.P10979489871963948744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A377702.P10979489871963948744

/-! ## A377702.P9548603125893510694

`filter[A001597(1+n), A347523(#)]`
-/

namespace A377702.P9548603125893510694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347523 (f1 j).toNat = 1) n)

end

end A377702.P9548603125893510694

/-! ## A377702.P17544452390603890554

`filter[A001597(n+1), A353626(#)]`
-/

namespace A377702.P17544452390603890554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353626 (f1 j).toNat = 1) n)

end

end A377702.P17544452390603890554

/-! ## A377702.P10708118069548457821

`filter[A396856(n+1), A202238(#)]`
-/

namespace A377702.P10708118069548457821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A377702.P10708118069548457821

/-! ## A377702.P13765219548292521994

`filter[A396856(n+1), A353626(#)]`
-/

namespace A377702.P13765219548292521994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353626 (f1 j).toNat = 1) n)

end

end A377702.P13765219548292521994

/-! ## A377702.P1207871424685282678

`∩[A001597(n+1), A038838(n+1)]`
-/

namespace A377702.P1207871424685282678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P1207871424685282678

/-! ## A377702.P14491311189316115423

`∩[A038838(n+1), A396856(n+1)]`
-/

namespace A377702.P14491311189316115423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P14491311189316115423

/-! ## A377702.P2489720919824735786

`∩[A001597(n+1), A390365(n+1)]`
-/

namespace A377702.P2489720919824735786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390365 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P2489720919824735786

/-! ## A377702.P5836431787169946541

`∩[A390365(n+1), A396856(n+1)]`
-/

namespace A377702.P5836431787169946541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390365 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P5836431787169946541

/-! ## A377702.P11570155612800773383

`filter[A304449(n+1), A353626(#)]`
-/

namespace A377702.P11570155612800773383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304449 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353626 (f1 j).toNat = 1) n)

end

end A377702.P11570155612800773383

/-! ## A377702.P2144529263205451047

`∩[A038838(n+1), A304449(n+1)]`
-/

namespace A377702.P2144529263205451047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304449 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P2144529263205451047

/-! ## A377702.P265298211220869435

`∩[A001597(n+1), A333312(n+1)]`
-/

namespace A377702.P265298211220869435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333312 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P265298211220869435

/-! ## A377702.P13983517470826208889

`∩[A333312(n+1), A396856(n+1)]`
-/

namespace A377702.P13983517470826208889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P13983517470826208889

/-! ## A377702.P12684715611225590147

`∩[A001597(n+1), A105441(n+1)]`
-/

namespace A377702.P12684715611225590147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105441 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P12684715611225590147

/-! ## A377702.P12136889130482871073

`∩[A001597(n+1), A365408(n+1)]`
-/

namespace A377702.P12136889130482871073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365408 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P12136889130482871073

/-! ## A377702.P14659065526340047720

`∩[A105441(n+1), A396856(n+1)]`
-/

namespace A377702.P14659065526340047720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105441 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P14659065526340047720

/-! ## A377702.P18379678093796918898

`∩[A365408(n+1), A396856(n+1)]`
-/

namespace A377702.P18379678093796918898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365408 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P18379678093796918898

/-! ## A377702.P15718383376929997845

`∩[A001597(n+1), A342082(n+1)]`
-/

namespace A377702.P15718383376929997845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342082 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P15718383376929997845

/-! ## A377702.P2460780901222245401

`∩[A342082(n+1), A396856(n+1)]`
-/

namespace A377702.P2460780901222245401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342082 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377702.P2460780901222245401

/-!
# A377703: First differences of the sequence A345531(k) = least prime-power greater than the k-th prime.

The programs for A377703, there is no canonical definition to state claims against.
-/

/-! ## A377703.P15285165431010837507

`Δ[A345531(1+n)]`
-/

namespace A377703.P15285165431010837507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345531 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377703.P15285165431010837507

/-! ## A377703.P6062161065182428224

`Δ[A120635(Δ[A007504(n)])]`
-/

namespace A377703.P6062161065182428224
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120635 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377703.P6062161065182428224

/-! ## A377703.P7112852102002073316

`Δ[A322991(Δ[A007504(n)])]`
-/

namespace A377703.P7112852102002073316
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322991 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377703.P7112852102002073316

/-! ## A377703.P13318931382063465102

`Δ[record[A345531(A126759(n))]]`
-/

namespace A377703.P13318931382063465102
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345531 (A126759 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377703.P13318931382063465102

/-! ## A377703.P13896355715267130235

`Δ[A000015(A008864(n+1))]`
-/

namespace A377703.P13896355715267130235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (A008864 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377703.P13896355715267130235

/-! ## A377703.P17481861430713435961

`Δ[A120635(A000040(n+1))]`
-/

namespace A377703.P17481861430713435961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120635 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377703.P17481861430713435961

/-! ## A377703.P9153512619958921365

`Δ[A246655(A024620(n+1))]`
-/

namespace A377703.P9153512619958921365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (A024620 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377703.P9153512619958921365

/-! ## A377703.P627246689671295735

`Δ[A000015(A000040(n+1)+1)]`
-/

namespace A377703.P627246689671295735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (A000040 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377703.P627246689671295735

/-! ## A377703.P8717941979848612760

`Δ[A000961(A027883(n+1)+2)]`
-/

namespace A377703.P8717941979848612760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (A027883 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377703.P8717941979848612760

/-! ## A377703.P4541228472151773895

`A345531(n+2)-A345531(n+1)`
-/

namespace A377703.P4541228472151773895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345531 (n + 2) - A345531 (n + 1)

end

end A377703.P4541228472151773895

/-!
# A377704: a(n) = binomial(Fibonacci(n)+Fibonacci(n+1)-2,Fibonacci(n)-1).

The programs for A377704, the canonical program `A377704.P8865962525338974261` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377704 has offset 1).

The definition of A377704 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(A000045(n+1)+A000045(n+2)-2, A000045(n+1)-1)` (program `A377704.P8865962525338974261`, by `A377704.P8865962525338974261.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A377704.P5446444601654641107

`C(A000045(n+3)-2, A000045(n+1)-1)`
-/

namespace A377704.P5446444601654641107
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000045 (n + 3) - 2).toNat (A000045 (n + 1) - 1).toNat

end

end A377704.P5446444601654641107

namespace A377704

/-- `C(A000045(n+3)-2, A000045(n+1)-1)` -/
def P5446444601654641107.Spec : Prop :=
  ∀ n, (P5446444601654641107.a n : ℤ) = A377704 (n + 1)

end A377704

/-! ## A377704.P8865962525338974261

`C(A000045(n+1)+A000045(n+2)-2, A000045(n+1)-1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377704

/-- `C(A000045(n+1)+A000045(n+2)-2, A000045(n+1)-1)` -/
def P8865962525338974261.Spec : Prop :=
  ∀ n, (P8865962525338974261.a n : ℤ) = A377704 (n + 1)

theorem P8865962525338974261.correct : P8865962525338974261.Spec := by
  intro n
  simp only [A377704, Nat.add_sub_cancel]

end A377704

/-! ## A377704.P6244185056425260573

`A135962(∑[A000045(n)])`
-/

namespace A377704.P6244185056425260573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135962 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A377704.P6244185056425260573

namespace A377704

/-- `A135962(∑[A000045(n)])` -/
def P6244185056425260573.Spec : Prop :=
  ∀ n, P6244185056425260573.a n = A377704 (n + 1)

end A377704

/-! ## A377704.P18436439237789770288

`A073028(A014739(n)-1)`
-/

namespace A377704.P18436439237789770288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073028 (A014739 n - 1).toNat

end

end A377704.P18436439237789770288

namespace A377704

/-- `A073028(A014739(n)-1)` -/
def P18436439237789770288.Spec : Prop :=
  ∀ n, P18436439237789770288.a n = A377704 (n + 1)

end A377704

/-! ## A377704.P9231588515779968651

`A039911(A131569(n+1))`
-/

namespace A377704.P9231588515779968651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039911 (A131569 (n + 1)).toNat

end

end A377704.P9231588515779968651

namespace A377704

/-- `A039911(A131569(n+1))` -/
def P9231588515779968651.Spec : Prop :=
  ∀ n, P9231588515779968651.a n = A377704 (n + 1)

end A377704

/-!
# A377707: Numbers k that have a record number of divisors d such that gcd(d, k/d) is a square.

The programs for A377707, there is no canonical definition to state claims against.
-/

/-! ## A377707.P1089565102430028274

`filter[A378133(n), A353519(#)]`
-/

namespace A377707.P1089565102430028274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378133 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353519 (f1 j).toNat = 1) n)

end

end A377707.P1089565102430028274

/-! ## A377707.P2950644063860725797

`filter[A060735(n+1), A353519(#)]`
-/

namespace A377707.P2950644063860725797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060735 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353519 (f1 j).toNat = 1) n)

end

end A377707.P2950644063860725797

/-! ## A377707.P17117432954010723198

`filter[A168264(n+1), A353519(#)]`
-/

namespace A377707.P17117432954010723198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168264 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353519 (f1 j).toNat = 1) n)

end

end A377707.P17117432954010723198

/-!
# A377709: Numbers that have a record number of infinitary divisors that are powerful (A001694).

The programs for A377709, there is no canonical definition to state claims against.
-/

/-! ## A377709.P10599455724568861343

`A298932(A006737(n))`
-/

namespace A377709.P10599455724568861343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298932 (A006737 n).toNat

end

end A377709.P10599455724568861343

/-!
# A377711: Numbers that have a record number of (1+phi)-divisors (A061389).

The programs for A377711, there is no canonical definition to state claims against.
-/

/-! ## A377711.P2788204352567899932

`A194712(A280731(n+1))`
-/

namespace A377711.P2788204352567899932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194712 (A280731 (n + 1)).toNat

end

end A377711.P2788204352567899932

/-! ## A377711.P5308221303581569996

`A305462(A178954(n+1))`
-/

namespace A377711.P5308221303581569996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305462 (A178954 (n + 1)).toNat

end

end A377711.P5308221303581569996

/-! ## A377711.P7445032702527948119

`record[A278523(∑[A005893(n)])]`
-/

namespace A377711.P7445032702527948119
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005893 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278523 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377711.P7445032702527948119

/-!
# A377712: a(n) is the least divisor of n with as many decimal digits as n.

The programs for A377712, there is no canonical definition to state claims against.
-/

/-! ## A377712.P14673641553292172372

`gcd(A111695(n+1), A378024(n+1))`
-/

namespace A377712.P14673641553292172372
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A111695 (n + 1)) (A378024 (n + 1))

end

end A377712.P14673641553292172372

/-!
# A377713: Squarefree composite k such that floor(log n/log lpf(k)) <= omega(k), where lpf = A020639 and omega = A001221.

The programs for A377713, there is no canonical definition to state claims against.
-/

/-! ## A377713.P6760284535362921571

`filter[A399864(1+n), A008966(#)]`
-/

namespace A377713.P6760284535362921571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A377713.P6760284535362921571

/-! ## A377713.P17511173363482662810

`filter[A399864(1+n), A354819(#)]`
-/

namespace A377713.P17511173363482662810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A377713.P17511173363482662810

/-! ## A377713.P6838790855169521431

`filter[A399864(n+1), A355447(#)+1]`
-/

namespace A377713.P6838790855169521431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat + 1 = 1) n)

end

end A377713.P6838790855169521431

/-! ## A377713.P14842819849956735651

`∩[A393644(n+1), A399864(n+1)]`
-/

namespace A377713.P14842819849956735651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393644 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P14842819849956735651

/-! ## A377713.P4976022057675703169

`∩[A005117(n+1), A399864(n+1)]`
-/

namespace A377713.P4976022057675703169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P4976022057675703169

/-! ## A377713.P16944861438519129371

`filter[A399864(n+1), A353559(#)]`
-/

namespace A377713.P16944861438519129371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353559 (f1 j).toNat = 1) n)

end

end A377713.P16944861438519129371

/-! ## A377713.P6870277309329136589

`∩[A397739(n+1), A399864(n+1)]`
-/

namespace A377713.P6870277309329136589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P6870277309329136589

/-! ## A377713.P524949946263469067

`∩[A344585(n+1), A399864(n+1)]`
-/

namespace A377713.P524949946263469067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344585 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P524949946263469067

/-! ## A377713.P3648786911666468914

`∩[A348506(n+1), A399864(n+1)]`
-/

namespace A377713.P3648786911666468914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348506 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P3648786911666468914

/-! ## A377713.P1429607250236872579

`∩[A348499(n+1), A399864(n+1)]`
-/

namespace A377713.P1429607250236872579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348499 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P1429607250236872579

/-! ## A377713.P13184248215408333187

`∩[A327829(n+1), A399864(n+1)]`
-/

namespace A377713.P13184248215408333187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P13184248215408333187

/-! ## A377713.P6425744185259304546

`∩[A000469(n+1), A399864(n+1)]`
-/

namespace A377713.P6425744185259304546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000469 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P6425744185259304546

/-! ## A377713.P11516145811073473822

`∩[A120944(n+1), A399864(n+1)]`
-/

namespace A377713.P11516145811073473822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P11516145811073473822

/-! ## A377713.P1403815810798990257

`∩[A388427(n+1), A399864(n+1)]`
-/

namespace A377713.P1403815810798990257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P1403815810798990257

/-! ## A377713.P13372822780042225565

`∩[A087249(n+1), A399864(n+1)]`
-/

namespace A377713.P13372822780042225565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P13372822780042225565

/-! ## A377713.P2937500570197711602

`∩[A069169(n+1), A399864(n+1)]`
-/

namespace A377713.P2937500570197711602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P2937500570197711602

/-! ## A377713.P13713698030850230865

`∩[A144338(n+1), A399864(n+1)]`
-/

namespace A377713.P13713698030850230865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P13713698030850230865

/-! ## A377713.P11563305090022120970

`∩[A167207(n+1), A399864(n+1)]`
-/

namespace A377713.P11563305090022120970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167207 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P11563305090022120970

/-! ## A377713.P16794001345475059035

`∩[A303554(n+1), A399864(n+1)]`
-/

namespace A377713.P16794001345475059035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P16794001345475059035

/-! ## A377713.P7570832742762705881

`∩[A285100(n+1), A399864(n+1)]`
-/

namespace A377713.P7570832742762705881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285100 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377713.P7570832742762705881

/-!
# A377714: Cogrowth sequence for the 8-element group C4 X C2 = <S,T | S^4, T^2, [S,T]>.

The programs for A377714, the canonical program `A377714.P6248570968444893570` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377714 has offset 0).

The definition of A377714 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377714.P8257786236126421712

`ogf((1-3x+2x^2-4x^3)/(1-4x+4x^2-16x^3))`
-/

namespace A377714.P8257786236126421712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 2, -4] [1, -4, 4, -16] n

end

end A377714.P8257786236126421712

namespace A377714

/-- `ogf((1-3x+2x^2-4x^3)/(1-4x+4x^2-16x^3))` -/
def P8257786236126421712.Spec : Prop :=
  ∀ n, P8257786236126421712.a n = A377714 n

/-- Found by the tactic `generating_function`. -/
theorem P8257786236126421712.correct : P8257786236126421712.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377714, Nat.add_sub_cancel, A377714.P8257786236126421712.a, A377714.P6248570968444893570.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A377714

/-! ## A377714.P6248570968444893570

`4*a(n-1)-4*a(n-2)+16*a(n-3)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=16`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377714

/-- `4*a(n-1)-4*a(n-2)+16*a(n-3)` -/
def P6248570968444893570.Spec : Prop :=
  ∀ n, P6248570968444893570.a n = A377714 n

theorem P6248570968444893570.correct : P6248570968444893570.Spec := by
  intro n
  simp only [A377714]

end A377714

/-! ## A377714.P7064570744479837375

`A038503(2*n)`
-/

namespace A377714.P7064570744479837375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038503 (2 * n)

end

end A377714.P7064570744479837375

namespace A377714

/-- `A038503(2*n)` -/
def P7064570744479837375.Spec : Prop :=
  ∀ n, P7064570744479837375.a n = A377714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7064570744479837375.correct : P7064570744479837375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377714] [A377714.P7064570744479837375.a, A377714.P6248570968444893570.a] [A038503, A038503.P6100478724578909006.a]

end A377714

/-! ## A377714.P15800454250568007850

`A038519(2*n)`
-/

namespace A377714.P15800454250568007850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038519 (2 * n)

end

end A377714.P15800454250568007850

namespace A377714

/-- `A038519(2*n)` -/
def P15800454250568007850.Spec : Prop :=
  ∀ n, P15800454250568007850.a n = A377714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15800454250568007850.correct : P15800454250568007850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377714] [A377714.P15800454250568007850.a, A377714.P6248570968444893570.a] [A038519, A038519.P16051754133522929450.a]

end A377714

/-! ## A377714.P4289331443400178843

`A137171(A017101(n))`
-/

namespace A377714.P4289331443400178843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137171 (A017101 n).toNat

end

end A377714.P4289331443400178843

namespace A377714

/-- `A137171(A017101(n))` -/
def P4289331443400178843.Spec : Prop :=
  ∀ n, P4289331443400178843.a n = A377714 n

end A377714

/-! ## A377714.P11721812383554000288

`A038505(2*n)+A009116(2*n)`
-/

namespace A377714.P11721812383554000288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038505 (2 * n) + A009116 (2 * n)

end

end A377714.P11721812383554000288

namespace A377714

/-- `A038505(2*n)+A009116(2*n)` -/
def P11721812383554000288.Spec : Prop :=
  ∀ n, P11721812383554000288.a n = A377714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11721812383554000288.correct : P11721812383554000288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377714] [A377714.P11721812383554000288.a, A377714.P6248570968444893570.a] [A009116, A009116.P721434042884447878.a, A038505, A038505.P15386344615957042470.a, A146559, A146559.P10823798363315330489.a]

end A377714

/-! ## A377714.P4322911693624426496

`A038518(2*n)+A009116(2*n)`
-/

namespace A377714.P4322911693624426496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038518 (2 * n) + A009116 (2 * n)

end

end A377714.P4322911693624426496

namespace A377714

/-- `A038518(2*n)+A009116(2*n)` -/
def P4322911693624426496.Spec : Prop :=
  ∀ n, P4322911693624426496.a n = A377714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4322911693624426496.correct : P4322911693624426496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377714] [A377714.P4322911693624426496.a, A377714.P6248570968444893570.a] [A009116, A009116.P721434042884447878.a, A038518, A038518.P15128670911872601038.a, A146559, A146559.P10823798363315330489.a]

end A377714

/-! ## A377714.P1838416172006099957

`A146559(2*n)+A038505(2*n)`
-/

namespace A377714.P1838416172006099957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146559 (2 * n) + A038505 (2 * n)

end

end A377714.P1838416172006099957

namespace A377714

/-- `A146559(2*n)+A038505(2*n)` -/
def P1838416172006099957.Spec : Prop :=
  ∀ n, P1838416172006099957.a n = A377714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1838416172006099957.correct : P1838416172006099957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377714] [A377714.P1838416172006099957.a, A377714.P6248570968444893570.a] [A038505, A038505.P15386344615957042470.a, A146559, A146559.P10823798363315330489.a]

end A377714

/-! ## A377714.P12313358014297484863

`A011782(2*n)-A038505(2*n)`
-/

namespace A377714.P12313358014297484863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (2 * n) - A038505 (2 * n)

end

end A377714.P12313358014297484863

namespace A377714

/-- `A011782(2*n)-A038505(2*n)` -/
def P12313358014297484863.Spec : Prop :=
  ∀ n, P12313358014297484863.a n = A377714 n

end A377714

/-! ## A377714.P15357704554166710493

`A011782(2*n)-A038518(2*n)`
-/

namespace A377714.P15357704554166710493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (2 * n) - A038518 (2 * n)

end

end A377714.P15357704554166710493

namespace A377714

/-- `A011782(2*n)-A038518(2*n)` -/
def P15357704554166710493.Spec : Prop :=
  ∀ n, P15357704554166710493.a n = A377714 n

end A377714

/-! ## A377714.P7870134177082025068

`A038518(2*n+1)-A000749(2*n)`
-/

namespace A377714.P7870134177082025068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038518 (2 * n + 1) - A000749 (2 * n)

end

end A377714.P7870134177082025068

namespace A377714

/-- `A038518(2*n+1)-A000749(2*n)` -/
def P7870134177082025068.Spec : Prop :=
  ∀ n, P7870134177082025068.a n = A377714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7870134177082025068.correct : P7870134177082025068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377714] [A377714.P7870134177082025068.a, A377714.P6248570968444893570.a] [A000749, A000749.P12361437164808729978.a, A038518, A038518.P15128670911872601038.a]

end A377714

/-! ## A377714.P7186055207538374040

`A038504(2*n+1)-A038504(2*n)`
-/

namespace A377714.P7186055207538374040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038504 (2 * n + 1) - A038504 (2 * n)

end

end A377714.P7186055207538374040

namespace A377714

/-- `A038504(2*n+1)-A038504(2*n)` -/
def P7186055207538374040.Spec : Prop :=
  ∀ n, P7186055207538374040.a n = A377714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7186055207538374040.correct : P7186055207538374040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377714] [A377714.P7186055207538374040.a, A377714.P6248570968444893570.a] [A038504, A038504.P339107708639265369.a]

end A377714

/-! ## A377714.P12118507443341828331

`A038518(2*n+1)-A038520(2*n)`
-/

namespace A377714.P12118507443341828331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038518 (2 * n + 1) - A038520 (2 * n)

end

end A377714.P12118507443341828331

namespace A377714

/-- `A038518(2*n+1)-A038520(2*n)` -/
def P12118507443341828331.Spec : Prop :=
  ∀ n, P12118507443341828331.a n = A377714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12118507443341828331.correct : P12118507443341828331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377714] [A377714.P12118507443341828331.a, A377714.P6248570968444893570.a] [A038518, A038518.P15128670911872601038.a, A038520, A038520.P4836941786753717559.a]

end A377714

/-! ## A377714.P7700197087972626619

`A038520(2*n+1)-A038521(2*n)`
-/

namespace A377714.P7700197087972626619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038520 (2 * n + 1) - A038521 (2 * n)

end

end A377714.P7700197087972626619

namespace A377714

/-- `A038520(2*n+1)-A038521(2*n)` -/
def P7700197087972626619.Spec : Prop :=
  ∀ n, P7700197087972626619.a n = A377714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7700197087972626619.correct : P7700197087972626619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377714] [A377714.P7700197087972626619.a, A377714.P6248570968444893570.a] [A038520, A038520.P4836941786753717559.a, A038521, A038521.P3204574119109807193.a]

end A377714

/-! ## A377714.P11629513815763419508

`A135360(2*n)-A038505(2*n+1)`
-/

namespace A377714.P11629513815763419508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135360 (2 * n) - A038505 (2 * n + 1)

end

end A377714.P11629513815763419508

namespace A377714

/-- `A135360(2*n)-A038505(2*n+1)` -/
def P11629513815763419508.Spec : Prop :=
  ∀ n, P11629513815763419508.a n = A377714 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11629513815763419508.correct : P11629513815763419508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377714] [A377714.P11629513815763419508.a, A377714.P6248570968444893570.a] [A038505, A038505.P15386344615957042470.a, A135360, A135360.P7792133165398640351.a]

end A377714

/-! ## A377714.P17284676965110748590

`∑{#}[n, C(2*n, 2*2*#)]`
-/

namespace A377714.P17284676965110748590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * n) (2 * (2 * k))

end

end A377714.P17284676965110748590

namespace A377714

/-- `∑{#}[n, C(2*n, 2*2*#)]` -/
def P17284676965110748590.Spec : Prop :=
  ∀ n, (P17284676965110748590.a n : ℤ) = A377714 n

end A377714

/-!
# A377715: Number of permutations (p(1),p(2),...,p(n)) of (1,2,...,n) such that p(i)-i is in {-2,3,4} for all i=1,...,n.

The programs for A377715, the canonical program `A377715.P13033335844774183477` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377715 has offset 0).

The definition of A377715 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377715.P13033335844774183477

`ogf((1-x^3-x^5-x^6+x^9)/(1-x^3-2x^5-2x^6+x^8+2x^9+x^10+x^11+x^12-x^15))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377715

/-- `ogf((1-x^3-x^5-x^6+x^9)/(1-x^3-2x^5-2x^6+x^8+2x^9+x^10+x^11+x^12-x^15))` -/
def P13033335844774183477.Spec : Prop :=
  ∀ n, P13033335844774183477.a n = A377715 n

theorem P13033335844774183477.correct : P13033335844774183477.Spec := by
  intro n
  simp only [A377715]

end A377715

/-! ## A377715.P4746177293267150097

`A000217(A017837(n)%A038460(n+1))`
-/

namespace A377715.P4746177293267150097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (Int.tmod (A017837 n) (A038460 (n + 1))).toNat

end

end A377715.P4746177293267150097

namespace A377715

/-- `A000217(A017837(n)%A038460(n+1))` -/
def P4746177293267150097.Spec : Prop :=
  ∀ n, P4746177293267150097.a n = A377715 n

end A377715

/-!
# A377716: E.g.f. satisfies A(x) = (1 + (exp(x) - 1) * A(x))^2.

The programs for A377716, there is no canonical definition to state claims against.
-/

/-! ## A377716.P9487003280793853483

`A363341(A052590(n))`
-/

namespace A377716.P9487003280793853483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363341 (A052590 n).toNat

end

end A377716.P9487003280793853483

/-!
# A377717: E.g.f. satisfies A(x) = (1 + (exp(x) - 1) * A(x))^3.

The programs for A377717, there is no canonical definition to state claims against.
-/

/-! ## A377717.P15368274848661228

`or(A005117(A099694(n)), A129271(n))`
-/

namespace A377717.P15368274848661228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A005117 (A099694 n).toNat) (A129271 n)

end

end A377717.P15368274848661228

/-!
# A377721: Numbers that are not of the form k(k+1)(2k+1)/6 + k.

The programs for A377721, the canonical program `A377721.P13608278594952562135` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377721 has offset 1).

The definition of A377721 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A074279, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A377721.P13608278594952562135

`A074279(n+1)+n`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377721

/-- `A074279(n+1)+n` -/
def P13608278594952562135.Spec : Prop :=
  ∀ n, P13608278594952562135.a n = A377721 (n + 1)

theorem P13608278594952562135.correct : P13608278594952562135.Spec := by
  intro n
  simp only [A377721, Nat.add_sub_cancel]

end A377721

/-! ## A377721.P1664400137824260239

`comp[n+∑[n²]]`
-/

namespace A377721.P1664400137824260239
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A377721.P1664400137824260239

namespace A377721

/-- `comp[n+∑[n²]]` -/
def P1664400137824260239.Spec : Prop :=
  ∀ n, (P1664400137824260239.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P7749470385448585760

`fp[∑[n²]]+n`
-/

namespace A377721.P7749470385448585760
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + n

end

end A377721.P7749470385448585760

namespace A377721

/-- `fp[∑[n²]]+n` -/
def P7749470385448585760.Spec : Prop :=
  ∀ n, (P7749470385448585760.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P3632469101748055169

`∑[char[∑[and(n, n)²]]]+n`
-/

namespace A377721.P3632469101748055169
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A377721.P3632469101748055169

namespace A377721

/-- `∑[char[∑[and(n, n)²]]]+n` -/
def P3632469101748055169.Spec : Prop :=
  ∀ n, (P3632469101748055169.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P5524284676530009489

`∑[(char[∑[(1+n)²]]+1)!]`
-/

namespace A377721.P5524284676530009489
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((if ∃ j, f2 j = n then 1 else 0) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377721.P5524284676530009489

namespace A377721

/-- `∑[(char[∑[(1+n)²]]+1)!]` -/
def P5524284676530009489.Spec : Prop :=
  ∀ n, (P5524284676530009489.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P3577475779339572083

`∑[char[∑[record[(n-1)²]]]+1]`
-/

namespace A377721.P3577475779339572083
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (SequenceMachineLib.nth (fun j => ∀ l < j, f4 l < f4 j) n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377721.P3577475779339572083

namespace A377721

/-- `∑[char[∑[record[(n-1)²]]]+1]` -/
def P3577475779339572083.Spec : Prop :=
  ∀ n, (P3577475779339572083.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P9289717083180107710

`or(comp[∑[n*n]+n], char[1])`
-/

namespace A377721.P9289717083180107710
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) (if ∃ j, f3 j = n then 1 else 0)

end

end A377721.P9289717083180107710

namespace A377721

/-- `or(comp[∑[n*n]+n], char[1])` -/
def P9289717083180107710.Spec : Prop :=
  ∀ n, (P9289717083180107710.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P467199048399637012

`comp[a(n-1)+n²+1]` with `a(0)=0`
-/

namespace A377721.P467199048399637012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + n ^ 2 + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A377721.P467199048399637012

namespace A377721

/-- `comp[a(n-1)+n²+1]` -/
def P467199048399637012.Spec : Prop :=
  ∀ n, (P467199048399637012.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P7259839528915633055

`∑[gcd(2, char[∑[(n+1)²]]+1)]`
-/

namespace A377721.P7259839528915633055
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 ((if ∃ j, f2 j = n then 1 else 0) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377721.P7259839528915633055

namespace A377721

/-- `∑[gcd(2, char[∑[(n+1)²]]+1)]` -/
def P7259839528915633055.Spec : Prop :=
  ∀ n, (P7259839528915633055.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P3739657276378464111

`and(comp[∑[n*n+1]-1], -1)`
-/

namespace A377721.P3739657276378464111
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) (-1)

end

end A377721.P3739657276378464111

namespace A377721

/-- `and(comp[∑[n*n+1]-1], -1)` -/
def P3739657276378464111.Spec : Prop :=
  ∀ n, P3739657276378464111.a n = A377721 (n + 1)

end A377721

/-! ## A377721.P16483150897911152486

`char[∑[n²]]+a(n-1)+1` with `a(0)=1`
-/

namespace A377721.P16483150897911152486
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + (a (n - 1) + 1)

end

end A377721.P16483150897911152486

namespace A377721

/-- `char[∑[n²]]+a(n-1)+1` -/
def P16483150897911152486.Spec : Prop :=
  ∀ n, (P16483150897911152486.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P15169813314533718119

`fp[∑[∑[2*n+1]]]+n+1`
-/

namespace A377721.P15169813314533718119
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + n + 1

end

end A377721.P15169813314533718119

namespace A377721

/-- `fp[∑[∑[2*n+1]]]+n+1` -/
def P15169813314533718119.Spec : Prop :=
  ∀ n, (P15169813314533718119.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P9055205978025920514

`∑[char[∑[(n+1)²]]]%41+1+n`
-/

namespace A377721.P9055205978025920514
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 41 + 1 + n

end

end A377721.P9055205978025920514

namespace A377721

/-- `∑[char[∑[(n+1)²]]]%41+1+n` -/
def P9055205978025920514.Spec : Prop :=
  ∀ n, (P9055205978025920514.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P17080431271253553386

`∑[char[∑[C(n+1, n)²]]]+n+1`
-/

namespace A377721.P17080431271253553386
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A377721.P17080431271253553386

namespace A377721

/-- `∑[char[∑[C(n+1, n)²]]]+n+1` -/
def P17080431271253553386.Spec : Prop :=
  ∀ n, (P17080431271253553386.a n : ℤ) = A377721 (n + 1)

end A377721

/-! ## A377721.P12231158142323976552

`∑[A253903(n)]+n`
-/

namespace A377721.P12231158142323976552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253903 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A377721.P12231158142323976552

namespace A377721

/-- `∑[A253903(n)]+n` -/
def P12231158142323976552.Spec : Prop :=
  ∀ n, P12231158142323976552.a n = A377721 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12231158142323976552.correct : P12231158142323976552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377721] [A377721.P12231158142323976552.f1, A377721.P12231158142323976552.a, A377721.P13608278594952562135.a] [A074279, A074279.P14114170349531926327.f3, A074279.P14114170349531926327.f2, A074279.P14114170349531926327.f1, A074279.P14114170349531926327.a, A253903, A253903.P5728462217858652956.f2, A253903.P5728462217858652956.f1, A253903.P5728462217858652956.a]

end A377721

/-! ## A377721.P8196462472327581559

`sqrt(A213083(n+1))+n`
-/

namespace A377721.P8196462472327581559
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A213083 (n + 1) : ℝ) + (n : ℝ)

end

end A377721.P8196462472327581559

namespace A377721

/-- `sqrt(A213083(n+1))+n` -/
def P8196462472327581559.Spec : Prop :=
  ∀ n, P8196462472327581559.a n = (A377721 (n + 1) : ℝ)

end A377721

/-! ## A377721.P3824223827033617242

`lt[1, A292781(n)²]`
-/

namespace A377721.P3824223827033617242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292781 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A377721.P3824223827033617242

namespace A377721

/-- `lt[1, A292781(n)²]` -/
def P3824223827033617242.Spec : Prop :=
  ∀ n, (P3824223827033617242.a n : ℤ) = A377721 (n + 1)

end A377721

/-!
# A377722: n appears n^4 times.

The programs for A377722, the canonical program `A377722.P5251673702475807750` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377722 has offset 1).

The definition of A377722 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377722.P9440567509591532640

`fp[∑[n^4]]`
-/

namespace A377722.P9440567509591532640
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A377722.P9440567509591532640

namespace A377722

/-- `fp[∑[n^4]]` -/
def P9440567509591532640.Spec : Prop :=
  ∀ n, (P9440567509591532640.a n : ℤ) = A377722 (n + 1)

end A377722

/-! ## A377722.P5251673702475807750

`∑[char[∑[n^4]]]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377722

/-- `∑[char[∑[n^4]]]` -/
def P5251673702475807750.Spec : Prop :=
  ∀ n, (P5251673702475807750.a n : ℤ) = A377722 (n + 1)

theorem P5251673702475807750.correct : P5251673702475807750.Spec := by
  intro n
  simp only [A377722, Nat.add_sub_cancel]

end A377722

/-! ## A377722.P6221465789817013344

`dr(fp[∑[n²²]])`
-/

namespace A377722.P6221465789817013344
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ)

end

end A377722.P6221465789817013344

namespace A377722

/-- `dr(fp[∑[n²²]])` -/
def P6221465789817013344.Spec : Prop :=
  ∀ n, (P6221465789817013344.a n : ℤ) = A377722 (n + 1)

end A377722

/-! ## A377722.P5620331503380705704

`dr(∑[char[∑[n²²]]])`
-/

namespace A377722.P5620331503380705704
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A377722.P5620331503380705704

namespace A377722

/-- `dr(∑[char[∑[n²²]]])` -/
def P5620331503380705704.Spec : Prop :=
  ∀ n, (P5620331503380705704.a n : ℤ) = A377722 (n + 1)

end A377722

/-! ## A377722.P17094246556310020959

`∑[char[∑[n²²]]]%22`
-/

namespace A377722.P17094246556310020959
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 22

end

end A377722.P17094246556310020959

namespace A377722

/-- `∑[char[∑[n²²]]]%22` -/
def P17094246556310020959.Spec : Prop :=
  ∀ n, (P17094246556310020959.a n : ℤ) = A377722 (n + 1)

end A377722

/-! ## A377722.P9780799715603643727

`char[∑[n²²]]+a(n-1)` with `a(0)=1`
-/

namespace A377722.P9780799715603643727
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + a (n - 1)

end

end A377722.P9780799715603643727

namespace A377722

/-- `char[∑[n²²]]+a(n-1)` -/
def P9780799715603643727.Spec : Prop :=
  ∀ n, (P9780799715603643727.a n : ℤ) = A377722 (n + 1)

end A377722

/-! ## A377722.P8729406796420094438

`comp[A231689(n)+n]-n`
-/

namespace A377722.P8729406796420094438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231689 n + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A377722.P8729406796420094438

namespace A377722

/-- `comp[A231689(n)+n]-n` -/
def P8729406796420094438.Spec : Prop :=
  ∀ n, P8729406796420094438.a n = A377722 (n + 1)

end A377722

/-! ## A377722.P15799465275947647559

`A007376(∑[char[∑[n²²]]])`
-/

namespace A377722.P15799465275947647559
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A377722.P15799465275947647559

namespace A377722

/-- `A007376(∑[char[∑[n²²]]])` -/
def P15799465275947647559.Spec : Prop :=
  ∀ n, P15799465275947647559.a n = A377722 (n + 1)

end A377722

/-! ## A377722.P5723541088783802882

`A198044(∑[char[∑[n²²]]])`
-/

namespace A377722.P5723541088783802882
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198044 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A377722.P5723541088783802882

namespace A377722

/-- `A198044(∑[char[∑[n²²]]])` -/
def P5723541088783802882.Spec : Prop :=
  ∀ n, P5723541088783802882.a n = A377722 (n + 1)

end A377722

/-! ## A377722.P7910248941395936519

`A194845(∑[char[∑[(n+1)²²]]]+1)`
-/

namespace A377722.P7910248941395936519
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194845 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A377722.P7910248941395936519

namespace A377722

/-- `A194845(∑[char[∑[(n+1)²²]]]+1)` -/
def P7910248941395936519.Spec : Prop :=
  ∀ n, P7910248941395936519.a n = A377722 (n + 1)

end A377722

/-!
# A377723: Numbers whose number of prime factors (counted with repetition) is greater than or equal to its smallest prime factor.

The programs for A377723, the canonical program `A377723.P18058257145428900685` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377723 has offset 1).

The definition of A377723 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377723.P18058257145428900685

`comp[A091377(1+n)-1]+1`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A377723

/-- `comp[A091377(1+n)-1]+1` -/
def P18058257145428900685.Spec : Prop :=
  ∀ n, (P18058257145428900685.a n : ℤ) = A377723 (n + 1)

theorem P18058257145428900685.correct : P18058257145428900685.Spec := by
  intro n
  simp only [A377723, Nat.add_sub_cancel]

end A377723

/-! ## A377723.P7085947493953243880

`∪[A091375(n+1), A091376(n+1)]`
-/

namespace A377723.P7085947493953243880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091376 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377723.P7085947493953243880

namespace A377723

/-- `∪[A091375(n+1), A091376(n+1)]` -/
def P7085947493953243880.Spec : Prop :=
  ∀ n, (P7085947493953243880.a n : ℤ) = A377723 (n + 1)

end A377723

/-! ## A377723.P11836383818007369382

`∪[A091375(1+n), A134333(n+1)]`
-/

namespace A377723.P11836383818007369382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091375 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A377723.P11836383818007369382

namespace A377723

/-- `∪[A091375(1+n), A134333(n+1)]` -/
def P11836383818007369382.Spec : Prop :=
  ∀ n, (P11836383818007369382.a n : ℤ) = A377723 (n + 1)

end A377723

/-! ## A377723.P2426094593328379539

`lt[A091371(n+1), 1]+1`
-/

namespace A377723.P2426094593328379539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091371 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A377723.P2426094593328379539

namespace A377723

/-- `lt[A091371(n+1), 1]+1` -/
def P2426094593328379539.Spec : Prop :=
  ∀ n, (P2426094593328379539.a n : ℤ) = A377723 (n + 1)

end A377723

/-! ## A377723.P13496153087522519631

`A020725(lt[A020639(n+1)+1-A073093(n+1), 1])`
-/

namespace A377723.P13496153087522519631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) + (1 - A073093 (n + 1))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A377723.P13496153087522519631

namespace A377723

/-- `A020725(lt[A020639(n+1)+1-A073093(n+1), 1])` -/
def P13496153087522519631.Spec : Prop :=
  ∀ n, P13496153087522519631.a n = A377723 (n + 1)

end A377723

/-! ## A377723.P9780506910406896925

`lt[A020639(n+1), A001222(A004275(n+2))]+1`
-/

namespace A377723.P9780506910406896925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A004275 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A377723.P9780506910406896925

namespace A377723

/-- `lt[A020639(n+1), A001222(A004275(n+2))]+1` -/
def P9780506910406896925.Spec : Prop :=
  ∀ n, (P9780506910406896925.a n : ℤ) = A377723 (n + 1)

end A377723

/-! ## A377723.P6896175337025202329

`lt[A091371(A233583(n+1)), 1]`
-/

namespace A377723.P6896175337025202329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091371 (A233583 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A377723.P6896175337025202329

namespace A377723

/-- `lt[A091371(A233583(n+1)), 1]` -/
def P6896175337025202329.Spec : Prop :=
  ∀ n, (P6896175337025202329.a n : ℤ) = A377723 (n + 1)

end A377723

/-!
# A377724: Smallest k such that 4^(5*4^n) - k is a safe prime.

The programs for A377724, there is no canonical definition to state claims against.
-/

/-! ## A377724.P15696151068169826445

`A057821(A002066(n))`
-/

namespace A377724.P15696151068169826445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057821 (A002066 n).toNat

end

end A377724.P15696151068169826445

/-!
# A377725: Length of the short leg of the unique primitive Pythagorean triple whose inradius is A002315(n) and such that its long leg and its hypotenuse are consecutive natural numbers.

The programs for A377725, the canonical program `A377725.P10966813579059079895` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377725 has offset 0).

The definition of A377725 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377725.P13773655436199115244

`ogf((3-6x-x^2)/(1-7x+7x^2-x^3))`
-/

namespace A377725.P13773655436199115244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -6, -1] [1, -7, 7, -1] n

end

end A377725.P13773655436199115244

namespace A377725

/-- `ogf((3-6x-x^2)/(1-7x+7x^2-x^3))` -/
def P13773655436199115244.Spec : Prop :=
  ∀ n, P13773655436199115244.a n = A377725 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13773655436199115244.correct : P13773655436199115244.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377725, Nat.add_sub_cancel, A377725.P13773655436199115244.a, A377725.P10966813579059079895.a, A002315, A002315.P5084403563182278193.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [3, -6, -1] [1, -7, 7, -1] [1] [1, -7, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A377725

/-! ## A377725.P10966813579059079895

`2*A002315(n)+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377725

/-- `2*A002315(n)+1` -/
def P10966813579059079895.Spec : Prop :=
  ∀ n, P10966813579059079895.a n = A377725 n

theorem P10966813579059079895.correct : P10966813579059079895.Spec := by
  intro n
  simp only [A377725]

end A377725

/-! ## A377725.P9917159772924840428

`Δ[∑{#}[n, C(2*n, 2*#)*2^#]]+1`
-/

namespace A377725.P9917159772924840428
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), Nat.choose (2 * n) (2 * k) * 2 ^ k

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1

end

end A377725.P9917159772924840428

namespace A377725

/-- `Δ[∑{#}[n, C(2*n, 2*#)*2^#]]+1` -/
def P9917159772924840428.Spec : Prop :=
  ∀ n, P9917159772924840428.a n = A377725 n

end A377725

/-! ## A377725.P10798888462370078704

`2*∑{#}[n, 2^#*C(2*n+1, 2*#)]+1`
-/

namespace A377725.P10798888462370078704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ k ∈ Finset.range (f1 n + 1), 2 ^ k * Nat.choose (2 * n + 1) (2 * k)) + 1

end

end A377725.P10798888462370078704

namespace A377725

/-- `2*∑{#}[n, 2^#*C(2*n+1, 2*#)]+1` -/
def P10798888462370078704.Spec : Prop :=
  ∀ n, (P10798888462370078704.a n : ℤ) = A377725 n

end A377725

/-! ## A377725.P310623698780049564

`A362545(n)+2`
-/

namespace A377725.P310623698780049564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362545 n + 2

end

end A377725.P310623698780049564

namespace A377725

/-- `A362545(n)+2` -/
def P310623698780049564.Spec : Prop :=
  ∀ n, P310623698780049564.a n = A377725 n

/-- Found by the tactic `unfold_references`. -/
theorem P310623698780049564.correct : P310623698780049564.Spec := by
  intro n
  simp only [A377725, Nat.add_sub_cancel, A377725.P310623698780049564.a, A377725.P10966813579059079895.a, A002315, A002315.P5084403563182278193.a, A362545, A362545.P6428571546983445576.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A377725

/-! ## A377725.P15675732167055008934

`A124696(Δ[n²])`
-/

namespace A377725.P15675732167055008934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124696 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A377725.P15675732167055008934

namespace A377725

/-- `A124696(Δ[n²])` -/
def P15675732167055008934.Spec : Prop :=
  ∀ n, P15675732167055008934.a n = A377725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15675732167055008934.correct : P15675732167055008934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377725] [A377725.P15675732167055008934.f1, A377725.P15675732167055008934.a, A377725.P10966813579059079895.a] [A002315, A002315.P5084403563182278193.a, A124696, A124696.P12068987899315503259.a]

end A377725

/-! ## A377725.P1520711341365679767

`A182143(Δ[n²])`
-/

namespace A377725.P1520711341365679767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182143 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A377725.P1520711341365679767

namespace A377725

/-- `A182143(Δ[n²])` -/
def P1520711341365679767.Spec : Prop :=
  ∀ n, P1520711341365679767.a n = A377725 n

end A377725

/-! ## A377725.P14068524959577727110

`A077444(n+1)+1`
-/

namespace A377725.P14068524959577727110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077444 (n + 1) + 1

end

end A377725.P14068524959577727110

namespace A377725

/-- `A077444(n+1)+1` -/
def P14068524959577727110.Spec : Prop :=
  ∀ n, P14068524959577727110.a n = A377725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14068524959577727110.correct : P14068524959577727110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377725] [A377725.P14068524959577727110.a, A377725.P10966813579059079895.a] [A002315, A002315.P5084403563182278193.a, A077444, A077444.P16963848625483484455.a]

end A377725

/-! ## A377725.P12176956444720268283

`1+A041010(2*n)`
-/

namespace A377725.P12176956444720268283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A041010 (2 * n)

end

end A377725.P12176956444720268283

namespace A377725

/-- `1+A041010(2*n)` -/
def P12176956444720268283.Spec : Prop :=
  ∀ n, P12176956444720268283.a n = A377725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12176956444720268283.correct : P12176956444720268283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377725] [A377725.P12176956444720268283.a, A377725.P10966813579059079895.a] [A002315, A002315.P5084403563182278193.a, A041010, A041010.P2487610298239819987.a]

end A377725

/-! ## A377725.P17984513067150834773

`4*A046090(n)-1`
-/

namespace A377725.P17984513067150834773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A046090 n - 1

end

end A377725.P17984513067150834773

namespace A377725

/-- `4*A046090(n)-1` -/
def P17984513067150834773.Spec : Prop :=
  ∀ n, P17984513067150834773.a n = A377725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17984513067150834773.correct : P17984513067150834773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377725] [A377725.P17984513067150834773.a, A377725.P10966813579059079895.a] [A002315, A002315.P5084403563182278193.a, A046090, A046090.P5392901098654976716.a]

end A377725

/-! ## A377725.P2529237815752120652

`4*A001652(n)+3`
-/

namespace A377725.P2529237815752120652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A001652 n + 3

end

end A377725.P2529237815752120652

namespace A377725

/-- `4*A001652(n)+3` -/
def P2529237815752120652.Spec : Prop :=
  ∀ n, P2529237815752120652.a n = A377725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2529237815752120652.correct : P2529237815752120652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377725] [A377725.P2529237815752120652.a, A377725.P10966813579059079895.a] [A001652, A001652.P6132989287930925608.a, A002315, A002315.P5084403563182278193.a]

end A377725

/-! ## A377725.P9623989006169824498

`A002203(Δ[n²])+1`
-/

namespace A377725.P9623989006169824498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A377725.P9623989006169824498

namespace A377725

/-- `A002203(Δ[n²])+1` -/
def P9623989006169824498.Spec : Prop :=
  ∀ n, P9623989006169824498.a n = A377725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9623989006169824498.correct : P9623989006169824498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377725] [A377725.P9623989006169824498.f1, A377725.P9623989006169824498.a, A377725.P10966813579059079895.a] [A002203, A002203.P17775519618444720850.a, A002315, A002315.P5084403563182278193.a]

end A377725

/-! ## A377725.P17593207181235774760

`A080039(Δ[n²])+1`
-/

namespace A377725.P17593207181235774760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080039 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A377725.P17593207181235774760

namespace A377725

/-- `A080039(Δ[n²])+1` -/
def P17593207181235774760.Spec : Prop :=
  ∀ n, P17593207181235774760.a n = A377725 n

end A377725

/-! ## A377725.P17319730837596201219

`A099425(Δ[n²])+1`
-/

namespace A377725.P17319730837596201219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099425 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A377725.P17319730837596201219

namespace A377725

/-- `A099425(Δ[n²])+1` -/
def P17319730837596201219.Spec : Prop :=
  ∀ n, P17319730837596201219.a n = A377725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17319730837596201219.correct : P17319730837596201219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377725] [A377725.P17319730837596201219.f1, A377725.P17319730837596201219.a, A377725.P10966813579059079895.a] [A002315, A002315.P5084403563182278193.a, A099425, A099425.P6176128933877223829.a]

end A377725

/-! ## A377725.P11717534176618237818

`A129744(Δ[n²])+1`
-/

namespace A377725.P11717534176618237818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129744 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A377725.P11717534176618237818

namespace A377725

/-- `A129744(Δ[n²])+1` -/
def P11717534176618237818.Spec : Prop :=
  ∀ n, P11717534176618237818.a n = A377725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11717534176618237818.correct : P11717534176618237818.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377725] [A377725.P11717534176618237818.f1, A377725.P11717534176618237818.a, A377725.P10966813579059079895.a] [A002315, A002315.P5084403563182278193.a, A129744, A129744.P3191332359840827283.a]

end A377725

/-! ## A377725.P333622570948503314

`A162484(Δ[n²])+1`
-/

namespace A377725.P333622570948503314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162484 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A377725.P333622570948503314

namespace A377725

/-- `A162484(Δ[n²])+1` -/
def P333622570948503314.Spec : Prop :=
  ∀ n, P333622570948503314.a n = A377725 n

end A377725

/-! ## A377725.P2776740464530235388

`A051927(Δ[n²])+2`
-/

namespace A377725.P2776740464530235388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051927 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 2

end

end A377725.P2776740464530235388

namespace A377725

/-- `A051927(Δ[n²])+2` -/
def P2776740464530235388.Spec : Prop :=
  ∀ n, P2776740464530235388.a n = A377725 n

end A377725

/-! ## A377725.P11550074683269101961

`A100227(Δ[n²])+2`
-/

namespace A377725.P11550074683269101961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100227 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 2

end

end A377725.P11550074683269101961

namespace A377725

/-- `A100227(Δ[n²])+2` -/
def P11550074683269101961.Spec : Prop :=
  ∀ n, P11550074683269101961.a n = A377725 n

end A377725

/-! ## A377725.P10137722814788664012

`A162485(Δ[n²])-1`
-/

namespace A377725.P10137722814788664012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162485 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A377725.P10137722814788664012

namespace A377725

/-- `A162485(Δ[n²])-1` -/
def P10137722814788664012.Spec : Prop :=
  ∀ n, P10137722814788664012.a n = A377725 n

end A377725

/-! ## A377725.P14123783908289798829

`1+A002203(2*n+1)`
-/

namespace A377725.P14123783908289798829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A002203 (2 * n + 1)

end

end A377725.P14123783908289798829

namespace A377725

/-- `1+A002203(2*n+1)` -/
def P14123783908289798829.Spec : Prop :=
  ∀ n, P14123783908289798829.a n = A377725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14123783908289798829.correct : P14123783908289798829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377725] [A377725.P14123783908289798829.a, A377725.P10966813579059079895.a] [A002203, A002203.P17775519618444720850.a, A002315, A002315.P5084403563182278193.a]

end A377725

/-!
# A377726: Length of the long leg of the unique primitive Pythagorean triple (x,y,z) such that (x-y+z)/2 is A002315(n) and such that its long leg and its hypotenuse are consecutive natural numbers.

The programs for A377726, the canonical program `A377726.P10665330491965238398` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377726 has offset 0).

The definition of A377726 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377726.P6726902582106748839

`ogf((84x-164x^2-52x^3+4x^4)/(1-41x+246x^2-246x^3+41x^4-x^5))`
-/

namespace A377726.P6726902582106748839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 84, -164, -52, 4] [1, -41, 246, -246, 41, -1] n

end

end A377726.P6726902582106748839

namespace A377726

/-- `ogf((84x-164x^2-52x^3+4x^4)/(1-41x+246x^2-246x^3+41x^4-x^5))` -/
def P6726902582106748839.Spec : Prop :=
  ∀ n, P6726902582106748839.a n = A377726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6726902582106748839.correct : P6726902582106748839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377726] [A377726.P6726902582106748839.a, A377726.P10665330491965238398.a] [A002315, A002315.P5084403563182278193.a]

end A377726

/-! ## A377726.P10665330491965238398

`2*A002315(n)*(A002315(n)-1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377726

/-- `2*A002315(n)*(A002315(n)-1)` -/
def P10665330491965238398.Spec : Prop :=
  ∀ n, P10665330491965238398.a n = A377726 n

theorem P10665330491965238398.correct : P10665330491965238398.Spec := by
  intro n
  simp only [A377726]

end A377726

/-! ## A377726.P13011182032567484213

`4*C(A002315(n), 2)`
-/

namespace A377726.P13011182032567484213
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose (A002315 n).toNat 2

end

end A377726.P13011182032567484213

namespace A377726

/-- `4*C(A002315(n), 2)` -/
def P13011182032567484213.Spec : Prop :=
  ∀ n, (P13011182032567484213.a n : ℤ) = A377726 n

end A377726

/-! ## A377726.P14426779739863042249

`4*C(A001333(2*n+1), 2)`
-/

namespace A377726.P14426779739863042249
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose (A001333 (2 * n + 1)).toNat 2

end

end A377726.P14426779739863042249

namespace A377726

/-- `4*C(A001333(2*n+1), 2)` -/
def P14426779739863042249.Spec : Prop :=
  ∀ n, (P14426779739863042249.a n : ℤ) = A377726 n

end A377726

/-! ## A377726.P13050654508816466410

`A378965(n)-A002315(n)`
-/

namespace A377726.P13050654508816466410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378965 n - A002315 n

end

end A377726.P13050654508816466410

namespace A377726

/-- `A378965(n)-A002315(n)` -/
def P13050654508816466410.Spec : Prop :=
  ∀ n, P13050654508816466410.a n = A377726 n

/-- Found by the tactic `unfold_references`. -/
theorem P13050654508816466410.correct : P13050654508816466410.Spec := by
  intro n
  simp only [A377726, Nat.add_sub_cancel, A377726.P13050654508816466410.a, A377726.P10665330491965238398.a, A002315, A002315.P5084403563182278193.a, A378965, A378965.P16390378883255238781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A377726

/-! ## A377726.P15560709356795153442

`A379508(n)-A362545(n)`
-/

namespace A377726.P15560709356795153442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379508 n - A362545 n

end

end A377726.P15560709356795153442

namespace A377726

/-- `A379508(n)-A362545(n)` -/
def P15560709356795153442.Spec : Prop :=
  ∀ n, P15560709356795153442.a n = A377726 n

/-- Found by the tactic `unfold_references`. -/
theorem P15560709356795153442.correct : P15560709356795153442.Spec := by
  intro n
  simp only [A377726, Nat.add_sub_cancel, A377726.P15560709356795153442.a, A377726.P10665330491965238398.a, A002315, A002315.P5084403563182278193.a, A362545, A362545.P6428571546983445576.a, A379508, A379508.P17211813283351291404.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A377726

/-! ## A377726.P1789347040776182051

`Δ[A003499(n)]*A001652(n)`
-/

namespace A377726.P1789347040776182051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003499 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001652 n

end

end A377726.P1789347040776182051

namespace A377726

/-- `Δ[A003499(n)]*A001652(n)` -/
def P1789347040776182051.Spec : Prop :=
  ∀ n, P1789347040776182051.a n = A377726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1789347040776182051.correct : P1789347040776182051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377726] [A377726.P1789347040776182051.f1, A377726.P1789347040776182051.a, A377726.P10665330491965238398.a] [A001652, A001652.P6132989287930925608.a, A002315, A002315.P5084403563182278193.a, A003499, A003499.P14975825228902094244.a]

end A377726

/-! ## A377726.P4386319549626463914

`Δ[A002203(2*n)]*A001652(n)`
-/

namespace A377726.P4386319549626463914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001652 n

end

end A377726.P4386319549626463914

namespace A377726

/-- `Δ[A002203(2*n)]*A001652(n)` -/
def P4386319549626463914.Spec : Prop :=
  ∀ n, P4386319549626463914.a n = A377726 n

end A377726

/-! ## A377726.P1924854367100820298

`(A002315(n)-1)*A077444(n+1)`
-/

namespace A377726.P1924854367100820298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002315 n - 1) * A077444 (n + 1)

end

end A377726.P1924854367100820298

namespace A377726

/-- `(A002315(n)-1)*A077444(n+1)` -/
def P1924854367100820298.Spec : Prop :=
  ∀ n, P1924854367100820298.a n = A377726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1924854367100820298.correct : P1924854367100820298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377726] [A377726.P1924854367100820298.a, A377726.P10665330491965238398.a] [A002315, A002315.P5084403563182278193.a, A077444, A077444.P16963848625483484455.a]

end A377726

/-! ## A377726.P104906791247281486

`A378965(n)-A001333(2*n+1)`
-/

namespace A377726.P104906791247281486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378965 n - A001333 (2 * n + 1)

end

end A377726.P104906791247281486

namespace A377726

/-- `A378965(n)-A001333(2*n+1)` -/
def P104906791247281486.Spec : Prop :=
  ∀ n, P104906791247281486.a n = A377726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P104906791247281486.correct : P104906791247281486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377726] [A377726.P104906791247281486.a, A377726.P10665330491965238398.a] [A001333, A001333.P7655660048620087713.a, A002315, A002315.P5084403563182278193.a, A378965, A378965.P16390378883255238781.a]

end A377726

/-!
# A377727: Number of digit patterns of length n that satisfy no divisibility rules but do not generate primes.

The programs for A377727, there is no canonical definition to state claims against.
-/

/-! ## A377727.P7266473161593528007

`A376918(n+1)-A267013(n+1)`
-/

namespace A377727.P7266473161593528007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376918 (n + 1) - A267013 (n + 1)

end

end A377727.P7266473161593528007

/-! ## A377727.P4897712052866086066

`A164864(n+1)-(A378199(n+1)+A267013(n+1))`
-/

namespace A377727.P4897712052866086066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164864 (n + 1) - (A378199 (n + 1) + A267013 (n + 1))

end

end A377727.P4897712052866086066

/-! ## A377727.P600068109225236480

`A145004(C(n, 9))`
-/

namespace A377727.P600068109225236480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145004 (Nat.choose n 9)

end

end A377727.P600068109225236480

/-! ## A377727.P14090911240335649648

`A291759(5+C(n, 9)^3)`
-/

namespace A377727.P14090911240335649648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291759 (5 + Nat.choose n 9 ^ 3)

end

end A377727.P14090911240335649648

/-! ## A377727.P5533099063717048027

`A097087((row(2*n)+1)*C(n, 9))`
-/

namespace A377727.P5533099063717048027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097087 ((SequenceMachineLib.triRow (2 * n) + 1) * Nat.choose n 9)

end

end A377727.P5533099063717048027

/-!
# A377728: Convolution of Leonardo numbers with Jacobsthal numbers.

The programs for A377728, the canonical program `A377728.P3167466172957171256` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377728 has offset 0).

The definition of A377728 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377728.P3167466172957171256

`ogf((x-x^2+x^3)/(1-3x+5x^3-x^4-2x^5))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377728

/-- `ogf((x-x^2+x^3)/(1-3x+5x^3-x^4-2x^5))` -/
def P3167466172957171256.Spec : Prop :=
  ∀ n, P3167466172957171256.a n = A377728 n

theorem P3167466172957171256.correct : P3167466172957171256.Spec := by
  intro n
  simp only [A377728]

end A377728

/-! ## A377728.P12513667672283676367

`A167821(1+n)+and(1, n)`
-/

namespace A377728.P12513667672283676367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167821 (1 + n) + (Nat.land 1 n : ℤ)

end

end A377728.P12513667672283676367

namespace A377728

/-- `A167821(1+n)+and(1, n)` -/
def P12513667672283676367.Spec : Prop :=
  ∀ n, P12513667672283676367.a n = A377728 n

end A377728

/-! ## A377728.P18298757384368993840

`A119587(n+1)-(n+1)%2`
-/

namespace A377728.P18298757384368993840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119587 (n + 1) - (((n + 1) % 2 : ℕ) : ℤ)

end

end A377728.P18298757384368993840

namespace A377728

/-- `A119587(n+1)-(n+1)%2` -/
def P18298757384368993840.Spec : Prop :=
  ∀ n, P18298757384368993840.a n = A377728 n

end A377728

/-! ## A377728.P16653431020867421654

`∑{#}[floor((n+1)/2), C(n+1-#, #)*A296953(#)]`
-/

namespace A377728.P16653431020867421654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n + 1 : ℤ) - (k : ℤ)).toNat k : ℤ) * A296953 k

end

end A377728.P16653431020867421654

namespace A377728

/-- `∑{#}[floor((n+1)/2), C(n+1-#, #)*A296953(#)]` -/
def P16653431020867421654.Spec : Prop :=
  ∀ n, P16653431020867421654.a n = A377728 n

end A377728

/-! ## A377728.P7667033957001193499

`A126646(n)-A066629(n)`
-/

namespace A377728.P7667033957001193499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - A066629 n

end

end A377728.P7667033957001193499

namespace A377728

/-- `A126646(n)-A066629(n)` -/
def P7667033957001193499.Spec : Prop :=
  ∀ n, P7667033957001193499.a n = A377728 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7667033957001193499.correct : P7667033957001193499.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377728, Nat.add_sub_cancel, A377728.P7667033957001193499.a, A377728.P3167466172957171256.a, A066629, A066629.P3516911385192021662.a, A126646, A126646.P3746310572697910447.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, -1, 1] [1, -3, 0, 5, -1, -2] [1] [1, -3, 0, 5, -1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A377728

/-! ## A377728.P18132277573828425051

`A084173(n)-A131269(n)`
-/

namespace A377728.P18132277573828425051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084173 n - A131269 n

end

end A377728.P18132277573828425051

namespace A377728

/-- `A084173(n)-A131269(n)` -/
def P18132277573828425051.Spec : Prop :=
  ∀ n, P18132277573828425051.a n = A377728 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18132277573828425051.correct : P18132277573828425051.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A377728, Nat.add_sub_cancel, A377728.P18132277573828425051.a, A377728.P3167466172957171256.a, A084173, A084173.P9361734417861287204.a, A131269, A131269.P8359004647041134044.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 1, -1, 1] [1, -3, 0, 5, -1, -2] [1, -3, 1, 3, -2] [1, -6, 10, 5, -27, 12, 20, -15, -4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A377728

/-! ## A377728.P16422277333620234122

`A131403(n)-A109613(n)`
-/

namespace A377728.P16422277333620234122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131403 n - A109613 n

end

end A377728.P16422277333620234122

namespace A377728

/-- `A131403(n)-A109613(n)` -/
def P16422277333620234122.Spec : Prop :=
  ∀ n, P16422277333620234122.a n = A377728 n

end A377728

/-! ## A377728.P13339906955751039589

`A264038(n)-A074331(n)`
-/

namespace A377728.P13339906955751039589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264038 n - A074331 n

end

end A377728.P13339906955751039589

namespace A377728

/-- `A264038(n)-A074331(n)` -/
def P13339906955751039589.Spec : Prop :=
  ∀ n, P13339906955751039589.a n = A377728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13339906955751039589.correct : P13339906955751039589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377728] [A377728.P13339906955751039589.a, A377728.P3167466172957171256.a] [A074331, A074331.P15331780069514350859.a, A264038, A264038.P9507820309913421679.a, A000032, A000032.P8352177345629330861.a, A014551, A014551.P15201545406723710920.a]

end A377728

/-! ## A377728.P3875813067441279228

`A167821(n+1)+A000035(n)`
-/

namespace A377728.P3875813067441279228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167821 (n + 1) + A000035 n

end

end A377728.P3875813067441279228

namespace A377728

/-- `A167821(n+1)+A000035(n)` -/
def P3875813067441279228.Spec : Prop :=
  ∀ n, P3875813067441279228.a n = A377728 n

end A377728

/-! ## A377728.P13084888181836959439

`A101351(n+1)-A245738(n+3)`
-/

namespace A377728.P13084888181836959439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101351 (n + 1) - A245738 (n + 3)

end

end A377728.P13084888181836959439

namespace A377728

/-- `A101351(n+1)-A245738(n+3)` -/
def P13084888181836959439.Spec : Prop :=
  ∀ n, P13084888181836959439.a n = A377728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13084888181836959439.correct : P13084888181836959439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377728] [A377728.P13084888181836959439.a, A377728.P3167466172957171256.a] [A101351, A101351.P5049263771825807542.a, A245738, A245738.P17389580106459038268.a, A000045, A000045.P11838749114346432762.a]

end A377728

/-! ## A377728.P17358736626564409461

`A074878(n+1)-A051049(n)`
-/

namespace A377728.P17358736626564409461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074878 (n + 1) - A051049 n

end

end A377728.P17358736626564409461

namespace A377728

/-- `A074878(n+1)-A051049(n)` -/
def P17358736626564409461.Spec : Prop :=
  ∀ n, P17358736626564409461.a n = A377728 n

end A377728

/-!
# A377729: a(n) is the smallest number which can be represented as the sum of n distinct nonzero n-gonal numbers in exactly 2 ways.

The programs for A377729, there is no canonical definition to state claims against.
-/

/-! ## A377729.P7286161031987908070

`ogf((19-5x-98x^2+199x^3-171x^4+72x^5-12x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A377729.P7286161031987908070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [19, -5, -98, 199, -171, 72, -12] [1, -5, 10, -10, 5, -1] n

end

end A377729.P7286161031987908070

/-!
# A377730: Number of integers less than n that have the same greatest prime factor as n.

The programs for A377730, there is no canonical definition to state claims against.
-/

/-! ## A377730.P4891745425427169350

`A078899(n+1)-1`
-/

namespace A377730.P4891745425427169350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078899 (n + 1) - 1

end

end A377730.P4891745425427169350

/-! ## A377730.P17455266979750647815

`log2(Δ[A339509(n)])`
-/

namespace A377730.P17455266979750647815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339509 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ)

end

end A377730.P17455266979750647815

/-! ## A377730.P8950891721575745223

`A023443(A078899(1+n))`
-/

namespace A377730.P8950891721575745223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A078899 (1 + n)).toNat

end

end A377730.P8950891721575745223

/-! ## A377730.P8765298785672738706

`A377734(2*A078899(n+1))`
-/

namespace A377730.P8765298785672738706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377734 (2 * A078899 (n + 1)).toNat

end

end A377730.P8765298785672738706

/-! ## A377730.P4804092855149871136

`log2(A339509(1+n)-A339509(n))`
-/

namespace A377730.P4804092855149871136
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A339509 (1 + n) - A339509 n : ℝ)

end

end A377730.P4804092855149871136

/-! ## A377730.P1100385417502379174

`A003056(C(A078899(n+1), 2))`
-/

namespace A377730.P1100385417502379174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (Nat.choose (A078899 (n + 1)).toNat 2)

end

end A377730.P1100385417502379174

/-! ## A377730.P9514582372110586173

`A214526(A078899(n+1)²)`
-/

namespace A377730.P9514582372110586173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214526 (A078899 (n + 1) ^ 2).toNat

end

end A377730.P9514582372110586173

/-! ## A377730.P9908250630010554681

`A117010(n+1)%A078899(n+1)`
-/

namespace A377730.P9908250630010554681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117010 (n + 1)) (A078899 (n + 1))

end

end A377730.P9908250630010554681

/-! ## A377730.P3502884320020571018

`A083800(n+1)%A078899(n+1)`
-/

namespace A377730.P3502884320020571018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083800 (n + 1)) (A078899 (n + 1))

end

end A377730.P3502884320020571018

/-! ## A377730.P5523405053931772137

`A070198(n)%A078899(n+1)`
-/

namespace A377730.P5523405053931772137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A078899 (n + 1))

end

end A377730.P5523405053931772137

/-! ## A377730.P11848858234948493486

`A079782(n+1)%A078899(n+1)`
-/

namespace A377730.P11848858234948493486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A078899 (n + 1))

end

end A377730.P11848858234948493486

/-! ## A377730.P6558272405828185441

`A083685(n+1)%A078899(n+1)`
-/

namespace A377730.P6558272405828185441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A078899 (n + 1))

end

end A377730.P6558272405828185441

/-! ## A377730.P4654211465004431500

`A121934(n+1)%A078899(n+1)`
-/

namespace A377730.P4654211465004431500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A078899 (n + 1))

end

end A377730.P4654211465004431500

/-! ## A377730.P11282716791625211971

`A377734(A298268(n+1))`
-/

namespace A377730.P11282716791625211971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377734 (A298268 (n + 1)).toNat

end

end A377730.P11282716791625211971

/-! ## A377730.P16316454901420596950

`A000005(Δ[A339509(n)])-1`
-/

namespace A377730.P16316454901420596950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339509 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (f1 (n + 1) - f1 n).toNat - 1

end

end A377730.P16316454901420596950

/-! ## A377730.P16004172762587526066

`A030494(n+1)%A078899(n+1)`
-/

namespace A377730.P16004172762587526066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A078899 (n + 1))

end

end A377730.P16004172762587526066

/-! ## A377730.P7695178691619321595

`A072828(n+1)%A078899(n+1)`
-/

namespace A377730.P7695178691619321595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A078899 (n + 1))

end

end A377730.P7695178691619321595

/-!
# A377732: Numbers k such that max{d|k, d <= sqrt(k)} + min{d|k, d >= sqrt(k)} is a square.

The programs for A377732, there is no canonical definition to state claims against.
-/

/-! ## A377732.P3489796356979566517

`eq[1, A007913(A063655(n+1))]+1`
-/

namespace A377732.P3489796356979566517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A063655 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A377732.P3489796356979566517

/-!
# A377733: Numbers k such that k and k+1 are both terms in A377732.

The programs for A377733, there is no canonical definition to state claims against.
-/

/-! ## A377733.P1797582096021088543

`∩[A377732(n+1)-1, A377732(n+1)]`
-/

namespace A377733.P1797582096021088543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377732 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377732 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377733.P1797582096021088543

/-! ## A377733.P10510529770250126798

`∩[A023443(A377732(n+1)), A377732(n+1)]`
-/

namespace A377733.P10510529770250126798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A377732 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377732 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377733.P10510529770250126798

/-!
# A377734: Number of integers less than n that have the same smallest prime factor as n.

The programs for A377734, there is no canonical definition to state claims against.
-/

/-! ## A377734.P2516897402826759486

`A078898(n+1)-1`
-/

namespace A377734.P2516897402826759486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (n + 1) - 1

end

end A377734.P2516897402826759486

/-! ## A377734.P16832124273640053841

`Δ[∑[A078898(n)]-n]`
-/

namespace A377734.P16832124273640053841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377734.P16832124273640053841

/-! ## A377734.P16790569752806912162

`∑{d}[n+1, A305804(#)]-1`
-/

namespace A377734.P16790569752806912162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A305804 d - 1

end

end A377734.P16790569752806912162

/-! ## A377734.P367846921256607277

`A023443(A078898(1+n))`
-/

namespace A377734.P367846921256607277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A078898 (1 + n)).toNat

end

end A377734.P367846921256607277

/-! ## A377734.P5788840152798226579

`A078898(A249744(n+1))`
-/

namespace A377734.P5788840152798226579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A249744 (n + 1)).toNat

end

end A377734.P5788840152798226579

/-! ## A377734.P5080400194523306275

`A249738(2*A078898(n+1))`
-/

namespace A377734.P5080400194523306275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249738 (2 * A078898 (n + 1)).toNat

end

end A377734.P5080400194523306275

/-! ## A377734.P11471658133361382462

`log2(Δ[A339510(n)])`
-/

namespace A377734.P11471658133361382462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339510 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ)

end

end A377734.P11471658133361382462

/-!
# A377735: Cogrowth sequence of the 16-element group Q8 X C2 = <S,T,U | S^4, T^4, U^2, STS^3T, S^2U^2, [S,U], [T,U]>.

The programs for A377735, the canonical program `A377735.P11338158900092844257` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377735 has offset 0).

The definition of A377735 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377735.P11338158900092844257

`ogf((1-7x-3x^2-27x^3)/(1-8x-2x^2-72x^3+81x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377735

/-- `ogf((1-7x-3x^2-27x^3)/(1-8x-2x^2-72x^3+81x^4))` -/
def P11338158900092844257.Spec : Prop :=
  ∀ n, P11338158900092844257.a n = A377735 n

theorem P11338158900092844257.correct : P11338158900092844257.Spec := by
  intro n
  simp only [A377735]

end A377735

/-!
# A377737: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 - log(1-2*x) / 2) ).

The programs for A377737, there is no canonical definition to state claims against.
-/

/-! ## A377737.P307477837209583121

`A326547(A335637(n))+A195193(n+1)`
-/

namespace A377737.P307477837209583121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326547 (A335637 n).toNat + A195193 (n + 1)

end

end A377737.P307477837209583121

/-! ## A377737.P11644273753908317160

`xor(A195193(n+1), A377730(A377735(n)))`
-/

namespace A377737.P11644273753908317160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A195193 (n + 1)) (A377730 (A377735 n).toNat)

end

end A377737.P11644273753908317160

/-!
# A377740: E.g.f. satisfies A(x) = exp(x) * (1 + x * A(x))^2.

The programs for A377740, the canonical program `A377740.P6640302430282032303` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377740 has offset 0).

The definition of A377740 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377740.P6640302430282032303

`n!*∑{#}[n, (#+1)^(n-#-1)*C(2*#+2, #)/(n-#)!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377740

/-- `n!*∑{#}[n, (#+1)^(n-#-1)*C(2*#+2, #)/(n-#)!]` -/
def P6640302430282032303.Spec : Prop :=
  ∀ n, P6640302430282032303.a n = (A377740 n : ℚ)

end A377740

/-! ## A377740.P16756512937747170574

`A295238(n+1)/(n+1)`
-/

namespace A377740.P16756512937747170574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295238 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A377740.P16756512937747170574

namespace A377740

/-- `A295238(n+1)/(n+1)` -/
def P16756512937747170574.Spec : Prop :=
  ∀ n, P16756512937747170574.a n = (A377740 n : ℚ)

end A377740

/-!
# A377741: E.g.f. satisfies A(x) = exp(x) * (1 + x * A(x))^3.

The programs for A377741, the canonical program `A377741.P7449320522861847299` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377741 has offset 0).

The definition of A377741 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377741.P7449320522861847299

`n!*∑{#}[n, (#+1)^(n-#-1)*C(3*#+3, #)/(n-#)!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377741

/-- `n!*∑{#}[n, (#+1)^(n-#-1)*C(3*#+3, #)/(n-#)!]` -/
def P7449320522861847299.Spec : Prop :=
  ∀ n, P7449320522861847299.a n = (A377741 n : ℚ)

end A377741

/-! ## A377741.P1610595427334650453

`A364983(n+1)/(n+1)`
-/

namespace A377741.P1610595427334650453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A364983 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A377741.P1610595427334650453

namespace A377741

/-- `A364983(n+1)/(n+1)` -/
def P1610595427334650453.Spec : Prop :=
  ∀ n, P1610595427334650453.a n = (A377741 n : ℚ)

end A377741

/-! ## A377741.P16589523174478723200

`record[A364983(A038568(n))/A038568(n)]`
-/

namespace A377741.P16589523174478723200
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A364983 (A038568 n).toNat : ℚ) / (A038568 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A377741.P16589523174478723200

namespace A377741

/-- `record[A364983(A038568(n))/A038568(n)]` -/
def P16589523174478723200.Spec : Prop :=
  ∀ n, P16589523174478723200.a n = (A377741 n : ℚ)

end A377741

/-!
# A377742: E.g.f. satisfies A(x) = exp(x) / (1 - x * A(x))^2.

The programs for A377742, the canonical program `A377742.P8588812125645939163` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377742 has offset 0).

The definition of A377742 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377742.P8588812125645939163

`n!*∑{#}[n, (#+1)^(n-#-1)*C(3*#+1, #)/(n-#)!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377742

/-- `n!*∑{#}[n, (#+1)^(n-#-1)*C(3*#+1, #)/(n-#)!]` -/
def P8588812125645939163.Spec : Prop :=
  ∀ n, P8588812125645939163.a n = (A377742 n : ℚ)

end A377742

/-!
# A377743: E.g.f. satisfies A(x) = exp(x) / (1 - x * A(x))^3.

The programs for A377743, the canonical program `A377743.P14849765311098376427` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377743 has offset 0).

The definition of A377743 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377743.P14849765311098376427

`n!*∑{#}[n, (#+1)^(n-#-1)*C(4*#+2, #)/(n-#)!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377743

/-- `n!*∑{#}[n, (#+1)^(n-#-1)*C(4*#+2, #)/(n-#)!]` -/
def P14849765311098376427.Spec : Prop :=
  ∀ n, P14849765311098376427.a n = (A377743 n : ℚ)

end A377743

/-!
# A377744: E.g.f. satisfies A(x) = exp(x) / (1 - x * A(x))^4.

The programs for A377744, the canonical program `A377744.P12578441222152922745` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377744 has offset 0).

The definition of A377744 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377744.P12578441222152922745

`n!*∑{#}[n, (#+1)^(n-#-1)*C(5*#+3, #)/(n-#)!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377744

/-- `n!*∑{#}[n, (#+1)^(n-#-1)*C(5*#+3, #)/(n-#)!]` -/
def P12578441222152922745.Spec : Prop :=
  ∀ n, P12578441222152922745.a n = (A377744 n : ℚ)

end A377744

/-!
# A377745: E.g.f. satisfies A(x) = exp(x) / (1 - x * A(x)^2)^2.

The programs for A377745, the canonical program `A377745.P11122791962125408` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377745 has offset 0).

The definition of A377745 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377745.P11122791962125408

`n!*∑{#}[n, (2*#+1)^(n-#-1)*C(5*#+1, #)/(n-#)!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377745

/-- `n!*∑{#}[n, (2*#+1)^(n-#-1)*C(5*#+1, #)/(n-#)!]` -/
def P11122791962125408.Spec : Prop :=
  ∀ n, P11122791962125408.a n = (A377745 n : ℚ)

end A377745

/-!
# A377746: E.g.f. satisfies A(x) = exp(x) * (1 + x * A(x)^2)^2.

The programs for A377746, the canonical program `A377746.P11140234448492353905` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377746 has offset 0).

The definition of A377746 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377746.P11140234448492353905

`n!*∑{#}[n, (2*#+1)^(n-#-1)*C(4*#+2, #)/(n-#)!]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A377746

/-- `n!*∑{#}[n, (2*#+1)^(n-#-1)*C(4*#+2, #)/(n-#)!]` -/
def P11140234448492353905.Spec : Prop :=
  ∀ n, P11140234448492353905.a n = (A377746 n : ℚ)

end A377746

/-!
# A377747: Centered triangular numbers that are pseudoperfect (semiperfect).

The programs for A377747, there is no canonical definition to state claims against.
-/

/-! ## A377747.P13255135055147164720

`filter[A005448(n+1), A378539(#)]`
-/

namespace A377747.P13255135055147164720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005448 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A377747.P13255135055147164720

/-! ## A377747.P18126646917993239538

`filter[A131355(2*n), A378539(#)]`
-/

namespace A377747.P18126646917993239538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131355 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A377747.P18126646917993239538

/-! ## A377747.P16662266174166717894

`filter[A058212(3*n), A378539(#)]`
-/

namespace A377747.P16662266174166717894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058212 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A377747.P16662266174166717894

/-! ## A377747.P8857975384616277467

`filter[A181482(3*n+1), A378539(#)]`
-/

namespace A377747.P8857975384616277467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181482 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A377747.P8857975384616277467

/-! ## A377747.P3285835248568975680

`filter[A239438(3*n+1), A378539(#)]`
-/

namespace A377747.P3285835248568975680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239438 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A377747.P3285835248568975680

/-!
# A377748: a(n) = (A000217(n) - A005132(n))/2.

The programs for A377748, there is no canonical definition to state claims against.
-/

/-! ## A377748.P2345023676895016365

`(A000217(n)-A005132(n))/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A377748.P2345023676895016365
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 n - A005132 n : ℚ) / 2

end

end A377748.P2345023676895016365

/-! ## A377748.P4480127017559732123

`∑[n]-A378120(n)`
-/

namespace A377748.P4480127017559732123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A378120 n

end

end A377748.P4480127017559732123

/-! ## A377748.P12588782059792466909

`(∑[n]-A005132(n))/2`
-/

namespace A377748.P12588782059792466909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A005132 n : ℚ) / 2

end

end A377748.P12588782059792466909

/-! ## A377748.P1092832961204695075

`∑[n*char[A057166(n+1)]]`
-/

namespace A377748.P1092832961204695075
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057166 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377748.P1092832961204695075

/-! ## A377748.P14532675589077900872

`∑[and(n, char[A057165(n+1)]-1)]`
-/

namespace A377748.P14532675589077900872
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057165 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A377748.P14532675589077900872

/-! ## A377748.P2635462490441869342

`(n²-C(n, 2)-(∑[A160356(abs(1-n)+1)]-2))/2`
-/

namespace A377748.P2635462490441869342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160356 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ) - (∑ j ∈ Finset.range (n + 1), f1 j - 2) : ℤ) : ℚ) / 2

end

end A377748.P2635462490441869342

/-! ## A377748.P7551129099727492117

`A378120(n)-A005132(n)`
-/

namespace A377748.P7551129099727492117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378120 n - A005132 n

end

end A377748.P7551129099727492117

/-! ## A377748.P13964837470983817371

`A014682(A000217(n)-A005132(n))`
-/

namespace A377748.P13964837470983817371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A000217 n - A005132 n).toNat

end

end A377748.P13964837470983817371

/-! ## A377748.P17887797162256211521

`A001281(A000217(n)-A005132(n))`
-/

namespace A377748.P17887797162256211521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A000217 n - A005132 n).toNat

end

end A377748.P17887797162256211521

/-! ## A377748.P1900835200903350333

`A004526(A000217(n)-A005132(n))`
-/

namespace A377748.P1900835200903350333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A000217 n - A005132 n).toNat

end

end A377748.P1900835200903350333

/-! ## A377748.P4003235843322503895

`A026741(A000217(n)-A005132(n))`
-/

namespace A377748.P4003235843322503895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A000217 n - A005132 n).toNat

end

end A377748.P4003235843322503895

/-!
# A377756: Number of free hexagonal polyominoes with n cells with at most 3 collinear cell centers on any line in the plane.

The programs for A377756, there is no canonical definition to state claims against.
-/

/-! ## A377756.P5588293510358731111

`A131909(2*n²+1)`
-/

namespace A377756.P5588293510358731111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131909 (2 * n ^ 2 + 1)

end

end A377756.P5588293510358731111

/-! ## A377756.P4615182125096106112

`A106432(A199102(n))`
-/

namespace A377756.P4615182125096106112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106432 (A199102 n).toNat

end

end A377756.P4615182125096106112

/-! ## A377756.P11956742996796484258

`A352130((n+1)²-A352128(n))`
-/

namespace A377756.P11956742996796484258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352130 (((n + 1) ^ 2 : ℤ) - A352128 n).toNat

end

end A377756.P11956742996796484258

/-!
# A377758: a(n) is the least i such that 2n-prime(i) is also a prime, where prime(i) is the i-th prime.

The programs for A377758, there is no canonical definition to state claims against.
-/

/-! ## A377758.P29182315288937331

`A000720(A020481(n+2))`
-/

namespace A377758.P29182315288937331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A020481 (n + 2)).toNat

end

end A377758.P29182315288937331

/-! ## A377758.P3101496083212782197

`A003963(A020481(2+n))`
-/

namespace A377758.P3101496083212782197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A020481 (2 + n)).toNat

end

end A377758.P3101496083212782197

/-! ## A377758.P2386111085903276559

`A061395(A020481(2+n)²)`
-/

namespace A377758.P2386111085903276559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A020481 (2 + n) ^ 2).toNat

end

end A377758.P2386111085903276559

/-! ## A377758.P760002892371322644

`A334201(A020481(n+2)²)`
-/

namespace A377758.P760002892371322644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334201 (A020481 (n + 2) ^ 2).toNat

end

end A377758.P760002892371322644

/-! ## A377758.P2053990711690581497

`A036234(A020481(n+2)-1)`
-/

namespace A377758.P2053990711690581497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A020481 (n + 2) - 1).toNat

end

end A377758.P2053990711690581497

/-! ## A377758.P287218274290355517

`A056172(2*A020481(2+n))`
-/

namespace A377758.P287218274290355517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (2 * A020481 (2 + n)).toNat

end

end A377758.P287218274290355517

/-! ## A377758.P8619758036817223371

`A377972(n+2)-A378020(n+1)`
-/

namespace A377758.P8619758036817223371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377972 (n + 2) - A378020 (n + 1)

end

end A377758.P8619758036817223371

/-! ## A377758.P4558425124056650752

`A056239(A020481(n+2)%A038446(n+1))`
-/

namespace A377758.P4558425124056650752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (Int.tmod (A020481 (n + 2)) (A038446 (n + 1))).toNat

end

end A377758.P4558425124056650752

/-! ## A377758.P10078590672664494190

`A289508(A020481(n+2)²)`
-/

namespace A377758.P10078590672664494190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (A020481 (n + 2) ^ 2).toNat

end

end A377758.P10078590672664494190

/-! ## A377758.P13372775194122120035

`A346698(A020481(n+2)²)`
-/

namespace A377758.P13372775194122120035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (A020481 (n + 2) ^ 2).toNat

end

end A377758.P13372775194122120035

/-! ## A377758.P1592779160588063478

`A055396(A020481(n+2)²)`
-/

namespace A377758.P1592779160588063478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A020481 (n + 2) ^ 2).toNat

end

end A377758.P1592779160588063478

/-! ## A377758.P338491974866744755

`A055396(A073046(n+2))`
-/

namespace A377758.P338491974866744755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A073046 (n + 2)).toNat

end

end A377758.P338491974866744755

/-!
# A377762: Number of edge cuts in the hypercube graph Q_n.

The programs for A377762, there is no canonical definition to state claims against.
-/

/-! ## A377762.P7717035148170053285

`A061301(n)-A372705(n)`
-/

namespace A377762.P7717035148170053285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061301 n - A372705 n

end

end A377762.P7717035148170053285

/-!
# A377766: Even numbers whose sum of proper (or aliquot) divisors is a prime.

The programs for A377766, there is no canonical definition to state claims against.
-/

/-! ## A377766.P15787535969577991573

`∩[A028982(n+1), A037020(n+1)]`
-/

namespace A377766.P15787535969577991573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028982 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377766.P15787535969577991573

/-! ## A377766.P11093936498911846494

`∩[A037020(n+1), A069265(n+1)]`
-/

namespace A377766.P11093936498911846494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069265 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377766.P11093936498911846494

/-! ## A377766.P2834973899591025821

`∩[A037020(n+1), A088827(n+1)]`
-/

namespace A377766.P2834973899591025821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088827 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377766.P2834973899591025821

/-! ## A377766.P10838540831473468991

`∩[A037020(n+1), A216781(n+1)]`
-/

namespace A377766.P10838540831473468991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216781 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377766.P10838540831473468991

/-! ## A377766.P1376539624459878551

`∩[A037020(n+1), A356382(n+1)]`
-/

namespace A377766.P1376539624459878551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377766.P1376539624459878551

/-! ## A377766.P17886382978625467740

`∩[2*n, A037020(n+1)]`
-/

namespace A377766.P17886382978625467740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377766.P17886382978625467740

/-! ## A377766.P18310315997557143966

`∩[A037020(n+1), A128106(n+1)]`
-/

namespace A377766.P18310315997557143966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377766.P18310315997557143966

/-! ## A377766.P390777074359014373

`filter[A037020(n+1), A053866(#)]`
-/

namespace A377766.P390777074359014373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053866 (f1 j).toNat = 1) n)

end

end A377766.P390777074359014373

/-! ## A377766.P7192881021763100602

`filter[A037020(n+1), A354034(#)]`
-/

namespace A377766.P7192881021763100602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354034 (f1 j).toNat = 1) n)

end

end A377766.P7192881021763100602

/-! ## A377766.P18206014795223874642

`∩[A037020(n+1), A319796(n+1)]`
-/

namespace A377766.P18206014795223874642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377766.P18206014795223874642

/-!
# A377767: Number of edge cuts in the path complement graph bar-P_n.

The programs for A377767, there is no canonical definition to state claims against.
-/

/-! ## A377767.P7847399445873469613

`A057502(A000045(floor(n²/3))²)`
-/

namespace A377767.P7847399445873469613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057502 (A000045 ⌊(n ^ 2 : ℚ) / 3⌋.toNat ^ 2).toNat

end

end A377767.P7847399445873469613

/-! ## A377767.P8321049623046327720

`A057504(A000045(floor(n²/3))²)`
-/

namespace A377767.P8321049623046327720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057504 (A000045 ⌊(n ^ 2 : ℚ) / 3⌋.toNat ^ 2).toNat

end

end A377767.P8321049623046327720

/-!
# A377773: Number of edge cuts in the n-web graph.

The programs for A377773, the canonical program `A377773.P17552371569840943923` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377773 has offset 0).

The definition of A377773 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A377773.P17552371569840943923

`16^n-8^n+A359621(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377773

/-- `16^n-8^n+A359621(n)` -/
def P17552371569840943923.Spec : Prop :=
  ∀ n, P17552371569840943923.a n = A377773 n

theorem P17552371569840943923.correct : P17552371569840943923.Spec := by
  intro n
  simp only [A377773]

end A377773

/-!
# A377774: a(n) = largest prime p < gpf(n) that does not divide n, or p = nextprime(gpf(n)) for n in A055932, where gpf = A006530.

The programs for A377774, the canonical program `A377774.P2554087647620533849` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377774 has offset 1).

The definition of A377774 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377774.P2554087647620533849

`max(A053669(n+1), A079068(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A377774

/-- `max(A053669(n+1), A079068(n+1))` -/
def P2554087647620533849.Spec : Prop :=
  ∀ n, P2554087647620533849.a n = A377774 (n + 1)

theorem P2554087647620533849.correct : P2554087647620533849.Spec := by
  intro n
  simp only [A377774, Nat.add_sub_cancel]

end A377774

/-! ## A377774.P9465999551038215020

`A006530(A053669(n+1)*A079068(n+1))`
-/

namespace A377774.P9465999551038215020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A053669 (n + 1) * A079068 (n + 1)).toNat

end

end A377774.P9465999551038215020

namespace A377774

/-- `A006530(A053669(n+1)*A079068(n+1))` -/
def P9465999551038215020.Spec : Prop :=
  ∀ n, P9465999551038215020.a n = A377774 (n + 1)

end A377774

/-! ## A377774.P14769006790957484699

`A034880(A205149(n+1))`
-/

namespace A377774.P14769006790957484699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034880 (A205149 (n + 1)).toNat

end

end A377774.P14769006790957484699

namespace A377774

/-- `A034880(A205149(n+1))` -/
def P14769006790957484699.Spec : Prop :=
  ∀ n, P14769006790957484699.a n = A377774 (n + 1)

end A377774

/-! ## A377774.P10994681494206258017

`A275542(A328890(n+1))`
-/

namespace A377774.P10994681494206258017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275542 (A328890 (n + 1)).toNat

end

end A377774.P10994681494206258017

namespace A377774

/-- `A275542(A328890(n+1))` -/
def P10994681494206258017.Spec : Prop :=
  ∀ n, P10994681494206258017.a n = A377774 (n + 1)

end A377774

/-!
# A377775: Least lucky multiple of 2*n+1, or 0 if no such multiple exists.

The programs for A377775, there is no canonical definition to state claims against.
-/

/-! ## A377775.P17164042994521093672

`(2*n+1)*A377776(n)`
-/

namespace A377775.P17164042994521093672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A377776 n

end

end A377775.P17164042994521093672

/-! ## A377775.P14190542956024628673

`(2*n+1)*A342671(A041457(n))`
-/

namespace A377775.P14190542956024628673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A342671 (A041457 n).toNat

end

end A377775.P14190542956024628673

/-! ## A377775.P7095267312406601405

`A355001(A275313(n+1))*A359415(2*n+1)`
-/

namespace A377775.P7095267312406601405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355001 (A275313 (n + 1)).toNat * A359415 (2 * n + 1)

end

end A377775.P7095267312406601405

/-! ## A377775.P14660673808258160509

`A000005(4^n)*A230405(n)`
-/

namespace A377775.P14660673808258160509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (4 ^ n) * A230405 n

end

end A377775.P14660673808258160509

/-! ## A377775.P9434144425132916936

`A000005(4^n)*A353517(n)`
-/

namespace A377775.P9434144425132916936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (4 ^ n) * A353517 n

end

end A377775.P9434144425132916936

/-!
# A377776: a(n) = A377775(n)/(2*n+1).

The programs for A377776, there is no canonical definition to state claims against.
-/

/-! ## A377776.P4419462053673503329

`A377775(n)/(2*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A377776.P4419462053673503329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A377775 n : ℚ) / (2 * n + 1 : ℚ)

end

end A377776.P4419462053673503329

/-! ## A377776.P16110014565327352763

`gcd(∑[A125246(n+1)], A356867(n+1))`
-/

namespace A377776.P16110014565327352763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125246 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A356867 (n + 1))

end

end A377776.P16110014565327352763

/-! ## A377776.P8475929841466404666

`A054424(gcd((n+1)/2^val(n+1, 2), A007199(n+1)))`
-/

namespace A377776.P8475929841466404666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054424 (Int.gcd (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))) (A007199 (n + 1)))

end

end A377776.P8475929841466404666

/-! ## A377776.P7187008491232972038

`gcd(A016813(n+3), A108278(A107236(3*n+1)))`
-/

namespace A377776.P7187008491232972038
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A016813 (n + 3)) (A108278 (A107236 (3 * n + 1)).toNat)

end

end A377776.P7187008491232972038

/-! ## A377776.P14102876891515181497

`gcd(A000217(A023545(3*n+4)), A072026(n+1))`
-/

namespace A377776.P14102876891515181497
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000217 (A023545 (3 * n + 4)).toNat) (A072026 (n + 1))

end

end A377776.P14102876891515181497

/-!
# A377777: Least ludic multiple of n, or 0 if no such multiple exists.

The programs for A377777, there is no canonical definition to state claims against.
-/

/-! ## A377777.P14535512459854741573

`(n+1)*A377778(n+1)`
-/

namespace A377777.P14535512459854741573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A377778 (n + 1)

end

end A377777.P14535512459854741573

/-! ## A377777.P2299200591271198518

`lcm(A064446(A064446(n+1)), A377778(n+1))`
-/

namespace A377777.P2299200591271198518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A064446 (A064446 (n + 1)).toNat) (A377778 (n + 1))

end

end A377777.P2299200591271198518

/-! ## A377777.P10170812586509641421

`lcm(A090106(n+1), A377778(n+1))`
-/

namespace A377777.P10170812586509641421
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A090106 (n + 1)) (A377778 (n + 1))

end

end A377777.P10170812586509641421

/-! ## A377777.P4255852369464832678

`C(A006530(∏{p}[n+1, #]²²), n)`
-/

namespace A377777.P4255852369464832678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006530 (((∏ p ∈ Nat.primeFactors (f1 n), p) ^ 2) ^ 2)).toNat n

end

end A377777.P4255852369464832678

/-! ## A377777.P14298990150171888415

`C(n+1, A316656(2*(n+1))²)`
-/

namespace A377777.P14298990150171888415
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A316656 (2 * (n + 1)) ^ 2).toNat

end

end A377777.P14298990150171888415

/-!
# A377778: a(n) = A377777(n)/n.

The programs for A377778, there is no canonical definition to state claims against.
-/

/-! ## A377778.P13744144181061854345

`A377777(n+1)/(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A377778.P13744144181061854345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A377777 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A377778.P13744144181061854345

/-! ## A377778.P9518694926687215298

`C(A022174(A172353(n)), A105608(n+1))`
-/

namespace A377778.P9518694926687215298
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A022174 (A172353 n).toNat).toNat (A105608 (n + 1)).toNat

end

end A377778.P9518694926687215298

/-! ## A377778.P7594255221365833693

`C(A006248(A335570(n)), A001065(n+1))`
-/

namespace A377778.P7594255221365833693
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006248 (A335570 n).toNat).toNat (A001065 (n + 1)).toNat

end

end A377778.P7594255221365833693

/-! ## A377778.P11614741551917153944

`C(A211970(A227578(n)), A001065(n+1))`
-/

namespace A377778.P11614741551917153944
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A211970 (A227578 n).toNat).toNat (A001065 (n + 1)).toNat

end

end A377778.P11614741551917153944

/-! ## A377778.P14395284217243006030

`C(A057568(A368025(n)), A057568(n+1))`
-/

namespace A377778.P14395284217243006030
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A057568 (A368025 n).toNat).toNat (A057568 (n + 1)).toNat

end

end A377778.P14395284217243006030

/-!
# A377780: First differences of A000015 (smallest prime-power >= n).

The programs for A377780, the canonical program `A377780.P5868691343462101646` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377780 has offset 1).

The definition of A377780 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377780.P5868691343462101646

`Δ[fp[A008475(n+1)]]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A377780

/-- `Δ[fp[A008475(n+1)]]` -/
def P5868691343462101646.Spec : Prop :=
  ∀ n, P5868691343462101646.a n = A377780 (n + 1)

theorem P5868691343462101646.correct : P5868691343462101646.Spec := by
  intro n
  simp only [A377780, Nat.add_sub_cancel]

end A377780

/-! ## A377780.P981300949195124937

`Δ[fp[A034699(n+2)]]`
-/

namespace A377780.P981300949195124937
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377780.P981300949195124937

namespace A377780

/-- `Δ[fp[A034699(n+2)]]` -/
def P981300949195124937.Spec : Prop :=
  ∀ n, P981300949195124937.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P10372321143422872114

`Δ[fp[A222416(n+2)]]`
-/

namespace A377780.P10372321143422872114
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222416 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377780.P10372321143422872114

namespace A377780

/-- `Δ[fp[A222416(n+2)]]` -/
def P10372321143422872114.Spec : Prop :=
  ∀ n, P10372321143422872114.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P13785628307238843047

`A069513(n+1)*A377282(n+1)`
-/

namespace A377780.P13785628307238843047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069513 (n + 1) * A377282 (n + 1)

end

end A377780.P13785628307238843047

namespace A377780

/-- `A069513(n+1)*A377282(n+1)` -/
def P13785628307238843047.Spec : Prop :=
  ∀ n, P13785628307238843047.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P11870245149490674797

`A120635(n+1)%A100994(n+1)`
-/

namespace A377780.P11870245149490674797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A120635 (n + 1)) (A100994 (n + 1))

end

end A377780.P11870245149490674797

namespace A377780

/-- `A120635(n+1)%A100994(n+1)` -/
def P11870245149490674797.Spec : Prop :=
  ∀ n, P11870245149490674797.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P6032845230057654313

`A322991(n+1)%A100994(n+1)`
-/

namespace A377780.P6032845230057654313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A322991 (n + 1)) (A100994 (n + 1))

end

end A377780.P6032845230057654313

namespace A377780

/-- `A322991(n+1)%A100994(n+1)` -/
def P6032845230057654313.Spec : Prop :=
  ∀ n, P6032845230057654313.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P14610694352285883696

`A377282(n+1)%A100994(n+1)`
-/

namespace A377780.P14610694352285883696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A377282 (n + 1)) (A100994 (n + 1))

end

end A377780.P14610694352285883696

namespace A377780

/-- `A377282(n+1)%A100994(n+1)` -/
def P14610694352285883696.Spec : Prop :=
  ∀ n, P14610694352285883696.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P6238491520305353824

`A120635(A031218(n+1))-A000015(n+1)`
-/

namespace A377780.P6238491520305353824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120635 (A031218 (n + 1)).toNat - A000015 (n + 1)

end

end A377780.P6238491520305353824

namespace A377780

/-- `A120635(A031218(n+1))-A000015(n+1)` -/
def P6238491520305353824.Spec : Prop :=
  ∀ n, P6238491520305353824.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P17553921481999370216

`Δ[A000015(n+1)]%(1+n)`
-/

namespace A377780.P17553921481999370216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (1 + n : ℤ)

end

end A377780.P17553921481999370216

namespace A377780

/-- `Δ[A000015(n+1)]%(1+n)` -/
def P17553921481999370216.Spec : Prop :=
  ∀ n, P17553921481999370216.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P17785820419917626705

`Δ[A000015(A028310(n)+1)]`
-/

namespace A377780.P17785820419917626705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (A028310 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377780.P17785820419917626705

namespace A377780

/-- `Δ[A000015(A028310(n)+1)]` -/
def P17785820419917626705.Spec : Prop :=
  ∀ n, P17785820419917626705.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P7556434869269698249

`Δ[A000015(A054977(n)+n)]`
-/

namespace A377780.P7556434869269698249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (A054977 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377780.P7556434869269698249

namespace A377780

/-- `Δ[A000015(A054977(n)+n)]` -/
def P7556434869269698249.Spec : Prop :=
  ∀ n, P7556434869269698249.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P17123387142836033713

`Δ[A000015(n+1)+A000007(n)]`
-/

namespace A377780.P17123387142836033713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1) + A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377780.P17123387142836033713

namespace A377780

/-- `Δ[A000015(n+1)+A000007(n)]` -/
def P17123387142836033713.Spec : Prop :=
  ∀ n, P17123387142836033713.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P11279525749820173474

`Δ[A378370(n+1)+A028310(n)]`
-/

namespace A377780.P11279525749820173474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378370 (n + 1) + A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377780.P11279525749820173474

namespace A377780

/-- `Δ[A378370(n+1)+A028310(n)]` -/
def P11279525749820173474.Spec : Prop :=
  ∀ n, P11279525749820173474.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P3623152061409944197

`Δ[A000015(n+1)-A040000(n)]`
-/

namespace A377780.P3623152061409944197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1) - A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377780.P3623152061409944197

namespace A377780

/-- `Δ[A000015(n+1)-A040000(n)]` -/
def P3623152061409944197.Spec : Prop :=
  ∀ n, P3623152061409944197.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P13885046249228542171

`Δ[A000015(n+1)]*A001221(n+1)`
-/

namespace A377780.P13885046249228542171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001221 (n + 1)

end

end A377780.P13885046249228542171

namespace A377780

/-- `Δ[A000015(n+1)]*A001221(n+1)` -/
def P13885046249228542171.Spec : Prop :=
  ∀ n, P13885046249228542171.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P9956676010866506944

`Δ[A000015(n+1)]*A071625(n+1)`
-/

namespace A377780.P9956676010866506944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A071625 (n + 1)

end

end A377780.P9956676010866506944

namespace A377780

/-- `Δ[A000015(n+1)]*A071625(n+1)` -/
def P9956676010866506944.Spec : Prop :=
  ∀ n, P9956676010866506944.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P1715572126480110213

`Δ[fp[A082081(n+1)]]`
-/

namespace A377780.P1715572126480110213
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082081 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377780.P1715572126480110213

namespace A377780

/-- `Δ[fp[A082081(n+1)]]` -/
def P1715572126480110213.Spec : Prop :=
  ∀ n, P1715572126480110213.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P6022885656942753483

`Δ[fp[A140523(n+1)]]`
-/

namespace A377780.P6022885656942753483
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140523 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377780.P6022885656942753483

namespace A377780

/-- `Δ[fp[A140523(n+1)]]` -/
def P6022885656942753483.Spec : Prop :=
  ∀ n, P6022885656942753483.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P9126456763621487934

`Δ[fp[A349958(n+1)]]`
-/

namespace A377780.P9126456763621487934
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349958 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377780.P9126456763621487934

namespace A377780

/-- `Δ[fp[A349958(n+1)]]` -/
def P9126456763621487934.Spec : Prop :=
  ∀ n, P9126456763621487934.a n = A377780 (n + 1)

end A377780

/-! ## A377780.P4598300121946785137

`Δ[fp[A028233(n+2)]]`
-/

namespace A377780.P4598300121946785137
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028233 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A377780.P4598300121946785137

namespace A377780

/-- `Δ[fp[A028233(n+2)]]` -/
def P4598300121946785137.Spec : Prop :=
  ∀ n, P4598300121946785137.a n = A377780 (n + 1)

end A377780

/-!
# A377781: First differences of A065514(n) = greatest number < prime(n) that is 1 or a prime-power.

The programs for A377781, the canonical program `A377781.P11633486755298452623` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377781 has offset 1).

The definition of A377781 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377781.P11633486755298452623

`Δ[A065514(1+n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A377781

/-- `Δ[A065514(1+n)]` -/
def P11633486755298452623.Spec : Prop :=
  ∀ n, P11633486755298452623.a n = A377781 (n + 1)

theorem P11633486755298452623.correct : P11633486755298452623.Spec := by
  intro n
  simp only [A377781, Nat.add_sub_cancel]

end A377781

/-! ## A377781.P16108429130332110896

`A065514(n+2)-A065514(n+1)`
-/

namespace A377781.P16108429130332110896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065514 (n + 2) - A065514 (n + 1)

end

end A377781.P16108429130332110896

namespace A377781

/-- `A065514(n+2)-A065514(n+1)` -/
def P16108429130332110896.Spec : Prop :=
  ∀ n, P16108429130332110896.a n = A377781 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16108429130332110896.correct : P16108429130332110896.Spec := by
  intro n
  simp only [A377781, Nat.add_sub_cancel, A377781.P16108429130332110896.a, A377781.P11633486755298452623.f1, A377781.P11633486755298452623.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A377781

/-! ## A377781.P6168276453517798804

`A001223(n+1)+A377289(n+1)-A377289(n+2)`
-/

namespace A377781.P6168276453517798804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) + (A377289 (n + 1) - A377289 (n + 2))

end

end A377781.P6168276453517798804

namespace A377781

/-- `A001223(n+1)+A377289(n+1)-A377289(n+2)` -/
def P6168276453517798804.Spec : Prop :=
  ∀ n, P6168276453517798804.a n = A377781 (n + 1)

end A377781

/-! ## A377781.P15030492227784201165

`A075526(n+1)+A377289(n+1)-A377289(n+2)`
-/

namespace A377781.P15030492227784201165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 (n + 1) + (A377289 (n + 1) - A377289 (n + 2))

end

end A377781.P15030492227784201165

namespace A377781

/-- `A075526(n+1)+A377289(n+1)-A377289(n+2)` -/
def P15030492227784201165.Spec : Prop :=
  ∀ n, P15030492227784201165.a n = A377781 (n + 1)

end A377781

/-! ## A377781.P10207236396690257437

`Δ[A000961(A027883(n+1))]`
-/

namespace A377781.P10207236396690257437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (A027883 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377781.P10207236396690257437

namespace A377781

/-- `Δ[A000961(A027883(n+1))]` -/
def P10207236396690257437.Spec : Prop :=
  ∀ n, P10207236396690257437.a n = A377781 (n + 1)

end A377781

/-! ## A377781.P12817447805817340316

`Δ[A322990(Δ[A007504(n)])]`
-/

namespace A377781.P12817447805817340316
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322990 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377781.P12817447805817340316

namespace A377781

/-- `Δ[A322990(Δ[A007504(n)])]` -/
def P12817447805817340316.Spec : Prop :=
  ∀ n, P12817447805817340316.a n = A377781 (n + 1)

end A377781

/-! ## A377781.P4336882944090246923

`Δ[A322990(A000040(n+1))]`
-/

namespace A377781.P4336882944090246923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322990 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377781.P4336882944090246923

namespace A377781

/-- `Δ[A322990(A000040(n+1))]` -/
def P4336882944090246923.Spec : Prop :=
  ∀ n, P4336882944090246923.a n = A377781 (n + 1)

end A377781

/-! ## A377781.P6266140007080280735

`Δ[A031218(∑[A075526(n)])]`
-/

namespace A377781.P6266140007080280735
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031218 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377781.P6266140007080280735

namespace A377781

/-- `Δ[A031218(∑[A075526(n)])]` -/
def P6266140007080280735.Spec : Prop :=
  ∀ n, P6266140007080280735.a n = A377781 (n + 1)

end A377781

/-! ## A377781.P13706447335876690855

`Δ[A136623(Δ[A007504(n)])]`
-/

namespace A377781.P13706447335876690855
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136623 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377781.P13706447335876690855

namespace A377781

/-- `Δ[A136623(Δ[A007504(n)])]` -/
def P13706447335876690855.Spec : Prop :=
  ∀ n, P13706447335876690855.a n = A377781 (n + 1)

end A377781

/-! ## A377781.P3455134872551802697

`Δ[A031218(A006093(n+1))]`
-/

namespace A377781.P3455134872551802697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031218 (A006093 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377781.P3455134872551802697

namespace A377781

/-- `Δ[A031218(A006093(n+1))]` -/
def P3455134872551802697.Spec : Prop :=
  ∀ n, P3455134872551802697.a n = A377781 (n + 1)

end A377781

/-!
# A377782: First-differences of A031218(n) = greatest number <= n that is 1 or a prime-power.

The programs for A377782, the canonical program `A377782.P5898398078359640013` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377782 has offset 1).

The definition of A377782 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A377782.P5898398078359640013

`1-Δ[A276781(1+n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A377782

/-- `1-Δ[A276781(1+n)]` -/
def P5898398078359640013.Spec : Prop :=
  ∀ n, P5898398078359640013.a n = A377782 (n + 1)

theorem P5898398078359640013.correct : P5898398078359640013.Spec := by
  intro n
  simp only [A377782, Nat.add_sub_cancel]

end A377782

/-! ## A377782.P15296113904619752403

`(A025528(n+2)-A025528(n+1))*A276781(n+1)`
-/

namespace A377782.P15296113904619752403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A025528 (n + 2) - A025528 (n + 1)) * A276781 (n + 1)

end

end A377782.P15296113904619752403

namespace A377782

/-- `(A025528(n+2)-A025528(n+1))*A276781(n+1)` -/
def P15296113904619752403.Spec : Prop :=
  ∀ n, P15296113904619752403.a n = A377782 (n + 1)

end A377782

/-! ## A377782.P16448683784428814161

`Δ[A031218(1+n)]`
-/

namespace A377782.P16448683784428814161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031218 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377782.P16448683784428814161

namespace A377782

/-- `Δ[A031218(1+n)]` -/
def P16448683784428814161.Spec : Prop :=
  ∀ n, P16448683784428814161.a n = A377782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16448683784428814161.correct : P16448683784428814161.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377782] [A377782.P16448683784428814161.f1, A377782.P16448683784428814161.a, A377782.P5898398078359640013.f1, A377782.P5898398078359640013.a] [A031218, A031218.P11079871404618641815.a, A276781, A276781.P2604158077506703315.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A065515, A065515.P15129427044826637405.a, A000079, A000079.P10855139691139572931.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a]

end A377782

/-! ## A377782.P8988311568355698993

`1-Δ[A378457(1+n)]`
-/

namespace A377782.P8988311568355698993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378457 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (f1 (n + 1) - f1 n)

end

end A377782.P8988311568355698993

namespace A377782

/-- `1-Δ[A378457(1+n)]` -/
def P8988311568355698993.Spec : Prop :=
  ∀ n, P8988311568355698993.a n = A377782 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8988311568355698993.correct : P8988311568355698993.Spec := by
  intro n
  simp only [A377782, Nat.add_sub_cancel, A377782.P8988311568355698993.f1, A377782.P8988311568355698993.a, A377782.P5898398078359640013.f1, A377782.P5898398078359640013.a, A276781, A276781.P2604158077506703315.a, A378457, A378457.P16628396355233593541.a, A031218, A031218.P11079871404618641815.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A065515, A065515.P15129427044826637405.a, A000079, A000079.P10855139691139572931.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A377782

/-! ## A377782.P10919911123339544602

`Δ[A000961(A065515(1+n))]`
-/

namespace A377782.P10919911123339544602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (A065515 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377782.P10919911123339544602

namespace A377782

/-- `Δ[A000961(A065515(1+n))]` -/
def P10919911123339544602.Spec : Prop :=
  ∀ n, P10919911123339544602.a n = A377782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10919911123339544602.correct : P10919911123339544602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377782] [A377782.P10919911123339544602.f1, A377782.P10919911123339544602.a, A377782.P5898398078359640013.f1, A377782.P5898398078359640013.a] [A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A065515, A065515.P15129427044826637405.a, A276781, A276781.P2604158077506703315.a, A000079, A000079.P10855139691139572931.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A031218, A031218.P11079871404618641815.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, A073491, A073491.P11977570695969770324.f1, A073491.P11977570695969770324.f2, A073491.P11977570695969770324.a, A340363, A340363.P15438000431600784952.a]

end A377782

/-! ## A377782.P4166156487810897938

`A031218(n+2)-A031218(n+1)`
-/

namespace A377782.P4166156487810897938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031218 (n + 2) - A031218 (n + 1)

end

end A377782.P4166156487810897938

namespace A377782

/-- `A031218(n+2)-A031218(n+1)` -/
def P4166156487810897938.Spec : Prop :=
  ∀ n, P4166156487810897938.a n = A377782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4166156487810897938.correct : P4166156487810897938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377782] [A377782.P4166156487810897938.a, A377782.P5898398078359640013.f1, A377782.P5898398078359640013.a] [A031218, A031218.P11079871404618641815.a, A276781, A276781.P2604158077506703315.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A065515, A065515.P15129427044826637405.a, A000079, A000079.P10855139691139572931.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a]

end A377782

/-! ## A377782.P5530990773701031133

`A276781(n+1)-A378457(n+2)`
-/

namespace A377782.P5530990773701031133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276781 (n + 1) - A378457 (n + 2)

end

end A377782.P5530990773701031133

namespace A377782

/-- `A276781(n+1)-A378457(n+2)` -/
def P5530990773701031133.Spec : Prop :=
  ∀ n, P5530990773701031133.a n = A377782 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5530990773701031133.correct : P5530990773701031133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A377782] [A377782.P5530990773701031133.a, A377782.P5898398078359640013.f1, A377782.P5898398078359640013.a] [A276781, A276781.P2604158077506703315.a, A378457, A378457.P16628396355233593541.a, A031218, A031218.P11079871404618641815.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A065515, A065515.P15129427044826637405.a, A000079, A000079.P10855139691139572931.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a]

end A377782

/-! ## A377782.P4661604605793901846

`A010055(n+2)*A276781(n+1)`
-/

namespace A377782.P4661604605793901846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010055 (n + 2) * A276781 (n + 1)

end

end A377782.P4661604605793901846

namespace A377782

/-- `A010055(n+2)*A276781(n+1)` -/
def P4661604605793901846.Spec : Prop :=
  ∀ n, P4661604605793901846.a n = A377782 (n + 1)

end A377782

/-! ## A377782.P8736924389441915609

`Δ[A238898(n+2)/2]`
-/

namespace A377782.P8736924389441915609
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A238898 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377782.P8736924389441915609

namespace A377782

/-- `Δ[A238898(n+2)/2]` -/
def P8736924389441915609.Spec : Prop :=
  ∀ n, P8736924389441915609.a n = (A377782 (n + 1) : ℚ)

end A377782

/-! ## A377782.P8385224961951551049

`Δ[A322990(A000015(n+2))]`
-/

namespace A377782.P8385224961951551049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322990 (A000015 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377782.P8385224961951551049

namespace A377782

/-- `Δ[A322990(A000015(n+2))]` -/
def P8385224961951551049.Spec : Prop :=
  ∀ n, P8385224961951551049.a n = A377782 (n + 1)

end A377782

/-!
# A377783: Least nonsquarefree number > prime(n).

The programs for A377783, the canonical program `A377783.P9497838708436341752` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A377783 has offset 1).

The definition of A377783 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A120327, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A377783.P9497838708436341752

`A120327(A000040(n+1))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A377783

/-- `A120327(A000040(n+1))` -/
def P9497838708436341752.Spec : Prop :=
  ∀ n, P9497838708436341752.a n = A377783 (n + 1)

theorem P9497838708436341752.correct : P9497838708436341752.Spec := by
  intro n
  simp only [A377783, Nat.add_sub_cancel]

end A377783

/-! ## A377783.P2324536809486628944

`A013929(A000040(n+1)-A112929(n+1))`
-/

namespace A377783.P2324536809486628944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (A000040 (n + 1) - A112929 (n + 1)).toNat

end

end A377783.P2324536809486628944

namespace A377783

/-- `A013929(A000040(n+1)-A112929(n+1))` -/
def P2324536809486628944.Spec : Prop :=
  ∀ n, P2324536809486628944.a n = A377783 (n + 1)

end A377783

/-! ## A377783.P5307289316103130382

`A013929(A378086(n+1)+1)`
-/

namespace A377783.P5307289316103130382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (A378086 (n + 1) + 1).toNat

end

end A377783.P5307289316103130382

namespace A377783

/-- `A013929(A378086(n+1)+1)` -/
def P5307289316103130382.Spec : Prop :=
  ∀ n, P5307289316103130382.a n = A377783 (n + 1)

end A377783

/-! ## A377783.P13583803825523132175

`A162966(A378086(n+1)+2)`
-/

namespace A377783.P13583803825523132175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162966 (A378086 (n + 1) + 2).toNat

end

end A377783.P13583803825523132175

namespace A377783

/-- `A162966(A378086(n+1)+2)` -/
def P13583803825523132175.Spec : Prop :=
  ∀ n, P13583803825523132175.a n = A377783 (n + 1)

end A377783

/-! ## A377783.P16336912124939742486

`A378369(A006005(n+1))+A006005(n+1)`
-/

namespace A377783.P16336912124939742486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378369 (A006005 (n + 1)).toNat + A006005 (n + 1)

end

end A377783.P16336912124939742486

namespace A377783

/-- `A378369(A006005(n+1))+A006005(n+1)` -/
def P16336912124939742486.Spec : Prop :=
  ∀ n, P16336912124939742486.a n = A377783 (n + 1)

end A377783

/-! ## A377783.P9309169015118293653

`A378369(A008864(n+1))+A008864(n+1)`
-/

namespace A377783.P9309169015118293653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378369 (A008864 (n + 1)).toNat + A008864 (n + 1)

end

end A377783.P9309169015118293653

namespace A377783

/-- `A378369(A008864(n+1))+A008864(n+1)` -/
def P9309169015118293653.Spec : Prop :=
  ∀ n, P9309169015118293653.a n = A377783 (n + 1)

end A377783

/-! ## A377783.P235560508282776925

`A378369(A161847(n+1))+A000040(n+1)`
-/

namespace A377783.P235560508282776925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378369 (A161847 (n + 1)).toNat + A000040 (n + 1)

end

end A377783.P235560508282776925

namespace A377783

/-- `A378369(A161847(n+1))+A000040(n+1)` -/
def P235560508282776925.Spec : Prop :=
  ∀ n, P235560508282776925.a n = A377783 (n + 1)

end A377783

/-! ## A377783.P17849489455871187961

`A120327(Δ[A007504(n)])`
-/

namespace A377783.P17849489455871187961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120327 (f1 (n + 1) - f1 n).toNat

end

end A377783.P17849489455871187961

namespace A377783

/-- `A120327(Δ[A007504(n)])` -/
def P17849489455871187961.Spec : Prop :=
  ∀ n, P17849489455871187961.a n = A377783 (n + 1)

end A377783

/-! ## A377783.P10118532721925920230

`A377784(n)+a(n-1)` with `a(0)=4`
-/

namespace A377783.P10118532721925920230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A377784 n + a (n - 1)

end

end A377783.P10118532721925920230

namespace A377783

/-- `A377784(n)+a(n-1)` -/
def P10118532721925920230.Spec : Prop :=
  ∀ n, P10118532721925920230.a n = A377783 (n + 1)

end A377783

/-!
# A377784: First-differences of A377783 (least nonsquarefree number > prime(n)).

The programs for A377784, there is no canonical definition to state claims against.
-/

/-! ## A377784.P3616369366124666757

`Δ[A377783(1+n)]`
-/

namespace A377784.P3616369366124666757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377783 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377784.P3616369366124666757

/-! ## A377784.P8960254235136935614

`Δ[A120327(Δ[A007504(n)])]`
-/

namespace A377784.P8960254235136935614
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120327 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377784.P8960254235136935614

/-! ## A377784.P2689699637098938535

`Δ[A120327(A000040(1+n))]`
-/

namespace A377784.P2689699637098938535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120327 (A000040 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377784.P2689699637098938535

/-! ## A377784.P8494702811358693021

`Δ[A120327(A008864(n+1))]`
-/

namespace A377784.P8494702811358693021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120327 (A008864 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377784.P8494702811358693021

/-! ## A377784.P2316598952923095494

`Δ[A120327(sqrt(A001248(n+1)))]`
-/

namespace A377784.P2316598952923095494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120327 (SequenceMachineLib.roundAway (Real.sqrt (A001248 (n + 1) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377784.P2316598952923095494

/-! ## A377784.P6869193647599893618

`Δ[A120327(A156037(n+1)+1)]`
-/

namespace A377784.P6869193647599893618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120327 (A156037 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377784.P6869193647599893618

/-! ## A377784.P17809689661502882259

`Δ[A120327(A001748(n+1)/3)]`
-/

namespace A377784.P17809689661502882259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120327 (SequenceMachineLib.roundAway ((A001748 (n + 1) : ℚ) / 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A377784.P17809689661502882259

/-! ## A377784.P8614167508219678605

`A377783(n+2)-A377783(n+1)`
-/

namespace A377784.P8614167508219678605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377783 (n + 2) - A377783 (n + 1)

end

end A377784.P8614167508219678605

/-!
# A377785: Number of n-node connected unsensed planar maps with an external face in which all internal faces are triangles.

The programs for A377785, there is no canonical definition to state claims against.
-/

/-! ## A377785.P8035739027255585250

`(A378335(n+3)+A378339(n+3))/2`
-/

namespace A377785.P8035739027255585250
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A378335 (n + 3) + A378339 (n + 3) : ℚ) / 2

end

end A377785.P8035739027255585250

/-! ## A377785.P4784969323128175477

`A273943(A378339(n+3)+A378335(n+3))`
-/

namespace A377785.P4784969323128175477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A378339 (n + 3) + A378335 (n + 3)).toNat

end

end A377785.P4784969323128175477

/-! ## A377785.P16478535415988263450

`A174221(A378339(n+3)+A378335(n+3))`
-/

namespace A377785.P16478535415988263450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174221 (A378339 (n + 3) + A378335 (n + 3)).toNat

end

end A377785.P16478535415988263450

/-!
# A377789: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 - 2*log(1-x)) ).

The programs for A377789, there is no canonical definition to state claims against.
-/

/-! ## A377789.P977791622010601269

`A046100(A385617(n))`
-/

namespace A377789.P977791622010601269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046100 (A385617 n).toNat

end

end A377789.P977791622010601269

/-!
# A377790: Expansion of e.g.f. (1/x) * Series_Reversion( x/(1 - 3*log(1-x)) ).

The programs for A377790, there is no canonical definition to state claims against.
-/

/-! ## A377790.P14187503459577591398

`A289508(n+1)+A036537(A351274(n))`
-/

namespace A377790.P14187503459577591398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (n + 1) + A036537 (A351274 n).toNat

end

end A377790.P14187503459577591398

/-!
# A377791: Primes in A194627.

The programs for A377791, there is no canonical definition to state claims against.
-/

/-! ## A377791.P12254566495614474541

`n²+(A377882(n+1)-(n+1))²+1`
-/

namespace A377791.P12254566495614474541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A377882 (n + 1) - (n + 1 : ℤ)) ^ 2 + 1

end

end A377791.P12254566495614474541

/-! ## A377791.P15412484047009334352

`A194627(A377882(n+1))`
-/

namespace A377791.P15412484047009334352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194627 (A377882 (n + 1)).toNat

end

end A377791.P15412484047009334352

/-! ## A377791.P14475842549715145851

`(A377882(n+1)-(n+1))²+n²+1`
-/

namespace A377791.P14475842549715145851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A377882 (n + 1) - (n + 1 : ℤ)) ^ 2 + (n ^ 2 + 1 : ℤ)

end

end A377791.P14475842549715145851

/-! ## A377791.P14386852812715473450

`p?[A194627(n+1)]`
-/

namespace A377791.P14386852812715473450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194627 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A377791.P14386852812715473450

/-! ## A377791.P8634854579000958411

`∩[A079545(n+1), A194627(n+1)]`
-/

namespace A377791.P8634854579000958411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377791.P8634854579000958411

/-!
# A377792: Irregular triangle where row n lists squarefree composite k with lpf(k) = prime(n) such that m <= Omega(k), where lpf = A020639, m = floor(log k / log lpf(k)), and Omega = A001222.

The programs for A377792, there is no canonical definition to state claims against.
-/

/-! ## A377792.P8826997148664874873

`∩[A080671(n+1), A377713(n+1)]`
-/

namespace A377792.P8826997148664874873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080671 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377792.P8826997148664874873

/-! ## A377792.P11220483483025769340

`∩[A281746(n+1), A377713(n+1)]`
-/

namespace A377792.P11220483483025769340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281746 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377792.P11220483483025769340

/-! ## A377792.P217932934241723890

`∩[A355641(n+1), A377713(n+1)]`
-/

namespace A377792.P217932934241723890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377792.P217932934241723890

/-! ## A377792.P12666721060386571449

`∩[A080671(n+1), A138109(n+1)]`
-/

namespace A377792.P12666721060386571449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080671 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377792.P12666721060386571449

/-! ## A377792.P2523536046307485129

`∩[A138109(n+1), A281746(n+1)]`
-/

namespace A377792.P2523536046307485129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281746 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A377792.P2523536046307485129

/-!
# A377793: a(n) is the number of squarefree composite k with lpf(k) = prime(n) such that m <= Omega(k), where lpf = A020639, m = floor(log k / log lpf(k)), and Omega = A001222.

The programs for A377793, there is no canonical definition to state claims against.
-/

/-! ## A377793.P1293872987486370776

`A330060(A098232(n))`
-/

namespace A377793.P1293872987486370776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330060 (A098232 n).toNat

end

end A377793.P1293872987486370776

/-!
# A377794: a(n) is the greatest number of prime factors with multiplicity of squarefree composite k such that k has lpf(k) = prime(n) such that m <= a(n), where lpf = A020639, m = floor(log k / log lpf(k)).

The programs for A377794, there is no canonical definition to state claims against.
-/

/-! ## A377794.P7959333406357933621

`A108582(A138985(n+1)*A219697(n+1))`
-/

namespace A377794.P7959333406357933621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108582 (A138985 (n + 1) * A219697 (n + 1)).toNat

end

end A377794.P7959333406357933621

/-! ## A377794.P8358337733208793821

`row(A375929(A062234(n+1)))`
-/

namespace A377794.P8358337733208793821
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A375929 (A062234 (n + 1)).toNat).toNat

end

end A377794.P8358337733208793821

/-! ## A377794.P1506202106523295222

`row(row(A047994(A079704(n+1))))`
-/

namespace A377794.P1506202106523295222
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A047994 (A079704 (n + 1)).toNat).toNat)

end

end A377794.P1506202106523295222

/-! ## A377794.P9046599189221971946

`round(sqrt(A382912(A069680(n+1))))-1`
-/

namespace A377794.P9046599189221971946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A382912 (A069680 (n + 1)).toNat : ℝ)) - 1

end

end A377794.P9046599189221971946

/-!
# A377797: Decimal expansion of the volume of a truncated icosidodecahedron (great rhombicosidodecahedron) with unit edge length.

The programs for A377797, there is no canonical definition to state claims against.
-/

/-! ## A377797.P13141243770237744473

`A038573(A220777(a(n-1)))*A104457(n)` with `a(0)=2, a(1)=0, a(2)=6`
-/

namespace A377797.P13141243770237744473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 0, 6] fun n a =>
  A038573 (A220777 (a (n - 1)).toNat).toNat * A104457 (n + 1)

end

end A377797.P13141243770237744473

/-! ## A377797.P8531108815473393111

`A002802(A326626(a(n-1)))*A104457(n)` with `a(0)=2, a(1)=0, a(2)=6`
-/

namespace A377797.P8531108815473393111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 0, 6] fun n a =>
  A002802 (A326626 (a (n - 1)).toNat).toNat * A104457 (n + 1)

end

end A377797.P8531108815473393111

/-! ## A377797.P18097806219476314926

`A179006(A000720(a(n-1)+1))+A104457(n)` with `a(0)=2, a(1)=0, a(2)=6`
-/

namespace A377797.P18097806219476314926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 0, 6] fun n a =>
  A179006 (A000720 (a (n - 1) + 1).toNat).toNat + A104457 (n + 1)

end

end A377797.P18097806219476314926

