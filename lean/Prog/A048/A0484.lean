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
import Seq.B000.C016
import Seq.B000.C017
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
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C049
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B007.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A048400: Primes with consecutive digits that differ exactly by 3.

The programs for A048400, there is no canonical definition to state claims against.
-/

/-! ## A048400.P17835584635179018718

`∩[A033081(n+1), A048415(n+1)]`
-/

namespace A048400.P17835584635179018718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048415 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048400.P17835584635179018718

/-! ## A048400.P5303684340447549439

`∩[A030144(n+1), A033081(n+1)]`
-/

namespace A048400.P5303684340447549439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033081 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048400.P5303684340447549439

/-! ## A048400.P803596318763493518

`∩[A030144(n+1), A048414(n+1)]`
-/

namespace A048400.P803596318763493518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048414 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048400.P803596318763493518

/-! ## A048400.P15789169227589311028

`∩[A030144(n+1), A048415(n+1)]`
-/

namespace A048400.P15789169227589311028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048415 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048400.P15789169227589311028

/-! ## A048400.P11551341319584292908

`∩[A033081(n+1), A048414(n+1)]`
-/

namespace A048400.P11551341319584292908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033081 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048414 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048400.P11551341319584292908

/-!
# A048401: Primes with consecutive digits that differ exactly by 4.

The programs for A048401, there is no canonical definition to state claims against.
-/

/-! ## A048401.P443131172731793961

`∩[A048416(n+1), A048406(n)]`
-/

namespace A048401.P443131172731793961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048406 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048401.P443131172731793961

/-! ## A048401.P2319190882268749906

`∩[A048415(n+1), A048406(n)]`
-/

namespace A048401.P2319190882268749906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048415 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048406 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048401.P2319190882268749906

/-! ## A048401.P7600439595382879278

`∩[A048415(n+1), A048416(n+1)]`
-/

namespace A048401.P7600439595382879278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048415 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048416 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048401.P7600439595382879278

/-! ## A048401.P13496252056704226584

`p?[A048406(n)]`
-/

namespace A048401.P13496252056704226584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048406 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048401.P13496252056704226584

/-! ## A048401.P10287868959442615551

`∩[A030475(n+1), A048406(n)]`
-/

namespace A048401.P10287868959442615551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030475 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048406 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048401.P10287868959442615551

/-!
# A048402: Primes with consecutive digits that differ exactly by 5.

The programs for A048402, there is no canonical definition to state claims against.
-/

/-! ## A048402.P12291370199907652414

`∩[A032758(n+1), A048407(n)]`
-/

namespace A048402.P12291370199907652414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032758 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048407 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048402.P12291370199907652414

/-! ## A048402.P1613508833002290950

`∩[A231588(n+1), A048407(n)]`
-/

namespace A048402.P1613508833002290950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048407 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048402.P1613508833002290950

/-! ## A048402.P10152229923510276722

`∩[A242541(n+1), A048407(n)]`
-/

namespace A048402.P10152229923510276722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242541 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048407 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048402.P10152229923510276722

/-! ## A048402.P595028511168607843

`∩[A048407(n), A343591(n+1)]`
-/

namespace A048402.P595028511168607843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048407 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343591 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048402.P595028511168607843

/-! ## A048402.P5292807418382810257

`∩[A048417(n+1), A048407(n)]`
-/

namespace A048402.P5292807418382810257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048407 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048402.P5292807418382810257

/-!
# A048404: Primes with consecutive digits that differ exactly by 7.

The programs for A048404, there is no canonical definition to state claims against.
-/

/-! ## A048404.P18146393652547421248

`∩[A032758(n+1), A048409(n)]`
-/

namespace A048404.P18146393652547421248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032758 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048409 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048404.P18146393652547421248

/-! ## A048404.P3278574660127695247

`∩[A242541(n+1), A048409(n)]`
-/

namespace A048404.P3278574660127695247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242541 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048409 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048404.P3278574660127695247

/-! ## A048404.P1731372013645531858

`∩[A343591(n+1), A048409(n)]`
-/

namespace A048404.P1731372013645531858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048409 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048404.P1731372013645531858

/-! ## A048404.P14991671326951622797

`∩[A030291(n+1), A048409(n)]`
-/

namespace A048404.P14991671326951622797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030291 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048409 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048404.P14991671326951622797

/-! ## A048404.P18260720983627615455

`∩[A048418(n+1), A048409(n)]`
-/

namespace A048404.P18260720983627615455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048418 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048409 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048404.P18260720983627615455

/-!
# A048405: Primes with consecutive digits that differ exactly by 8.

The programs for A048405, there is no canonical definition to state claims against.
-/

/-! ## A048405.P4671864866221794373

`∩[A032758(n+1), A048410(n)]`
-/

namespace A048405.P4671864866221794373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032758 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048410 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048405.P4671864866221794373

/-! ## A048405.P16877703484891648948

`∩[A242541(n+1), A048410(n)]`
-/

namespace A048405.P16877703484891648948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242541 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048410 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048405.P16877703484891648948

/-! ## A048405.P17034320122742987536

`∩[A048410(n), A048420(n+1)]`
-/

namespace A048405.P17034320122742987536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048410 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048405.P17034320122742987536

/-! ## A048405.P17550475663867550123

`∩[A032758(n+1), A048420(n+1)]`
-/

namespace A048405.P17550475663867550123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032758 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048405.P17550475663867550123

/-! ## A048405.P15423910872676661961

`∩[A033619(n+1), A048420(n+1)]`
-/

namespace A048405.P15423910872676661961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048405.P15423910872676661961

/-!
# A048406: Numbers whose consecutive digits differ by 4.

The programs for A048406, there is no canonical definition to state claims against.
-/

/-! ## A048406.P7741656275617853479

`eq[abs(A307651(n)), A138908(n)]`
-/

namespace A048406.P7741656275617853479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A307651 n|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138908 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048406.P7741656275617853479

/-! ## A048406.P1191772651748488480

`eq[abs(A307651(n)), A196222(n)]`
-/

namespace A048406.P1191772651748488480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A307651 n|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196222 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048406.P1191772651748488480

/-! ## A048406.P5293958125894173703

`eq[A007318(A064834(n)), A138902(n)]`
-/

namespace A048406.P5293958125894173703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A064834 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138902 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048406.P5293958125894173703

/-! ## A048406.P5169797359378173702

`eq[A007318(A151950(n)), A055642(n)]`
-/

namespace A048406.P5169797359378173702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A151950 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048406.P5169797359378173702

/-! ## A048406.P6237613517757651956

`eq[A028310(A064834(n)), A138908(n)]`
-/

namespace A048406.P6237613517757651956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A064834 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138908 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048406.P6237613517757651956

/-!
# A048407: Numbers whose consecutive digits differ by 5.

The programs for A048407, there is no canonical definition to state claims against.
-/

/-! ## A048407.P7868133402644888449

`∩[A219248(n+1), A385294(n+1)]`
-/

namespace A048407.P7868133402644888449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385294 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048407.P7868133402644888449

/-! ## A048407.P14410300194575553998

`∩[A030141(n+1), A385294(n+1)]`
-/

namespace A048407.P14410300194575553998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030141 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385294 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048407.P14410300194575553998

/-! ## A048407.P12712753475196575691

`∩[A355301(n+1), A385294(n+1)]`
-/

namespace A048407.P12712753475196575691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385294 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048407.P12712753475196575691

/-! ## A048407.P17644238577542898671

`record[A321802(A385294(n+1))]`
-/

namespace A048407.P17644238577542898671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321802 (A385294 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048407.P17644238577542898671

/-! ## A048407.P3799518540143392415

`filter[A385294(n+1), A196368(#)]`
-/

namespace A048407.P3799518540143392415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385294 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A196368 (f1 j).toNat = 1) n)

end

end A048407.P3799518540143392415

/-!
# A048408: Numbers whose consecutive digits differ by 6.

The programs for A048408, there is no canonical definition to state claims against.
-/

/-! ## A048408.P10927681900405766499

`∩[A355301(n+1), A385295(n+1)]`
-/

namespace A048408.P10927681900405766499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385295 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048408.P10927681900405766499

/-! ## A048408.P245711304403564080

`record[A321802(A385295(n+1))]`
-/

namespace A048408.P245711304403564080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321802 (A385295 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048408.P245711304403564080

/-! ## A048408.P14425122391783467643

`filter[A385295(n+1), A196368(#)]`
-/

namespace A048408.P14425122391783467643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385295 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A196368 (f1 j).toNat = 1) n)

end

end A048408.P14425122391783467643

/-! ## A048408.P17536929301038989962

`∩[A043096(n+1), A385295(n+1)]`
-/

namespace A048408.P17536929301038989962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043096 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385295 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048408.P17536929301038989962

/-! ## A048408.P3677483323230734088

`record[A137564(A385295(n+1))]`
-/

namespace A048408.P3677483323230734088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 (A385295 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048408.P3677483323230734088

/-!
# A048409: Numbers whose consecutive digits differ by 7.

The programs for A048409, there is no canonical definition to state claims against.
-/

/-! ## A048409.P5063318112518525444

`∩[A219248(n+1), A385296(n+1)]`
-/

namespace A048409.P5063318112518525444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385296 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048409.P5063318112518525444

/-! ## A048409.P18397417754631716418

`∩[A030141(n+1), A385296(n+1)]`
-/

namespace A048409.P18397417754631716418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030141 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385296 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048409.P18397417754631716418

/-! ## A048409.P11755840402825121280

`∩[A355301(n+1), A385296(n+1)]`
-/

namespace A048409.P11755840402825121280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385296 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048409.P11755840402825121280

/-! ## A048409.P15721499637199010937

`filter[A385296(n+1), A196368(#)]`
-/

namespace A048409.P15721499637199010937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A196368 (f1 j).toNat = 1) n)

end

end A048409.P15721499637199010937

/-! ## A048409.P4276967850150150524

`filter[A385296(n+1), A228710(#)]`
-/

namespace A048409.P4276967850150150524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A228710 (f1 j).toNat = 1) n)

end

end A048409.P4276967850150150524

/-!
# A048410: Numbers whose consecutive digits differ by 8.

The programs for A048410, there is no canonical definition to state claims against.
-/

/-! ## A048410.P17552738838489079465

`∩[A355301(n+1), A385297(n+1)]`
-/

namespace A048410.P17552738838489079465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048410.P17552738838489079465

/-! ## A048410.P1126579423190654087

`record[A321802(A385297(n+1))]`
-/

namespace A048410.P1126579423190654087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321802 (A385297 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048410.P1126579423190654087

/-! ## A048410.P791488031806427848

`filter[A385297(n+1), A196368(#)]`
-/

namespace A048410.P791488031806427848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385297 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A196368 (f1 j).toNat = 1) n)

end

end A048410.P791488031806427848

/-! ## A048410.P5228572035497962969

`∩[A043096(n+1), A385297(n+1)]`
-/

namespace A048410.P5228572035497962969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043096 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048410.P5228572035497962969

/-! ## A048410.P3236145185685883922

`record[A137564(A385297(n+1))]`
-/

namespace A048410.P3236145185685883922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 (A385297 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048410.P3236145185685883922

/-!
# A048411: Squares whose consecutive digits differ by 1.

The programs for A048411, there is no canonical definition to state claims against.
-/

/-! ## A048411.P8444898556252957088

`A048412(n+1)²`
-/

namespace A048411.P8444898556252957088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048412 (n + 1) ^ 2

end

end A048411.P8444898556252957088

/-! ## A048411.P3724637276955230072

`∩[A002779(n+1), A087553(n+1)]`
-/

namespace A048411.P3724637276955230072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002779 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087553 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048411.P3724637276955230072

/-! ## A048411.P3022127519123346086

`∩[A030152(n+1), A087553(n+1)]`
-/

namespace A048411.P3022127519123346086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030152 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087553 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048411.P3022127519123346086

/-! ## A048411.P13274485141666849582

`A048412(n+1)^A086858(2*n+1)`
-/

namespace A048411.P13274485141666849582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048412 (n + 1) : ℚ) ^ (A086858 (2 * n + 1) : ℤ)

end

end A048411.P13274485141666849582

/-! ## A048411.P15908995134675279812

`A048412(n+1)^A055642(3*n+4)`
-/

namespace A048411.P15908995134675279812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048412 (n + 1) : ℚ) ^ (A055642 (3 * n + 4) : ℤ)

end

end A048411.P15908995134675279812

/-!
# A048412: a(n)^2 is a square whose consecutive digits differ by 1.

The programs for A048412, there is no canonical definition to state claims against.
-/

/-! ## A048412.P3671308386446407948

`sqrt(A048411(n+1))`
-/

namespace A048412.P3671308386446407948
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A048411 (n + 1) : ℝ)

end

end A048412.P3671308386446407948

/-! ## A048412.P15693393198380380168

`A048411(n+1)^(A007318(C(n, 2))/2)`
-/

namespace A048412.P15693393198380380168
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048411 (n + 1) : ℝ) ^ ((A007318 (Nat.choose n 2) : ℚ) / 2 : ℝ)

end

end A048412.P15693393198380380168

/-! ## A048412.P8774591451372084553

`A048411(n+1)^(A014963(30*(n+1))/2)`
-/

namespace A048412.P8774591451372084553
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048411 (n + 1) : ℝ) ^ ((A014963 (30 * (n + 1)) : ℚ) / 2 : ℝ)

end

end A048412.P8774591451372084553

/-! ## A048412.P18109295798197587014

`∪[A002275(n), A100881(A143672(n))]`
-/

namespace A048412.P18109295798197587014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100881 (A143672 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048412.P18109295798197587014

/-! ## A048412.P14595636546558770983

`∪[A002275(n), A107881(A076317(n+1))]`
-/

namespace A048412.P14595636546558770983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107881 (A076317 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048412.P14595636546558770983

/-!
# A048413: Primes whose consecutive digits differ by 1 or 2.

The programs for A048413, there is no canonical definition to state claims against.
-/

/-! ## A048413.P4428286681549592409

`record[A051698(A190217(n+1))]`
-/

namespace A048413.P4428286681549592409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 (A190217 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048413.P4428286681549592409

/-! ## A048413.P14701063851851641981

`A056813(7*(8*C(n, 3)+2*n+1))`
-/

namespace A048413.P14701063851851641981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056813 (7 * (8 * Nat.choose n 3 + (2 * n + 1)))

end

end A048413.P14701063851851641981

/-! ## A048413.P4111431899677211867

`record[A051698(A296712(n+1)%A337488(2*(n+2)))]`
-/

namespace A048413.P4111431899677211867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 (Int.tmod (A296712 (n + 1)) (A337488 (2 * (n + 2)))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048413.P4111431899677211867

/-! ## A048413.P13685935887477714954

`∩[A330968(n+1), A392969(n+1)]`
-/

namespace A048413.P13685935887477714954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330968 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048413.P13685935887477714954

/-!
# A048414: Primes whose consecutive digits differ by 2 or 3.

The programs for A048414, there is no canonical definition to state claims against.
-/

/-! ## A048414.P1582923764412659358

`p?[A244016(record[A049727(n)])]`
-/

namespace A048414.P1582923764412659358
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049727 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244016 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048414.P1582923764412659358

/-! ## A048414.P13143579931253777199

`p?[∑[A055980(A289192(n))]]`
-/

namespace A048414.P13143579931253777199
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055980 (A289192 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048414.P13143579931253777199

/-! ## A048414.P1859661473821867761

`∩[A063792(n+1), A175140(n+1)]`
-/

namespace A048414.P1859661473821867761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063792 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048414.P1859661473821867761

/-! ## A048414.P16021938440134088971

`∩[A115261(n+1), A175140(n+1)]`
-/

namespace A048414.P16021938440134088971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115261 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048414.P16021938440134088971

/-! ## A048414.P16925232755986368923

`∩[A158281(n+1), A175140(n+1)]`
-/

namespace A048414.P16925232755986368923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158281 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048414.P16925232755986368923

/-!
# A048415: Primes whose consecutive digits differ by 3 or 4.

The programs for A048415, there is no canonical definition to state claims against.
-/

/-! ## A048415.P4759907023500973157

`p?[∑[A116447(A005044(n))]]`
-/

namespace A048415.P4759907023500973157
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116447 (A005044 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048415.P4759907023500973157

/-! ## A048415.P4445813859175076397

`p?[record[A137735(A326470(n))]]`
-/

namespace A048415.P4445813859175076397
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 (A326470 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048415.P4445813859175076397

/-! ## A048415.P4057295066328521790

`p?[record[A203814(A111791(n+1))]]`
-/

namespace A048415.P4057295066328521790
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203814 (A111791 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048415.P4057295066328521790

/-! ## A048415.P9112656239937817493

`∩[A144561(n+1), A357758(n+1)]`
-/

namespace A048415.P9112656239937817493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144561 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357758 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048415.P9112656239937817493

/-!
# A048416: Primes whose consecutive digits differ by 4 or 5.

The programs for A048416, there is no canonical definition to state claims against.
-/

/-! ## A048416.P3497483101069490462

`A020639(A048401(n+1)*A079149(n+5))`
-/

namespace A048416.P3497483101069490462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A048401 (n + 1) * A079149 (n + 5)).toNat

end

end A048416.P3497483101069490462

/-!
# A048418: Primes whose consecutive digits differ by 6 or 7.

The programs for A048418, there is no canonical definition to state claims against.
-/

/-! ## A048418.P1924861082654218861

`A335325(lt[a(n-2)+6^(n%2), 8])` with `a(0)=8, a(1)=0, a(2)=2`
-/

namespace A048418.P1924861082654218861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 0, 2] fun n f1 =>
  f1 (n - 2) + 6 ^ (n % 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335325 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A048418.P1924861082654218861

/-!
# A048419: Primes whose consecutive digits differ by 7 or 8.

The programs for A048419, there is no canonical definition to state claims against.
-/

/-! ## A048419.P436916889890857051

`∪[A048404(n+1), p?[A048410(n)]]`
-/

namespace A048419.P436916889890857051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048404 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048410 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048419.P436916889890857051

/-! ## A048419.P581044747351902690

`∪[A048404(n+1), A000027(A048405(n+1))]`
-/

namespace A048419.P581044747351902690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A048405 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048419.P581044747351902690

/-! ## A048419.P11281812573672415176

`∪[A048404(n+1), A048405(A268448(n+1))]`
-/

namespace A048419.P11281812573672415176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048405 (A268448 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048419.P11281812573672415176

/-! ## A048419.P12052324397106417246

`∪[A048404(n+1), A020639(A048405(n+2))]`
-/

namespace A048419.P12052324397106417246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A048405 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A048419.P12052324397106417246

/-!
# A048420: Primes whose consecutive digits differ by 8 or 9.

The programs for A048420, there is no canonical definition to state claims against.
-/

/-! ## A048420.P14933166731685010234

`p?[or(floor(n/8), A048410(n+1))]`
-/

namespace A048420.P14933166731685010234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌊(n : ℚ) / 8⌋ (A048410 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048420.P14933166731685010234

/-! ## A048420.P4533366010185417241

`p?[A151795(n)+A048410(n)]`
-/

namespace A048420.P4533366010185417241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151795 n + A048410 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048420.P4533366010185417241

/-! ## A048420.P286654908422114202

`p?[or(A048410(n), A080843(n))]`
-/

namespace A048420.P286654908422114202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A048410 n) (A080843 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048420.P286654908422114202

/-! ## A048420.P1431308722525069055

`p?[or(A048410(n), A151755(n))]`
-/

namespace A048420.P1431308722525069055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A048410 n) (A151755 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048420.P1431308722525069055

/-!
# A048421: Squares composed of two '1-digit' overlapping subsquares.

The programs for A048421, there is no canonical definition to state claims against.
-/

/-! ## A048421.P9685158881259729637

`A048422(1+n)²`
-/

namespace A048421.P9685158881259729637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048422 (1 + n) ^ 2

end

end A048421.P9685158881259729637

/-! ## A048421.P15087542096185841753

`A048422(Δ[n²]-n)^2`
-/

namespace A048421.P15087542096185841753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048422 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat ^ 2

end

end A048421.P15087542096185841753

/-! ## A048421.P1280216519167233347

`record[A048422(A065648(n))²]`
-/

namespace A048421.P1280216519167233347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048422 (A065648 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048421.P1280216519167233347

/-! ## A048421.P15780728430518219137

`record[A048422(A100727(n))²]`
-/

namespace A048421.P15780728430518219137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048422 (A100727 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048421.P15780728430518219137

/-! ## A048421.P5901469165721142200

`record[A048422(A133310(n))²]`
-/

namespace A048421.P5901469165721142200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048422 (A133310 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048421.P5901469165721142200

/-! ## A048421.P2564756977665611434

`record[A048422(A134478(n))²]`
-/

namespace A048421.P2564756977665611434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048422 (A134478 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048421.P2564756977665611434

/-! ## A048421.P3264357898710035543

`record[A048422(A152271(n))²]`
-/

namespace A048421.P3264357898710035543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048422 (A152271 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048421.P3264357898710035543

/-! ## A048421.P15664486503125568890

`record[A048422(A158416(n))²]`
-/

namespace A048421.P15664486503125568890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048422 (A158416 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048421.P15664486503125568890

/-! ## A048421.P16437236950640093940

`record[A048422(A193592(n))²]`
-/

namespace A048421.P16437236950640093940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048422 (A193592 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048421.P16437236950640093940

/-! ## A048421.P17573497564946555125

`A048422(n+1)*A048422(n+1)`
-/

namespace A048421.P17573497564946555125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048422 (n + 1) * A048422 (n + 1)

end

end A048421.P17573497564946555125

/-!
# A048422: Numbers k such that k^2 is formed from two subsquares that overlap in a single digit.

The programs for A048422, there is no canonical definition to state claims against.
-/

/-! ## A048422.P5772659635250384022

`sqrt(A048421(n+1))`
-/

namespace A048422.P5772659635250384022
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A048421 (n + 1) : ℝ)

end

end A048422.P5772659635250384022

/-! ## A048422.P14619910439325446768

`root(A048421(1+n), 2)`
-/

namespace A048422.P14619910439325446768
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048421 (1 + n) : ℝ) ^ (1 / (2 : ℝ))

end

end A048422.P14619910439325446768

/-!
# A048423: Squares composed of two '2-digit' overlapping subsquares.

The programs for A048423, there is no canonical definition to state claims against.
-/

/-! ## A048423.P7394422384473259634

`A048424(n+1)²`
-/

namespace A048423.P7394422384473259634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048424 (n + 1) ^ 2

end

end A048423.P7394422384473259634

/-! ## A048423.P5142157531010553435

`A048424(n+1)^p?[A025462(n)]`
-/

namespace A048423.P5142157531010553435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025462 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048424 (n + 1) : ℚ) ^ (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℤ)

end

end A048423.P5142157531010553435

/-! ## A048423.P8418581486625907427

`A048424(n+1)^A020639(2*(n+1))`
-/

namespace A048423.P8418581486625907427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048424 (n + 1) : ℚ) ^ (A020639 (2 * (n + 1)) : ℤ)

end

end A048423.P8418581486625907427

/-! ## A048423.P14818624057343312354

`A048424(n+1)*A048424(A000027(n+1))`
-/

namespace A048423.P14818624057343312354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048424 (n + 1) * A048424 (A000027 (n + 1)).toNat

end

end A048423.P14818624057343312354

/-! ## A048423.P16697292831670202815

`A048424(n+1)*A048424(A132264(n+1))`
-/

namespace A048423.P16697292831670202815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048424 (n + 1) * A048424 (A132264 (n + 1)).toNat

end

end A048423.P16697292831670202815

/-!
# A048424: Numbers k such that the decimal expansion of k^2 consists of two squares that overlap in 2 digits.

The programs for A048424, there is no canonical definition to state claims against.
-/

/-! ## A048424.P15890220822712415854

`sqrt(A048423(n+1))`
-/

namespace A048424.P15890220822712415854
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A048423 (n + 1) : ℝ)

end

end A048424.P15890220822712415854

/-! ## A048424.P3350229525552319938

`root(A048423(n+1), p?[A131851(n)])`
-/

namespace A048424.P3350229525552319938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131851 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048423 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A048424.P3350229525552319938

/-! ## A048424.P904501478739434577

`root(A048423(n+1), A040000(n+1))`
-/

namespace A048424.P904501478739434577
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048423 (n + 1) : ℝ) ^ (1 / (A040000 (n + 1) : ℝ))

end

end A048424.P904501478739434577

/-! ## A048424.P3435836120486800338

`root(A048423(n+1), A020639(2*(n+1)))`
-/

namespace A048424.P3435836120486800338
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048423 (n + 1) : ℝ) ^ (1 / (A020639 (2 * (n + 1)) : ℝ))

end

end A048424.P3435836120486800338

/-! ## A048424.P7195909494137126454

`root(A048423(n+1), A001316(A001316(n)))`
-/

namespace A048424.P7195909494137126454
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048423 (n + 1) : ℝ) ^ (1 / (A001316 (A001316 n).toNat : ℝ))

end

end A048424.P7195909494137126454

/-!
# A048425: Squares composed of three overlapping subsquares, which overlap by one digit.

The programs for A048425, there is no canonical definition to state claims against.
-/

/-! ## A048425.P4417362098034142233

`A048426(n+1)²`
-/

namespace A048425.P4417362098034142233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048426 (n + 1) ^ 2

end

end A048425.P4417362098034142233

/-! ## A048425.P5432618260509615589

`A048426(1+n)^2`
-/

namespace A048425.P5432618260509615589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048426 (1 + n) ^ 2

end

end A048425.P5432618260509615589

/-! ## A048425.P7508169253543567192

`A048426(A000027(n+1))*A048426(n+1)`
-/

namespace A048425.P7508169253543567192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048426 (A000027 (n + 1)).toNat * A048426 (n + 1)

end

end A048425.P7508169253543567192

/-! ## A048425.P4898170183156794508

`A000290(A048426(A000290(n+1)/(n+1)))`
-/

namespace A048425.P4898170183156794508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A048426 (SequenceMachineLib.roundAway ((A000290 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat).toNat

end

end A048425.P4898170183156794508

/-!
# A048426: Numbers k such that k^2 is composed of three 1-digit-overlapping subsquares.

The programs for A048426, there is no canonical definition to state claims against.
-/

/-! ## A048426.P7455359585243485792

`sqrt(A048425(n+1))`
-/

namespace A048426.P7455359585243485792
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A048425 (n + 1) : ℝ)

end

end A048426.P7455359585243485792

/-!
# A048427: Squares composed of three '2 digit' overlapping subsquares.

The programs for A048427, there is no canonical definition to state claims against.
-/

/-! ## A048427.P10034112609580413910

`A048428(n+1)²`
-/

namespace A048427.P10034112609580413910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048428 (n + 1) ^ 2

end

end A048427.P10034112609580413910

/-! ## A048427.P3250891101124515451

`A048428(Δ[n²]-n)^2`
-/

namespace A048427.P3250891101124515451
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048428 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat ^ 2

end

end A048427.P3250891101124515451

/-! ## A048427.P6220988575733395406

`record[A048428(A000174(n))²]`
-/

namespace A048427.P6220988575733395406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048428 (A000174 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048427.P6220988575733395406

/-! ## A048427.P12360040626003046252

`record[A048428(A065648(n))²]`
-/

namespace A048427.P12360040626003046252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048428 (A065648 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048427.P12360040626003046252

/-! ## A048427.P12461814894641645608

`record[A048428(A106466(n))²]`
-/

namespace A048427.P12461814894641645608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048428 (A106466 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048427.P12461814894641645608

/-!
# A048428: a(n)^2 is a square composed of three '2 digit' overlapping subsquares.

The programs for A048428, there is no canonical definition to state claims against.
-/

/-! ## A048428.P3994129628441322266

`sqrt(A048427(n+1))`
-/

namespace A048428.P3994129628441322266
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A048427 (n + 1) : ℝ)

end

end A048428.P3994129628441322266

/-! ## A048428.P584777242968780952

`root(A048427(n+1), p?[A045887(n)])`
-/

namespace A048428.P584777242968780952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045887 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048427 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A048428.P584777242968780952

/-! ## A048428.P4294868836148454380

`root(A048427(n+1), p?[A305614(n)])`
-/

namespace A048428.P4294868836148454380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305614 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048427 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A048428.P4294868836148454380

/-! ## A048428.P7638494955960182158

`root(A048427(n+1), A020639(2*(n+1)))`
-/

namespace A048428.P7638494955960182158
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A048427 (n + 1) : ℝ) ^ (1 / (A020639 (2 * (n + 1)) : ℝ))

end

end A048428.P7638494955960182158

/-!
# A048435: Take the first n numbers written in base 3, concatenate them, then convert from base 3 to base 10.

The programs for A048435, there is no canonical definition to state claims against.
-/

/-! ## A048435.P6312465405659931897

`A055144(∑[∑[char[3^n-1]]])`
-/

namespace A048435.P6312465405659931897
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - 1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055144 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A048435.P6312465405659931897

/-! ## A048435.P8496105482250976288

`A000027(9*a(n-1)+n)+1` with `a(0)=1, a(1)=5`
-/

namespace A048435.P8496105482250976288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  A000027 (9 * a (n - 1) + (n : ℤ)).toNat + 1

end

end A048435.P8496105482250976288

/-!
# A048436: Take the first n numbers written in base 4, concatenate them, then convert from base 4 to base 10.

The programs for A048436, there is no canonical definition to state claims against.
-/

/-! ## A048436.P16417674220299516407

`A055145(∑[∑[A353817(2*(1+n))]])`
-/

namespace A048436.P16417674220299516407
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353817 (2 * (1 + n))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055145 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A048436.P16417674220299516407

/-! ## A048436.P7155945502442754524

`A053644(A000267(n+1))²*a(n-1)+1+n` with `a(0)=1`
-/

namespace A048436.P7155945502442754524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053644 (A000267 (n + 1)).toNat ^ 2 * a (n - 1) + 1 + (n : ℤ)

end

end A048436.P7155945502442754524

/-!
# A048437: Take the first n numbers written in base 5, concatenate them, then convert from base 5 to base 10.

The programs for A048437, there is no canonical definition to state claims against.
-/

/-! ## A048437.P14391670688589356085

`A055146(lt[A132692(n), A000244(n)])`
-/

namespace A048437.P14391670688589356085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132692 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055146 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A048437.P14391670688589356085

/-! ## A048437.P2775945771751765272

`A055146(eq[0, A296605(2*n)])`
-/

namespace A048437.P2775945771751765272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296605 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055146 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048437.P2775945771751765272

/-!
# A048438: Take the first n numbers written in base 6, concatenate them, then convert from base 6 to base 10.

The programs for A048438, there is no canonical definition to state claims against.
-/

/-! ## A048438.P12743499980100099695

`A055147(A123193(n+1)^A044932(n+1))`
-/

namespace A048438.P12743499980100099695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055147 (SequenceMachineLib.roundAway ((A123193 (n + 1) : ℚ) ^ (A044932 (n + 1) : ℤ))).toNat

end

end A048438.P12743499980100099695

/-! ## A048438.P11725440572485972402

`filter[A055147(n+1), A356163(#)]`
-/

namespace A048438.P11725440572485972402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055147 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356163 (f1 j).toNat = 1) n)

end

end A048438.P11725440572485972402

/-!
# A048439: Take the first n numbers written in base 7, concatenate them, then convert from base 7 to base 10.

The programs for A048439, there is no canonical definition to state claims against.
-/

/-! ## A048439.P9677977027459460008

`A055148(lt[A132692(n), Δ[n^5]])`
-/

namespace A048439.P9677977027459460008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132692 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055148 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A048439.P9677977027459460008

/-! ## A048439.P8742434601616474222

`A007429(7^n)`
-/

namespace A048439.P8742434601616474222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007429 (7 ^ n)

end

end A048439.P8742434601616474222

/-!
# A048440: Take the first n numbers written in base 8, concatenate them, then convert from base 8 to base 10.

The programs for A048440, there is no canonical definition to state claims against.
-/

/-! ## A048440.P3616454394048864624

`A055149(lt[(-2)^(n-2), n²])`
-/

namespace A048440.P3616454394048864624
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055149 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n)

end

end A048440.P3616454394048864624

/-! ## A048440.P1380971922724266402

`∑[A361794(4^n)]`
-/

namespace A048440.P1380971922724266402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361794 (4 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048440.P1380971922724266402

/-!
# A048441: Take the first n numbers written in base 9, concatenate them, then convert from base 9 to base 10.

The programs for A048441, there is no canonical definition to state claims against.
-/

/-! ## A048441.P7215598689838127767

`A055150(lt[A330150(n), A000108(n)])`
-/

namespace A048441.P7215598689838127767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330150 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055150 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A048441.P7215598689838127767

/-! ## A048441.P6135641114845589879

`A055150(lt[A132692(n), 7^n])`
-/

namespace A048441.P6135641114845589879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132692 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055150 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A048441.P6135641114845589879

/-! ## A048441.P7993796703843348598

`A079249(3^(n+1))`
-/

namespace A048441.P7993796703843348598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079249 (3 ^ (n + 1))

end

end A048441.P7993796703843348598

/-! ## A048441.P14465519138068872263

`∑[A001971(3^(n+1))]`
-/

namespace A048441.P14465519138068872263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001971 (3 ^ (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048441.P14465519138068872263

/-!
# A048442: Take the first n numbers written in base 11, concatenate them, then convert from base 11 to base 10.

The programs for A048442, there is no canonical definition to state claims against.
-/

/-! ## A048442.P14090820136594042747

`∑[((11^(n+1)-1)/10)^(1-∑{digits}[n, #]+n)]`
-/

namespace A048442.P14090820136594042747
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((11 ^ (n + 1) : ℤ) - 1 : ℚ) / 10) ^ (1 - ((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) + (n : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048442.P14090820136594042747

/-! ## A048442.P713317733422120475

`∑[∑[11^A051022(n)]]`
-/

namespace A048442.P713317733422120475
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 : ℚ) ^ (A051022 n : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048442.P713317733422120475

/-! ## A048442.P18444151779586928557

`∑[∑[11^A135295(n)]]`
-/

namespace A048442.P18444151779586928557
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 : ℚ) ^ (A135295 n : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048442.P18444151779586928557

/-! ## A048442.P9811745752647643454

`∑[∑[(A163139(10*n^3+1)+1)^n]]`
-/

namespace A048442.P9811745752647643454
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A163139 (10 * n ^ 3 + 1) + 1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048442.P9811745752647643454

/-! ## A048442.P3436554299091676871

`∑[A016123(A002998(n))]`
-/

namespace A048442.P3436554299091676871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016123 (A002998 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048442.P3436554299091676871

/-!
# A048443: Take the first n numbers written in base 12, concatenate them, then convert from base 12 to base 10.

The programs for A048443, there is no canonical definition to state claims against.
-/

/-! ## A048443.P16501844347154754134

`∑[∑[12^n]^gcd(11, n)]`
-/

namespace A048443.P16501844347154754134
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ Nat.gcd 11 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048443.P16501844347154754134

/-! ## A048443.P8834051247034404815

`∑[∑[12^A351870(n)]]`
-/

namespace A048443.P8834051247034404815
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (12 : ℚ) ^ (A351870 n : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048443.P8834051247034404815

/-! ## A048443.P709353100973682311

`∑[C((12^(n+1)-1)/11, A001987(n+1))]`
-/

namespace A048443.P709353100973682311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (((12 ^ (n + 1) : ℤ) - 1 : ℚ) / 11)).toNat (A001987 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048443.P709353100973682311

/-!
# A048444: Take the first n numbers written in base 13, concatenate them, then convert from base 13 to base 10.

The programs for A048444, there is no canonical definition to state claims against.
-/

/-! ## A048444.P9856979181978478644

`∑[∑[A001022(A049872(n))]]`
-/

namespace A048444.P9856979181978478644
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001022 (A049872 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048444.P9856979181978478644

/-! ## A048444.P4179711772930577782

`A014896(C(A051038(n+1), n))`
-/

namespace A048444.P4179711772930577782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014896 (Nat.choose (A051038 (n + 1)).toNat n)

end

end A048444.P4179711772930577782

/-! ## A048444.P1860279831632514572

`∑[record[A091030(A358169(n+2))]]`
-/

namespace A048444.P1860279831632514572
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091030 (A358169 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048444.P1860279831632514572

/-! ## A048444.P10264500393236895449

`∑[record[A091030(A354598(n+8))]]`
-/

namespace A048444.P10264500393236895449
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091030 (A354598 (n + 8)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048444.P10264500393236895449

/-! ## A048444.P2968704434047933500

`A010054(A248349(n+1))+∑[∑[13^n]]`
-/

namespace A048444.P2968704434047933500
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A248349 (n + 1)).toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A048444.P2968704434047933500

/-!
# A048445: Take the first n numbers written in base 14, concatenate them, then convert from base 14 to base 10.

The programs for A048445, there is no canonical definition to state claims against.
-/

/-! ## A048445.P9200147755836282919

`∑[∑[14^A004896(n+1)]]`
-/

namespace A048445.P9200147755836282919
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (14 : ℚ) ^ (A004896 (n + 1) : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048445.P9200147755836282919

/-! ## A048445.P3053138867602981766

`∑[∑[14*a((n-1)%A270929(3*n+2))]]` with `a(0)=1`
-/

namespace A048445.P3053138867602981766
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  14 * f2 (Int.tmod ((n : ℤ) - 1) (A270929 (3 * n + 2))).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048445.P3053138867602981766

/-! ## A048445.P8102783610577226854

`∑[A032826(∑[A000079(n)])]`
-/

namespace A048445.P8102783610577226854
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032826 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048445.P8102783610577226854

/-! ## A048445.P14939803437252606329

`∑[A032921(∑[A000079(n)])]`
-/

namespace A048445.P14939803437252606329
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032921 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048445.P14939803437252606329

/-! ## A048445.P17184427651927675666

`∑[A032934(∑[A000079(n)])]`
-/

namespace A048445.P17184427651927675666
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032934 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048445.P17184427651927675666

/-!
# A048446: Take the first n numbers written in base 15, concatenate them, then convert from base 15 to base 10.

The programs for A048446, there is no canonical definition to state claims against.
-/

/-! ## A048446.P14056463975342416888

`∑[sqrt(A260865(n+1)%A260866(2*n+3))]`
-/

namespace A048446.P14056463975342416888
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.tmod (A260865 (n + 1)) (A260866 (2 * n + 3)) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048446.P14056463975342416888

/-! ## A048446.P3598659580208405600

`∑[sqrt(A260865(n+1))%A260871(n+1)]`
-/

namespace A048446.P3598659580208405600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (A260865 (n + 1) : ℝ))) (A260871 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048446.P3598659580208405600

/-! ## A048446.P15816499013286486205

`∑[sqrt(A260865(n+1)%A159993(3*n+1))]`
-/

namespace A048446.P15816499013286486205
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.tmod (A260865 (n + 1)) (A159993 (3 * n + 1)) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048446.P15816499013286486205

/-!
# A048447: Take the first n numbers written in base 16, concatenate them, then convert from base 16 to base 10.

The programs for A048447, there is no canonical definition to state claims against.
-/

/-! ## A048447.P17887918879705842004

`∑[∑[4^A322131(n)]]`
-/

namespace A048447.P17887918879705842004
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A322131 n : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048447.P17887918879705842004

/-! ## A048447.P1969968627886107029

`∑[∑[A001025(A055646(n))]]`
-/

namespace A048447.P1969968627886107029
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001025 (A055646 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048447.P1969968627886107029

/-! ## A048447.P18392840347182802015

`∑[∑[A040056(A000079(n))^n]]`
-/

namespace A048447.P18392840347182802015
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040056 (A000079 n).toNat ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048447.P18392840347182802015

/-! ## A048447.P8140718630840134320

`∑[∑[A040056(A056040(n))^n]]`
-/

namespace A048447.P8140718630840134320
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040056 (A056040 n).toNat ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048447.P8140718630840134320

/-! ## A048447.P1713417226388607373

`∑[A033114(A043320(n+1)+n)]`
-/

namespace A048447.P1713417226388607373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033114 (A043320 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048447.P1713417226388607373

/-!
# A048448: a(n) = prime(n-1) + prime(n+1) (assuming prime(i) = 0 for i < 1).

The programs for A048448, the canonical program `A048448.P11536706727464176124` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048448 has offset 0).

The definition of A048448 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048448.P15021692574821640679

`A176099(1+n)-char[1]`
-/

namespace A048448.P15021692574821640679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176099 (1 + n) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A048448.P15021692574821640679

namespace A048448

/-- `A176099(1+n)-char[1]` -/
def P15021692574821640679.Spec : Prop :=
  ∀ n, P15021692574821640679.a n = A048448 n

end A048448

/-! ## A048448.P8572686801904876097

`∑{d}[n, A143444(#)]+A000040(n+1)`
-/

namespace A048448.P8572686801904876097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A143444 d + A000040 (n + 1)

end

end A048448.P8572686801904876097

namespace A048448

/-- `∑{d}[n, A143444(#)]+A000040(n+1)` -/
def P8572686801904876097.Spec : Prop :=
  ∀ n, P8572686801904876097.a n = A048448 n

end A048448

/-! ## A048448.P1353551400214372386

`A076368(n+1)+A076273(n-char[1])`
-/

namespace A048448.P1353551400214372386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076368 (n + 1) + A076273 (n - (if ∃ j, f1 j = n then 1 else 0))

end

end A048448.P1353551400214372386

namespace A048448

/-- `A076368(n+1)+A076273(n-char[1])` -/
def P1353551400214372386.Spec : Prop :=
  ∀ n, P1353551400214372386.a n = A048448 n

end A048448

/-! ## A048448.P11536706727464176124

`A000040(n+1)+∑{p}[A158611(n+1), #]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A048448

/-- `A000040(n+1)+∑{p}[A158611(n+1), #]` -/
def P11536706727464176124.Spec : Prop :=
  ∀ n, P11536706727464176124.a n = A048448 n

theorem P11536706727464176124.correct : P11536706727464176124.Spec := by
  intro n
  simp only [A048448]

end A048448

/-! ## A048448.P12284180437342332206

`A182986(A028310(n))+Δ[A007504(n)]`
-/

namespace A048448.P12284180437342332206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A028310 n).toNat + (f1 (n + 1) - f1 n)

end

end A048448.P12284180437342332206

namespace A048448

/-- `A182986(A028310(n))+Δ[A007504(n)]` -/
def P12284180437342332206.Spec : Prop :=
  ∀ n, P12284180437342332206.a n = A048448 n

end A048448

/-! ## A048448.P11509372677836106252

`A182986(A028310(n))+A000040(n+1)`
-/

namespace A048448.P11509372677836106252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A028310 n).toNat + A000040 (n + 1)

end

end A048448.P11509372677836106252

namespace A048448

/-- `A182986(A028310(n))+A000040(n+1)` -/
def P11509372677836106252.Spec : Prop :=
  ∀ n, P11509372677836106252.a n = A048448 n

end A048448

/-! ## A048448.P15386771811511504579

`A182986(A028310(n))+abs(A273960(n+1))`
-/

namespace A048448.P15386771811511504579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A028310 n).toNat + |A273960 (n + 1)|

end

end A048448.P15386771811511504579

namespace A048448

/-- `A182986(A028310(n))+abs(A273960(n+1))` -/
def P15386771811511504579.Spec : Prop :=
  ∀ n, P15386771811511504579.a n = A048448 n

end A048448

/-! ## A048448.P8700415638417856387

`A182986(A028310(n))+A138636(n+1)/6`
-/

namespace A048448.P8700415638417856387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182986 (A028310 n).toNat : ℚ) + (A138636 (n + 1) : ℚ) / 6

end

end A048448.P8700415638417856387

namespace A048448

/-- `A182986(A028310(n))+A138636(n+1)/6` -/
def P8700415638417856387.Spec : Prop :=
  ∀ n, P8700415638417856387.a n = (A048448 n : ℚ)

end A048448

/-! ## A048448.P5967645832853701305

`A182986(n+2)+A182986(A028310(n))`
-/

namespace A048448.P5967645832853701305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 2) + A182986 (A028310 n).toNat

end

end A048448.P5967645832853701305

namespace A048448

/-- `A182986(n+2)+A182986(A028310(n))` -/
def P5967645832853701305.Spec : Prop :=
  ∀ n, P5967645832853701305.a n = A048448 n

end A048448

/-! ## A048448.P15698892668682342336

`A158611(n+1)+A151800(A040976(n+1))`
-/

namespace A048448.P15698892668682342336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1) + A151800 (A040976 (n + 1)).toNat

end

end A048448.P15698892668682342336

namespace A048448

/-- `A158611(n+1)+A151800(A040976(n+1))` -/
def P15698892668682342336.Spec : Prop :=
  ∀ n, P15698892668682342336.a n = A048448 n

end A048448

/-! ## A048448.P1616214480276948940

`record[A151800(n+1)+A078773(n+1)]`
-/

namespace A048448.P1616214480276948940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (n + 1) + A078773 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048448.P1616214480276948940

namespace A048448

/-- `record[A151800(n+1)+A078773(n+1)]` -/
def P1616214480276948940.Spec : Prop :=
  ∀ n, P1616214480276948940.a n = A048448 n

end A048448

/-! ## A048448.P4200505488913465108

`record[A117366(n+1)+A078773(n+1)]`
-/

namespace A048448.P4200505488913465108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117366 (n + 1) + A078773 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048448.P4200505488913465108

namespace A048448

/-- `record[A117366(n+1)+A078773(n+1)]` -/
def P4200505488913465108.Spec : Prop :=
  ∀ n, P4200505488913465108.a n = A048448 n

end A048448

/-! ## A048448.P7931016294198832563

`record[A326041(A064989(n+1))+A000010(n+1)]`
-/

namespace A048448.P7931016294198832563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326041 (A064989 (n + 1)).toNat + A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048448.P7931016294198832563

namespace A048448

/-- `record[A326041(A064989(n+1))+A000010(n+1)]` -/
def P7931016294198832563.Spec : Prop :=
  ∀ n, P7931016294198832563.a n = A048448 n

end A048448

/-! ## A048448.P166205617228269005

`A158611(n+1)+A007918(A000040(n+1)-1)`
-/

namespace A048448.P166205617228269005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1) + A007918 (A000040 (n + 1) - 1).toNat

end

end A048448.P166205617228269005

namespace A048448

/-- `A158611(n+1)+A007918(A000040(n+1)-1)` -/
def P166205617228269005.Spec : Prop :=
  ∀ n, P166205617228269005.a n = A048448 n

end A048448

/-! ## A048448.P11339234340378076328

`record[A117366(n+1)+A023889(A250470(n+1))]`
-/

namespace A048448.P11339234340378076328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117366 (n + 1) + A023889 (A250470 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048448.P11339234340378076328

namespace A048448

/-- `record[A117366(n+1)+A023889(A250470(n+1))]` -/
def P11339234340378076328.Spec : Prop :=
  ∀ n, P11339234340378076328.a n = A048448 n

end A048448

/-! ## A048448.P16802863064002981489

`A047844(A133263(n))`
-/

namespace A048448.P16802863064002981489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (A133263 n).toNat

end

end A048448.P16802863064002981489

namespace A048448

/-- `A047844(A133263(n))` -/
def P16802863064002981489.Spec : Prop :=
  ∀ n, P16802863064002981489.a n = A048448 n

end A048448

/-!
# A048449: Starting from generation 2 add previous and next term yielding generation 3.

The programs for A048449, the canonical program `A048449.P12200641501554695606` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048449 has offset 0).

The definition of A048449 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048449.P10486465794202551086

`A004139(n+1)+A048448(n)+Δ[A007504(n)]`
-/

namespace A048449.P10486465794202551086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1) + (A048448 n + (f1 (n + 1) - f1 n))

end

end A048449.P10486465794202551086

namespace A048449

/-- `A004139(n+1)+A048448(n)+Δ[A007504(n)]` -/
def P10486465794202551086.Spec : Prop :=
  ∀ n, P10486465794202551086.a n = A048449 n

end A048449

/-! ## A048449.P6673321998005368879

`A004139(n+1)+A048448(n)+p?[A259153(n)]`
-/

namespace A048449.P6673321998005368879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259153 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1) + (A048448 n + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A048449.P6673321998005368879

namespace A048449

/-- `A004139(n+1)+A048448(n)+p?[A259153(n)]` -/
def P6673321998005368879.Spec : Prop :=
  ∀ n, P6673321998005368879.a n = A048449 n

end A048449

/-! ## A048449.P12200641501554695606

`A000040(n+1)+A048448(n)+A004139(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A048449

/-- `A000040(n+1)+A048448(n)+A004139(n+1)` -/
def P12200641501554695606.Spec : Prop :=
  ∀ n, P12200641501554695606.a n = A048449 n

theorem P12200641501554695606.correct : P12200641501554695606.Spec := by
  intro n
  simp only [A048449]

end A048449

/-! ## A048449.P1314070843291092308

`A004139(n+1)+A048448(n)+∑[A054541(n+1)]`
-/

namespace A048449.P1314070843291092308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1) + (A048448 n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A048449.P1314070843291092308

namespace A048449

/-- `A004139(n+1)+A048448(n)+∑[A054541(n+1)]` -/
def P1314070843291092308.Spec : Prop :=
  ∀ n, P1314070843291092308.a n = A048449 n

end A048449

/-! ## A048449.P3631928517958363468

`A048448(n)+A004139(n+1)+A040976(n+1)+2`
-/

namespace A048449.P3631928517958363468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048448 n + (A004139 (n + 1) + (A040976 (n + 1) + 2))

end

end A048449.P3631928517958363468

namespace A048449

/-- `A048448(n)+A004139(n+1)+A040976(n+1)+2` -/
def P3631928517958363468.Spec : Prop :=
  ∀ n, P3631928517958363468.a n = A048449 n

/-- Found by the tactic `unfold_references`. -/
theorem P3631928517958363468.correct : P3631928517958363468.Spec := by
  intro n
  simp only [A048449, Nat.add_sub_cancel, A048449.P3631928517958363468.a, A048449.P12200641501554695606.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A004139, A004139.P7741252772910998599.f1, A004139.P7741252772910998599.a, A040976, A040976.P11599754272797435513.a, A048448, A048448.P11536706727464176124.f1, A048448.P11536706727464176124.a, A158611, A158611.P9275629407611603775.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048449

/-! ## A048449.P10619228923837995460

`A048448(n)+A004139(n+1)+A001748(n+1)/3`
-/

namespace A048449.P10619228923837995460
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048448 n : ℚ) + ((A004139 (n + 1) : ℚ) + (A001748 (n + 1) : ℚ) / 3)

end

end A048449.P10619228923837995460

namespace A048449

/-- `A048448(n)+A004139(n+1)+A001748(n+1)/3` -/
def P10619228923837995460.Spec : Prop :=
  ∀ n, P10619228923837995460.a n = (A048449 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10619228923837995460.correct : P10619228923837995460.Spec := by
  intro n
  simp only [A048449, Nat.add_sub_cancel, A048449.P10619228923837995460.a, A048449.P12200641501554695606.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A004139, A004139.P7741252772910998599.f1, A004139.P7741252772910998599.a, A048448, A048448.P11536706727464176124.f1, A048448.P11536706727464176124.a, A158611, A158611.P9275629407611603775.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048449

/-! ## A048449.P1099943473569090651

`A048448(n)+A004139(n+1)+A014692(n+1)+n`
-/

namespace A048449.P1099943473569090651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048448 n + (A004139 (n + 1) + (A014692 (n + 1) + (n : ℤ)))

end

end A048449.P1099943473569090651

namespace A048449

/-- `A048448(n)+A004139(n+1)+A014692(n+1)+n` -/
def P1099943473569090651.Spec : Prop :=
  ∀ n, P1099943473569090651.a n = A048449 n

/-- Found by the tactic `unfold_references`. -/
theorem P1099943473569090651.correct : P1099943473569090651.Spec := by
  intro n
  simp only [A048449, Nat.add_sub_cancel, A048449.P1099943473569090651.a, A048449.P12200641501554695606.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A004139, A004139.P7741252772910998599.f1, A004139.P7741252772910998599.a, A014692, A014692.P2004927767556050134.a, A048448, A048448.P11536706727464176124.f1, A048448.P11536706727464176124.a, A158611, A158611.P9275629407611603775.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048449

/-! ## A048449.P7511900890957367116

`p?[A018252(n+1)-7]+A048448(n)+A004139(n+1)`
-/

namespace A048449.P7511900890957367116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + (A048448 n + A004139 (n + 1))

end

end A048449.P7511900890957367116

namespace A048449

/-- `p?[A018252(n+1)-7]+A048448(n)+A004139(n+1)` -/
def P7511900890957367116.Spec : Prop :=
  ∀ n, P7511900890957367116.a n = A048449 n

end A048449

/-! ## A048449.P5150011270311068464

`A047844(∑[n+2]+4)`
-/

namespace A048449.P5150011270311068464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A048449.P5150011270311068464

namespace A048449

/-- `A047844(∑[n+2]+4)` -/
def P5150011270311068464.Spec : Prop :=
  ∀ n, P5150011270311068464.a n = A048449 n

end A048449

/-! ## A048449.P13860267298493992969

`record[A047844(9-∑[3-n])]`
-/

namespace A048449.P13860267298493992969
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (9 - ∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048449.P13860267298493992969

namespace A048449

/-- `record[A047844(9-∑[3-n])]` -/
def P13860267298493992969.Spec : Prop :=
  ∀ n, P13860267298493992969.a n = A048449 n

end A048449

/-!
# A048450: Starting from generation 3 add previous and next term yielding generation 4.

The programs for A048450, there is no canonical definition to state claims against.
-/

/-! ## A048450.P5908200306649508595

`A047844(A052905(n)+9)`
-/

namespace A048450.P5908200306649508595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (A052905 n + 9).toNat

end

end A048450.P5908200306649508595

/-!
# A048451: Starting from generation 4 add previous and next term yielding generation 5.

The programs for A048451, there is no canonical definition to state claims against.
-/

/-! ## A048451.P16345922039458308493

`A047844(A167499(n+3))`
-/

namespace A048451.P16345922039458308493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (A167499 (n + 3)).toNat

end

end A048451.P16345922039458308493

/-!
# A048452: Starting from generation 5 add previous and next term yielding generation 6.

The programs for A048452, there is no canonical definition to state claims against.
-/

/-! ## A048452.P9750021470795927880

`A047844(A056115(n)+21)`
-/

namespace A048452.P9750021470795927880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (A056115 n + 21).toNat

end

end A048452.P9750021470795927880

/-!
# A048453: Starting from generation 6 add previous and next term yielding generation 7.

The programs for A048453, there is no canonical definition to state claims against.
-/

/-! ## A048453.P1386343910621798174

`A047844(A167487(n+5))`
-/

namespace A048453.P1386343910621798174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (A167487 (n + 5)).toNat

end

end A048453.P1386343910621798174

/-!
# A048454: Starting from generation 7 add previous and next term yielding generation 8.

The programs for A048454, there is no canonical definition to state claims against.
-/

/-! ## A048454.P9075731690961589371

`A047844(A167487(n+6)+1)`
-/

namespace A048454.P9075731690961589371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (A167487 (n + 6) + 1).toNat

end

end A048454.P9075731690961589371

/-!
# A048455: Starting from generation 8 add previous and next term yielding generation 9.

The programs for A048455, there is no canonical definition to state claims against.
-/

/-! ## A048455.P2050807549810401817

`A047844(A000124(n+8)+8)`
-/

namespace A048455.P2050807549810401817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (A000124 (n + 8) + 8).toNat

end

end A048455.P2050807549810401817

/-!
# A048456: First terms from generation 1 onwards.

The programs for A048456, there is no canonical definition to state claims against.
-/

/-! ## A048456.P18180497878776513488

`A047844(∑[1+n])`
-/

namespace A048456.P18180497878776513488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A048456.P18180497878776513488

/-! ## A048456.P6809661789998144030

`record[A047844(A066182(n+1))]`
-/

namespace A048456.P6809661789998144030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (A066182 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048456.P6809661789998144030

/-! ## A048456.P11551684108655004669

`record[A047844(A038722(n+1))]`
-/

namespace A048456.P11551684108655004669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048456.P11551684108655004669

/-! ## A048456.P4136586046754834632

`record[A047844(n+1)*A115952(n)]`
-/

namespace A048456.P4136586046754834632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (n + 1) * A115952 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048456.P4136586046754834632

/-! ## A048456.P8628116425854332140

`record[A047844(n+1)/A117317(n)]`
-/

namespace A048456.P8628116425854332140
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047844 (n + 1) : ℚ) / (A117317 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048456.P8628116425854332140

/-! ## A048456.P10843692100193239270

`record[A047844(n+1)/A122075(n)]`
-/

namespace A048456.P10843692100193239270
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047844 (n + 1) : ℚ) / (A122075 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048456.P10843692100193239270

/-! ## A048456.P4249060012259303510

`record[A047844(n+1)/A135278(n)]`
-/

namespace A048456.P4249060012259303510
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047844 (n + 1) : ℚ) / (A135278 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048456.P4249060012259303510

/-! ## A048456.P6056957349165728708

`record[gcd(A025581(n), A047844(n+1))]`
-/

namespace A048456.P6056957349165728708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025581 n) (A047844 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048456.P6056957349165728708

/-! ## A048456.P2491340315270917233

`record[A047844(n+1)/A280580(n)]`
-/

namespace A048456.P2491340315270917233
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047844 (n + 1) : ℚ) / (A280580 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048456.P2491340315270917233

/-!
# A048457: Last odd terms from generation 2 onwards.

The programs for A048457, the canonical program `A048457.P17368363527500543387` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048457 has offset 1).

The definition of A048457 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A048457.P17368363527500543387

`∑{#}[n, C(n, #)*A345071(#+1)]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A048457

/-- `∑{#}[n, C(n, #)*A345071(#+1)]` -/
def P17368363527500543387.Spec : Prop :=
  ∀ n, P17368363527500543387.a n = A048457 (n + 1)

theorem P17368363527500543387.correct : P17368363527500543387.Spec := by
  intro n
  simp only [A048457, Nat.add_sub_cancel]

end A048457

/-! ## A048457.P4254338415415517711

`∑{#}[n+1, C(n+1, #)*A031368(#+1)]`
-/

namespace A048457.P4254338415415517711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A031368 (k + 1)

end

end A048457.P4254338415415517711

namespace A048457

/-- `∑{#}[n+1, C(n+1, #)*A031368(#+1)]` -/
def P4254338415415517711.Spec : Prop :=
  ∀ n, P4254338415415517711.a n = A048457 (n + 1)

end A048457

/-! ## A048457.P6027445495810229538

`A047844((n+1)²+(n+2)²)`
-/

namespace A048457.P6027445495810229538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 ((n + 1) ^ 2 + (n + 2) ^ 2)

end

end A048457.P6027445495810229538

namespace A048457

/-- `A047844((n+1)²+(n+2)²)` -/
def P6027445495810229538.Spec : Prop :=
  ∀ n, P6027445495810229538.a n = A048457 (n + 1)

end A048457

/-! ## A048457.P9329501402924526375

`record[A047844(A001844(val(n+1, 2)+1))]`
-/

namespace A048457.P9329501402924526375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (A001844 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048457.P9329501402924526375

namespace A048457

/-- `record[A047844(A001844(val(n+1, 2)+1))]` -/
def P9329501402924526375.Spec : Prop :=
  ∀ n, P9329501402924526375.a n = A048457 (n + 1)

end A048457

/-!
# A048458: 'Prime last odd terms' from generation 2 onwards.

The programs for A048458, there is no canonical definition to state claims against.
-/

/-! ## A048458.P14401914171212577138

`A048457(A048459(n+1)-1)`
-/

namespace A048458.P14401914171212577138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048457 (A048459 (n + 1) - 1).toNat

end

end A048458.P14401914171212577138

/-! ## A048458.P13572768671802851214

`∩[A048457(n+1), A048465(n+1)]`
-/

namespace A048458.P13572768671802851214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048465 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048458.P13572768671802851214

/-! ## A048458.P10276127388107502172

`∩[A047844((n+1)²+(n+2)²), A048465(n+1)]`
-/

namespace A048458.P10276127388107502172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 ((n + 1) ^ 2 + (n + 2) ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048465 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048458.P10276127388107502172

/-!
# A048460: Total of odd numbers in the generations from 2 onwards.

The programs for A048460, the canonical program `A048460.P728019189363879930` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048460 has offset 2).

The definition of A048460 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A105321, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A048460.P728019189363879930

`A105321(n+2)/2`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A048460

/-- `A105321(n+2)/2` -/
def P728019189363879930.Spec : Prop :=
  ∀ n, P728019189363879930.a n = (A048460 (n + 2) : ℚ)

end A048460

/-! ## A048460.P16884199159959666607

`A048896(n+1)+A048896(n)`
-/

namespace A048460.P16884199159959666607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048896 (n + 1) + A048896 n

end

end A048460.P16884199159959666607

namespace A048460

/-- `A048896(n+1)+A048896(n)` -/
def P16884199159959666607.Spec : Prop :=
  ∀ n, P16884199159959666607.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P2860749967187943672

`A001316(A025480(n))+A001316(A025480(n+1))`
-/

namespace A048460.P2860749967187943672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A025480 n).toNat + A001316 (A025480 (n + 1)).toNat

end

end A048460.P2860749967187943672

namespace A048460

/-- `A001316(A025480(n))+A001316(A025480(n+1))` -/
def P2860749967187943672.Spec : Prop :=
  ∀ n, P2860749967187943672.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P5470734300529108612

`A000079(A048881(n))+A000079(A048881(n+1))`
-/

namespace A048460.P5470734300529108612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A048881 n).toNat + A000079 (A048881 (n + 1)).toNat

end

end A048460.P5470734300529108612

namespace A048460

/-- `A000079(A048881(n))+A000079(A048881(n+1))` -/
def P5470734300529108612.Spec : Prop :=
  ∀ n, P5470734300529108612.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P4994096278667906425

`A001316(A071055(n))+A001316(A071055(n+1))`
-/

namespace A048460.P4994096278667906425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A071055 n).toNat + A001316 (A071055 (n + 1)).toNat

end

end A048460.P4994096278667906425

namespace A048460

/-- `A001316(A071055(n))+A001316(A071055(n+1))` -/
def P4994096278667906425.Spec : Prop :=
  ∀ n, P4994096278667906425.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P5880686576876158113

`A060632(A000265(n+1))+A060632(A000265(n+2))`
-/

namespace A048460.P5880686576876158113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (A000265 (n + 1)).toNat + A060632 (A000265 (n + 2)).toNat

end

end A048460.P5880686576876158113

namespace A048460

/-- `A060632(A000265(n+1))+A060632(A000265(n+2))` -/
def P5880686576876158113.Spec : Prop :=
  ∀ n, P5880686576876158113.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P3010862610523312585

`Δ[A173537(n+2)]`
-/

namespace A048460.P3010862610523312585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173537 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048460.P3010862610523312585

namespace A048460

/-- `Δ[A173537(n+2)]` -/
def P3010862610523312585.Spec : Prop :=
  ∀ n, P3010862610523312585.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P11011485644676301642

`A014682(A105321(2+n))`
-/

namespace A048460.P11011485644676301642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A105321 (2 + n)).toNat

end

end A048460.P11011485644676301642

namespace A048460

/-- `A014682(A105321(2+n))` -/
def P11011485644676301642.Spec : Prop :=
  ∀ n, P11011485644676301642.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P17897729385053232042

`A193494(n+2)-A193494(n)`
-/

namespace A048460.P17897729385053232042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193494 (n + 2) - A193494 n

end

end A048460.P17897729385053232042

namespace A048460

/-- `A193494(n+2)-A193494(n)` -/
def P17897729385053232042.Spec : Prop :=
  ∀ n, P17897729385053232042.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P11983701360006475843

`Δ[A193494(n+1)+A193494(n)]`
-/

namespace A048460.P11983701360006475843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193494 (n + 1) + A193494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048460.P11983701360006475843

namespace A048460

/-- `Δ[A193494(n+1)+A193494(n)]` -/
def P11983701360006475843.Spec : Prop :=
  ∀ n, P11983701360006475843.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P16675088183388982999

`A173537(n+3)-A173537(n+2)`
-/

namespace A048460.P16675088183388982999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173537 (n + 3) - A173537 (n + 2)

end

end A048460.P16675088183388982999

namespace A048460

/-- `A173537(n+3)-A173537(n+2)` -/
def P16675088183388982999.Spec : Prop :=
  ∀ n, P16675088183388982999.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P15561069613809829425

`A001316(n+1)+A151930(n+1)/2`
-/

namespace A048460.P15561069613809829425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001316 (n + 1) : ℚ) + (A151930 (n + 1) : ℚ) / 2

end

end A048460.P15561069613809829425

namespace A048460

/-- `A001316(n+1)+A151930(n+1)/2` -/
def P15561069613809829425.Spec : Prop :=
  ∀ n, P15561069613809829425.a n = (A048460 (n + 2) : ℚ)

end A048460

/-! ## A048460.P13864475148169689371

`Δ[A173522(2+n)]/2`
-/

namespace A048460.P13864475148169689371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173522 (2 + n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A048460.P13864475148169689371

namespace A048460

/-- `Δ[A173522(2+n)]/2` -/
def P13864475148169689371.Spec : Prop :=
  ∀ n, P13864475148169689371.a n = (A048460 (n + 2) : ℚ)

end A048460

/-! ## A048460.P9043408467103606908

`A001281(A105321(n+2))`
-/

namespace A048460.P9043408467103606908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A105321 (n + 2)).toNat

end

end A048460.P9043408467103606908

namespace A048460

/-- `A001281(A105321(n+2))` -/
def P9043408467103606908.Spec : Prop :=
  ∀ n, P9043408467103606908.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P7364669337388859078

`A004525(Δ[A173522(n+2)])`
-/

namespace A048460.P7364669337388859078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173522 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (f1 (n + 1) - f1 n).toNat

end

end A048460.P7364669337388859078

namespace A048460

/-- `A004525(Δ[A173522(n+2)])` -/
def P7364669337388859078.Spec : Prop :=
  ∀ n, P7364669337388859078.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P1436629415587249708

`A004526(Δ[A173522(n+2)])`
-/

namespace A048460.P1436629415587249708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173522 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (f1 (n + 1) - f1 n).toNat

end

end A048460.P1436629415587249708

namespace A048460

/-- `A004526(Δ[A173522(n+2)])` -/
def P1436629415587249708.Spec : Prop :=
  ∀ n, P1436629415587249708.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P645878366654987293

`A026741(Δ[A173522(n+2)])`
-/

namespace A048460.P645878366654987293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173522 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (f1 (n + 1) - f1 n).toNat

end

end A048460.P645878366654987293

namespace A048460

/-- `A026741(Δ[A173522(n+2)])` -/
def P645878366654987293.Spec : Prop :=
  ∀ n, P645878366654987293.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P16408833290227525804

`A220466(A105321(n+2)-1)`
-/

namespace A048460.P16408833290227525804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220466 (A105321 (n + 2) - 1).toNat

end

end A048460.P16408833290227525804

namespace A048460

/-- `A220466(A105321(n+2)-1)` -/
def P16408833290227525804.Spec : Prop :=
  ∀ n, P16408833290227525804.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P8446446208478720395

`A243036(2*(n+1))+A243036(n+2)`
-/

namespace A048460.P8446446208478720395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243036 (2 * (n + 1)) + A243036 (n + 2)

end

end A048460.P8446446208478720395

namespace A048460

/-- `A243036(2*(n+1))+A243036(n+2)` -/
def P8446446208478720395.Spec : Prop :=
  ∀ n, P8446446208478720395.a n = A048460 (n + 2)

end A048460

/-! ## A048460.P13339027942355735095

`A001316(A053645(2*(n+1)))+A001316(A053645(n+2))`
-/

namespace A048460.P13339027942355735095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A053645 (2 * (n + 1))).toNat + A001316 (A053645 (n + 2)).toNat

end

end A048460.P13339027942355735095

namespace A048460

/-- `A001316(A053645(2*(n+1)))+A001316(A053645(n+2))` -/
def P13339027942355735095.Spec : Prop :=
  ∀ n, P13339027942355735095.a n = A048460 (n + 2)

end A048460

/-!
# A048461: Numbers in sorted order taken from all generations.

The programs for A048461, there is no canonical definition to state claims against.
-/

/-! ## A048461.P13661614328331700089

`eq[1, char[A047844(n+1)]]`
-/

namespace A048461.P13661614328331700089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048461.P13661614328331700089

/-! ## A048461.P15162304828302910226

`lt[A130706(n), char[A047844(n+1)]]`
-/

namespace A048461.P15162304828302910226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A048461.P15162304828302910226

/-! ## A048461.P1193252884861934048

`lt[11, A273059(char[A047844(n+1)]*n)]`
-/

namespace A048461.P1193252884861934048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047844 (n + 1)

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 ((if ∃ j, f3 j = (n : ℤ) then 1 else 0) * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A048461.P1193252884861934048

/-! ## A048461.P9262054444529285089

`eq[2, A139764(A329350(n+1))]+1`
-/

namespace A048461.P9262054444529285089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139764 (A329350 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048461.P9262054444529285089

/-! ## A048461.P3675267858971275283

`eq[A001221(A306709(2*(n+2))), A306734(n)]`
-/

namespace A048461.P3675267858971275283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A306709 (2 * (n + 2))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306734 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048461.P3675267858971275283

/-!
# A048462: Odd numbers in sorted order from generation 2 onwards.

The programs for A048462, there is no canonical definition to state claims against.
-/

/-! ## A048462.P6775582992475351807

`A249370(∑[∑[A328572(n)]])`
-/

namespace A048462.P6775582992475351807
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328572 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249370 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A048462.P6775582992475351807

/-! ## A048462.P447171992184459916

`A336620(A193739(n+2)+n²)`
-/

namespace A048462.P447171992184459916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336620 (A193739 (n + 2) + (n ^ 2 : ℤ)).toNat

end

end A048462.P447171992184459916

/-!
# A048463: Smallest prime occurring in generation n (0 if none).

The programs for A048463, there is no canonical definition to state claims against.
-/

/-! ## A048463.P12554886282024451070

`p?[A305462(p?[round(8*n/7)]-n)]`
-/

namespace A048463.P12554886282024451070
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305462 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048463.P12554886282024451070

/-! ## A048463.P6019857936369421181

`A371694(A019464(n+1))`
-/

namespace A048463.P6019857936369421181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371694 (A019464 (n + 1)).toNat

end

end A048463.P6019857936369421181

/-!
# A048464: Indices of primefree generations.

The programs for A048464, there is no canonical definition to state claims against.
-/

/-! ## A048464.P3877523550576621779

`eq[0, A048466(n+2)]+2`
-/

namespace A048464.P3877523550576621779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048466 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A048464.P3877523550576621779

/-! ## A048464.P2461011776996546668

`lt[A048466(n+4), 1]+4`
-/

namespace A048464.P2461011776996546668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048466 (n + 4)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 4

end

end A048464.P2461011776996546668

/-! ## A048464.P12713532957709811117

`eq[0, A048466(A233583(n+1))]`
-/

namespace A048464.P12713532957709811117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048466 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A048464.P12713532957709811117

/-! ## A048464.P13783016121963964573

`A009056(eq[0, A048466(n+2)])`
-/

namespace A048464.P13783016121963964573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048466 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048464.P13783016121963964573

/-! ## A048464.P2684741858272319052

`eq[0, A048463(n)]+1`
-/

namespace A048464.P2684741858272319052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048463 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A048464.P2684741858272319052

/-! ## A048464.P16065622150580610212

`A020725(eq[0, A048463(n)])`
-/

namespace A048464.P16065622150580610212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048464.P16065622150580610212

/-! ## A048464.P13160584469293642166

`A008619(2*eq[0, A048463(n)])`
-/

namespace A048464.P13160584469293642166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048464.P13160584469293642166

/-! ## A048464.P5278488011734907305

`eq[A000007(n), A048463(abs(1-n))]`
-/

namespace A048464.P5278488011734907305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048463 |1 - (n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048464.P5278488011734907305

/-!
# A048465: Distinct primes in sorted order from generation 2 onwards.

The programs for A048465, there is no canonical definition to state claims against.
-/

/-! ## A048465.P6816492631786068825

`p?[A048462(n)]`
-/

namespace A048465.P6816492631786068825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A048465.P6816492631786068825

/-! ## A048465.P18256915707521082545

`∩[A015919(n+1), A048462(n)]`
-/

namespace A048465.P18256915707521082545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048462 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048465.P18256915707521082545

/-! ## A048465.P1674093088054590669

`∩[A048462(n), A066720(n+1)]`
-/

namespace A048465.P1674093088054590669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048462 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066720 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048465.P1674093088054590669

/-! ## A048465.P14548227326049749038

`filter[A048462(n), A010051(#)]`
-/

namespace A048465.P14548227326049749038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A048465.P14548227326049749038

/-! ## A048465.P5784375510885166799

`filter[A048462(n), A358672(#)]`
-/

namespace A048465.P5784375510885166799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358672 (f1 j).toNat = 1) n)

end

end A048465.P5784375510885166799

/-!
# A048467: a(n) = T(6,n), array T given by A047858.

The programs for A048467, the canonical program `A048467.P14248279573820867899` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048467 has offset 0).

The definition of A048467 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048467.P351753678713082632

`ogf((1+3x-9x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048467.P351753678713082632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -9] [1, -5, 8, -4] n

end

end A048467.P351753678713082632

namespace A048467

/-- `ogf((1+3x-9x^2)/(1-5x+8x^2-4x^3))` -/
def P351753678713082632.Spec : Prop :=
  ∀ n, P351753678713082632.a n = A048467 n

/-- Found by the tactic `generating_function`. -/
theorem P351753678713082632.correct : P351753678713082632.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048467, Nat.add_sub_cancel, A048467.P351753678713082632.a, A048467.P14248279573820867899.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048467

/-! ## A048467.P482252860779251471

`2^(n-1)*(n+12)-5`
-/

namespace A048467.P482252860779251471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n + 12 : ℚ) - 5

end

end A048467.P482252860779251471

namespace A048467

/-- `2^(n-1)*(n+12)-5` -/
def P482252860779251471.Spec : Prop :=
  ∀ n, P482252860779251471.a n = (A048467 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P482252860779251471.correct : P482252860779251471.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048467, Nat.add_sub_cancel, A048467.P482252860779251471.a, A048467.P14248279573820867899.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048467, Nat.add_sub_cancel, A048467.P482252860779251471.a, A048467.P14248279573820867899.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048467

/-! ## A048467.P14248279573820867899

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=8, a(2)=23`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048467

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P14248279573820867899.Spec : Prop :=
  ∀ n, P14248279573820867899.a n = A048467 n

theorem P14248279573820867899.correct : P14248279573820867899.Spec := by
  intro n
  simp only [A048467]

end A048467

/-! ## A048467.P14505467970916636797

`∑[ogf((1+3x-9x^2)/(1-4x+4x^2))]`
-/

namespace A048467.P14505467970916636797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -9] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048467.P14505467970916636797

namespace A048467

/-- `∑[ogf((1+3x-9x^2)/(1-4x+4x^2))]` -/
def P14505467970916636797.Spec : Prop :=
  ∀ n, P14505467970916636797.a n = A048467 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14505467970916636797.correct : P14505467970916636797.Spec := by
  sequence_tactic Tactics.keepers_merged [A048467] [A048467.P14505467970916636797.f1, A048467.P14505467970916636797.a, A048467.P14248279573820867899.a] []

end A048467

/-! ## A048467.P2240949672598329472

`4*(a(n-1)-a(n-2))-5` with `a(0)=1, a(1)=8`
-/

namespace A048467.P2240949672598329472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  4 * (a (n - 1) - a (n - 2)) - 5

end

end A048467.P2240949672598329472

namespace A048467

/-- `4*(a(n-1)-a(n-2))-5` -/
def P2240949672598329472.Spec : Prop :=
  ∀ n, P2240949672598329472.a n = A048467 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2240949672598329472.correct : P2240949672598329472.Spec := by
  sequence_tactic Tactics.keepers_merged [A048467] [A048467.P2240949672598329472.a, A048467.P14248279573820867899.a] []

end A048467

/-! ## A048467.P3242140571384409200

`abs(5-A159694(n))`
-/

namespace A048467.P3242140571384409200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |5 - A159694 n|

end

end A048467.P3242140571384409200

namespace A048467

/-- `abs(5-A159694(n))` -/
def P3242140571384409200.Spec : Prop :=
  ∀ n, P3242140571384409200.a n = A048467 n

end A048467

/-! ## A048467.P17342714946561309090

`Δ[A047862(n)+2-5*n]`
-/

namespace A048467.P17342714946561309090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047862 n + (2 - (5 * n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048467.P17342714946561309090

namespace A048467

/-- `Δ[A047862(n)+2-5*n]` -/
def P17342714946561309090.Spec : Prop :=
  ∀ n, P17342714946561309090.a n = A048467 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17342714946561309090.correct : P17342714946561309090.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048467] [A048467.P17342714946561309090.f1, A048467.P17342714946561309090.a, A048467.P14248279573820867899.a] [A047862, A047862.P15315658899118465992.a]

end A048467

/-! ## A048467.P8868818325453915470

`(A048469(n)+A047861(n))/2`
-/

namespace A048467.P8868818325453915470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048469 n + A047861 n : ℚ) / 2

end

end A048467.P8868818325453915470

namespace A048467

/-- `(A048469(n)+A047861(n))/2` -/
def P8868818325453915470.Spec : Prop :=
  ∀ n, P8868818325453915470.a n = (A048467 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8868818325453915470.correct : P8868818325453915470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048467] [A048467.P8868818325453915470.a, A048467.P14248279573820867899.a] [A047861, A047861.P11076207078560853232.a, A048469, A048469.P4286843280505245345.a]

end A048467

/-! ## A048467.P13937040319883418602

`(A195857(n)+A047860(n))/2`
-/

namespace A048467.P13937040319883418602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A195857 n + A047860 n : ℚ) / 2

end

end A048467.P13937040319883418602

namespace A048467

/-- `(A195857(n)+A047860(n))/2` -/
def P13937040319883418602.Spec : Prop :=
  ∀ n, P13937040319883418602.a n = (A048467 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13937040319883418602.correct : P13937040319883418602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048467] [A048467.P13937040319883418602.a, A048467.P14248279573820867899.a] [A047860, A047860.P18247353731459343160.a, A195857, A195857.P9516586569974294241.a]

end A048467

/-!
# A048468: a(n) = T(7,n), array T given by A047858.

The programs for A048468, the canonical program `A048468.P9682769447696974564` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048468 has offset 0).

The definition of A048468 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048468.P1327624792483941997

`ogf((1+4x-11x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048468.P1327624792483941997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -11] [1, -5, 8, -4] n

end

end A048468.P1327624792483941997

namespace A048468

/-- `ogf((1+4x-11x^2)/(1-5x+8x^2-4x^3))` -/
def P1327624792483941997.Spec : Prop :=
  ∀ n, P1327624792483941997.a n = A048468 n

/-- Found by the tactic `generating_function`. -/
theorem P1327624792483941997.correct : P1327624792483941997.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048468, Nat.add_sub_cancel, A048468.P1327624792483941997.a, A048468.P9682769447696974564.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048468

/-! ## A048468.P8908760283281614714

`2^(n-1)*(n+14)-6`
-/

namespace A048468.P8908760283281614714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n + 14 : ℚ) - 6

end

end A048468.P8908760283281614714

namespace A048468

/-- `2^(n-1)*(n+14)-6` -/
def P8908760283281614714.Spec : Prop :=
  ∀ n, P8908760283281614714.a n = (A048468 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P8908760283281614714.correct : P8908760283281614714.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048468, Nat.add_sub_cancel, A048468.P8908760283281614714.a, A048468.P9682769447696974564.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048468, Nat.add_sub_cancel, A048468.P8908760283281614714.a, A048468.P9682769447696974564.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048468

/-! ## A048468.P9682769447696974564

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=9, a(2)=26`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048468

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P9682769447696974564.Spec : Prop :=
  ∀ n, P9682769447696974564.a n = A048468 n

theorem P9682769447696974564.correct : P9682769447696974564.Spec := by
  intro n
  simp only [A048468]

end A048468

/-! ## A048468.P10134306682939714178

`abs(6-A159695(n))`
-/

namespace A048468.P10134306682939714178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |6 - A159695 n|

end

end A048468.P10134306682939714178

namespace A048468

/-- `abs(6-A159695(n))` -/
def P10134306682939714178.Spec : Prop :=
  ∀ n, P10134306682939714178.a n = A048468 n

end A048468

/-! ## A048468.P2738358789060658885

`Δ[A048467(n)-A016969(n)]`
-/

namespace A048468.P2738358789060658885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048467 n - A016969 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048468.P2738358789060658885

namespace A048468

/-- `Δ[A048467(n)-A016969(n)]` -/
def P2738358789060658885.Spec : Prop :=
  ∀ n, P2738358789060658885.a n = A048468 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2738358789060658885.correct : P2738358789060658885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048468] [A048468.P2738358789060658885.f1, A048468.P2738358789060658885.a, A048468.P9682769447696974564.a] [A016969, A016969.P9377817521032485226.a, A048467, A048467.P14248279573820867899.a]

end A048468

/-! ## A048468.P5942456357305506501

`Δ[A159694(n)-A008588(n)]`
-/

namespace A048468.P5942456357305506501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159694 n - A008588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048468.P5942456357305506501

namespace A048468

/-- `Δ[A159694(n)-A008588(n)]` -/
def P5942456357305506501.Spec : Prop :=
  ∀ n, P5942456357305506501.a n = A048468 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5942456357305506501.correct : P5942456357305506501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048468] [A048468.P5942456357305506501.f1, A048468.P5942456357305506501.a, A048468.P9682769447696974564.a] [A008588, A008588.P12386450284809463491.a, A159694, A159694.P9554522275770969141.a]

end A048468

/-! ## A048468.P4934503260613435302

`Δ[A159694(n)-A016945(n)]`
-/

namespace A048468.P4934503260613435302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159694 n - A016945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048468.P4934503260613435302

namespace A048468

/-- `Δ[A159694(n)-A016945(n)]` -/
def P4934503260613435302.Spec : Prop :=
  ∀ n, P4934503260613435302.a n = A048468 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4934503260613435302.correct : P4934503260613435302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048468] [A048468.P4934503260613435302.f1, A048468.P4934503260613435302.a, A048468.P9682769447696974564.a] [A016945, A016945.P12463160785118576711.a, A159694, A159694.P9554522275770969141.a]

end A048468

/-! ## A048468.P12611610665554795546

`(A048469(n)+A048467(n))/2`
-/

namespace A048468.P12611610665554795546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048469 n + A048467 n : ℚ) / 2

end

end A048468.P12611610665554795546

namespace A048468

/-- `(A048469(n)+A048467(n))/2` -/
def P12611610665554795546.Spec : Prop :=
  ∀ n, P12611610665554795546.a n = (A048468 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12611610665554795546.correct : P12611610665554795546.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048468] [A048468.P12611610665554795546.a, A048468.P9682769447696974564.a] [A048467, A048467.P14248279573820867899.a, A048469, A048469.P4286843280505245345.a]

end A048468

/-! ## A048468.P11007679187607770758

`Δ[A159694(n)-A016777(2*n)]`
-/

namespace A048468.P11007679187607770758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159694 n - A016777 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048468.P11007679187607770758

namespace A048468

/-- `Δ[A159694(n)-A016777(2*n)]` -/
def P11007679187607770758.Spec : Prop :=
  ∀ n, P11007679187607770758.a n = A048468 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11007679187607770758.correct : P11007679187607770758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048468] [A048468.P11007679187607770758.f1, A048468.P11007679187607770758.a, A048468.P9682769447696974564.a] [A016777, A016777.P9931792138852554157.a, A159694, A159694.P9554522275770969141.a]

end A048468

/-! ## A048468.P14398993825052722488

`A047858(eq[7, A002262(n)])`
-/

namespace A048468.P14398993825052722488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047858 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048468.P14398993825052722488

namespace A048468

/-- `A047858(eq[7, A002262(n)])` -/
def P14398993825052722488.Spec : Prop :=
  ∀ n, P14398993825052722488.a n = A048468 n

end A048468

/-!
# A048469: a(n) = T(8,n), array T given by A047858.

The programs for A048469, the canonical program `A048469.P4286843280505245345` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048469 has offset 0).

The definition of A048469 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048469.P6313007127337354568

`ogf((1+5x-13x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048469.P6313007127337354568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -13] [1, -5, 8, -4] n

end

end A048469.P6313007127337354568

namespace A048469

/-- `ogf((1+5x-13x^2)/(1-5x+8x^2-4x^3))` -/
def P6313007127337354568.Spec : Prop :=
  ∀ n, P6313007127337354568.a n = A048469 n

/-- Found by the tactic `generating_function`. -/
theorem P6313007127337354568.correct : P6313007127337354568.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048469, Nat.add_sub_cancel, A048469.P6313007127337354568.a, A048469.P4286843280505245345.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048469

/-! ## A048469.P5656944866439569387

`2^(n-1)*(n+16)-7`
-/

namespace A048469.P5656944866439569387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n + 16 : ℚ) - 7

end

end A048469.P5656944866439569387

namespace A048469

/-- `2^(n-1)*(n+16)-7` -/
def P5656944866439569387.Spec : Prop :=
  ∀ n, P5656944866439569387.a n = (A048469 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P5656944866439569387.correct : P5656944866439569387.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048469, Nat.add_sub_cancel, A048469.P5656944866439569387.a, A048469.P4286843280505245345.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048469, Nat.add_sub_cancel, A048469.P5656944866439569387.a, A048469.P4286843280505245345.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048469

/-! ## A048469.P4286843280505245345

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=10, a(2)=29`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048469

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P4286843280505245345.Spec : Prop :=
  ∀ n, P4286843280505245345.a n = A048469 n

theorem P4286843280505245345.correct : P4286843280505245345.Spec := by
  intro n
  simp only [A048469]

end A048469

/-! ## A048469.P3434573834451665305

`abs(7-A159696(n))`
-/

namespace A048469.P3434573834451665305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |7 - A159696 n|

end

end A048469.P3434573834451665305

namespace A048469

/-- `abs(7-A159696(n))` -/
def P3434573834451665305.Spec : Prop :=
  ∀ n, P3434573834451665305.a n = A048469 n

end A048469

/-! ## A048469.P16926881731673682216

`lcm(7-A159696(n), A020985(n))`
-/

namespace A048469.P16926881731673682216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (7 - A159696 n) (A020985 n)

end

end A048469.P16926881731673682216

namespace A048469

/-- `lcm(7-A159696(n), A020985(n))` -/
def P16926881731673682216.Spec : Prop :=
  ∀ n, (P16926881731673682216.a n : ℤ) = A048469 n

end A048469

/-! ## A048469.P14429460862103495811

`abs(7-Δ[A048468(n)])`
-/

namespace A048469.P14429460862103495811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048468 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |7 - (f1 (n + 1) - f1 n)|

end

end A048469.P14429460862103495811

namespace A048469

/-- `abs(7-Δ[A048468(n)])` -/
def P14429460862103495811.Spec : Prop :=
  ∀ n, P14429460862103495811.a n = A048469 n

end A048469

/-! ## A048469.P15906839470658928400

`Δ[A159695(n)-7*n]`
-/

namespace A048469.P15906839470658928400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159695 n - (7 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048469.P15906839470658928400

namespace A048469

/-- `Δ[A159695(n)-7*n]` -/
def P15906839470658928400.Spec : Prop :=
  ∀ n, P15906839470658928400.a n = A048469 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15906839470658928400.correct : P15906839470658928400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048469] [A048469.P15906839470658928400.f1, A048469.P15906839470658928400.a, A048469.P4286843280505245345.a] [A159695, A159695.P14453977927676091739.a]

end A048469

/-! ## A048469.P15384417914725967376

`(A195858(n)+A048467(n))/2`
-/

namespace A048469.P15384417914725967376
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A195858 n + A048467 n : ℚ) / 2

end

end A048469.P15384417914725967376

namespace A048469

/-- `(A195858(n)+A048467(n))/2` -/
def P15384417914725967376.Spec : Prop :=
  ∀ n, P15384417914725967376.a n = (A048469 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15384417914725967376.correct : P15384417914725967376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048469] [A048469.P15384417914725967376.a, A048469.P4286843280505245345.a] [A048467, A048467.P14248279573820867899.a, A195858, A195858.P4544665211524753311.a]

end A048469

/-! ## A048469.P7071758861863266882

`A047858(A000096(n+7)+9)`
-/

namespace A048469.P7071758861863266882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047858 (A000096 (n + 7) + 9).toNat

end

end A048469.P7071758861863266882

namespace A048469

/-- `A047858(A000096(n+7)+9)` -/
def P7071758861863266882.Spec : Prop :=
  ∀ n, P7071758861863266882.a n = A048469 n

end A048469

/-!
# A048470: a(n) = (n+1)*(2^(n+1) - n)/2.

The programs for A048470, the canonical program `A048470.P14527179413476603892` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048470 has offset 0).

The definition of A048470 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A048470.anchor (n : ℕ) : (A048470 n : ℚ) = ((n + 1 : ℤ) * ((2 ^ (n + 1) : ℤ) - (n : ℤ)) : ℚ) / 2` in `Proof.A048.A048470`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048470.P14527179413476603892

`(n+1)*(2^(n+1)-n)/2`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048470

/-- `(n+1)*(2^(n+1)-n)/2` -/
def P14527179413476603892.Spec : Prop :=
  ∀ n, P14527179413476603892.a n = (A048470 n : ℚ)

end A048470

/-! ## A048470.P2949022378340744112

`ogf((1-4x+7x^2-5x^3)/(1-7x+19x^2-25x^3+16x^4-4x^5))`
-/

namespace A048470.P2949022378340744112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 7, -5] [1, -7, 19, -25, 16, -4] n

end

end A048470.P2949022378340744112

namespace A048470

/-- `ogf((1-4x+7x^2-5x^3)/(1-7x+19x^2-25x^3+16x^4-4x^5))` -/
def P2949022378340744112.Spec : Prop :=
  ∀ n, P2949022378340744112.a n = A048470 n

end A048470

/-! ## A048470.P3251636531809687709

`∑{#}[n, 2^n-#]`
-/

namespace A048470.P3251636531809687709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((2 ^ n : ℤ) - (k : ℤ))

end

end A048470.P3251636531809687709

namespace A048470

/-- `∑{#}[n, 2^n-#]` -/
def P3251636531809687709.Spec : Prop :=
  ∀ n, P3251636531809687709.a n = A048470 n

end A048470

/-! ## A048470.P11762859386592373770

`2^n*(1+n)-C(n+1, 2)`
-/

namespace A048470.P11762859386592373770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n * (1 + n) : ℤ) - (Nat.choose (n + 1) 2 : ℤ)

end

end A048470.P11762859386592373770

namespace A048470

/-- `2^n*(1+n)-C(n+1, 2)` -/
def P11762859386592373770.Spec : Prop :=
  ∀ n, P11762859386592373770.a n = A048470 n

end A048470

/-! ## A048470.P5012797330222348699

`∑[4*(a(n-1)+1-a(n-2))-n]` with `a(0)=1, a(1)=2`
-/

namespace A048470.P5012797330222348699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  4 * (f1 (n - 1) + (1 - f1 (n - 2))) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P5012797330222348699

namespace A048470

/-- `∑[4*(a(n-1)+1-a(n-2))-n]` -/
def P5012797330222348699.Spec : Prop :=
  ∀ n, P5012797330222348699.a n = A048470 n

end A048470

/-! ## A048470.P1963013458924591250

`∑[A066368(n)+n]`
-/

namespace A048470.P1963013458924591250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066368 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P1963013458924591250

namespace A048470

/-- `∑[A066368(n)+n]` -/
def P1963013458924591250.Spec : Prop :=
  ∀ n, P1963013458924591250.a n = A048470 n

end A048470

/-! ## A048470.P8262969957194607730

`∑[A001792(n)-n]`
-/

namespace A048470.P8262969957194607730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P8262969957194607730

namespace A048470

/-- `∑[A001792(n)-n]` -/
def P8262969957194607730.Spec : Prop :=
  ∀ n, P8262969957194607730.a n = A048470 n

end A048470

/-! ## A048470.P5787778449017583462

`∑[∑[A045623(n)]-n]`
-/

namespace A048470.P5787778449017583462
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045623 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P5787778449017583462

namespace A048470

/-- `∑[∑[A045623(n)]-n]` -/
def P5787778449017583462.Spec : Prop :=
  ∀ n, P5787778449017583462.a n = A048470 n

end A048470

/-! ## A048470.P2231168263660209906

`∑[Δ[A001787(n)]-n]`
-/

namespace A048470.P2231168263660209906
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P2231168263660209906

namespace A048470

/-- `∑[Δ[A001787(n)]-n]` -/
def P2231168263660209906.Spec : Prop :=
  ∀ n, P2231168263660209906.a n = A048470 n

end A048470

/-! ## A048470.P14260397713722391504

`∑[Δ[A005183(n)]-n]`
-/

namespace A048470.P14260397713722391504
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005183 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P14260397713722391504

namespace A048470

/-- `∑[Δ[A005183(n)]-n]` -/
def P14260397713722391504.Spec : Prop :=
  ∀ n, P14260397713722391504.a n = A048470 n

end A048470

/-! ## A048470.P14891060883626371687

`A001787(n+1)-∑[n]`
-/

namespace A048470.P14891060883626371687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A048470.P14891060883626371687

namespace A048470

/-- `A001787(n+1)-∑[n]` -/
def P14891060883626371687.Spec : Prop :=
  ∀ n, P14891060883626371687.a n = A048470 n

end A048470

/-! ## A048470.P4815798867304985769

`∑[A049610(n+2)-n]`
-/

namespace A048470.P4815798867304985769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049610 (n + 2) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P4815798867304985769

namespace A048470

/-- `∑[A049610(n+2)-n]` -/
def P4815798867304985769.Spec : Prop :=
  ∀ n, P4815798867304985769.a n = A048470 n

end A048470

/-! ## A048470.P17415526413837958588

`∑[A211227(2*n)-n]`
-/

namespace A048470.P17415526413837958588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211227 (2 * n) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P17415526413837958588

namespace A048470

/-- `∑[A211227(2*n)-n]` -/
def P17415526413837958588.Spec : Prop :=
  ∀ n, P17415526413837958588.a n = A048470 n

end A048470

/-! ## A048470.P5650156943164761549

`∑[Δ[A097067(n+1)]-n]`
-/

namespace A048470.P5650156943164761549
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097067 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P5650156943164761549

namespace A048470

/-- `∑[Δ[A097067(n+1)]-n]` -/
def P5650156943164761549.Spec : Prop :=
  ∀ n, P5650156943164761549.a n = A048470 n

end A048470

/-! ## A048470.P13035359381994814361

`∑[Δ[A139756(n+1)]-n]`
-/

namespace A048470.P13035359381994814361
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139756 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P13035359381994814361

namespace A048470

/-- `∑[Δ[A139756(n+1)]-n]` -/
def P13035359381994814361.Spec : Prop :=
  ∀ n, P13035359381994814361.a n = A048470 n

end A048470

/-! ## A048470.P4083356551494473284

`∑[Δ[n*A011782(n)]-n]`
-/

namespace A048470.P4083356551494473284
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A011782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P4083356551494473284

namespace A048470

/-- `∑[Δ[n*A011782(n)]-n]` -/
def P4083356551494473284.Spec : Prop :=
  ∀ n, P4083356551494473284.a n = A048470 n

end A048470

/-! ## A048470.P6368715829917721652

`A215149(n+1)-∑[n+1]`
-/

namespace A048470.P6368715829917721652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215149 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A048470.P6368715829917721652

namespace A048470

/-- `A215149(n+1)-∑[n+1]` -/
def P6368715829917721652.Spec : Prop :=
  ∀ n, P6368715829917721652.a n = A048470 n

end A048470

/-! ## A048470.P15253638314968809434

`∑[A211164(2*n+1)-n]`
-/

namespace A048470.P15253638314968809434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211164 (2 * n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048470.P15253638314968809434

namespace A048470

/-- `∑[A211164(2*n+1)-n]` -/
def P15253638314968809434.Spec : Prop :=
  ∀ n, P15253638314968809434.a n = A048470 n

end A048470

/-! ## A048470.P15591159932395859950

`(n+1)/2*A132045(n+1)`
-/

namespace A048470.P15591159932395859950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A132045 (n + 1) : ℚ)

end

end A048470.P15591159932395859950

namespace A048470

/-- `(n+1)/2*A132045(n+1)` -/
def P15591159932395859950.Spec : Prop :=
  ∀ n, P15591159932395859950.a n = (A048470 n : ℚ)

end A048470

/-!
# A048471: Array T read by diagonals: T(k,n) = 2^(k-1) * (3^n - 1) + 1.

The programs for A048471, the canonical program `A048471.P172707365601557108` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048471 has offset 0).

The definition of A048471 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048471.P172707365601557108

`2^(col(n)-1)*(3^(row(n)-col(n))-1)+1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048471

/-- `2^(col(n)-1)*(3^(row(n)-col(n))-1)+1` -/
def P172707365601557108.Spec : Prop :=
  ∀ n, P172707365601557108.a n = (A048471 n : ℚ)

end A048471

/-! ## A048471.P10932283056959266550

`(A175840(n)-A059268(n))/2+1`
-/

namespace A048471.P10932283056959266550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175840 n - A059268 n : ℚ) / 2 + 1

end

end A048471.P10932283056959266550

namespace A048471

/-- `(A175840(n)-A059268(n))/2+1` -/
def P10932283056959266550.Spec : Prop :=
  ∀ n, P10932283056959266550.a n = (A048471 n : ℚ)

end A048471

/-! ## A048471.P8508553989797315947

`A261393(A173787(n))+1`
-/

namespace A048471.P8508553989797315947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261393 (A173787 n).toNat + 1

end

end A048471.P8508553989797315947

namespace A048471

/-- `A261393(A173787(n))+1` -/
def P8508553989797315947.Spec : Prop :=
  ∀ n, P8508553989797315947.a n = A048471 n

end A048471

/-! ## A048471.P5830854752481420469

`A005836(A130321(n))*A059268(n)+1`
-/

namespace A048471.P5830854752481420469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (A130321 n).toNat * A059268 n + 1

end

end A048471.P5830854752481420469

namespace A048471

/-- `A005836(A130321(n))*A059268(n)+1` -/
def P5830854752481420469.Spec : Prop :=
  ∀ n, P5830854752481420469.a n = A048471 n

end A048471

/-! ## A048471.P12965613508109814833

`A005408(n)-(2*n-A261393(A173787(n)))`
-/

namespace A048471.P12965613508109814833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - ((2 * n : ℤ) - A261393 (A173787 n).toNat)

end

end A048471.P12965613508109814833

namespace A048471

/-- `A005408(n)-(2*n-A261393(A173787(n)))` -/
def P12965613508109814833.Spec : Prop :=
  ∀ n, P12965613508109814833.a n = A048471 n

end A048471

/-! ## A048471.P2003270079869921071

`A000034(n)-(A000035(n)-A261393(A173787(n)))`
-/

namespace A048471.P2003270079869921071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n - (A000035 n - A261393 (A173787 n).toNat)

end

end A048471.P2003270079869921071

namespace A048471

/-- `A000034(n)-(A000035(n)-A261393(A173787(n)))` -/
def P2003270079869921071.Spec : Prop :=
  ∀ n, P2003270079869921071.a n = A048471 n

end A048471

/-! ## A048471.P12105366587751974440

`A008619(n)-(A004526(n)-A261393(A173787(n)))`
-/

namespace A048471.P12105366587751974440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n - (A004526 n - A261393 (A173787 n).toNat)

end

end A048471.P12105366587751974440

namespace A048471

/-- `A008619(n)-(A004526(n)-A261393(A173787(n)))` -/
def P12105366587751974440.Spec : Prop :=
  ∀ n, P12105366587751974440.a n = A048471 n

end A048471

/-! ## A048471.P10837463422200850683

`A014682(A175840(n)-A059268(n))+1`
-/

namespace A048471.P10837463422200850683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A175840 n - A059268 n).toNat + 1

end

end A048471.P10837463422200850683

namespace A048471

/-- `A014682(A175840(n)-A059268(n))+1` -/
def P10837463422200850683.Spec : Prop :=
  ∀ n, P10837463422200850683.a n = A048471 n

end A048471

/-! ## A048471.P12152721159180225505

`A014682(2-(A059268(n)-A175840(n)))`
-/

namespace A048471.P12152721159180225505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (2 - (A059268 n - A175840 n)).toNat

end

end A048471.P12152721159180225505

namespace A048471

/-- `A014682(2-(A059268(n)-A175840(n)))` -/
def P12152721159180225505.Spec : Prop :=
  ∀ n, P12152721159180225505.a n = A048471 n

end A048471

/-! ## A048471.P11627738199236519210

`1+A206428(n)`
-/

namespace A048471.P11627738199236519210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A206428 n

end

end A048471.P11627738199236519210

namespace A048471

/-- `1+A206428(n)` -/
def P11627738199236519210.Spec : Prop :=
  ∀ n, P11627738199236519210.a n = A048471 n

end A048471

/-!
# A048472: Array T by antidiagonals, T(k,n)=(k+1)*n*2^(n-1)+1, n >= 0, k >= 1.

The programs for A048472, the canonical program `A048472.P14178526546607767986` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048472 has offset 0).

The definition of A048472 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048472.P14178526546607767986

`(col(n)+1)*(row(n)-col(n))*2^(row(n)-col(n)-1)+1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048472

/-- `(col(n)+1)*(row(n)-col(n))*2^(row(n)-col(n)-1)+1` -/
def P14178526546607767986.Spec : Prop :=
  ∀ n, P14178526546607767986.a n = (A048472 n : ℚ)

end A048472

/-! ## A048472.P10433507711319556140

`A025581(n)*A296612(n)+1`
-/

namespace A048472.P10433507711319556140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n * A296612 n + 1

end

end A048472.P10433507711319556140

namespace A048472

/-- `A025581(n)*A296612(n)+1` -/
def P10433507711319556140.Spec : Prop :=
  ∀ n, P10433507711319556140.a n = A048472 n

end A048472

/-! ## A048472.P4061842657563418374

`A049069(A061579(n))`
-/

namespace A048472.P4061842657563418374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049069 (A061579 n).toNat

end

end A048472.P4061842657563418374

namespace A048472

/-- `A049069(A061579(n))` -/
def P4061842657563418374.Spec : Prop :=
  ∀ n, P4061842657563418374.a n = A048472 n

end A048472

/-! ## A048472.P12728609177384383055

`A002262(A061579(n))*A296612(n)+1`
-/

namespace A048472.P12728609177384383055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A061579 n).toNat * A296612 n + 1

end

end A048472.P12728609177384383055

namespace A048472

/-- `A002262(A061579(n))*A296612(n)+1` -/
def P12728609177384383055.Spec : Prop :=
  ∀ n, P12728609177384383055.a n = A048472 n

end A048472

/-! ## A048472.P10419081608143535777

`A049513(A380649(n+1))`
-/

namespace A048472.P10419081608143535777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049513 (A380649 (n + 1)).toNat

end

end A048472.P10419081608143535777

namespace A048472

/-- `A049513(A380649(n+1))` -/
def P10419081608143535777.Spec : Prop :=
  ∀ n, P10419081608143535777.a n = A048472 n

end A048472

/-!
# A048473: a(0)=1, a(n) = 3*a(n-1) + 2; a(n) = 2*3^n - 1.

The programs for A048473, the canonical program `A048473.P18137977496735268190` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048473 has offset 0).

The definition of A048473 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*3^n-1` (program `A048473.P18137977496735268190`, by `A048473.P18137977496735268190.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048473.P18137977496735268190

`2*3^n-1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048473

/-- `2*3^n-1` -/
def P18137977496735268190.Spec : Prop :=
  ∀ n, P18137977496735268190.a n = A048473 n

theorem P18137977496735268190.correct : P18137977496735268190.Spec := by
  intro n
  simp only [A048473]

end A048473

/-! ## A048473.P11222757043682582287

`ogf((1+x)/(1-4x+3x^2))`
-/

namespace A048473.P11222757043682582287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -4, 3] n

end

end A048473.P11222757043682582287

namespace A048473

/-- `ogf((1+x)/(1-4x+3x^2))` -/
def P11222757043682582287.Spec : Prop :=
  ∀ n, P11222757043682582287.a n = A048473 n

/-- Found by the tactic `generating_function`. -/
theorem P11222757043682582287.correct : P11222757043682582287.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048473, Nat.add_sub_cancel, A048473.P11222757043682582287.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048473

/-! ## A048473.P7594223606417559924

`3*a(n-1)+2` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048473.P7594223606417559924
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + 2

end

end A048473.P7594223606417559924

namespace A048473

/-- `3*a(n-1)+2` -/
def P7594223606417559924.Spec : Prop :=
  ∀ n, (P7594223606417559924.a n : ℤ) = A048473 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7594223606417559924.correct : P7594223606417559924.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048473, Nat.add_sub_cancel, A048473.P7594223606417559924.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048473, Nat.add_sub_cancel, A048473.P7594223606417559924.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048473

/-! ## A048473.P10673182210239376081

`a(n-1)+3^n+3^(n-1)` with `a(0)=1`
-/

namespace A048473.P10673182210239376081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (3 ^ n : ℚ) + (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A048473.P10673182210239376081

namespace A048473

/-- `a(n-1)+3^n+3^(n-1)` -/
def P10673182210239376081.Spec : Prop :=
  ∀ n, P10673182210239376081.a n = (A048473 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P10673182210239376081.correct : P10673182210239376081.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048473, Nat.add_sub_cancel, A048473.P10673182210239376081.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048473, Nat.add_sub_cancel, A048473.P10673182210239376081.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048473

/-! ## A048473.P11865586668257938093

`∑{#}[n, A112468(C(n+1, 2)+#)*4^#]`
-/

namespace A048473.P11865586668257938093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A112468 (Nat.choose (n + 1) 2 + k) * (4 ^ k : ℤ)

end

end A048473.P11865586668257938093

namespace A048473

/-- `∑{#}[n, A112468(C(n+1, 2)+#)*4^#]` -/
def P11865586668257938093.Spec : Prop :=
  ∀ n, P11865586668257938093.a n = A048473 n

end A048473

/-! ## A048473.P7567361676922066874

`xor(3, Δ[3^n])`
-/

namespace A048473.P7567361676922066874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A048473.P7567361676922066874

namespace A048473

/-- `xor(3, Δ[3^n])` -/
def P7567361676922066874.Spec : Prop :=
  ∀ n, P7567361676922066874.a n = A048473 n

end A048473

/-! ## A048473.P12042345012522975700

`abs(1-lcm(2, 3^n))`
-/

namespace A048473.P12042345012522975700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (Nat.lcm 2 (3 ^ n) : ℤ)|

end

end A048473.P12042345012522975700

namespace A048473

/-- `abs(1-lcm(2, 3^n))` -/
def P12042345012522975700.Spec : Prop :=
  ∀ n, P12042345012522975700.a n = A048473 n

end A048473

/-! ## A048473.P4228378648670669966

`-or(1, Δ[-3^n])`
-/

namespace A048473.P4228378648670669966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (f1 (n + 1) - f1 n)

end

end A048473.P4228378648670669966

namespace A048473

/-- `-or(1, Δ[-3^n])` -/
def P4228378648670669966.Spec : Prop :=
  ∀ n, P4228378648670669966.a n = A048473 n

end A048473

/-! ## A048473.P14699359753019908578

`lcm(3, a(n-1))+2` with `a(0)=1`
-/

namespace A048473.P14699359753019908578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 3 (a (n - 1)) + 2

end

end A048473.P14699359753019908578

namespace A048473

/-- `lcm(3, a(n-1))+2` -/
def P14699359753019908578.Spec : Prop :=
  ∀ n, (P14699359753019908578.a n : ℤ) = A048473 n

end A048473

/-! ## A048473.P6630353042898140665

`∑[3*a(n-1)]` with `a(0)=1, a(1)=4`
-/

namespace A048473.P6630353042898140665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048473.P6630353042898140665

namespace A048473

/-- `∑[3*a(n-1)]` -/
def P6630353042898140665.Spec : Prop :=
  ∀ n, (P6630353042898140665.a n : ℤ) = A048473 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6630353042898140665.correct : P6630353042898140665.Spec := by
  sequence_tactic Tactics.keepers_merged [A048473] [A048473.P6630353042898140665.f1, A048473.P6630353042898140665.a, A048473.P18137977496735268190.a] []

end A048473

/-! ## A048473.P17651900303607339784

`Δ[3*a(n-1)]-1` with `a(0)=1`
-/

namespace A048473.P17651900303607339784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A048473.P17651900303607339784

namespace A048473

/-- `Δ[3*a(n-1)]-1` -/
def P17651900303607339784.Spec : Prop :=
  ∀ n, P17651900303607339784.a n = A048473 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17651900303607339784.correct : P17651900303607339784.Spec := by
  sequence_tactic Tactics.keepers_merged [A048473] [A048473.P17651900303607339784.f1, A048473.P17651900303607339784.a, A048473.P18137977496735268190.a] []

end A048473

/-! ## A048473.P4828205143564241285

`5-3*(1-a(n-1))` with `a(0)=1`
-/

namespace A048473.P4828205143564241285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 - 3 * (1 - a (n - 1))

end

end A048473.P4828205143564241285

namespace A048473

/-- `5-3*(1-a(n-1))` -/
def P4828205143564241285.Spec : Prop :=
  ∀ n, P4828205143564241285.a n = A048473 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4828205143564241285.correct : P4828205143564241285.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048473, Nat.add_sub_cancel, A048473.P4828205143564241285.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048473, Nat.add_sub_cancel, A048473.P4828205143564241285.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048473

/-! ## A048473.P17934845729611916777

`∑[a(n-1)/(1-2/3)]` with `a(0)=1, a(1)=4`
-/

namespace A048473.P17934845729611916777
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 1) / (1 - (2 : ℚ) / 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048473.P17934845729611916777

namespace A048473

/-- `∑[a(n-1)/(1-2/3)]` -/
def P17934845729611916777.Spec : Prop :=
  ∀ n, P17934845729611916777.a n = (A048473 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17934845729611916777.correct : P17934845729611916777.Spec := by
  sequence_tactic Tactics.offset_window_closers [A048473] [A048473.P17934845729611916777.f1, A048473.P17934845729611916777.a, A048473.P18137977496735268190.a] []

end A048473

/-! ## A048473.P14892557846023159550

`a(n-1)+(a(n-1)+1)/(1-1/2)` with `a(0)=1`
-/

namespace A048473.P14892557846023159550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 1) / (1 - (1 : ℚ) / 2)

end

end A048473.P14892557846023159550

namespace A048473

/-- `a(n-1)+(a(n-1)+1)/(1-1/2)` -/
def P14892557846023159550.Spec : Prop :=
  ∀ n, P14892557846023159550.a n = (A048473 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14892557846023159550.correct : P14892557846023159550.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048473, Nat.add_sub_cancel, A048473.P14892557846023159550.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048473, Nat.add_sub_cancel, A048473.P14892557846023159550.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048473

/-! ## A048473.P8018078182067030082

`floor(a(n-1)+a(n-1)+a(n-1)+2)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A048473.P8018078182067030082
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + 2))

end

end A048473.P8018078182067030082

namespace A048473

/-- `floor(a(n-1)+a(n-1)+a(n-1)+2)` -/
def P8018078182067030082.Spec : Prop :=
  ∀ n, (P8018078182067030082.a n : ℤ) = A048473 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8018078182067030082.correct : P8018078182067030082.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048473, Nat.add_sub_cancel, A048473.P8018078182067030082.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048473, Nat.add_sub_cancel, A048473.P8018078182067030082.a, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048473

/-! ## A048473.P10330291080676125173

`floor(a(n-1)-(a(n-1)/(1/2-1)-2))` with `a(0)=1`
-/

namespace A048473.P10330291080676125173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℚ) - ((a (n - 1) : ℚ) / ((1 : ℚ) / 2 - 1) - 2)⌋

end

end A048473.P10330291080676125173

namespace A048473

/-- `floor(a(n-1)-(a(n-1)/(1/2-1)-2))` -/
def P10330291080676125173.Spec : Prop :=
  ∀ n, P10330291080676125173.a n = A048473 n

end A048473

/-! ## A048473.P4461414592707105173

`∑[A003946(n)]`
-/

namespace A048473.P4461414592707105173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048473.P4461414592707105173

namespace A048473

/-- `∑[A003946(n)]` -/
def P4461414592707105173.Spec : Prop :=
  ∀ n, P4461414592707105173.a n = A048473 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4461414592707105173.correct : P4461414592707105173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048473] [A048473.P4461414592707105173.f1, A048473.P4461414592707105173.a, A048473.P18137977496735268190.a] [A003946, A003946.P16906267465822723131.a]

end A048473

/-! ## A048473.P14113078300139305329

`Δ[A024024(n)]`
-/

namespace A048473.P14113078300139305329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024024 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048473.P14113078300139305329

namespace A048473

/-- `Δ[A024024(n)]` -/
def P14113078300139305329.Spec : Prop :=
  ∀ n, P14113078300139305329.a n = A048473 n

/-- Found by the tactic `unfold_references`. -/
theorem P14113078300139305329.correct : P14113078300139305329.Spec := by
  intro n
  simp only [A048473, Nat.add_sub_cancel, A048473.P14113078300139305329.f1, A048473.P14113078300139305329.a, A048473.P18137977496735268190.a, A024024, A024024.P10852439479803095698.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048473

/-! ## A048473.P15082609588268239230

`A154992(n+2)`
-/

namespace A048473.P15082609588268239230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154992 (n + 2)

end

end A048473.P15082609588268239230

namespace A048473

/-- `A154992(n+2)` -/
def P15082609588268239230.Spec : Prop :=
  ∀ n, P15082609588268239230.a n = A048473 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15082609588268239230.correct : P15082609588268239230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048473] [A048473.P15082609588268239230.a, A048473.P18137977496735268190.a] [A154992, A154992.P16188601840061605728.a]

end A048473

/-! ## A048473.P7320062039648250805

`A060647(2*n)`
-/

namespace A048473.P7320062039648250805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060647 (2 * n)

end

end A048473.P7320062039648250805

namespace A048473

/-- `A060647(2*n)` -/
def P7320062039648250805.Spec : Prop :=
  ∀ n, P7320062039648250805.a n = A048473 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7320062039648250805.correct : P7320062039648250805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048473] [A048473.P7320062039648250805.a, A048473.P18137977496735268190.a] [A060647, A060647.P3350534032327216351.a]

end A048473

/-!
# A048474: a(n) = 3*n*2^(n-1) + 1.

The programs for A048474, the canonical program `A048474.P15782759110277562790` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048474 has offset 0).

The definition of A048474 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A048474.anchor (n : ℕ) : (A048474 n : ℚ) = (3 * n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1` in `Proof.A048.A048474`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048474.P15782759110277562790

`3*n*2^(n-1)+1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048474

/-- `3*n*2^(n-1)+1` -/
def P15782759110277562790.Spec : Prop :=
  ∀ n, P15782759110277562790.a n = (A048474 n : ℚ)

end A048474

/-! ## A048474.P12791619439062546911

`ogf((1-x+x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048474.P12791619439062546911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -5, 8, -4] n

end

end A048474.P12791619439062546911

namespace A048474

/-- `ogf((1-x+x^2)/(1-5x+8x^2-4x^3))` -/
def P12791619439062546911.Spec : Prop :=
  ∀ n, P12791619439062546911.a n = A048474 n

end A048474

/-! ## A048474.P3297580510111283070

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=4, a(2)=13`
-/

namespace A048474.P3297580510111283070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 13] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A048474.P3297580510111283070

namespace A048474

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P3297580510111283070.Spec : Prop :=
  ∀ n, P3297580510111283070.a n = A048474 n

end A048474

/-! ## A048474.P8384610969152774248

`∑[ogf((1-x+x^2)/(1-4x+4x^2))]`
-/

namespace A048474.P8384610969152774248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048474.P8384610969152774248

namespace A048474

/-- `∑[ogf((1-x+x^2)/(1-4x+4x^2))]` -/
def P8384610969152774248.Spec : Prop :=
  ∀ n, P8384610969152774248.a n = A048474 n

end A048474

/-! ## A048474.P15085553474489745198

`∑[(2/n+2)*a(n-1)]` with `a(0)=1, a(1)=3`
-/

namespace A048474.P15085553474489745198
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  (2 / (n : ℚ) + 2) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048474.P15085553474489745198

namespace A048474

/-- `∑[(2/n+2)*a(n-1)]` -/
def P15085553474489745198.Spec : Prop :=
  ∀ n, P15085553474489745198.a n = (A048474 n : ℚ)

end A048474

/-! ## A048474.P756975341300011850

`4*(a(n-1)-a(n-2))+1` with `a(0)=1, a(1)=4`
-/

namespace A048474.P756975341300011850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 * (a (n - 1) - a (n - 2)) + 1

end

end A048474.P756975341300011850

namespace A048474

/-- `4*(a(n-1)-a(n-2))+1` -/
def P756975341300011850.Spec : Prop :=
  ∀ n, P756975341300011850.a n = A048474 n

end A048474

/-! ## A048474.P2206552956093288846

`1-4*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=4`
-/

namespace A048474.P2206552956093288846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  1 - 4 * (a (n - 2) - a (n - 1))

end

end A048474.P2206552956093288846

namespace A048474

/-- `1-4*(a(n-2)-a(n-1))` -/
def P2206552956093288846.Spec : Prop :=
  ∀ n, P2206552956093288846.a n = A048474 n

end A048474

/-! ## A048474.P15511808162141112561

`∑[A084858(n)]`
-/

namespace A048474.P15511808162141112561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048474.P15511808162141112561

namespace A048474

/-- `∑[A084858(n)]` -/
def P15511808162141112561.Spec : Prop :=
  ∀ n, P15511808162141112561.a n = A048474 n

end A048474

/-! ## A048474.P2297462109605981675

`∑[∑[A084860(n)]]`
-/

namespace A048474.P2297462109605981675
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084860 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048474.P2297462109605981675

namespace A048474

/-- `∑[∑[A084860(n)]]` -/
def P2297462109605981675.Spec : Prop :=
  ∀ n, P2297462109605981675.a n = A048474 n

end A048474

/-! ## A048474.P12347595544461505691

`∑[∑[∑[A084861(n)]]]`
-/

namespace A048474.P12347595544461505691
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084861 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048474.P12347595544461505691

namespace A048474

/-- `∑[∑[∑[A084861(n)]]]` -/
def P12347595544461505691.Spec : Prop :=
  ∀ n, P12347595544461505691.a n = A048474 n

end A048474

/-! ## A048474.P11856297118200614196

`∑[A045623(n)+A001787(n)]`
-/

namespace A048474.P11856297118200614196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045623 n + A001787 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048474.P11856297118200614196

namespace A048474

/-- `∑[A045623(n)+A001787(n)]` -/
def P11856297118200614196.Spec : Prop :=
  ∀ n, P11856297118200614196.a n = A048474 n

end A048474

/-! ## A048474.P8585736587852990447

`(A048477(n)+1)/2`
-/

namespace A048474.P8585736587852990447
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048477 n + 1 : ℚ) / 2

end

end A048474.P8585736587852990447

namespace A048474

/-- `(A048477(n)+1)/2` -/
def P8585736587852990447.Spec : Prop :=
  ∀ n, P8585736587852990447.a n = (A048474 n : ℚ)

end A048474

/-! ## A048474.P15288282446167222582

`(∑[A128543(n+1)]+1)/2`
-/

namespace A048474.P15288282446167222582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128543 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A048474.P15288282446167222582

namespace A048474

/-- `(∑[A128543(n+1)]+1)/2` -/
def P15288282446167222582.Spec : Prop :=
  ∀ n, P15288282446167222582.a n = (A048474 n : ℚ)

end A048474

/-! ## A048474.P7829710078410834079

`(∑[A074494(n+1)]+n)/2`
-/

namespace A048474.P7829710078410834079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074494 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) : ℤ) : ℚ) / 2

end

end A048474.P7829710078410834079

namespace A048474

/-- `(∑[A074494(n+1)]+n)/2` -/
def P7829710078410834079.Spec : Prop :=
  ∀ n, P7829710078410834079.a n = (A048474 n : ℚ)

end A048474

/-! ## A048474.P12534745886517483363

`(3*n*A000079(n)+2)/2`
-/

namespace A048474.P12534745886517483363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * ((n : ℤ) * A000079 n) + 2 : ℚ) / 2

end

end A048474.P12534745886517483363

namespace A048474

/-- `(3*n*A000079(n)+2)/2` -/
def P12534745886517483363.Spec : Prop :=
  ∀ n, P12534745886517483363.a n = (A048474 n : ℚ)

end A048474

/-! ## A048474.P15267220329897887678

`∑[ceil((n+1)*A007283(n)/4)]`
-/

namespace A048474.P15267220329897887678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1 : ℤ) * A007283 n : ℚ) / 4⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048474.P15267220329897887678

namespace A048474

/-- `∑[ceil((n+1)*A007283(n)/4)]` -/
def P15267220329897887678.Spec : Prop :=
  ∀ n, P15267220329897887678.a n = A048474 n

end A048474

/-! ## A048474.P12352172394858735999

`ceil((n*A003945(n+1)+1)/2)`
-/

namespace A048474.P12352172394858735999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) * A003945 (n + 1) + 1 : ℚ) / 2⌉

end

end A048474.P12352172394858735999

namespace A048474

/-- `ceil((n*A003945(n+1)+1)/2)` -/
def P12352172394858735999.Spec : Prop :=
  ∀ n, P12352172394858735999.a n = A048474 n

end A048474

/-! ## A048474.P10372534233890979268

`(A048476(n)+A005183(n))/2`
-/

namespace A048474.P10372534233890979268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048476 n + A005183 n : ℚ) / 2

end

end A048474.P10372534233890979268

namespace A048474

/-- `(A048476(n)+A005183(n))/2` -/
def P10372534233890979268.Spec : Prop :=
  ∀ n, P10372534233890979268.a n = (A048474 n : ℚ)

end A048474

/-! ## A048474.P7600853425053666091

`A288038(n+1)%A066373(n+2)`
-/

namespace A048474.P7600853425053666091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A288038 (n + 1)) (A066373 (n + 2))

end

end A048474.P7600853425053666091

namespace A048474

/-- `A288038(n+1)%A066373(n+2)` -/
def P7600853425053666091.Spec : Prop :=
  ∀ n, P7600853425053666091.a n = A048474 n

end A048474

/-! ## A048474.P16341941056342022420

`(A048480(n)+2)/3`
-/

namespace A048474.P16341941056342022420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048480 n + 2 : ℚ) / 3

end

end A048474.P16341941056342022420

namespace A048474

/-- `(A048480(n)+2)/3` -/
def P16341941056342022420.Spec : Prop :=
  ∀ n, P16341941056342022420.a n = (A048474 n : ℚ)

end A048474

/-!
# A048475: a(n) is the smallest k at which the number of divisors of binomial(n,k) is maximized.

The programs for A048475, there is no canonical definition to state claims against.
-/

/-! ## A048475.P14702148283469128064

`round(n/2-A048485(n+1))`
-/

namespace A048475.P14702148283469128064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / 2 - (A048485 (n + 1) : ℚ))

end

end A048475.P14702148283469128064

/-! ## A048475.P3467480599366861505

`A110654(n)-A048485(n+1)`
-/

namespace A048475.P3467480599366861505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n - A048485 (n + 1)

end

end A048475.P3467480599366861505

/-! ## A048475.P13339631060490779217

`A004526(n+1)-A048485(n+1)`
-/

namespace A048475.P13339631060490779217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (n + 1) - A048485 (n + 1)

end

end A048475.P13339631060490779217

/-! ## A048475.P13375242210545934888

`A080513(n)-(A048485(n+1)+1)`
-/

namespace A048475.P13375242210545934888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 n - (A048485 (n + 1) + 1)

end

end A048475.P13375242210545934888

/-! ## A048475.P262345594987630415

`A007494(n)-(A048485(n+1)+n)`
-/

namespace A048475.P262345594987630415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n - (A048485 (n + 1) + (n : ℤ))

end

end A048475.P262345594987630415

/-! ## A048475.P1449539436376048739

`n+1-(A048485(n+1)+A008619(n))`
-/

namespace A048475.P1449539436376048739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (A048485 (n + 1) + A008619 n)

end

end A048475.P1449539436376048739

/-! ## A048475.P14467190733046426708

`A004396(1-A008621(n)+n)-A048485(n+1)`
-/

namespace A048475.P14467190733046426708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (1 - A008621 n + (n : ℤ)).toNat - A048485 (n + 1)

end

end A048475.P14467190733046426708

/-! ## A048475.P17626024389453627810

`∑[A130125(A130125(∑[n]))]-A048485(n+1)`
-/

namespace A048475.P17626024389453627810
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130125 (A130125 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A048485 (n + 1)

end

end A048475.P17626024389453627810

/-!
# A048476: a(n) = T(4,n), array T given by A048472.

The programs for A048476, the canonical program `A048476.P10003839793024114892` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048476 has offset 0).

The definition of A048476 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048476.P5211314698378596392

`5*n*2^(n-1)+1`
-/

namespace A048476.P5211314698378596392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1

end

end A048476.P5211314698378596392

namespace A048476

/-- `5*n*2^(n-1)+1` -/
def P5211314698378596392.Spec : Prop :=
  ∀ n, P5211314698378596392.a n = (A048476 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P5211314698378596392.correct : P5211314698378596392.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048476, Nat.add_sub_cancel, A048476.P5211314698378596392.a, A048476.P10003839793024114892.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048476, Nat.add_sub_cancel, A048476.P5211314698378596392.a, A048476.P10003839793024114892.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048476

/-! ## A048476.P7719452365934338387

`ogf((1+x-x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048476.P7719452365934338387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -5, 8, -4] n

end

end A048476.P7719452365934338387

namespace A048476

/-- `ogf((1+x-x^2)/(1-5x+8x^2-4x^3))` -/
def P7719452365934338387.Spec : Prop :=
  ∀ n, P7719452365934338387.a n = A048476 n

/-- Found by the tactic `generating_function`. -/
theorem P7719452365934338387.correct : P7719452365934338387.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048476, Nat.add_sub_cancel, A048476.P7719452365934338387.a, A048476.P10003839793024114892.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048476

/-! ## A048476.P10003839793024114892

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=6, a(2)=21`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048476

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P10003839793024114892.Spec : Prop :=
  ∀ n, P10003839793024114892.a n = A048476 n

theorem P10003839793024114892.correct : P10003839793024114892.Spec := by
  intro n
  simp only [A048476]

end A048476

/-! ## A048476.P17280917734743094604

`∑[ogf((1+x-x^2)/(1-4x+4x^2))]`
-/

namespace A048476.P17280917734743094604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048476.P17280917734743094604

namespace A048476

/-- `∑[ogf((1+x-x^2)/(1-4x+4x^2))]` -/
def P17280917734743094604.Spec : Prop :=
  ∀ n, P17280917734743094604.a n = A048476 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17280917734743094604.correct : P17280917734743094604.Spec := by
  sequence_tactic Tactics.keepers_merged [A048476] [A048476.P17280917734743094604.f1, A048476.P17280917734743094604.a, A048476.P10003839793024114892.a] []

end A048476

/-! ## A048476.P8540108726620053394

`∑[∏[4-4/a(n-1)]]` with `a(0)=1, a(1)=5, a(2)=3`
-/

namespace A048476.P8540108726620053394
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 5, 3] fun n f2 =>
  4 - 4 / f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048476.P8540108726620053394

namespace A048476

/-- `∑[∏[4-4/a(n-1)]]` -/
def P8540108726620053394.Spec : Prop :=
  ∀ n, P8540108726620053394.a n = (A048476 n : ℚ)

end A048476

/-! ## A048476.P7536431869699685458

`∑[(2/n+2)*a(n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A048476.P7536431869699685458
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  (2 / (n : ℚ) + 2) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048476.P7536431869699685458

namespace A048476

/-- `∑[(2/n+2)*a(n-1)]` -/
def P7536431869699685458.Spec : Prop :=
  ∀ n, P7536431869699685458.a n = (A048476 n : ℚ)

end A048476

/-! ## A048476.P7382147321666984480

`4*(a(n-1)-a(n-2))+1` with `a(0)=1, a(1)=6`
-/

namespace A048476.P7382147321666984480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  4 * (a (n - 1) - a (n - 2)) + 1

end

end A048476.P7382147321666984480

namespace A048476

/-- `4*(a(n-1)-a(n-2))+1` -/
def P7382147321666984480.Spec : Prop :=
  ∀ n, P7382147321666984480.a n = A048476 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7382147321666984480.correct : P7382147321666984480.Spec := by
  sequence_tactic Tactics.keepers_merged [A048476] [A048476.P7382147321666984480.a, A048476.P10003839793024114892.a] []

end A048476

/-! ## A048476.P14876871489120231488

`1-4*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=6`
-/

namespace A048476.P14876871489120231488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  1 - 4 * (a (n - 2) - a (n - 1))

end

end A048476.P14876871489120231488

namespace A048476

/-- `1-4*(a(n-2)-a(n-1))` -/
def P14876871489120231488.Spec : Prop :=
  ∀ n, P14876871489120231488.a n = A048476 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14876871489120231488.correct : P14876871489120231488.Spec := by
  sequence_tactic Tactics.keepers_merged [A048476] [A048476.P14876871489120231488.a, A048476.P10003839793024114892.a] []

end A048476

/-! ## A048476.P16173352780162712295

`∑[A339252(n)+A001787(n)]`
-/

namespace A048476.P16173352780162712295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339252 n + A001787 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048476.P16173352780162712295

namespace A048476

/-- `∑[A339252(n)+A001787(n)]` -/
def P16173352780162712295.Spec : Prop :=
  ∀ n, P16173352780162712295.a n = A048476 n

end A048476

/-! ## A048476.P17939643490321471063

`∑[A339252(n)+A036289(n)/2]`
-/

namespace A048476.P17939643490321471063
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A339252 n : ℚ) + (A036289 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048476.P17939643490321471063

namespace A048476

/-- `∑[A339252(n)+A036289(n)/2]` -/
def P17939643490321471063.Spec : Prop :=
  ∀ n, P17939643490321471063.a n = (A048476 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17939643490321471063.correct : P17939643490321471063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048476] [A048476.P17939643490321471063.f1, A048476.P17939643490321471063.a, A048476.P10003839793024114892.a] [A036289, A036289.P13525419631139213940.a, A339252, A339252.P11751569909095406909.a]

end A048476

/-! ## A048476.P8342958509499863317

`ceil(xor(1, 5*2^n*n)/2)`
-/

namespace A048476.P8342958509499863317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 (5 * 2 ^ n * n) : ℚ) / 2⌉

end

end A048476.P8342958509499863317

namespace A048476

/-- `ceil(xor(1, 5*2^n*n)/2)` -/
def P8342958509499863317.Spec : Prop :=
  ∀ n, P8342958509499863317.a n = A048476 n

end A048476

/-! ## A048476.P8647803437219322931

`(5*n*A000079(n)+2)/2`
-/

namespace A048476.P8647803437219322931
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * ((n : ℤ) * A000079 n) + 2 : ℚ) / 2

end

end A048476.P8647803437219322931

namespace A048476

/-- `(5*n*A000079(n)+2)/2` -/
def P8647803437219322931.Spec : Prop :=
  ∀ n, P8647803437219322931.a n = (A048476 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P8647803437219322931.correct : P8647803437219322931.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048476, Nat.add_sub_cancel, A048476.P8647803437219322931.a, A048476.P10003839793024114892.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048476, Nat.add_sub_cancel, A048476.P8647803437219322931.a, A048476.P10003839793024114892.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A048476

/-! ## A048476.P3322526673187058440

`(5*n*xor(1, A000051(n))+2)/2`
-/

namespace A048476.P3322526673187058440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * n : ℤ) * Int.xor 1 (A000051 n) + 2 : ℚ) / 2

end

end A048476.P3322526673187058440

namespace A048476

/-- `(5*n*xor(1, A000051(n))+2)/2` -/
def P3322526673187058440.Spec : Prop :=
  ∀ n, P3322526673187058440.a n = (A048476 n : ℚ)

end A048476

/-! ## A048476.P4227453431104411938

`(A048479(n)+A002064(n))/2`
-/

namespace A048476.P4227453431104411938
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048479 n + A002064 n : ℚ) / 2

end

end A048476.P4227453431104411938

namespace A048476

/-- `(A048479(n)+A002064(n))/2` -/
def P4227453431104411938.Spec : Prop :=
  ∀ n, P4227453431104411938.a n = (A048476 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4227453431104411938.correct : P4227453431104411938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048476] [A048476.P4227453431104411938.a, A048476.P10003839793024114892.a] [A002064, A002064.P16424863031535762998.a, A048479, A048479.P1911745015479396287.a]

end A048476

/-! ## A048476.P13723328167353993775

`ceil((2^n*A008592(n)+1)/4)`
-/

namespace A048476.P13723328167353993775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 ^ n : ℤ) * A008592 n + 1 : ℚ) / 4⌉

end

end A048476.P13723328167353993775

namespace A048476

/-- `ceil((2^n*A008592(n)+1)/4)` -/
def P13723328167353993775.Spec : Prop :=
  ∀ n, P13723328167353993775.a n = A048476 n

end A048476

/-! ## A048476.P6101632590538305918

`∑{#}[n, C(n, #)*A008706(#)]`
-/

namespace A048476.P6101632590538305918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A008706 k

end

end A048476.P6101632590538305918

namespace A048476

/-- `∑{#}[n, C(n, #)*A008706(#)]` -/
def P6101632590538305918.Spec : Prop :=
  ∀ n, P6101632590538305918.a n = A048476 n

end A048476

/-! ## A048476.P1944230244606800747

`A049069(eq[4, A025581(n)])`
-/

namespace A048476.P1944230244606800747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049069 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048476.P1944230244606800747

namespace A048476

/-- `A049069(eq[4, A025581(n)])` -/
def P1944230244606800747.Spec : Prop :=
  ∀ n, P1944230244606800747.a n = A048476 n

end A048476

/-!
# A048477: a(n) = T(5,n), array T given by A048472.

The programs for A048477, the canonical program `A048477.P4668765606070532470` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048477 has offset 0).

The definition of A048477 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048477.P4668765606070532470

`3*n*2^n+1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048477

/-- `3*n*2^n+1` -/
def P4668765606070532470.Spec : Prop :=
  ∀ n, (P4668765606070532470.a n : ℤ) = A048477 n

theorem P4668765606070532470.correct : P4668765606070532470.Spec := by
  intro n
  simp only [A048477]

end A048477

/-! ## A048477.P5800769364447148777

`ogf((1+2x-2x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048477.P5800769364447148777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2] [1, -5, 8, -4] n

end

end A048477.P5800769364447148777

namespace A048477

/-- `ogf((1+2x-2x^2)/(1-5x+8x^2-4x^3))` -/
def P5800769364447148777.Spec : Prop :=
  ∀ n, P5800769364447148777.a n = A048477 n

/-- Found by the tactic `generating_function`. -/
theorem P5800769364447148777.correct : P5800769364447148777.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048477, Nat.add_sub_cancel, A048477.P5800769364447148777.a, A048477.P4668765606070532470.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048477

/-! ## A048477.P18081466792933862168

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=7, a(2)=25`
-/

namespace A048477.P18081466792933862168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 25] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A048477.P18081466792933862168

namespace A048477

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P18081466792933862168.Spec : Prop :=
  ∀ n, P18081466792933862168.a n = A048477 n

/-- Found by the tactic `recursion_induction`. -/
theorem P18081466792933862168.correct : P18081466792933862168.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048477, Nat.add_sub_cancel, A048477.P18081466792933862168.a, A048477.P4668765606070532470.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048477, Nat.add_sub_cancel, A048477.P18081466792933862168.a, A048477.P4668765606070532470.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048477

/-! ## A048477.P13198828863051699836

`or(1, 2^n*3*n)`
-/

namespace A048477.P13198828863051699836
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 ^ n * (3 * n))

end

end A048477.P13198828863051699836

namespace A048477

/-- `or(1, 2^n*3*n)` -/
def P13198828863051699836.Spec : Prop :=
  ∀ n, (P13198828863051699836.a n : ℤ) = A048477 n

end A048477

/-! ## A048477.P677655365847608251

`xor(1, 2^n*3*n)`
-/

namespace A048477.P677655365847608251
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 ^ n * (3 * n))

end

end A048477.P677655365847608251

namespace A048477

/-- `xor(1, 2^n*3*n)` -/
def P677655365847608251.Spec : Prop :=
  ∀ n, (P677655365847608251.a n : ℤ) = A048477 n

end A048477

/-! ## A048477.P11013143074371595348

`∑[ogf((1+2x-2x^2)/(1-4x+4x^2))]`
-/

namespace A048477.P11013143074371595348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048477.P11013143074371595348

namespace A048477

/-- `∑[ogf((1+2x-2x^2)/(1-4x+4x^2))]` -/
def P11013143074371595348.Spec : Prop :=
  ∀ n, P11013143074371595348.a n = A048477 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11013143074371595348.correct : P11013143074371595348.Spec := by
  sequence_tactic Tactics.keepers_merged [A048477] [A048477.P11013143074371595348.f1, A048477.P11013143074371595348.a, A048477.P4668765606070532470.a] []

end A048477

/-! ## A048477.P9363476428836527010

`n*∑[2*a(n-1)]+1` with `a(0)=3, a(1)=3`
-/

namespace A048477.P9363476428836527010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 3] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A048477.P9363476428836527010

namespace A048477

/-- `n*∑[2*a(n-1)]+1` -/
def P9363476428836527010.Spec : Prop :=
  ∀ n, (P9363476428836527010.a n : ℤ) = A048477 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9363476428836527010.correct : P9363476428836527010.Spec := by
  sequence_tactic Tactics.keepers_merged [A048477] [A048477.P9363476428836527010.f1, A048477.P9363476428836527010.a, A048477.P4668765606070532470.a] []

end A048477

/-! ## A048477.P3300999942486459585

`4*(a(n-1)-a(n-2))+1` with `a(0)=1, a(1)=7`
-/

namespace A048477.P3300999942486459585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  4 * (a (n - 1) - a (n - 2)) + 1

end

end A048477.P3300999942486459585

namespace A048477

/-- `4*(a(n-1)-a(n-2))+1` -/
def P3300999942486459585.Spec : Prop :=
  ∀ n, P3300999942486459585.a n = A048477 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3300999942486459585.correct : P3300999942486459585.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048477, Nat.add_sub_cancel, A048477.P3300999942486459585.a, A048477.P4668765606070532470.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048477, Nat.add_sub_cancel, A048477.P3300999942486459585.a, A048477.P4668765606070532470.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048477

/-! ## A048477.P5907436949936606135

`1-4*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=7`
-/

namespace A048477.P5907436949936606135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  1 - 4 * (a (n - 2) - a (n - 1))

end

end A048477.P5907436949936606135

namespace A048477

/-- `1-4*(a(n-2)-a(n-1))` -/
def P5907436949936606135.Spec : Prop :=
  ∀ n, P5907436949936606135.a n = A048477 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5907436949936606135.correct : P5907436949936606135.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048477, Nat.add_sub_cancel, A048477.P5907436949936606135.a, A048477.P4668765606070532470.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048477, Nat.add_sub_cancel, A048477.P5907436949936606135.a, A048477.P4668765606070532470.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048477

/-! ## A048477.P5621303414314428145

`∑[A128543(n+1)]`
-/

namespace A048477.P5621303414314428145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128543 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048477.P5621303414314428145

namespace A048477

/-- `∑[A128543(n+1)]` -/
def P5621303414314428145.Spec : Prop :=
  ∀ n, P5621303414314428145.a n = A048477 n

end A048477

/-! ## A048477.P1122625864395320145

`∑[(n+1)*A003945(n)]`
-/

namespace A048477.P1122625864395320145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A003945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048477.P1122625864395320145

namespace A048477

/-- `∑[(n+1)*A003945(n)]` -/
def P1122625864395320145.Spec : Prop :=
  ∀ n, P1122625864395320145.a n = A048477 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1122625864395320145.correct : P1122625864395320145.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048477] [A048477.P1122625864395320145.f1, A048477.P1122625864395320145.a, A048477.P4668765606070532470.a] [A003945, A003945.P12788170286662564492.a]

end A048477

/-! ## A048477.P1939506401897865527

`record[n*A077958(n)+1]`
-/

namespace A048477.P1939506401897865527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A077958 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048477.P1939506401897865527

namespace A048477

/-- `record[n*A077958(n)+1]` -/
def P1939506401897865527.Spec : Prop :=
  ∀ n, P1939506401897865527.a n = A048477 n

end A048477

/-! ## A048477.P17387915134746700651

`record[n*A078029(n)+1]`
-/

namespace A048477.P17387915134746700651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A078029 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048477.P17387915134746700651

namespace A048477

/-- `record[n*A078029(n)+1]` -/
def P17387915134746700651.Spec : Prop :=
  ∀ n, P17387915134746700651.a n = A048477 n

end A048477

/-! ## A048477.P3502189906833141364

`∑[(n+1)*Δ[A042950(n)]]`
-/

namespace A048477.P3502189906833141364
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048477.P3502189906833141364

namespace A048477

/-- `∑[(n+1)*Δ[A042950(n)]]` -/
def P3502189906833141364.Spec : Prop :=
  ∀ n, P3502189906833141364.a n = A048477 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3502189906833141364.correct : P3502189906833141364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048477] [A048477.P3502189906833141364.f2, A048477.P3502189906833141364.f1, A048477.P3502189906833141364.a, A048477.P4668765606070532470.a] [A042950, A042950.P4347672096873643109.a]

end A048477

/-! ## A048477.P17498270200170236139

`∑[(n+1)*A122391(n+2)]`
-/

namespace A048477.P17498270200170236139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A122391 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048477.P17498270200170236139

namespace A048477

/-- `∑[(n+1)*A122391(n+2)]` -/
def P17498270200170236139.Spec : Prop :=
  ∀ n, P17498270200170236139.a n = A048477 n

end A048477

/-! ## A048477.P12353849274426226902

`∑[(n+1)*A074323(2*n)]`
-/

namespace A048477.P12353849274426226902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A074323 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048477.P12353849274426226902

namespace A048477

/-- `∑[(n+1)*A074323(2*n)]` -/
def P12353849274426226902.Spec : Prop :=
  ∀ n, P12353849274426226902.a n = A048477 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12353849274426226902.correct : P12353849274426226902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048477] [A048477.P12353849274426226902.f1, A048477.P12353849274426226902.a, A048477.P4668765606070532470.a] [A074323, A074323.P17540863446012312962.a]

end A048477

/-! ## A048477.P11172355669575024332

`∑[(n+1)*Δ[A266550(n+2)]]`
-/

namespace A048477.P11172355669575024332
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266550 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048477.P11172355669575024332

namespace A048477

/-- `∑[(n+1)*Δ[A266550(n+2)]]` -/
def P11172355669575024332.Spec : Prop :=
  ∀ n, P11172355669575024332.a n = A048477 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11172355669575024332.correct : P11172355669575024332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048477] [A048477.P11172355669575024332.f2, A048477.P11172355669575024332.f1, A048477.P11172355669575024332.a, A048477.P4668765606070532470.a] [A266550, A266550.P14581450661997540046.a]

end A048477

/-! ## A048477.P5062341338557329795

`∑[(n+1)*A029744(2*n+1)]`
-/

namespace A048477.P5062341338557329795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A029744 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048477.P5062341338557329795

namespace A048477

/-- `∑[(n+1)*A029744(2*n+1)]` -/
def P5062341338557329795.Spec : Prop :=
  ∀ n, P5062341338557329795.a n = A048477 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5062341338557329795.correct : P5062341338557329795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048477] [A048477.P5062341338557329795.f1, A048477.P5062341338557329795.a, A048477.P4668765606070532470.a] [A029744, A029744.P1115822501332250061.a]

end A048477

/-! ## A048477.P2992439902937520674

`∑[(n+1)*floor(A091629(n+1)/4)]`
-/

namespace A048477.P2992439902937520674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ⌊(A091629 (n + 1) : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048477.P2992439902937520674

namespace A048477

/-- `∑[(n+1)*floor(A091629(n+1)/4)]` -/
def P2992439902937520674.Spec : Prop :=
  ∀ n, P2992439902937520674.a n = A048477 n

end A048477

/-! ## A048477.P3862833326708326753

`Δ[(n-2)*A181565(n)]`
-/

namespace A048477.P3862833326708326753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) * A181565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048477.P3862833326708326753

namespace A048477

/-- `Δ[(n-2)*A181565(n)]` -/
def P3862833326708326753.Spec : Prop :=
  ∀ n, P3862833326708326753.a n = A048477 n

/-- Found by the tactic `unfold_references`. -/
theorem P3862833326708326753.correct : P3862833326708326753.Spec := by
  intro n
  simp only [A048477, Nat.add_sub_cancel, A048477.P3862833326708326753.f1, A048477.P3862833326708326753.a, A048477.P4668765606070532470.a, A181565, A181565.P8755880695475505405.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048477

/-!
# A048478: a(n) = T(6,n), array T given by A048472.

The programs for A048478, the canonical program `A048478.P17080470673211959206` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048478 has offset 0).

The definition of A048478 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048478.P15691648648047949246

`7*n*2^(n-1)+1`
-/

namespace A048478.P15691648648047949246
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 * n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1

end

end A048478.P15691648648047949246

namespace A048478

/-- `7*n*2^(n-1)+1` -/
def P15691648648047949246.Spec : Prop :=
  ∀ n, P15691648648047949246.a n = (A048478 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P15691648648047949246.correct : P15691648648047949246.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048478, Nat.add_sub_cancel, A048478.P15691648648047949246.a, A048478.P17080470673211959206.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048478, Nat.add_sub_cancel, A048478.P15691648648047949246.a, A048478.P17080470673211959206.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048478

/-! ## A048478.P15433338682511152652

`ogf((1+3x-3x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048478.P15433338682511152652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -3] [1, -5, 8, -4] n

end

end A048478.P15433338682511152652

namespace A048478

/-- `ogf((1+3x-3x^2)/(1-5x+8x^2-4x^3))` -/
def P15433338682511152652.Spec : Prop :=
  ∀ n, P15433338682511152652.a n = A048478 n

/-- Found by the tactic `generating_function`. -/
theorem P15433338682511152652.correct : P15433338682511152652.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048478, Nat.add_sub_cancel, A048478.P15433338682511152652.a, A048478.P17080470673211959206.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048478

/-! ## A048478.P17080470673211959206

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=8, a(2)=29`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048478

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P17080470673211959206.Spec : Prop :=
  ∀ n, P17080470673211959206.a n = A048478 n

theorem P17080470673211959206.correct : P17080470673211959206.Spec := by
  intro n
  simp only [A048478]

end A048478

/-! ## A048478.P4256759716138313743

`∑[ogf((1+3x-3x^2)/(1-4x+4x^2))]`
-/

namespace A048478.P4256759716138313743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -3] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048478.P4256759716138313743

namespace A048478

/-- `∑[ogf((1+3x-3x^2)/(1-4x+4x^2))]` -/
def P4256759716138313743.Spec : Prop :=
  ∀ n, P4256759716138313743.a n = A048478 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4256759716138313743.correct : P4256759716138313743.Spec := by
  sequence_tactic Tactics.keepers_merged [A048478] [A048478.P4256759716138313743.f1, A048478.P4256759716138313743.a, A048478.P17080470673211959206.a] []

end A048478

/-! ## A048478.P16335789464468788599

`abs(n*record[2*a(n-2)]+1)` with `a(0)=2, a(1)=7`
-/

namespace A048478.P16335789464468788599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 7] fun n f1 =>
  2 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A048478.P16335789464468788599

namespace A048478

/-- `abs(n*record[2*a(n-2)]+1)` -/
def P16335789464468788599.Spec : Prop :=
  ∀ n, (P16335789464468788599.a n : ℤ) = A048478 n

end A048478

/-! ## A048478.P8443656738431984478

`4*(a(n-1)-a(n-2))+1` with `a(0)=1, a(1)=8`
-/

namespace A048478.P8443656738431984478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  4 * (a (n - 1) - a (n - 2)) + 1

end

end A048478.P8443656738431984478

namespace A048478

/-- `4*(a(n-1)-a(n-2))+1` -/
def P8443656738431984478.Spec : Prop :=
  ∀ n, P8443656738431984478.a n = A048478 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8443656738431984478.correct : P8443656738431984478.Spec := by
  sequence_tactic Tactics.keepers_merged [A048478] [A048478.P8443656738431984478.a, A048478.P17080470673211959206.a] []

end A048478

/-! ## A048478.P15090746156768230092

`1-4*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=8`
-/

namespace A048478.P15090746156768230092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  1 - 4 * (a (n - 2) - a (n - 1))

end

end A048478.P15090746156768230092

namespace A048478

/-- `1-4*(a(n-2)-a(n-1))` -/
def P15090746156768230092.Spec : Prop :=
  ∀ n, P15090746156768230092.a n = A048478 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15090746156768230092.correct : P15090746156768230092.Spec := by
  sequence_tactic Tactics.keepers_merged [A048478] [A048478.P15090746156768230092.a, A048478.P17080470673211959206.a] []

end A048478

/-! ## A048478.P3455022378754225862

`(7*n*A000079(n)+2)/2`
-/

namespace A048478.P3455022378754225862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 * ((n : ℤ) * A000079 n) + 2 : ℚ) / 2

end

end A048478.P3455022378754225862

namespace A048478

/-- `(7*n*A000079(n)+2)/2` -/
def P3455022378754225862.Spec : Prop :=
  ∀ n, P3455022378754225862.a n = (A048478 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3455022378754225862.correct : P3455022378754225862.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048478, Nat.add_sub_cancel, A048478.P3455022378754225862.a, A048478.P17080470673211959206.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048478, Nat.add_sub_cancel, A048478.P3455022378754225862.a, A048478.P17080470673211959206.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A048478

/-! ## A048478.P7836555552041229036

`∑[floor((n+1)*A005009(n)/4)]`
-/

namespace A048478.P7836555552041229036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1 : ℤ) * A005009 n : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048478.P7836555552041229036

namespace A048478

/-- `∑[floor((n+1)*A005009(n)/4)]` -/
def P7836555552041229036.Spec : Prop :=
  ∀ n, P7836555552041229036.a n = A048478 n

end A048478

/-! ## A048478.P6995095578990178027

`abs(A001787(n)-A048479(n))`
-/

namespace A048478.P6995095578990178027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001787 n - A048479 n|

end

end A048478.P6995095578990178027

namespace A048478

/-- `abs(A001787(n)-A048479(n))` -/
def P6995095578990178027.Spec : Prop :=
  ∀ n, P6995095578990178027.a n = A048478 n

end A048478

/-! ## A048478.P7288491254566835876

`Δ[A048500(n)-A000295(n)]`
-/

namespace A048478.P7288491254566835876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048500 n - A000295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048478.P7288491254566835876

namespace A048478

/-- `Δ[A048500(n)-A000295(n)]` -/
def P7288491254566835876.Spec : Prop :=
  ∀ n, P7288491254566835876.a n = A048478 n

end A048478

/-! ## A048478.P16862071064525418417

`(A048479(n)+A048477(n))/2`
-/

namespace A048478.P16862071064525418417
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048479 n + A048477 n : ℚ) / 2

end

end A048478.P16862071064525418417

namespace A048478

/-- `(A048479(n)+A048477(n))/2` -/
def P16862071064525418417.Spec : Prop :=
  ∀ n, P16862071064525418417.a n = (A048478 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16862071064525418417.correct : P16862071064525418417.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048478] [A048478.P16862071064525418417.a, A048478.P17080470673211959206.a] [A048477, A048477.P4668765606070532470.a, A048479, A048479.P1911745015479396287.a]

end A048478

/-! ## A048478.P7611038039819656298

`(A048480(n)+A048476(n))/2`
-/

namespace A048478.P7611038039819656298
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048480 n + A048476 n : ℚ) / 2

end

end A048478.P7611038039819656298

namespace A048478

/-- `(A048480(n)+A048476(n))/2` -/
def P7611038039819656298.Spec : Prop :=
  ∀ n, P7611038039819656298.a n = (A048478 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7611038039819656298.correct : P7611038039819656298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048478] [A048478.P7611038039819656298.a, A048478.P17080470673211959206.a] [A048476, A048476.P10003839793024114892.a, A048480, A048480.P6137349481202250879.a]

end A048478

/-! ## A048478.P4420339028015353883

`A048472(eq[7, A002260(n+1)])`
-/

namespace A048478.P4420339028015353883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048472 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048478.P4420339028015353883

namespace A048478

/-- `A048472(eq[7, A002260(n+1)])` -/
def P4420339028015353883.Spec : Prop :=
  ∀ n, P4420339028015353883.a n = A048478 n

end A048478

/-! ## A048478.P4674710576617111286

`A049069(eq[6, A025581(n)])`
-/

namespace A048478.P4674710576617111286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049069 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048478.P4674710576617111286

namespace A048478

/-- `A049069(eq[6, A025581(n)])` -/
def P4674710576617111286.Spec : Prop :=
  ∀ n, P4674710576617111286.a n = A048478 n

end A048478

/-! ## A048478.P9291428633709208522

`A049513(eq[7, A025581(n)])`
-/

namespace A048478.P9291428633709208522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049513 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A048478.P9291428633709208522

namespace A048478

/-- `A049513(eq[7, A025581(n)])` -/
def P9291428633709208522.Spec : Prop :=
  ∀ n, P9291428633709208522.a n = A048478 n

end A048478

/-!
# A048479: a(n) = T(7,n), array T given by A048472.

The programs for A048479, the canonical program `A048479.P1911745015479396287` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048479 has offset 0).

The definition of A048479 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048479.P2402636118414596872

`ogf((1+4x-4x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048479.P2402636118414596872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -4] [1, -5, 8, -4] n

end

end A048479.P2402636118414596872

namespace A048479

/-- `ogf((1+4x-4x^2)/(1-5x+8x^2-4x^3))` -/
def P2402636118414596872.Spec : Prop :=
  ∀ n, P2402636118414596872.a n = A048479 n

/-- Found by the tactic `generating_function`. -/
theorem P2402636118414596872.correct : P2402636118414596872.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048479, Nat.add_sub_cancel, A048479.P2402636118414596872.a, A048479.P1911745015479396287.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048479

/-! ## A048479.P14112863334807549375

`8*n*2^(n-1)+1`
-/

namespace A048479.P14112863334807549375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 * n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1

end

end A048479.P14112863334807549375

namespace A048479

/-- `8*n*2^(n-1)+1` -/
def P14112863334807549375.Spec : Prop :=
  ∀ n, P14112863334807549375.a n = (A048479 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P14112863334807549375.correct : P14112863334807549375.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048479, Nat.add_sub_cancel, A048479.P14112863334807549375.a, A048479.P1911745015479396287.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048479, Nat.add_sub_cancel, A048479.P14112863334807549375.a, A048479.P1911745015479396287.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048479

/-! ## A048479.P1911745015479396287

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=9, a(2)=33`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048479

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P1911745015479396287.Spec : Prop :=
  ∀ n, P1911745015479396287.a n = A048479 n

theorem P1911745015479396287.correct : P1911745015479396287.Spec := by
  intro n
  simp only [A048479]

end A048479

/-! ## A048479.P3173277409972379044

`or(1, 2^(n+2)*n)`
-/

namespace A048479.P3173277409972379044
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 ^ (n + 2) * n)

end

end A048479.P3173277409972379044

namespace A048479

/-- `or(1, 2^(n+2)*n)` -/
def P3173277409972379044.Spec : Prop :=
  ∀ n, (P3173277409972379044.a n : ℤ) = A048479 n

end A048479

/-! ## A048479.P1486149424636993288

`xor(1, 2^(2+n)*n)`
-/

namespace A048479.P1486149424636993288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 ^ (2 + n) * n)

end

end A048479.P1486149424636993288

namespace A048479

/-- `xor(1, 2^(2+n)*n)` -/
def P1486149424636993288.Spec : Prop :=
  ∀ n, (P1486149424636993288.a n : ℤ) = A048479 n

end A048479

/-! ## A048479.P3460681822327600430

`∑[ogf((1+4x-4x^2)/(1-4x+4x^2))]`
-/

namespace A048479.P3460681822327600430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -4] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048479.P3460681822327600430

namespace A048479

/-- `∑[ogf((1+4x-4x^2)/(1-4x+4x^2))]` -/
def P3460681822327600430.Spec : Prop :=
  ∀ n, P3460681822327600430.a n = A048479 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3460681822327600430.correct : P3460681822327600430.Spec := by
  sequence_tactic Tactics.keepers_merged [A048479] [A048479.P3460681822327600430.f1, A048479.P3460681822327600430.a, A048479.P1911745015479396287.a] []

end A048479

/-! ## A048479.P15392059997441211707

`n*∑[2*a(n-1)]+1` with `a(0)=4, a(1)=4`
-/

namespace A048479.P15392059997441211707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 4] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A048479.P15392059997441211707

namespace A048479

/-- `n*∑[2*a(n-1)]+1` -/
def P15392059997441211707.Spec : Prop :=
  ∀ n, (P15392059997441211707.a n : ℤ) = A048479 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15392059997441211707.correct : P15392059997441211707.Spec := by
  sequence_tactic Tactics.keepers_merged [A048479] [A048479.P15392059997441211707.f1, A048479.P15392059997441211707.a, A048479.P1911745015479396287.a] []

end A048479

/-! ## A048479.P18022074948013985003

`∑[2^n*A103517(n)]`
-/

namespace A048479.P18022074948013985003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A103517 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048479.P18022074948013985003

namespace A048479

/-- `∑[2^n*A103517(n)]` -/
def P18022074948013985003.Spec : Prop :=
  ∀ n, P18022074948013985003.a n = A048479 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18022074948013985003.correct : P18022074948013985003.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048479] [A048479.P18022074948013985003.f1, A048479.P18022074948013985003.a, A048479.P1911745015479396287.a] [A103517, A103517.P5904106709824261984.a]

end A048479

/-! ## A048479.P8917755287344043272

`∑[(n+1)*A151821(n+1)]`
-/

namespace A048479.P8917755287344043272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A151821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048479.P8917755287344043272

namespace A048479

/-- `∑[(n+1)*A151821(n+1)]` -/
def P8917755287344043272.Spec : Prop :=
  ∀ n, P8917755287344043272.a n = A048479 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8917755287344043272.correct : P8917755287344043272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048479] [A048479.P8917755287344043272.f1, A048479.P8917755287344043272.a, A048479.P1911745015479396287.a] [A151821, A151821.P6425832466505603123.a]

end A048479

/-! ## A048479.P11748322811382013125

`∑[(n+1)*A029746(2*n)]`
-/

namespace A048479.P11748322811382013125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A029746 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048479.P11748322811382013125

namespace A048479

/-- `∑[(n+1)*A029746(2*n)]` -/
def P11748322811382013125.Spec : Prop :=
  ∀ n, P11748322811382013125.a n = A048479 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11748322811382013125.correct : P11748322811382013125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048479] [A048479.P11748322811382013125.f1, A048479.P11748322811382013125.a, A048479.P1911745015479396287.a] [A029746, A029746.P15943029397173327638.a]

end A048479

/-! ## A048479.P2189203491187968348

`∑[(n+1)*A063759(2*n)]`
-/

namespace A048479.P2189203491187968348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A063759 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048479.P2189203491187968348

namespace A048479

/-- `∑[(n+1)*A063759(2*n)]` -/
def P2189203491187968348.Spec : Prop :=
  ∀ n, P2189203491187968348.a n = A048479 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2189203491187968348.correct : P2189203491187968348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048479] [A048479.P2189203491187968348.f1, A048479.P2189203491187968348.a, A048479.P1911745015479396287.a] [A063759, A063759.P13169766541335737416.a]

end A048479

/-! ## A048479.P9250785118220665642

`∑[(n+1)*record[A135530(n+1)]]`
-/

namespace A048479.P9250785118220665642
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135530 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048479.P9250785118220665642

namespace A048479

/-- `∑[(n+1)*record[A135530(n+1)]]` -/
def P9250785118220665642.Spec : Prop :=
  ∀ n, P9250785118220665642.a n = A048479 n

end A048479

/-! ## A048479.P7222765427896703608

`∑[(n+1)*A094958(2*n+1)]`
-/

namespace A048479.P7222765427896703608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A094958 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048479.P7222765427896703608

namespace A048479

/-- `∑[(n+1)*A094958(2*n+1)]` -/
def P7222765427896703608.Spec : Prop :=
  ∀ n, P7222765427896703608.a n = A048479 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7222765427896703608.correct : P7222765427896703608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048479] [A048479.P7222765427896703608.f1, A048479.P7222765427896703608.a, A048479.P1911745015479396287.a] [A094958, A094958.P10548225227132967451.a]

end A048479

/-! ## A048479.P17820584086830423659

`∑[(n+1)*A263660(2*n+1)]`
-/

namespace A048479.P17820584086830423659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A263660 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048479.P17820584086830423659

namespace A048479

/-- `∑[(n+1)*A263660(2*n+1)]` -/
def P17820584086830423659.Spec : Prop :=
  ∀ n, P17820584086830423659.a n = A048479 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17820584086830423659.correct : P17820584086830423659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048479] [A048479.P17820584086830423659.f1, A048479.P17820584086830423659.a, A048479.P1911745015479396287.a] [A263660, A263660.P3455493495069079220.a]

end A048479

/-! ## A048479.P10148198872410257983

`floor(a(n-1)+2*A001787(n+1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A048479.P10148198872410257983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 * A001787 (n + 1)

end

end A048479.P10148198872410257983

namespace A048479

/-- `floor(a(n-1)+2*A001787(n+1))` -/
def P10148198872410257983.Spec : Prop :=
  ∀ n, P10148198872410257983.a n = A048479 n

end A048479

/-! ## A048479.P13134412767450916145

`Δ[(n-2)*A020737(n)]`
-/

namespace A048479.P13134412767450916145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) * A020737 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048479.P13134412767450916145

namespace A048479

/-- `Δ[(n-2)*A020737(n)]` -/
def P13134412767450916145.Spec : Prop :=
  ∀ n, P13134412767450916145.a n = A048479 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P13134412767450916145.correct : P13134412767450916145.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048479, Nat.add_sub_cancel, A048479.P13134412767450916145.f1, A048479.P13134412767450916145.a, A048479.P1911745015479396287.a, A020737, A020737.P8756672290686718691.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048479, Nat.add_sub_cancel, A048479.P13134412767450916145.f1, A048479.P13134412767450916145.a, A048479.P1911745015479396287.a, A020737, A020737.P8756672290686718691.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A048479

/-! ## A048479.P933272154501686050

`Δ[(n-2)*A048578(n+1)]`
-/

namespace A048479.P933272154501686050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) * A048578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048479.P933272154501686050

namespace A048479

/-- `Δ[(n-2)*A048578(n+1)]` -/
def P933272154501686050.Spec : Prop :=
  ∀ n, P933272154501686050.a n = A048479 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P933272154501686050.correct : P933272154501686050.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048479, Nat.add_sub_cancel, A048479.P933272154501686050.f1, A048479.P933272154501686050.a, A048479.P1911745015479396287.a, A048578, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048479, Nat.add_sub_cancel, A048479.P933272154501686050.f1, A048479.P933272154501686050.a, A048479.P1911745015479396287.a, A048578, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A048479

/-! ## A048479.P3876335910934210054

`Δ[(n-2)*A000051(n+2)]`
-/

namespace A048479.P3876335910934210054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) * A000051 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048479.P3876335910934210054

namespace A048479

/-- `Δ[(n-2)*A000051(n+2)]` -/
def P3876335910934210054.Spec : Prop :=
  ∀ n, P3876335910934210054.a n = A048479 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3876335910934210054.correct : P3876335910934210054.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048479, Nat.add_sub_cancel, A048479.P3876335910934210054.f1, A048479.P3876335910934210054.a, A048479.P1911745015479396287.a, A000051, A000051.P14067217022188782580.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048479, Nat.add_sub_cancel, A048479.P3876335910934210054.f1, A048479.P3876335910934210054.a, A048479.P1911745015479396287.a, A000051, A000051.P14067217022188782580.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A048479

/-! ## A048479.P10636329104898244890

`Δ[(n-2)*A083318(n+2)]`
-/

namespace A048479.P10636329104898244890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) * A083318 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048479.P10636329104898244890

namespace A048479

/-- `Δ[(n-2)*A083318(n+2)]` -/
def P10636329104898244890.Spec : Prop :=
  ∀ n, P10636329104898244890.a n = A048479 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10636329104898244890.correct : P10636329104898244890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048479] [A048479.P10636329104898244890.f1, A048479.P10636329104898244890.a, A048479.P1911745015479396287.a] [A083318, A083318.P12261063635234226654.a]

end A048479

/-! ## A048479.P10937962480241153216

`∑{#}[n, C(n, #)*A022144(#)]`
-/

namespace A048479.P10937962480241153216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A022144 k

end

end A048479.P10937962480241153216

namespace A048479

/-- `∑{#}[n, C(n, #)*A022144(#)]` -/
def P10937962480241153216.Spec : Prop :=
  ∀ n, P10937962480241153216.a n = A048479 n

end A048479

/-!
# A048480: a(n) = T(8,n), array T given by A048472.

The programs for A048480, the canonical program `A048480.P6137349481202250879` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048480 has offset 0).

The definition of A048480 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048480.P1568248633082050655

`ogf((1+5x-5x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048480.P1568248633082050655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -5] [1, -5, 8, -4] n

end

end A048480.P1568248633082050655

namespace A048480

/-- `ogf((1+5x-5x^2)/(1-5x+8x^2-4x^3))` -/
def P1568248633082050655.Spec : Prop :=
  ∀ n, P1568248633082050655.a n = A048480 n

/-- Found by the tactic `generating_function`. -/
theorem P1568248633082050655.correct : P1568248633082050655.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048480, Nat.add_sub_cancel, A048480.P1568248633082050655.a, A048480.P6137349481202250879.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048480

/-! ## A048480.P16295939413752333624

`9*n*2^(n-1)+1`
-/

namespace A048480.P16295939413752333624
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1

end

end A048480.P16295939413752333624

namespace A048480

/-- `9*n*2^(n-1)+1` -/
def P16295939413752333624.Spec : Prop :=
  ∀ n, P16295939413752333624.a n = (A048480 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P16295939413752333624.correct : P16295939413752333624.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048480, Nat.add_sub_cancel, A048480.P16295939413752333624.a, A048480.P6137349481202250879.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048480, Nat.add_sub_cancel, A048480.P16295939413752333624.a, A048480.P6137349481202250879.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048480

/-! ## A048480.P6137349481202250879

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=10, a(2)=37`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048480

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P6137349481202250879.Spec : Prop :=
  ∀ n, P6137349481202250879.a n = A048480 n

theorem P6137349481202250879.correct : P6137349481202250879.Spec := by
  intro n
  simp only [A048480]

end A048480

/-! ## A048480.P10473740022766924553

`∑[ogf((1+5x-5x^2)/(1-4x+4x^2))]`
-/

namespace A048480.P10473740022766924553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -5] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048480.P10473740022766924553

namespace A048480

/-- `∑[ogf((1+5x-5x^2)/(1-4x+4x^2))]` -/
def P10473740022766924553.Spec : Prop :=
  ∀ n, P10473740022766924553.a n = A048480 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10473740022766924553.correct : P10473740022766924553.Spec := by
  sequence_tactic Tactics.keepers_merged [A048480] [A048480.P10473740022766924553.f1, A048480.P10473740022766924553.a, A048480.P6137349481202250879.a] []

end A048480

/-! ## A048480.P13534132446513952609

`or(1, 4*(a(n-1)-a(n-2)))` with `a(0)=1, a(1)=10`
-/

namespace A048480.P13534132446513952609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  Int.lor 1 (4 * (a (n - 1) - a (n - 2)))

end

end A048480.P13534132446513952609

namespace A048480

/-- `or(1, 4*(a(n-1)-a(n-2)))` -/
def P13534132446513952609.Spec : Prop :=
  ∀ n, P13534132446513952609.a n = A048480 n

end A048480

/-! ## A048480.P509087222756095431

`xor(1, 4*(a(n-1)-a(n-2)))` with `a(0)=1, a(1)=10`
-/

namespace A048480.P509087222756095431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  Int.xor 1 (4 * (a (n - 1) - a (n - 2)))

end

end A048480.P509087222756095431

namespace A048480

/-- `xor(1, 4*(a(n-1)-a(n-2)))` -/
def P509087222756095431.Spec : Prop :=
  ∀ n, P509087222756095431.a n = A048480 n

end A048480

/-! ## A048480.P16833157789669302075

`(8*(a(n-1)-a(n-2))+2)/2` with `a(0)=1, a(1)=10`
-/

namespace A048480.P16833157789669302075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 10] fun n a =>
  (8 * (a (n - 1) - a (n - 2)) + 2) / 2

end

end A048480.P16833157789669302075

namespace A048480

/-- `(8*(a(n-1)-a(n-2))+2)/2` -/
def P16833157789669302075.Spec : Prop :=
  ∀ n, P16833157789669302075.a n = (A048480 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P16833157789669302075.correct : P16833157789669302075.Spec := by
  sequence_tactic Tactics.keepers_merged [A048480] [A048480.P16833157789669302075.a, A048480.P6137349481202250879.a] []

end A048480

/-! ## A048480.P3573524416866370887

`(9*n*A000079(n)+2)/2`
-/

namespace A048480.P3573524416866370887
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * ((n : ℤ) * A000079 n) + 2 : ℚ) / 2

end

end A048480.P3573524416866370887

namespace A048480

/-- `(9*n*A000079(n)+2)/2` -/
def P3573524416866370887.Spec : Prop :=
  ∀ n, P3573524416866370887.a n = (A048480 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P3573524416866370887.correct : P3573524416866370887.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048480, Nat.add_sub_cancel, A048480.P3573524416866370887.a, A048480.P6137349481202250879.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048480, Nat.add_sub_cancel, A048480.P3573524416866370887.a, A048480.P6137349481202250879.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A048480

/-! ## A048480.P14280653427939895096

`ceil((2*A003945(n)*3*n+1)/2)`
-/

namespace A048480.P14280653427939895096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * A003945 n * (3 * n : ℤ) + 1 : ℚ) / 2⌉

end

end A048480.P14280653427939895096

namespace A048480

/-- `ceil((2*A003945(n)*3*n+1)/2)` -/
def P14280653427939895096.Spec : Prop :=
  ∀ n, P14280653427939895096.a n = A048480 n

end A048480

/-! ## A048480.P13162702162669993124

`floor(6*(n*A007283(n)+1)/4)`
-/

namespace A048480.P13162702162669993124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(6 * ((n : ℤ) * A007283 n + 1) : ℚ) / 4⌋

end

end A048480.P13162702162669993124

namespace A048480

/-- `floor(6*(n*A007283(n)+1)/4)` -/
def P13162702162669993124.Spec : Prop :=
  ∀ n, P13162702162669993124.a n = A048480 n

end A048480

/-! ## A048480.P7203439277015411078

`∑{#}[n+1, C(n+1, #)*A063289(#+2)]`
-/

namespace A048480.P7203439277015411078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A063289 (k + 2)

end

end A048480.P7203439277015411078

namespace A048480

/-- `∑{#}[n+1, C(n+1, #)*A063289(#+2)]` -/
def P7203439277015411078.Spec : Prop :=
  ∀ n, P7203439277015411078.a n = A048480 n

end A048480

/-!
# A048481: a(n) = T(0,n) + T(1,n-1) + ... + T(n,0), array T given by A048472.

The programs for A048481, the canonical program `A048481.P7174928985242152464` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048481 has offset 0).

The definition of A048481 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048481.P7174928985242152464

`2^(n+1)*(n-2)+2*n+5`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048481

/-- `2^(n+1)*(n-2)+2*n+5` -/
def P7174928985242152464.Spec : Prop :=
  ∀ n, P7174928985242152464.a n = A048481 n

theorem P7174928985242152464.correct : P7174928985242152464.Spec := by
  intro n
  simp only [A048481]

end A048481

/-! ## A048481.P240273374287935839

`ogf((1-3x+4x^2)/(1-6x+13x^2-12x^3+4x^4))`
-/

namespace A048481.P240273374287935839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 4] [1, -6, 13, -12, 4] n

end

end A048481.P240273374287935839

namespace A048481

/-- `ogf((1-3x+4x^2)/(1-6x+13x^2-12x^3+4x^4))` -/
def P240273374287935839.Spec : Prop :=
  ∀ n, P240273374287935839.a n = A048481 n

/-- Found by the tactic `generating_function`. -/
theorem P240273374287935839.correct : P240273374287935839.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048481, Nat.add_sub_cancel, A048481.P240273374287935839.a, A048481.P7174928985242152464.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A048481

/-! ## A048481.P12366651176440593328

`6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27`
-/

namespace A048481.P12366651176440593328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9, 27] fun n a =>
  6 * a (n - 1) - 13 * a (n - 2) + 12 * a (n - 3) - 4 * a (n - 4)

end

end A048481.P12366651176440593328

namespace A048481

/-- `6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` -/
def P12366651176440593328.Spec : Prop :=
  ∀ n, P12366651176440593328.a n = A048481 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12366651176440593328.correct : P12366651176440593328.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048481, Nat.add_sub_cancel, A048481.P12366651176440593328.a, A048481.P7174928985242152464.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048481, Nat.add_sub_cancel, A048481.P12366651176440593328.a, A048481.P7174928985242152464.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048481

/-! ## A048481.P1999862677912160810

`∑[∑[ogf((1-3x+4x^2)/(1-4x+4x^2))]]`
-/

namespace A048481.P1999862677912160810
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 4] [1, -4, 4] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P1999862677912160810

namespace A048481

/-- `∑[∑[ogf((1-3x+4x^2)/(1-4x+4x^2))]]` -/
def P1999862677912160810.Spec : Prop :=
  ∀ n, P1999862677912160810.a n = A048481 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1999862677912160810.correct : P1999862677912160810.Spec := by
  sequence_tactic Tactics.keepers_merged [A048481] [A048481.P1999862677912160810.f2, A048481.P1999862677912160810.f1, A048481.P1999862677912160810.a, A048481.P7174928985242152464.a] []

end A048481

/-! ## A048481.P11469338558878793675

`∑[abs(xor((n-1)*2^n, -2))]`
-/

namespace A048481.P11469338558878793675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (((n : ℤ) - 1) * (2 ^ n : ℤ)) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P11469338558878793675

namespace A048481

/-- `∑[abs(xor((n-1)*2^n, -2))]` -/
def P11469338558878793675.Spec : Prop :=
  ∀ n, P11469338558878793675.a n = A048481 n

end A048481

/-! ## A048481.P11900271287736705725

`∑[∑{#}[n, 2^n-2^#]+1]`
-/

namespace A048481.P11900271287736705725
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), ((2 ^ n : ℤ) - (2 ^ k : ℤ)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P11900271287736705725

namespace A048481

/-- `∑[∑{#}[n, 2^n-2^#]+1]` -/
def P11900271287736705725.Spec : Prop :=
  ∀ n, P11900271287736705725.a n = A048481 n

end A048481

/-! ## A048481.P11371263279300256865

`∑[∑[2^(n-1)*gcd(n, n)]+1]`
-/

namespace A048481.P11371263279300256865
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (Nat.gcd n n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P11371263279300256865

namespace A048481

/-- `∑[∑[2^(n-1)*gcd(n, n)]+1]` -/
def P11371263279300256865.Spec : Prop :=
  ∀ n, P11371263279300256865.a n = (A048481 n : ℚ)

end A048481

/-! ## A048481.P9003583953753254843

`∑[2^(n-1)*n+a(n-1)]` with `a(0)=1`
-/

namespace A048481.P9003583953753254843
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n : ℚ) + f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P9003583953753254843

namespace A048481

/-- `∑[2^(n-1)*n+a(n-1)]` -/
def P9003583953753254843.Spec : Prop :=
  ∀ n, P9003583953753254843.a n = (A048481 n : ℚ)

end A048481

/-! ## A048481.P1901599750162506669

`∑[∑[lcm(n, n/2*(-2)^n)]+1]`
-/

namespace A048481.P1901599750162506669
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (SequenceMachineLib.roundAway ((n : ℚ) / 2 * ((-2) ^ n : ℚ)))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P1901599750162506669

namespace A048481

/-- `∑[∑[lcm(n, n/2*(-2)^n)]+1]` -/
def P1901599750162506669.Spec : Prop :=
  ∀ n, (P1901599750162506669.a n : ℤ) = A048481 n

end A048481

/-! ## A048481.P12877754539253119150

`∑[4*(a(n-1)-a(n-2))+2]` with `a(0)=1, a(1)=2`
-/

namespace A048481.P12877754539253119150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  4 * (f1 (n - 1) - f1 (n - 2)) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P12877754539253119150

namespace A048481

/-- `∑[4*(a(n-1)-a(n-2))+2]` -/
def P12877754539253119150.Spec : Prop :=
  ∀ n, P12877754539253119150.a n = A048481 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12877754539253119150.correct : P12877754539253119150.Spec := by
  sequence_tactic Tactics.keepers_merged [A048481] [A048481.P12877754539253119150.f1, A048481.P12877754539253119150.a, A048481.P7174928985242152464.a] []

end A048481

/-! ## A048481.P17117608293911821350

`∑[2-4*(a(n-2)-a(n-1))]` with `a(0)=1, a(1)=2`
-/

namespace A048481.P17117608293911821350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  2 - 4 * (f1 (n - 2) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P17117608293911821350

namespace A048481

/-- `∑[2-4*(a(n-2)-a(n-1))]` -/
def P17117608293911821350.Spec : Prop :=
  ∀ n, P17117608293911821350.a n = A048481 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17117608293911821350.correct : P17117608293911821350.Spec := by
  sequence_tactic Tactics.keepers_merged [A048481] [A048481.P17117608293911821350.f1, A048481.P17117608293911821350.a, A048481.P7174928985242152464.a] []

end A048481

/-! ## A048481.P10967975500467258601

`∑[∑[a(n-1)+a(n-1)+2^(n-1)]]` with `a(0)=1, a(1)=1`
-/

namespace A048481.P10967975500467258601
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P10967975500467258601

namespace A048481

/-- `∑[∑[a(n-1)+a(n-1)+2^(n-1)]]` -/
def P10967975500467258601.Spec : Prop :=
  ∀ n, P10967975500467258601.a n = (A048481 n : ℚ)

end A048481

/-! ## A048481.P10460321144129905543

`∑[A048495(n)]`
-/

namespace A048481.P10460321144129905543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P10460321144129905543

namespace A048481

/-- `∑[A048495(n)]` -/
def P10460321144129905543.Spec : Prop :=
  ∀ n, P10460321144129905543.a n = A048481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10460321144129905543.correct : P10460321144129905543.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048481] [A048481.P10460321144129905543.f1, A048481.P10460321144129905543.a, A048481.P7174928985242152464.a] [A048495, A048495.P13601989703998276379.a]

end A048481

/-! ## A048481.P18004429701509460323

`∑[A000337(n)+1]`
-/

namespace A048481.P18004429701509460323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000337 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P18004429701509460323

namespace A048481

/-- `∑[A000337(n)+1]` -/
def P18004429701509460323.Spec : Prop :=
  ∀ n, P18004429701509460323.a n = A048481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18004429701509460323.correct : P18004429701509460323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048481] [A048481.P18004429701509460323.f1, A048481.P18004429701509460323.a, A048481.P7174928985242152464.a] [A000337, A000337.P10298485350018343423.a]

end A048481

/-! ## A048481.P1673988933728630552

`∑[A188716(n)+n]`
-/

namespace A048481.P1673988933728630552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188716 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P1673988933728630552

namespace A048481

/-- `∑[A188716(n)+n]` -/
def P1673988933728630552.Spec : Prop :=
  ∀ n, P1673988933728630552.a n = A048481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1673988933728630552.correct : P1673988933728630552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048481] [A048481.P1673988933728630552.f1, A048481.P1673988933728630552.a, A048481.P7174928985242152464.a] [A188716, A188716.P341178310088021676.a]

end A048481

/-! ## A048481.P18201905947859093373

`∑[A098821(n+1)-3]`
-/

namespace A048481.P18201905947859093373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098821 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P18201905947859093373

namespace A048481

/-- `∑[A098821(n+1)-3]` -/
def P18201905947859093373.Spec : Prop :=
  ∀ n, P18201905947859093373.a n = A048481 n

end A048481

/-! ## A048481.P87163054726672392

`∑[A343291(n+1)-(n+1)]`
-/

namespace A048481.P87163054726672392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343291 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P87163054726672392

namespace A048481

/-- `∑[A343291(n+1)-(n+1)]` -/
def P87163054726672392.Spec : Prop :=
  ∀ n, P87163054726672392.a n = A048481 n

end A048481

/-! ## A048481.P11237189303286161190

`Δ[A360606(n)]`
-/

namespace A048481.P11237189303286161190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360606 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048481.P11237189303286161190

namespace A048481

/-- `Δ[A360606(n)]` -/
def P11237189303286161190.Spec : Prop :=
  ∀ n, P11237189303286161190.a n = A048481 n

/-- Found by the tactic `unfold_references`. -/
theorem P11237189303286161190.correct : P11237189303286161190.Spec := by
  intro n
  simp only [A048481, Nat.add_sub_cancel, A048481.P11237189303286161190.f1, A048481.P11237189303286161190.a, A048481.P7174928985242152464.a, A360606, A360606.P14808680459708010105.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A048481

/-! ## A048481.P4962220866264022288

`∑[2-A159964(n)]`
-/

namespace A048481.P4962220866264022288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A159964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048481.P4962220866264022288

namespace A048481

/-- `∑[2-A159964(n)]` -/
def P4962220866264022288.Spec : Prop :=
  ∀ n, P4962220866264022288.a n = A048481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4962220866264022288.correct : P4962220866264022288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048481] [A048481.P4962220866264022288.f1, A048481.P4962220866264022288.a, A048481.P7174928985242152464.a] [A159964, A159964.P12711502051530852782.a]

end A048481

/-! ## A048481.P1889746077299145949

`∑{#}[n, C(n, #)*A019442(#+1)]`
-/

namespace A048481.P1889746077299145949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A019442 (k + 1)

end

end A048481.P1889746077299145949

namespace A048481

/-- `∑{#}[n, C(n, #)*A019442(#+1)]` -/
def P1889746077299145949.Spec : Prop :=
  ∀ n, P1889746077299145949.a n = A048481 n

end A048481

/-!
# A048482: a(n) = T(n,n), array T given by A048472.

The programs for A048482, the canonical program `A048482.P12325578775991912642` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048482 has offset 0).

The definition of A048482 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048482.P13152164092618838336

`(n²+n)*2^(n-1)+1`
-/

namespace A048482.P13152164092618838336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 1

end

end A048482.P13152164092618838336

namespace A048482

/-- `(n²+n)*2^(n-1)+1` -/
def P13152164092618838336.Spec : Prop :=
  ∀ n, P13152164092618838336.a n = (A048482 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P13152164092618838336.correct : P13152164092618838336.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048482, Nat.add_sub_cancel, A048482.P13152164092618838336.a, A048482.P12325578775991912642.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048482, Nat.add_sub_cancel, A048482.P13152164092618838336.a, A048482.P12325578775991912642.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048482

/-! ## A048482.P12496285146261936732

`ogf((1-4x+10x^2-8x^3)/(1-7x+18x^2-20x^3+8x^4))`
-/

namespace A048482.P12496285146261936732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 10, -8] [1, -7, 18, -20, 8] n

end

end A048482.P12496285146261936732

namespace A048482

/-- `ogf((1-4x+10x^2-8x^3)/(1-7x+18x^2-20x^3+8x^4))` -/
def P12496285146261936732.Spec : Prop :=
  ∀ n, P12496285146261936732.a n = A048482 n

/-- Found by the tactic `generating_function`. -/
theorem P12496285146261936732.correct : P12496285146261936732.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048482, Nat.add_sub_cancel, A048482.P12496285146261936732.a, A048482.P12325578775991912642.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048482

/-! ## A048482.P12325578775991912642

`7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` with `a(0)=1, a(1)=3, a(2)=13, a(3)=49`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048482

/-- `7*a(n-1)-18*a(n-2)+20*a(n-3)-8*a(n-4)` -/
def P12325578775991912642.Spec : Prop :=
  ∀ n, P12325578775991912642.a n = A048482 n

theorem P12325578775991912642.correct : P12325578775991912642.Spec := by
  intro n
  simp only [A048482]

end A048482

/-! ## A048482.P6749924858748021900

`or(1, 2^n*∑[n])`
-/

namespace A048482.P6749924858748021900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A048482.P6749924858748021900

namespace A048482

/-- `or(1, 2^n*∑[n])` -/
def P6749924858748021900.Spec : Prop :=
  ∀ n, (P6749924858748021900.a n : ℤ) = A048482 n

end A048482

/-! ## A048482.P9052377715211852708

`xor(1, 2^n*∑[n])`
-/

namespace A048482.P9052377715211852708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A048482.P9052377715211852708

namespace A048482

/-- `xor(1, 2^n*∑[n])` -/
def P9052377715211852708.Spec : Prop :=
  ∀ n, (P9052377715211852708.a n : ℤ) = A048482 n

end A048482

/-! ## A048482.P6735394967415906170

`1+∑{#}[n, #*2^n]`
-/

namespace A048482.P6735394967415906170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ∑ k ∈ Finset.range (f1 n + 1), k * 2 ^ n

end

end A048482.P6735394967415906170

namespace A048482

/-- `1+∑{#}[n, #*2^n]` -/
def P6735394967415906170.Spec : Prop :=
  ∀ n, (P6735394967415906170.a n : ℤ) = A048482 n

end A048482

/-! ## A048482.P7568837692684348694

`1+∑[gcd(n, n)]*2^n`
-/

namespace A048482.P7568837692684348694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (∑ j ∈ Finset.range (n + 1), f1 j) * 2 ^ n

end

end A048482.P7568837692684348694

namespace A048482

/-- `1+∑[gcd(n, n)]*2^n` -/
def P7568837692684348694.Spec : Prop :=
  ∀ n, (P7568837692684348694.a n : ℤ) = A048482 n

end A048482

/-! ## A048482.P11098118401655962694

`2^n*∑[lcm(n, n)]+1`
-/

namespace A048482.P11098118401655962694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A048482.P11098118401655962694

namespace A048482

/-- `2^n*∑[lcm(n, n)]+1` -/
def P11098118401655962694.Spec : Prop :=
  ∀ n, (P11098118401655962694.a n : ℤ) = A048482 n

end A048482

/-! ## A048482.P9660753271354088504

`1+C(n+1, 2)*2^n`
-/

namespace A048482.P9660753271354088504
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.choose (n + 1) 2 * 2 ^ n

end

end A048482.P9660753271354088504

namespace A048482

/-- `1+C(n+1, 2)*2^n` -/
def P9660753271354088504.Spec : Prop :=
  ∀ n, (P9660753271354088504.a n : ℤ) = A048482 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9660753271354088504.correct : P9660753271354088504.Spec := by
  sequence_tactic Tactics.keepers_merged [A048482] [A048482.P9660753271354088504.a, A048482.P12325578775991912642.a] []

end A048482

/-! ## A048482.P4333179139098965651

`Δ[∑[A001815(n)]+n]`
-/

namespace A048482.P4333179139098965651
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001815 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048482.P4333179139098965651

namespace A048482

/-- `Δ[∑[A001815(n)]+n]` -/
def P4333179139098965651.Spec : Prop :=
  ∀ n, P4333179139098965651.a n = A048482 n

end A048482

/-! ## A048482.P139292865707930637

`(A048504(n+1)-n)/2`
-/

namespace A048482.P139292865707930637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048504 (n + 1) - (n : ℤ) : ℚ) / 2

end

end A048482.P139292865707930637

namespace A048482

/-- `(A048504(n+1)-n)/2` -/
def P139292865707930637.Spec : Prop :=
  ∀ n, P139292865707930637.a n = (A048482 n : ℚ)

end A048482

/-! ## A048482.P1641874521972631479

`abs(A100381(n)-A248917(n))`
-/

namespace A048482.P1641874521972631479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A100381 n - A248917 n|

end

end A048482.P1641874521972631479

namespace A048482

/-- `abs(A100381(n)-A248917(n))` -/
def P1641874521972631479.Spec : Prop :=
  ∀ n, P1641874521972631479.a n = A048482 n

end A048482

/-! ## A048482.P16175832171979927069

`(A248917(n)+A002064(n))/2`
-/

namespace A048482.P16175832171979927069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248917 n + A002064 n : ℚ) / 2

end

end A048482.P16175832171979927069

namespace A048482

/-- `(A248917(n)+A002064(n))/2` -/
def P16175832171979927069.Spec : Prop :=
  ∀ n, P16175832171979927069.a n = (A048482 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P16175832171979927069.correct : P16175832171979927069.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048482, Nat.add_sub_cancel, A048482.P16175832171979927069.a, A048482.P12325578775991912642.a, A002064, A002064.P16424863031535762998.a, A248917, A248917.P11121051063052159615.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048482, Nat.add_sub_cancel, A048482.P16175832171979927069.a, A048482.P12325578775991912642.a, A002064, A002064.P16424863031535762998.a, A248917, A248917.P11121051063052159615.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A048482

/-! ## A048482.P9903099980854904774

`record[2*A048505(n)-1]`
-/

namespace A048482.P9903099980854904774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A048505 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048482.P9903099980854904774

namespace A048482

/-- `record[2*A048505(n)-1]` -/
def P9903099980854904774.Spec : Prop :=
  ∀ n, P9903099980854904774.a n = A048482 n

end A048482

/-! ## A048482.P4001937973716044758

`record[n*A068009(n)+1]`
-/

namespace A048482.P4001937973716044758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A068009 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048482.P4001937973716044758

namespace A048482

/-- `record[n*A068009(n)+1]` -/
def P4001937973716044758.Spec : Prop :=
  ∀ n, P4001937973716044758.a n = A048482 n

end A048482

/-! ## A048482.P17320942372151066219

`record[n*A101508(n)+1]`
-/

namespace A048482.P17320942372151066219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A101508 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048482.P17320942372151066219

namespace A048482

/-- `record[n*A101508(n)+1]` -/
def P17320942372151066219.Spec : Prop :=
  ∀ n, P17320942372151066219.a n = A048482 n

end A048482

/-! ## A048482.P17017187827722217471

`record[n*A117352(n)+1]`
-/

namespace A048482.P17017187827722217471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A117352 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048482.P17017187827722217471

namespace A048482

/-- `record[n*A117352(n)+1]` -/
def P17017187827722217471.Spec : Prop :=
  ∀ n, P17017187827722217471.a n = A048482 n

end A048482

/-! ## A048482.P2175235548676991788

`record[n*A130321(n)+1]`
-/

namespace A048482.P2175235548676991788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A130321 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048482.P2175235548676991788

namespace A048482

/-- `record[n*A130321(n)+1]` -/
def P2175235548676991788.Spec : Prop :=
  ∀ n, P2175235548676991788.a n = A048482 n

end A048482

/-! ## A048482.P9522650361697398463

`record[A048505(n)+A048505(n)-A026692(n+1)]`
-/

namespace A048482.P9522650361697398463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048505 n + (A048505 n - A026692 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048482.P9522650361697398463

namespace A048482

/-- `record[A048505(n)+A048505(n)-A026692(n+1)]` -/
def P9522650361697398463.Spec : Prop :=
  ∀ n, P9522650361697398463.a n = A048482 n

end A048482

/-!
# A048483: Array read by antidiagonals: T(k,n) = (k+1)2^n - k.

The programs for A048483, the canonical program `A048483.P12015334516961724592` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048483 has offset 0).

The definition of A048483 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A048483.anchor (n : ℕ) : (A048483 n : ℚ) = (SequenceMachineLib.triCol n + 1 : ℚ) * (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) - (SequenceMachineLib.triCol n : ℚ)` in `Proof.A048.A048483`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048483.P12015334516961724592

`(col(n)+1)*2^(row(n)-col(n))-col(n)`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048483

/-- `(col(n)+1)*2^(row(n)-col(n))-col(n)` -/
def P12015334516961724592.Spec : Prop :=
  ∀ n, P12015334516961724592.a n = (A048483 n : ℚ)

end A048483

/-! ## A048483.P16273975052745950630

`T(n-1,k-1)+T(n-1,k)+(1-col(n))*(T(n-1,k)-T(n-2,k-1))` with `a(0)=1`
-/

namespace A048483.P16273975052745950630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + (1 - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2Left a n)

end

end A048483.P16273975052745950630

namespace A048483

/-- `T(n-1,k-1)+T(n-1,k)+(1-col(n))*(T(n-1,k)-T(n-2,k-1))` -/
def P16273975052745950630.Spec : Prop :=
  ∀ n, P16273975052745950630.a n = A048483 n

end A048483

/-! ## A048483.P982875846979790104

`ceil(2/(1+A002262(n))*T(n-1,k)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A048483.P982875846979790104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈2 / (1 + A002262 n : ℚ) * ((SequenceMachineLib.triUp a n : ℤ) : ℚ) + ((SequenceMachineLib.triUpLeft a n : ℤ) : ℚ)⌉

end

end A048483.P982875846979790104

namespace A048483

/-- `ceil(2/(1+A002262(n))*T(n-1,k)+T(n-1,k-1))` -/
def P982875846979790104.Spec : Prop :=
  ∀ n, P982875846979790104.a n = A048483 n

end A048483

/-! ## A048483.P15355820841660739898

`A002260(n+1)*A130321(n)-col(n)`
-/

namespace A048483.P15355820841660739898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A130321 n - (SequenceMachineLib.triCol n : ℤ)

end

end A048483.P15355820841660739898

namespace A048483

/-- `A002260(n+1)*A130321(n)-col(n)` -/
def P15355820841660739898.Spec : Prop :=
  ∀ n, P15355820841660739898.a n = A048483 n

end A048483

/-! ## A048483.P2760044418831201233

`A209274(n+1)-A000096(A002262(n))`
-/

namespace A048483.P2760044418831201233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209274 (n + 1) - A000096 (A002262 n).toNat

end

end A048483.P2760044418831201233

namespace A048483

/-- `A209274(n+1)-A000096(A002262(n))` -/
def P2760044418831201233.Spec : Prop :=
  ∀ n, P2760044418831201233.a n = A048483 n

end A048483

/-! ## A048483.P4078213338101920587

`A000225(A025581(n))*A002260(n+1)+1`
-/

namespace A048483.P4078213338101920587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A025581 n).toNat * A002260 (n + 1) + 1

end

end A048483.P4078213338101920587

namespace A048483

/-- `A000225(A025581(n))*A002260(n+1)+1` -/
def P4078213338101920587.Spec : Prop :=
  ∀ n, P4078213338101920587.a n = A048483 n

end A048483

/-! ## A048483.P16892615221856382219

`A002260(n+1)*A130321(n)-A002262(n)`
-/

namespace A048483.P16892615221856382219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A130321 n - A002262 n

end

end A048483.P16892615221856382219

namespace A048483

/-- `A002260(n+1)*A130321(n)-A002262(n)` -/
def P16892615221856382219.Spec : Prop :=
  ∀ n, P16892615221856382219.a n = A048483 n

end A048483

/-! ## A048483.P5285794469840772654

`A002262(n+1)*A130330(n+1)+1`
-/

namespace A048483.P5285794469840772654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (n + 1) * A130330 (n + 1) + 1

end

end A048483.P5285794469840772654

namespace A048483

/-- `A002262(n+1)*A130330(n+1)+1` -/
def P5285794469840772654.Spec : Prop :=
  ∀ n, P5285794469840772654.a n = A048483 n

end A048483

/-! ## A048483.P14804559465792040167

`A130128(A038722(n+1))-A002262(n)`
-/

namespace A048483.P14804559465792040167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130128 (A038722 (n + 1)).toNat - A002262 n

end

end A048483.P14804559465792040167

namespace A048483

/-- `A130128(A038722(n+1))-A002262(n)` -/
def P14804559465792040167.Spec : Prop :=
  ∀ n, P14804559465792040167.a n = A048483 n

end A048483

/-! ## A048483.P1190638765798593297

`A130128(A038722(n+1))-log2(A059268(n))`
-/

namespace A048483.P1190638765798593297
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A130128 (A038722 (n + 1)).toNat : ℝ) - Real.logb 2 (A059268 n : ℝ)

end

end A048483.P1190638765798593297

namespace A048483

/-- `A130128(A038722(n+1))-log2(A059268(n))` -/
def P1190638765798593297.Spec : Prop :=
  ∀ n, P1190638765798593297.a n = (A048483 n : ℝ)

end A048483

/-! ## A048483.P171271191077363667

`A130321(n)+A001065(A130321(n))*A002262(n)`
-/

namespace A048483.P171271191077363667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n + A001065 (A130321 n).toNat * A002262 n

end

end A048483.P171271191077363667

namespace A048483

/-- `A130321(n)+A001065(A130321(n))*A002262(n)` -/
def P171271191077363667.Spec : Prop :=
  ∀ n, P171271191077363667.a n = A048483 n

end A048483

/-!
# A048484: a(n) = abs(floor(n/2) - A048299(n)).

The programs for A048484, there is no canonical definition to state claims against.
-/

/-! ## A048484.P492846013573139650

`floor((n+1)/2)-A048299(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048484.P492846013573139650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋ - A048299 (n + 1)

end

end A048484.P492846013573139650

/-! ## A048484.P1209118085427206865

`abs(floor((n+1)/2)-A048299(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048484.P1209118085427206865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊(n + 1 : ℚ) / 2⌋ - A048299 (n + 1)|

end

end A048484.P1209118085427206865

/-! ## A048484.P461149332689174335

`ceil(n/2-A048299(n+1))`
-/

namespace A048484.P461149332689174335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2 - (A048299 (n + 1) : ℚ)⌉

end

end A048484.P461149332689174335

/-! ## A048484.P15423830738973052193

`A080513(n)-(A048299(n+1)+1)`
-/

namespace A048484.P15423830738973052193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 n - (A048299 (n + 1) + 1)

end

end A048484.P15423830738973052193

/-! ## A048484.P2951788249482393692

`n+1-(A048299(n+1)+A008619(n))`
-/

namespace A048484.P2951788249482393692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (A048299 (n + 1) + A008619 n)

end

end A048484.P2951788249482393692

/-!
# A048485: a(n) = floor(n/2) - A048475(n).

The programs for A048485, there is no canonical definition to state claims against.
-/

/-! ## A048485.P9429522972684377019

`floor((n+1)/2)-A048475(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048485.P9429522972684377019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋ - A048475 (n + 1)

end

end A048485.P9429522972684377019

/-! ## A048485.P8664252253460662468

`A000217(n)-(A007590(n)+A048475(n+1))`
-/

namespace A048485.P8664252253460662468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n - (A007590 n + A048475 (n + 1))

end

end A048485.P8664252253460662468

/-! ## A048485.P9655318443241585543

`A008619(n)-(A059841(n)+A048475(n+1))`
-/

namespace A048485.P9655318443241585543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n - (A059841 n + A048475 (n + 1))

end

end A048485.P9655318443241585543

/-!
# A048486: Values of k for which the earliest maximal value of A001221(C(k,j)) is j = floor(k/2).

The programs for A048486, there is no canonical definition to state claims against.
-/

/-! ## A048486.P16738371320819073823

`record[gcd(n+1, A048484(n+1))]`
-/

namespace A048486.P16738371320819073823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A048484 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048486.P16738371320819073823

/-! ## A048486.P13252577529812862482

`eq[A048299(n+1), A110654(n)]+1`
-/

namespace A048486.P13252577529812862482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048299 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A048486.P13252577529812862482

/-! ## A048486.P5632533390734272486

`eq[A048299(A123108(2*n)), A123108(n)]`
-/

namespace A048486.P5632533390734272486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048299 (A123108 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048486.P5632533390734272486

/-! ## A048486.P2777413851237555391

`eq[A048299(A000007(n)+n), A123108(n)]`
-/

namespace A048486.P2777413851237555391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048299 (A000007 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A048486.P2777413851237555391

/-! ## A048486.P171298458935123539

`eq[A048484(n+1), A324824(A048484(n+1)+1)]+1`
-/

namespace A048486.P171298458935123539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048484 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324824 (A048484 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A048486.P171298458935123539

/-!
# A048487: a(n) = T(4,n), array T given by A048483.

The programs for A048487, the canonical program `A048487.P12792762817219359153` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048487 has offset 0).

The definition of A048487 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048487.P12792762817219359153

`5*2^n-4`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048487

/-- `5*2^n-4` -/
def P12792762817219359153.Spec : Prop :=
  ∀ n, P12792762817219359153.a n = A048487 n

theorem P12792762817219359153.correct : P12792762817219359153.Spec := by
  intro n
  simp only [A048487]

end A048487

/-! ## A048487.P3882246504381298800

`ogf((1+3x)/(1-3x+2x^2))`
-/

namespace A048487.P3882246504381298800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -3, 2] n

end

end A048487.P3882246504381298800

namespace A048487

/-- `ogf((1+3x)/(1-3x+2x^2))` -/
def P3882246504381298800.Spec : Prop :=
  ∀ n, P3882246504381298800.a n = A048487 n

/-- Found by the tactic `generating_function`. -/
theorem P3882246504381298800.correct : P3882246504381298800.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048487, Nat.add_sub_cancel, A048487.P3882246504381298800.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048487

/-! ## A048487.P15003595361087625864

`2*a(n-1)+4` with `a(0)=1`
-/

namespace A048487.P15003595361087625864
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 4

end

end A048487.P15003595361087625864

namespace A048487

/-- `2*a(n-1)+4` -/
def P15003595361087625864.Spec : Prop :=
  ∀ n, (P15003595361087625864.a n : ℤ) = A048487 n

/-- Found by the tactic `recursion_induction`. -/
theorem P15003595361087625864.correct : P15003595361087625864.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048487, Nat.add_sub_cancel, A048487.P15003595361087625864.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048487, Nat.add_sub_cancel, A048487.P15003595361087625864.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048487

/-! ## A048487.P6378430897968919572

`A123208(2*n)`
-/

namespace A048487.P6378430897968919572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123208 (2 * n)

end

end A048487.P6378430897968919572

namespace A048487

/-- `A123208(2*n)` -/
def P6378430897968919572.Spec : Prop :=
  ∀ n, P6378430897968919572.a n = A048487 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6378430897968919572.correct : P6378430897968919572.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048487] [A048487.P6378430897968919572.a, A048487.P12792762817219359153.a] [A123208, A123208.P7410047828164580163.a]

end A048487

/-! ## A048487.P10116452036377760715

`abs(4-lcm(5, 2^n))`
-/

namespace A048487.P10116452036377760715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 - (Nat.lcm 5 (2 ^ n) : ℤ)|

end

end A048487.P10116452036377760715

namespace A048487

/-- `abs(4-lcm(5, 2^n))` -/
def P10116452036377760715.Spec : Prop :=
  ∀ n, P10116452036377760715.a n = A048487 n

end A048487

/-! ## A048487.P1830267057776282900

`2*(2+a(n-1))` with `a(0)=1`
-/

namespace A048487.P1830267057776282900
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (2 + a (n - 1))

end

end A048487.P1830267057776282900

namespace A048487

/-- `2*(2+a(n-1))` -/
def P1830267057776282900.Spec : Prop :=
  ∀ n, (P1830267057776282900.a n : ℤ) = A048487 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1830267057776282900.correct : P1830267057776282900.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048487, Nat.add_sub_cancel, A048487.P1830267057776282900.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048487, Nat.add_sub_cancel, A048487.P1830267057776282900.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048487

/-! ## A048487.P18178364280551131687

`∑[2*a(n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A048487.P18178364280551131687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048487.P18178364280551131687

namespace A048487

/-- `∑[2*a(n-1)]` -/
def P18178364280551131687.Spec : Prop :=
  ∀ n, (P18178364280551131687.a n : ℤ) = A048487 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18178364280551131687.correct : P18178364280551131687.Spec := by
  sequence_tactic Tactics.keepers_merged [A048487] [A048487.P18178364280551131687.f1, A048487.P18178364280551131687.a, A048487.P12792762817219359153.a] []

end A048487

/-! ## A048487.P1244662323926190227

`6-2*(1-a(n-1))` with `a(0)=1`
-/

namespace A048487.P1244662323926190227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 - 2 * (1 - a (n - 1))

end

end A048487.P1244662323926190227

namespace A048487

/-- `6-2*(1-a(n-1))` -/
def P1244662323926190227.Spec : Prop :=
  ∀ n, P1244662323926190227.a n = A048487 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1244662323926190227.correct : P1244662323926190227.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048487, Nat.add_sub_cancel, A048487.P1244662323926190227.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048487, Nat.add_sub_cancel, A048487.P1244662323926190227.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048487

/-! ## A048487.P17952857099450542357

`4+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A048487.P17952857099450542357
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  4 + (a (n - 1) + a (n - 1))

end

end A048487.P17952857099450542357

namespace A048487

/-- `4+a(n-1)+a(n-1)` -/
def P17952857099450542357.Spec : Prop :=
  ∀ n, (P17952857099450542357.a n : ℤ) = A048487 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17952857099450542357.correct : P17952857099450542357.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048487, Nat.add_sub_cancel, A048487.P17952857099450542357.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048487, Nat.add_sub_cancel, A048487.P17952857099450542357.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048487

/-! ## A048487.P2434285411948855551

`4-a(n-1)/(1/2-1)` with `a(0)=1`
-/

namespace A048487.P2434285411948855551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  4 - a (n - 1) / ((1 : ℚ) / 2 - 1)

end

end A048487.P2434285411948855551

namespace A048487

/-- `4-a(n-1)/(1/2-1)` -/
def P2434285411948855551.Spec : Prop :=
  ∀ n, P2434285411948855551.a n = (A048487 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2434285411948855551.correct : P2434285411948855551.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048487, Nat.add_sub_cancel, A048487.P2434285411948855551.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048487, Nat.add_sub_cancel, A048487.P2434285411948855551.a, A048487.P12792762817219359153.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048487

/-! ## A048487.P3095240580738694234

`∑[A146523(n)]`
-/

namespace A048487.P3095240580738694234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146523 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048487.P3095240580738694234

namespace A048487

/-- `∑[A146523(n)]` -/
def P3095240580738694234.Spec : Prop :=
  ∀ n, P3095240580738694234.a n = A048487 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3095240580738694234.correct : P3095240580738694234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048487] [A048487.P3095240580738694234.f1, A048487.P3095240580738694234.a, A048487.P12792762817219359153.a] [A146523, A146523.P4113601937970053729.a]

end A048487

/-! ## A048487.P11276331732650105292

`A268896(3*n)`
-/

namespace A048487.P11276331732650105292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268896 (3 * n)

end

end A048487.P11276331732650105292

namespace A048487

/-- `A268896(3*n)` -/
def P11276331732650105292.Spec : Prop :=
  ∀ n, P11276331732650105292.a n = A048487 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11276331732650105292.correct : P11276331732650105292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048487] [A048487.P11276331732650105292.a, A048487.P12792762817219359153.a] [A268896, A268896.P17804772452590196860.a]

end A048487

/-! ## A048487.P16310488064676870785

`A238549(Δ[n²])`
-/

namespace A048487.P16310488064676870785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238549 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A048487.P16310488064676870785

namespace A048487

/-- `A238549(Δ[n²])` -/
def P16310488064676870785.Spec : Prop :=
  ∀ n, P16310488064676870785.a n = A048487 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16310488064676870785.correct : P16310488064676870785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048487] [A048487.P16310488064676870785.f1, A048487.P16310488064676870785.a, A048487.P12792762817219359153.a] [A238549, A238549.P4049361369938499386.a]

end A048487

/-! ## A048487.P11869409267080532863

`∑[A029749(3*n)]`
-/

namespace A048487.P11869409267080532863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048487.P11869409267080532863

namespace A048487

/-- `∑[A029749(3*n)]` -/
def P11869409267080532863.Spec : Prop :=
  ∀ n, P11869409267080532863.a n = A048487 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11869409267080532863.correct : P11869409267080532863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048487] [A048487.P11869409267080532863.f1, A048487.P11869409267080532863.a, A048487.P12792762817219359153.a] [A029749, A029749.P3177627627170957820.a]

end A048487

/-! ## A048487.P15979868935515786959

`A200678(A016813(n))`
-/

namespace A048487.P15979868935515786959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200678 (A016813 n).toNat

end

end A048487.P15979868935515786959

namespace A048487

/-- `A200678(A016813(n))` -/
def P15979868935515786959.Spec : Prop :=
  ∀ n, P15979868935515786959.a n = A048487 n

end A048487

/-! ## A048487.P13956563333535884860

`A270810(A065475(n+1))`
-/

namespace A048487.P13956563333535884860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270810 (A065475 (n + 1)).toNat

end

end A048487.P13956563333535884860

namespace A048487

/-- `A270810(A065475(n+1))` -/
def P13956563333535884860.Spec : Prop :=
  ∀ n, P13956563333535884860.a n = A048487 n

end A048487

/-! ## A048487.P11405860840204819242

`∩[A123208(n), A270810(n)]`
-/

namespace A048487.P11405860840204819242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123208 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270810 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048487.P11405860840204819242

namespace A048487

/-- `∩[A123208(n), A270810(n)]` -/
def P11405860840204819242.Spec : Prop :=
  ∀ n, (P11405860840204819242.a n : ℤ) = A048487 n

end A048487

/-! ## A048487.P17118749240032719117

`∩[A268896(n), A270810(n)]`
-/

namespace A048487.P17118749240032719117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268896 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270810 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A048487.P17118749240032719117

namespace A048487

/-- `∩[A268896(n), A270810(n)]` -/
def P17118749240032719117.Spec : Prop :=
  ∀ n, (P17118749240032719117.a n : ℤ) = A048487 n

end A048487

/-! ## A048487.P7698513922182533493

`Δ[A131064(n)]`
-/

namespace A048487.P7698513922182533493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131064 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048487.P7698513922182533493

namespace A048487

/-- `Δ[A131064(n)]` -/
def P7698513922182533493.Spec : Prop :=
  ∀ n, P7698513922182533493.a n = A048487 n

/-- Found by the tactic `unfold_references`. -/
theorem P7698513922182533493.correct : P7698513922182533493.Spec := by
  intro n
  simp only [A048487, Nat.add_sub_cancel, A048487.P7698513922182533493.f1, A048487.P7698513922182533493.a, A048487.P12792762817219359153.a, A131064, A131064.P1020797284623814673.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048487

/-! ## A048487.P16554038952554271132

`A154252(n+1)/2`
-/

namespace A048487.P16554038952554271132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A154252 (n + 1) : ℚ) / 2

end

end A048487.P16554038952554271132

namespace A048487

/-- `A154252(n+1)/2` -/
def P16554038952554271132.Spec : Prop :=
  ∀ n, P16554038952554271132.a n = (A048487 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16554038952554271132.correct : P16554038952554271132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048487] [A048487.P16554038952554271132.a, A048487.P12792762817219359153.a] [A154252, A154252.P7940482620804903077.a]

end A048487

/-!
# A048488: a(n) = 6*2^n - 5.

The programs for A048488, the canonical program `A048488.P11176368568571230835` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048488 has offset 0).

The definition of A048488 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*2^n-5` (program `A048488.P11176368568571230835`, by `A048488.P11176368568571230835.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048488.P11176368568571230835

`6*2^n-5`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048488

/-- `6*2^n-5` -/
def P11176368568571230835.Spec : Prop :=
  ∀ n, P11176368568571230835.a n = A048488 n

theorem P11176368568571230835.correct : P11176368568571230835.Spec := by
  intro n
  simp only [A048488]

end A048488

/-! ## A048488.P11725970959995220788

`ogf((1+4x)/(1-3x+2x^2))`
-/

namespace A048488.P11725970959995220788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -3, 2] n

end

end A048488.P11725970959995220788

namespace A048488

/-- `ogf((1+4x)/(1-3x+2x^2))` -/
def P11725970959995220788.Spec : Prop :=
  ∀ n, P11725970959995220788.a n = A048488 n

/-- Found by the tactic `generating_function`. -/
theorem P11725970959995220788.correct : P11725970959995220788.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048488, Nat.add_sub_cancel, A048488.P11725970959995220788.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048488

/-! ## A048488.P4856880181162143410

`2*a(n-1)+5` with `a(0)=1`
-/

namespace A048488.P4856880181162143410
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 5

end

end A048488.P4856880181162143410

namespace A048488

/-- `2*a(n-1)+5` -/
def P4856880181162143410.Spec : Prop :=
  ∀ n, (P4856880181162143410.a n : ℤ) = A048488 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4856880181162143410.correct : P4856880181162143410.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048488, Nat.add_sub_cancel, A048488.P4856880181162143410.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048488, Nat.add_sub_cancel, A048488.P4856880181162143410.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048488

/-! ## A048488.P4367776141418761794

`(3*A000918(n+2)-4)/2`
-/

namespace A048488.P4367776141418761794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A000918 (n + 2) - 4 : ℚ) / 2

end

end A048488.P4367776141418761794

namespace A048488

/-- `(3*A000918(n+2)-4)/2` -/
def P4367776141418761794.Spec : Prop :=
  ∀ n, P4367776141418761794.a n = (A048488 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4367776141418761794.correct : P4367776141418761794.Spec := by
  intro n
  simp only [A048488, Nat.add_sub_cancel, A048488.P4367776141418761794.a, A048488.P11176368568571230835.a, A000918, A000918.P14329454465793069288.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048488

/-! ## A048488.P9637392010544854408

`lcm(2, a(n-1))+5` with `a(0)=1`
-/

namespace A048488.P9637392010544854408
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (a (n - 1)) + 5

end

end A048488.P9637392010544854408

namespace A048488

/-- `lcm(2, a(n-1))+5` -/
def P9637392010544854408.Spec : Prop :=
  ∀ n, (P9637392010544854408.a n : ℤ) = A048488 n

end A048488

/-! ## A048488.P7518276746543509167

`∑[2*a(n-1)]` with `a(0)=1, a(1)=6`
-/

namespace A048488.P7518276746543509167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048488.P7518276746543509167

namespace A048488

/-- `∑[2*a(n-1)]` -/
def P7518276746543509167.Spec : Prop :=
  ∀ n, (P7518276746543509167.a n : ℤ) = A048488 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7518276746543509167.correct : P7518276746543509167.Spec := by
  sequence_tactic Tactics.keepers_merged [A048488] [A048488.P7518276746543509167.f1, A048488.P7518276746543509167.a, A048488.P11176368568571230835.a] []

end A048488

/-! ## A048488.P6172854979373966747

`abs(∑[lcm(3, 2^n)]-2)`
-/

namespace A048488.P6172854979373966747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (2 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2|

end

end A048488.P6172854979373966747

namespace A048488

/-- `abs(∑[lcm(3, 2^n)]-2)` -/
def P6172854979373966747.Spec : Prop :=
  ∀ n, P6172854979373966747.a n = A048488 n

end A048488

/-! ## A048488.P10034570974479095929

`7-2*(1-a(n-1))` with `a(0)=1`
-/

namespace A048488.P10034570974479095929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  7 - 2 * (1 - a (n - 1))

end

end A048488.P10034570974479095929

namespace A048488

/-- `7-2*(1-a(n-1))` -/
def P10034570974479095929.Spec : Prop :=
  ∀ n, P10034570974479095929.a n = A048488 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10034570974479095929.correct : P10034570974479095929.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048488, Nat.add_sub_cancel, A048488.P10034570974479095929.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048488, Nat.add_sub_cancel, A048488.P10034570974479095929.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048488

/-! ## A048488.P5808820605426100652

`∑[2^n*3%(2*(n+1))]`
-/

namespace A048488.P5808820605426100652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (3 % (2 * (n + 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048488.P5808820605426100652

namespace A048488

/-- `∑[2^n*3%(2*(n+1))]` -/
def P5808820605426100652.Spec : Prop :=
  ∀ n, (P5808820605426100652.a n : ℤ) = A048488 n

end A048488

/-! ## A048488.P10734526046595356372

`a(n-1)/(1-1/2)+5` with `a(0)=1`
-/

namespace A048488.P10734526046595356372
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / (1 - (1 : ℚ) / 2) + 5

end

end A048488.P10734526046595356372

namespace A048488

/-- `a(n-1)/(1-1/2)+5` -/
def P10734526046595356372.Spec : Prop :=
  ∀ n, P10734526046595356372.a n = (A048488 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10734526046595356372.correct : P10734526046595356372.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048488, Nat.add_sub_cancel, A048488.P10734526046595356372.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048488, Nat.add_sub_cancel, A048488.P10734526046595356372.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048488

/-! ## A048488.P11487960115172749697

`5-a(n-1)/(1/2-1)` with `a(0)=1`
-/

namespace A048488.P11487960115172749697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  5 - a (n - 1) / ((1 : ℚ) / 2 - 1)

end

end A048488.P11487960115172749697

namespace A048488

/-- `5-a(n-1)/(1/2-1)` -/
def P11487960115172749697.Spec : Prop :=
  ∀ n, P11487960115172749697.a n = (A048488 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11487960115172749697.correct : P11487960115172749697.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048488, Nat.add_sub_cancel, A048488.P11487960115172749697.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048488, Nat.add_sub_cancel, A048488.P11487960115172749697.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048488

/-! ## A048488.P1746556512180857183

`abs(a(n-1)+a(n-1)+5)` with `a(0)=1`
-/

namespace A048488.P1746556512180857183
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 5)

end

end A048488.P1746556512180857183

namespace A048488

/-- `abs(a(n-1)+a(n-1)+5)` -/
def P1746556512180857183.Spec : Prop :=
  ∀ n, (P1746556512180857183.a n : ℤ) = A048488 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1746556512180857183.correct : P1746556512180857183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048488, Nat.add_sub_cancel, A048488.P1746556512180857183.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048488, Nat.add_sub_cancel, A048488.P1746556512180857183.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048488

/-! ## A048488.P2494812773835246692

`floor(a(n-1)+a(n-1)+5)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A048488.P2494812773835246692
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 5)

end

end A048488.P2494812773835246692

namespace A048488

/-- `floor(a(n-1)+a(n-1)+5)` -/
def P2494812773835246692.Spec : Prop :=
  ∀ n, (P2494812773835246692.a n : ℤ) = A048488 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2494812773835246692.correct : P2494812773835246692.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048488, Nat.add_sub_cancel, A048488.P2494812773835246692.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048488, Nat.add_sub_cancel, A048488.P2494812773835246692.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048488

/-! ## A048488.P10718436011497522766

`ceil(a(n-1)+a(n-1)+5)` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A048488.P10718436011497522766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 5)

end

end A048488.P10718436011497522766

namespace A048488

/-- `ceil(a(n-1)+a(n-1)+5)` -/
def P10718436011497522766.Spec : Prop :=
  ∀ n, (P10718436011497522766.a n : ℤ) = A048488 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10718436011497522766.correct : P10718436011497522766.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048488, Nat.add_sub_cancel, A048488.P10718436011497522766.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048488, Nat.add_sub_cancel, A048488.P10718436011497522766.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048488

/-! ## A048488.P3018974588965133762

`round(a(n-1)+a(n-1)+5)` with `a(0)=1`

`round` is left out, it is the identity on integers.
-/

namespace A048488.P3018974588965133762
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 5)

end

end A048488.P3018974588965133762

namespace A048488

/-- `round(a(n-1)+a(n-1)+5)` -/
def P3018974588965133762.Spec : Prop :=
  ∀ n, (P3018974588965133762.a n : ℤ) = A048488 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3018974588965133762.correct : P3018974588965133762.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048488, Nat.add_sub_cancel, A048488.P3018974588965133762.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048488, Nat.add_sub_cancel, A048488.P3018974588965133762.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048488

/-! ## A048488.P16676631414191784744

`or(1, a(n-1)+a(n-1)+4)` with `a(0)=1`
-/

namespace A048488.P16676631414191784744
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (a (n - 1) + (a (n - 1) + 4))

end

end A048488.P16676631414191784744

namespace A048488

/-- `or(1, a(n-1)+a(n-1)+4)` -/
def P16676631414191784744.Spec : Prop :=
  ∀ n, (P16676631414191784744.a n : ℤ) = A048488 n

end A048488

/-! ## A048488.P6927975412926565286

`a(n-1)+2^(n+1)+2^n` with `a(0)=1`
-/

namespace A048488.P6927975412926565286
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 ^ (n + 1) + 2 ^ n

end

end A048488.P6927975412926565286

namespace A048488

/-- `a(n-1)+2^(n+1)+2^n` -/
def P6927975412926565286.Spec : Prop :=
  ∀ n, (P6927975412926565286.a n : ℤ) = A048488 n

/-- Found by the tactic `recursion_induction`. -/
theorem P6927975412926565286.correct : P6927975412926565286.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048488, Nat.add_sub_cancel, A048488.P6927975412926565286.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048488, Nat.add_sub_cancel, A048488.P6927975412926565286.a, A048488.P11176368568571230835.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048488

/-! ## A048488.P12194840099898820580

`A079360(2*n)`
-/

namespace A048488.P12194840099898820580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079360 (2 * n)

end

end A048488.P12194840099898820580

namespace A048488

/-- `A079360(2*n)` -/
def P12194840099898820580.Spec : Prop :=
  ∀ n, P12194840099898820580.a n = A048488 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12194840099898820580.correct : P12194840099898820580.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048488] [A048488.P12194840099898820580.a, A048488.P11176368568571230835.a] [A079360, A079360.P8254351751828332288.a]

end A048488

/-! ## A048488.P11540931341025113656

`∑[A082505(n+1)]`
-/

namespace A048488.P11540931341025113656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048488.P11540931341025113656

namespace A048488

/-- `∑[A082505(n+1)]` -/
def P11540931341025113656.Spec : Prop :=
  ∀ n, P11540931341025113656.a n = A048488 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11540931341025113656.correct : P11540931341025113656.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048488] [A048488.P11540931341025113656.f1, A048488.P11540931341025113656.a, A048488.P11176368568571230835.a] [A082505, A082505.P9746330865414232677.a]

end A048488

/-! ## A048488.P5365473976351602505

`∑[A072946(2*n)]`
-/

namespace A048488.P5365473976351602505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072946 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048488.P5365473976351602505

namespace A048488

/-- `∑[A072946(2*n)]` -/
def P5365473976351602505.Spec : Prop :=
  ∀ n, P5365473976351602505.a n = A048488 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5365473976351602505.correct : P5365473976351602505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048488] [A048488.P5365473976351602505.f1, A048488.P5365473976351602505.a, A048488.P11176368568571230835.a] [A072946, A072946.P5008411836977411716.a]

end A048488

/-!
# A048489: a(n) = 7*2^n - 6.

The programs for A048489, the canonical program `A048489.P11253217557276495286` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048489 has offset 0).

The definition of A048489 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*2^n-6` (program `A048489.P11253217557276495286`, by `A048489.P11253217557276495286.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048489.P11253217557276495286

`7*2^n-6`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048489

/-- `7*2^n-6` -/
def P11253217557276495286.Spec : Prop :=
  ∀ n, P11253217557276495286.a n = A048489 n

theorem P11253217557276495286.correct : P11253217557276495286.Spec := by
  intro n
  simp only [A048489]

end A048489

/-! ## A048489.P3075890479422696933

`ogf((1+5x)/(1-3x+2x^2))`
-/

namespace A048489.P3075890479422696933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5] [1, -3, 2] n

end

end A048489.P3075890479422696933

namespace A048489

/-- `ogf((1+5x)/(1-3x+2x^2))` -/
def P3075890479422696933.Spec : Prop :=
  ∀ n, P3075890479422696933.a n = A048489 n

/-- Found by the tactic `generating_function`. -/
theorem P3075890479422696933.correct : P3075890479422696933.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048489, Nat.add_sub_cancel, A048489.P3075890479422696933.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048489

/-! ## A048489.P13583009770982714556

`2*a(n-1)+6` with `a(0)=1`
-/

namespace A048489.P13583009770982714556
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 6

end

end A048489.P13583009770982714556

namespace A048489

/-- `2*a(n-1)+6` -/
def P13583009770982714556.Spec : Prop :=
  ∀ n, (P13583009770982714556.a n : ℤ) = A048489 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13583009770982714556.correct : P13583009770982714556.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048489, Nat.add_sub_cancel, A048489.P13583009770982714556.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048489, Nat.add_sub_cancel, A048489.P13583009770982714556.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048489

/-! ## A048489.P6030293451992988552

`A063757(2*n)`
-/

namespace A048489.P6030293451992988552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063757 (2 * n)

end

end A048489.P6030293451992988552

namespace A048489

/-- `A063757(2*n)` -/
def P6030293451992988552.Spec : Prop :=
  ∀ n, P6030293451992988552.a n = A048489 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6030293451992988552.correct : P6030293451992988552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048489] [A048489.P6030293451992988552.a, A048489.P11253217557276495286.a] [A063757, A063757.P10025757676693359246.a]

end A048489

/-! ## A048489.P4001052613653341815

`2*(3+a(n-1))` with `a(0)=1`
-/

namespace A048489.P4001052613653341815
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (3 + a (n - 1))

end

end A048489.P4001052613653341815

namespace A048489

/-- `2*(3+a(n-1))` -/
def P4001052613653341815.Spec : Prop :=
  ∀ n, (P4001052613653341815.a n : ℤ) = A048489 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4001052613653341815.correct : P4001052613653341815.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048489, Nat.add_sub_cancel, A048489.P4001052613653341815.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048489, Nat.add_sub_cancel, A048489.P4001052613653341815.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048489

/-! ## A048489.P2871902258877481954

`∑[2*a(n-1)]` with `a(0)=1, a(1)=7`
-/

namespace A048489.P2871902258877481954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048489.P2871902258877481954

namespace A048489

/-- `∑[2*a(n-1)]` -/
def P2871902258877481954.Spec : Prop :=
  ∀ n, (P2871902258877481954.a n : ℤ) = A048489 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2871902258877481954.correct : P2871902258877481954.Spec := by
  sequence_tactic Tactics.keepers_merged [A048489] [A048489.P2871902258877481954.f1, A048489.P2871902258877481954.a, A048489.P11253217557276495286.a] []

end A048489

/-! ## A048489.P14247927766095610787

`lcm(2, a(n-1)+3)` with `a(0)=1, a(1)=8`
-/

namespace A048489.P14247927766095610787
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n a =>
  Nat.lcm 2 (a (n - 1) + 3)

end

end A048489.P14247927766095610787

namespace A048489

/-- `lcm(2, a(n-1)+3)` -/
def P14247927766095610787.Spec : Prop :=
  ∀ n, (P14247927766095610787.a n : ℤ) = A048489 n

end A048489

/-! ## A048489.P2972806826900099197

`8-2*(1-a(n-1))` with `a(0)=1`
-/

namespace A048489.P2972806826900099197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  8 - 2 * (1 - a (n - 1))

end

end A048489.P2972806826900099197

namespace A048489

/-- `8-2*(1-a(n-1))` -/
def P2972806826900099197.Spec : Prop :=
  ∀ n, P2972806826900099197.a n = A048489 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2972806826900099197.correct : P2972806826900099197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048489, Nat.add_sub_cancel, A048489.P2972806826900099197.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048489, Nat.add_sub_cancel, A048489.P2972806826900099197.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048489

/-! ## A048489.P112258094908515587

`∑[a(n-1)+a(n-1)]` with `a(0)=1, a(1)=7`
-/

namespace A048489.P112258094908515587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  f1 (n - 1) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048489.P112258094908515587

namespace A048489

/-- `∑[a(n-1)+a(n-1)]` -/
def P112258094908515587.Spec : Prop :=
  ∀ n, (P112258094908515587.a n : ℤ) = A048489 n

/-- Found by the tactic `keepers_merged`. -/
theorem P112258094908515587.correct : P112258094908515587.Spec := by
  sequence_tactic Tactics.keepers_merged [A048489] [A048489.P112258094908515587.f1, A048489.P112258094908515587.a, A048489.P11253217557276495286.a] []

end A048489

/-! ## A048489.P15912788164662474515

`(a(n-1)+3)/(1-1/2)` with `a(0)=1`
-/

namespace A048489.P15912788164662474515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + 3) / (1 - (1 : ℚ) / 2)

end

end A048489.P15912788164662474515

namespace A048489

/-- `(a(n-1)+3)/(1-1/2)` -/
def P15912788164662474515.Spec : Prop :=
  ∀ n, P15912788164662474515.a n = (A048489 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15912788164662474515.correct : P15912788164662474515.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048489, Nat.add_sub_cancel, A048489.P15912788164662474515.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048489, Nat.add_sub_cancel, A048489.P15912788164662474515.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048489

/-! ## A048489.P3426391946395885213

`floor(a(n-1)+a(n-1)+6)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A048489.P3426391946395885213
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 6)

end

end A048489.P3426391946395885213

namespace A048489

/-- `floor(a(n-1)+a(n-1)+6)` -/
def P3426391946395885213.Spec : Prop :=
  ∀ n, (P3426391946395885213.a n : ℤ) = A048489 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3426391946395885213.correct : P3426391946395885213.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048489, Nat.add_sub_cancel, A048489.P3426391946395885213.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048489, Nat.add_sub_cancel, A048489.P3426391946395885213.a, A048489.P11253217557276495286.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048489

/-! ## A048489.P16482252104371696344

`∑[A135092(n)]`
-/

namespace A048489.P16482252104371696344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135092 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048489.P16482252104371696344

namespace A048489

/-- `∑[A135092(n)]` -/
def P16482252104371696344.Spec : Prop :=
  ∀ n, P16482252104371696344.a n = A048489 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16482252104371696344.correct : P16482252104371696344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048489] [A048489.P16482252104371696344.f1, A048489.P16482252104371696344.a, A048489.P11253217557276495286.a] [A135092, A135092.P17755858082793932819.a]

end A048489

/-! ## A048489.P10115600289863996009

`A220753(2*n)`
-/

namespace A048489.P10115600289863996009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220753 (2 * n)

end

end A048489.P10115600289863996009

namespace A048489

/-- `A220753(2*n)` -/
def P10115600289863996009.Spec : Prop :=
  ∀ n, P10115600289863996009.a n = A048489 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10115600289863996009.correct : P10115600289863996009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048489] [A048489.P10115600289863996009.a, A048489.P11253217557276495286.a] [A220753, A220753.P17164166992255779045.a]

end A048489

/-! ## A048489.P13529073679015008649

`record[∑[A063759(n)]/A010685(n)]`
-/

namespace A048489.P13529073679015008649
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / (A010685 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048489.P13529073679015008649

namespace A048489

/-- `record[∑[A063759(n)]/A010685(n)]` -/
def P13529073679015008649.Spec : Prop :=
  ∀ n, P13529073679015008649.a n = (A048489 n : ℚ)

end A048489

/-! ## A048489.P2538434746813818568

`∑[or(A082505(n+1), A082505(n))]`
-/

namespace A048489.P2538434746813818568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A082505 (n + 1)) (A082505 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048489.P2538434746813818568

namespace A048489

/-- `∑[or(A082505(n+1), A082505(n))]` -/
def P2538434746813818568.Spec : Prop :=
  ∀ n, P2538434746813818568.a n = A048489 n

end A048489

/-! ## A048489.P13330054477079242847

`Δ[A131068(n)]`
-/

namespace A048489.P13330054477079242847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131068 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A048489.P13330054477079242847

namespace A048489

/-- `Δ[A131068(n)]` -/
def P13330054477079242847.Spec : Prop :=
  ∀ n, P13330054477079242847.a n = A048489 n

/-- Found by the tactic `unfold_references`. -/
theorem P13330054477079242847.correct : P13330054477079242847.Spec := by
  intro n
  simp only [A048489, Nat.add_sub_cancel, A048489.P13330054477079242847.f1, A048489.P13330054477079242847.a, A048489.P11253217557276495286.a, A131068, A131068.P10384673899537543651.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048489

/-! ## A048489.P10403359883988488353

`(A173873(n+1)+1)/2`
-/

namespace A048489.P10403359883988488353
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173873 (n + 1) + 1 : ℚ) / 2

end

end A048489.P10403359883988488353

namespace A048489

/-- `(A173873(n+1)+1)/2` -/
def P10403359883988488353.Spec : Prop :=
  ∀ n, P10403359883988488353.a n = (A048489 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10403359883988488353.correct : P10403359883988488353.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048489] [A048489.P10403359883988488353.a, A048489.P11253217557276495286.a] [A173873, A173873.P7416192542268757021.a]

end A048489

/-! ## A048489.P16979740444087582801

`A159741(n+1)%A176449(n)`
-/

namespace A048489.P16979740444087582801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A159741 (n + 1)) (A176449 n)

end

end A048489.P16979740444087582801

namespace A048489

/-- `A159741(n+1)%A176449(n)` -/
def P16979740444087582801.Spec : Prop :=
  ∀ n, P16979740444087582801.a n = A048489 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16979740444087582801.correct : P16979740444087582801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048489] [A048489.P16979740444087582801.a, A048489.P11253217557276495286.a] [A159741, A159741.P12178551765370653186.a, A176449, A176449.P17517383944047529496.a]

end A048489

/-! ## A048489.P14780674218310874516

`(A305164(n)-2)/4`
-/

namespace A048489.P14780674218310874516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A305164 n - 2 : ℚ) / 4

end

end A048489.P14780674218310874516

namespace A048489

/-- `(A305164(n)-2)/4` -/
def P14780674218310874516.Spec : Prop :=
  ∀ n, P14780674218310874516.a n = (A048489 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14780674218310874516.correct : P14780674218310874516.Spec := by
  intro n
  simp only [A048489, Nat.add_sub_cancel, A048489.P14780674218310874516.a, A048489.P11253217557276495286.a, A305164, A305164.P9426542476634233805.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A048489

/-! ## A048489.P16205229422575749690

`A175805(n)%A164285(n)`
-/

namespace A048489.P16205229422575749690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175805 n) (A164285 n)

end

end A048489.P16205229422575749690

namespace A048489

/-- `A175805(n)%A164285(n)` -/
def P16205229422575749690.Spec : Prop :=
  ∀ n, P16205229422575749690.a n = A048489 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16205229422575749690.correct : P16205229422575749690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048489] [A048489.P16205229422575749690.a, A048489.P11253217557276495286.a] [A164285, A164285.P3743901133409701877.a, A175805, A175805.P14748781579154574710.a]

end A048489

/-!
# A048490: a(n) = T(7,n), array T given by A048483.

The programs for A048490, the canonical program `A048490.P10521047800746211574` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048490 has offset 0).

The definition of A048490 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048490.P10521047800746211574

`8*2^n-7`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048490

/-- `8*2^n-7` -/
def P10521047800746211574.Spec : Prop :=
  ∀ n, P10521047800746211574.a n = A048490 n

theorem P10521047800746211574.correct : P10521047800746211574.Spec := by
  intro n
  simp only [A048490]

end A048490

/-! ## A048490.P7222954641787592932

`ogf((1+6x)/(1-3x+2x^2))`
-/

namespace A048490.P7222954641787592932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6] [1, -3, 2] n

end

end A048490.P7222954641787592932

namespace A048490

/-- `ogf((1+6x)/(1-3x+2x^2))` -/
def P7222954641787592932.Spec : Prop :=
  ∀ n, P7222954641787592932.a n = A048490 n

/-- Found by the tactic `generating_function`. -/
theorem P7222954641787592932.correct : P7222954641787592932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048490, Nat.add_sub_cancel, A048490.P7222954641787592932.a, A048490.P10521047800746211574.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048490

/-! ## A048490.P10949164639246567858

`2*a(n-1)+7` with `a(0)=1`
-/

namespace A048490.P10949164639246567858
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 7

end

end A048490.P10949164639246567858

namespace A048490

/-- `2*a(n-1)+7` -/
def P10949164639246567858.Spec : Prop :=
  ∀ n, (P10949164639246567858.a n : ℤ) = A048490 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10949164639246567858.correct : P10949164639246567858.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048490, Nat.add_sub_cancel, A048490.P10949164639246567858.a, A048490.P10521047800746211574.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048490, Nat.add_sub_cancel, A048490.P10949164639246567858.a, A048490.P10521047800746211574.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048490

/-! ## A048490.P10178632301181550935

`xor(5, ∑[2^(n+2)])`
-/

namespace A048490.P10178632301181550935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 5 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A048490.P10178632301181550935

namespace A048490

/-- `xor(5, ∑[2^(n+2)])` -/
def P10178632301181550935.Spec : Prop :=
  ∀ n, (P10178632301181550935.a n : ℤ) = A048490 n

end A048490

/-! ## A048490.P11678454969319606885

`∑[record[and(2^n, -7)]]`
-/

namespace A048490.P11678454969319606885
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 ^ n : ℤ) (-7)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048490.P11678454969319606885

namespace A048490

/-- `∑[record[and(2^n, -7)]]` -/
def P11678454969319606885.Spec : Prop :=
  ∀ n, P11678454969319606885.a n = A048490 n

end A048490

/-! ## A048490.P2143798238796037004

`lcm(2, a(n-1))+7` with `a(0)=1`
-/

namespace A048490.P2143798238796037004
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (a (n - 1)) + 7

end

end A048490.P2143798238796037004

namespace A048490

/-- `lcm(2, a(n-1))+7` -/
def P2143798238796037004.Spec : Prop :=
  ∀ n, (P2143798238796037004.a n : ℤ) = A048490 n

end A048490

/-! ## A048490.P6187601248018979297

`∑[2*a(n-1)]` with `a(0)=1, a(1)=8`
-/

namespace A048490.P6187601248018979297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048490.P6187601248018979297

namespace A048490

/-- `∑[2*a(n-1)]` -/
def P6187601248018979297.Spec : Prop :=
  ∀ n, (P6187601248018979297.a n : ℤ) = A048490 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6187601248018979297.correct : P6187601248018979297.Spec := by
  sequence_tactic Tactics.keepers_merged [A048490] [A048490.P6187601248018979297.f1, A048490.P6187601248018979297.a, A048490.P10521047800746211574.a] []

end A048490

/-! ## A048490.P11198165965949813377

`abs(or(7, -2^(n+3)))`
-/

namespace A048490.P11198165965949813377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 7 (-(2 ^ (n + 3) : ℤ))|

end

end A048490.P11198165965949813377

namespace A048490

/-- `abs(or(7, -2^(n+3)))` -/
def P11198165965949813377.Spec : Prop :=
  ∀ n, P11198165965949813377.a n = A048490 n

end A048490

/-! ## A048490.P1399139825953367021

`-or(7, -2^(n+3))`
-/

namespace A048490.P1399139825953367021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 7 (-(2 ^ (n + 3) : ℤ))

end

end A048490.P1399139825953367021

namespace A048490

/-- `-or(7, -2^(n+3))` -/
def P1399139825953367021.Spec : Prop :=
  ∀ n, P1399139825953367021.a n = A048490 n

end A048490

/-! ## A048490.P2432683854907601620

`abs(xor(7, -2^(n+3)))`
-/

namespace A048490.P2432683854907601620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 7 (-(2 ^ (n + 3) : ℤ))|

end

end A048490.P2432683854907601620

namespace A048490

/-- `abs(xor(7, -2^(n+3)))` -/
def P2432683854907601620.Spec : Prop :=
  ∀ n, P2432683854907601620.a n = A048490 n

end A048490

/-! ## A048490.P17155059336204260655

`-xor(7, -2^(n+3))`
-/

namespace A048490.P17155059336204260655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor 7 (-(2 ^ (n + 3) : ℤ))

end

end A048490.P17155059336204260655

namespace A048490

/-- `-xor(7, -2^(n+3))` -/
def P17155059336204260655.Spec : Prop :=
  ∀ n, P17155059336204260655.a n = A048490 n

end A048490

/-! ## A048490.P3733029410765945446

`record[2^abs(3-n)-7]`
-/

namespace A048490.P3733029410765945446
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (|3 - (n : ℤ)| : ℤ) - 7

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048490.P3733029410765945446

namespace A048490

/-- `record[2^abs(3-n)-7]` -/
def P3733029410765945446.Spec : Prop :=
  ∀ n, P3733029410765945446.a n = (A048490 n : ℚ)

end A048490

/-! ## A048490.P18225831911759162746

`∑[2^(2%(n+2)+n)]`
-/

namespace A048490.P18225831911759162746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (2 % (n + 2) + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048490.P18225831911759162746

namespace A048490

/-- `∑[2^(2%(n+2)+n)]` -/
def P18225831911759162746.Spec : Prop :=
  ∀ n, (P18225831911759162746.a n : ℤ) = A048490 n

end A048490

/-! ## A048490.P9783654629082022557

`∑[ceil(atan(n+1))^(n+2)]`
-/

namespace A048490.P9783654629082022557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n + 1 : ℝ)⌉ ^ (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048490.P9783654629082022557

namespace A048490

/-- `∑[ceil(atan(n+1))^(n+2)]` -/
def P9783654629082022557.Spec : Prop :=
  ∀ n, P9783654629082022557.a n = A048490 n

end A048490

/-! ## A048490.P11159660482537563726

`9-2*(1-a(n-1))` with `a(0)=1`
-/

namespace A048490.P11159660482537563726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  9 - 2 * (1 - a (n - 1))

end

end A048490.P11159660482537563726

namespace A048490

/-- `9-2*(1-a(n-1))` -/
def P11159660482537563726.Spec : Prop :=
  ∀ n, P11159660482537563726.a n = A048490 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11159660482537563726.correct : P11159660482537563726.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048490, Nat.add_sub_cancel, A048490.P11159660482537563726.a, A048490.P10521047800746211574.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048490, Nat.add_sub_cancel, A048490.P11159660482537563726.a, A048490.P10521047800746211574.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048490

/-! ## A048490.P1800708534209886292

`a(n-1)+2^(n+2)` with `a(0)=1`
-/

namespace A048490.P1800708534209886292
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 ^ (n + 2)

end

end A048490.P1800708534209886292

namespace A048490

/-- `a(n-1)+2^(n+2)` -/
def P1800708534209886292.Spec : Prop :=
  ∀ n, (P1800708534209886292.a n : ℤ) = A048490 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1800708534209886292.correct : P1800708534209886292.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048490, Nat.add_sub_cancel, A048490.P1800708534209886292.a, A048490.P10521047800746211574.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048490, Nat.add_sub_cancel, A048490.P1800708534209886292.a, A048490.P10521047800746211574.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048490

/-! ## A048490.P16160716549181831377

`∑[∪[2^(n+3), (4^n)²]]`
-/

namespace A048490.P16160716549181831377
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 3)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (4 ^ n) ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048490.P16160716549181831377

namespace A048490

/-- `∑[∪[2^(n+3), (4^n)²]]` -/
def P16160716549181831377.Spec : Prop :=
  ∀ n, (P16160716549181831377.a n : ℤ) = A048490 n

end A048490

/-! ## A048490.P11430415251423144985

`a(n-1)+a(n-1)+7` with `a(0)=1`
-/

namespace A048490.P11430415251423144985
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + a (n - 1) + 7

end

end A048490.P11430415251423144985

namespace A048490

/-- `a(n-1)+a(n-1)+7` -/
def P11430415251423144985.Spec : Prop :=
  ∀ n, (P11430415251423144985.a n : ℤ) = A048490 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11430415251423144985.correct : P11430415251423144985.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048490, Nat.add_sub_cancel, A048490.P11430415251423144985.a, A048490.P10521047800746211574.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048490, Nat.add_sub_cancel, A048490.P11430415251423144985.a, A048490.P10521047800746211574.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048490

/-! ## A048490.P11555449259523911815

`∑[ceil((2*n+1)/(n+1))!^(n+2)]`
-/

namespace A048490.P11555449259523911815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ⌈(2 * n + 1 : ℚ) / (n + 1 : ℚ)⌉.toNat ^ (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048490.P11555449259523911815

namespace A048490

/-- `∑[ceil((2*n+1)/(n+1))!^(n+2)]` -/
def P11555449259523911815.Spec : Prop :=
  ∀ n, (P11555449259523911815.a n : ℤ) = A048490 n

end A048490

/-! ## A048490.P10045915482464734181

`∑[A146541(n)]`
-/

namespace A048490.P10045915482464734181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146541 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048490.P10045915482464734181

namespace A048490

/-- `∑[A146541(n)]` -/
def P10045915482464734181.Spec : Prop :=
  ∀ n, P10045915482464734181.a n = A048490 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10045915482464734181.correct : P10045915482464734181.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048490] [A048490.P10045915482464734181.f1, A048490.P10045915482464734181.a, A048490.P10521047800746211574.a] [A146541, A146541.P409439072290511295.a]

end A048490

/-!
# A048491: a(n) = T(8,n), array T given by A048483.

The programs for A048491, the canonical program `A048491.P7822580525472508904` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048491 has offset 0).

The definition of A048491 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048491.P7822580525472508904

`9*2^n-8`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048491

/-- `9*2^n-8` -/
def P7822580525472508904.Spec : Prop :=
  ∀ n, P7822580525472508904.a n = A048491 n

theorem P7822580525472508904.correct : P7822580525472508904.Spec := by
  intro n
  simp only [A048491]

end A048491

/-! ## A048491.P16476110893745162970

`ogf((1+7x)/(1-3x+2x^2))`
-/

namespace A048491.P16476110893745162970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7] [1, -3, 2] n

end

end A048491.P16476110893745162970

namespace A048491

/-- `ogf((1+7x)/(1-3x+2x^2))` -/
def P16476110893745162970.Spec : Prop :=
  ∀ n, P16476110893745162970.a n = A048491 n

/-- Found by the tactic `generating_function`. -/
theorem P16476110893745162970.correct : P16476110893745162970.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048491, Nat.add_sub_cancel, A048491.P16476110893745162970.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048491

/-! ## A048491.P14224241412606105892

`2*a(n-1)+8` with `a(0)=1`
-/

namespace A048491.P14224241412606105892
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 8

end

end A048491.P14224241412606105892

namespace A048491

/-- `2*a(n-1)+8` -/
def P14224241412606105892.Spec : Prop :=
  ∀ n, (P14224241412606105892.a n : ℤ) = A048491 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14224241412606105892.correct : P14224241412606105892.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048491, Nat.add_sub_cancel, A048491.P14224241412606105892.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048491, Nat.add_sub_cancel, A048491.P14224241412606105892.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048491

/-! ## A048491.P9114719449390867688

`abs(8-lcm(9, 2^n))`
-/

namespace A048491.P9114719449390867688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |8 - (Nat.lcm 9 (2 ^ n) : ℤ)|

end

end A048491.P9114719449390867688

namespace A048491

/-- `abs(8-lcm(9, 2^n))` -/
def P9114719449390867688.Spec : Prop :=
  ∀ n, P9114719449390867688.a n = A048491 n

end A048491

/-! ## A048491.P4564970401979713862

`2*(4+a(n-1))` with `a(0)=1`
-/

namespace A048491.P4564970401979713862
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (4 + a (n - 1))

end

end A048491.P4564970401979713862

namespace A048491

/-- `2*(4+a(n-1))` -/
def P4564970401979713862.Spec : Prop :=
  ∀ n, (P4564970401979713862.a n : ℤ) = A048491 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4564970401979713862.correct : P4564970401979713862.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048491, Nat.add_sub_cancel, A048491.P4564970401979713862.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048491, Nat.add_sub_cancel, A048491.P4564970401979713862.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048491

/-! ## A048491.P3581274631327666744

`∑[2*a(n-1)]` with `a(0)=1, a(1)=9`
-/

namespace A048491.P3581274631327666744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048491.P3581274631327666744

namespace A048491

/-- `∑[2*a(n-1)]` -/
def P3581274631327666744.Spec : Prop :=
  ∀ n, (P3581274631327666744.a n : ℤ) = A048491 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3581274631327666744.correct : P3581274631327666744.Spec := by
  sequence_tactic Tactics.keepers_merged [A048491] [A048491.P3581274631327666744.f1, A048491.P3581274631327666744.a, A048491.P7822580525472508904.a] []

end A048491

/-! ## A048491.P12856431553276285310

`10-2*(1-a(n-1))` with `a(0)=1`
-/

namespace A048491.P12856431553276285310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  10 - 2 * (1 - a (n - 1))

end

end A048491.P12856431553276285310

namespace A048491

/-- `10-2*(1-a(n-1))` -/
def P12856431553276285310.Spec : Prop :=
  ∀ n, P12856431553276285310.a n = A048491 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12856431553276285310.correct : P12856431553276285310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048491, Nat.add_sub_cancel, A048491.P12856431553276285310.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048491, Nat.add_sub_cancel, A048491.P12856431553276285310.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048491

/-! ## A048491.P16085698415112419998

`∑[a(n-1)+a(n-1)]` with `a(0)=1, a(1)=9`
-/

namespace A048491.P16085698415112419998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n f1 =>
  f1 (n - 1) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048491.P16085698415112419998

namespace A048491

/-- `∑[a(n-1)+a(n-1)]` -/
def P16085698415112419998.Spec : Prop :=
  ∀ n, (P16085698415112419998.a n : ℤ) = A048491 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16085698415112419998.correct : P16085698415112419998.Spec := by
  sequence_tactic Tactics.keepers_merged [A048491] [A048491.P16085698415112419998.f1, A048491.P16085698415112419998.a, A048491.P7822580525472508904.a] []

end A048491

/-! ## A048491.P16925932937491746338

`(a(n-1)+4)/(1-1/2)` with `a(0)=1`
-/

namespace A048491.P16925932937491746338
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + 4) / (1 - (1 : ℚ) / 2)

end

end A048491.P16925932937491746338

namespace A048491

/-- `(a(n-1)+4)/(1-1/2)` -/
def P16925932937491746338.Spec : Prop :=
  ∀ n, P16925932937491746338.a n = (A048491 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16925932937491746338.correct : P16925932937491746338.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048491, Nat.add_sub_cancel, A048491.P16925932937491746338.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048491, Nat.add_sub_cancel, A048491.P16925932937491746338.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048491

/-! ## A048491.P11884414055736764995

`floor(a(n-1)+a(n-1)+8)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A048491.P11884414055736764995
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 8)

end

end A048491.P11884414055736764995

namespace A048491

/-- `floor(a(n-1)+a(n-1)+8)` -/
def P11884414055736764995.Spec : Prop :=
  ∀ n, (P11884414055736764995.a n : ℤ) = A048491 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11884414055736764995.correct : P11884414055736764995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048491, Nat.add_sub_cancel, A048491.P11884414055736764995.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048491, Nat.add_sub_cancel, A048491.P11884414055736764995.a, A048491.P7822580525472508904.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048491

/-! ## A048491.P13573956034847602051

`A224692(2*n)`
-/

namespace A048491.P13573956034847602051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224692 (2 * n)

end

end A048491.P13573956034847602051

namespace A048491

/-- `A224692(2*n)` -/
def P13573956034847602051.Spec : Prop :=
  ∀ n, P13573956034847602051.a n = A048491 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13573956034847602051.correct : P13573956034847602051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048491] [A048491.P13573956034847602051.a, A048491.P7822580525472508904.a] [A224692, A224692.P10613662654404712952.a]

end A048491

/-! ## A048491.P12699823111713795227

`∑[A160824(2*n+3)]`
-/

namespace A048491.P12699823111713795227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160824 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048491.P12699823111713795227

namespace A048491

/-- `∑[A160824(2*n+3)]` -/
def P12699823111713795227.Spec : Prop :=
  ∀ n, P12699823111713795227.a n = A048491 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12699823111713795227.correct : P12699823111713795227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048491] [A048491.P12699823111713795227.f1, A048491.P12699823111713795227.a, A048491.P7822580525472508904.a] [A160824, A160824.P11111843052834014508.a]

end A048491

/-! ## A048491.P5562368916511390836

`abs(Δ[Δ[A122959(n+1)]])`
-/

namespace A048491.P5562368916511390836
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122959 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A048491.P5562368916511390836

namespace A048491

/-- `abs(Δ[Δ[A122959(n+1)]])` -/
def P5562368916511390836.Spec : Prop :=
  ∀ n, P5562368916511390836.a n = A048491 n

end A048491

/-! ## A048491.P14410379900144218447

`abs(7-abs(1-A005010(n)))`
-/

namespace A048491.P14410379900144218447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(7 - |1 - A005010 n|)|

end

end A048491.P14410379900144218447

namespace A048491

/-- `abs(7-abs(1-A005010(n)))` -/
def P14410379900144218447.Spec : Prop :=
  ∀ n, P14410379900144218447.a n = A048491 n

end A048491

/-! ## A048491.P396633271872937738

`A040000(n)*A053209(n)`
-/

namespace A048491.P396633271872937738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A053209 n

end

end A048491.P396633271872937738

namespace A048491

/-- `A040000(n)*A053209(n)` -/
def P396633271872937738.Spec : Prop :=
  ∀ n, P396633271872937738.a n = A048491 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P396633271872937738.correct : P396633271872937738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048491] [A048491.P396633271872937738.a, A048491.P7822580525472508904.a] [A040000, A040000.P13981935369101830614.a, A053209, A053209.P17662316802954712760.a]

end A048491

/-! ## A048491.P9688772173935923573

`A036453(n+1)*A053209(n)`
-/

namespace A048491.P9688772173935923573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A053209 n

end

end A048491.P9688772173935923573

namespace A048491

/-- `A036453(n+1)*A053209(n)` -/
def P9688772173935923573.Spec : Prop :=
  ∀ n, P9688772173935923573.a n = A048491 n

end A048491

/-! ## A048491.P9210521731533917854

`A182461(n)%A110286(n)`
-/

namespace A048491.P9210521731533917854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182461 n) (A110286 n)

end

end A048491.P9210521731533917854

namespace A048491

/-- `A182461(n)%A110286(n)` -/
def P9210521731533917854.Spec : Prop :=
  ∀ n, P9210521731533917854.a n = A048491 n

end A048491

/-! ## A048491.P14054092395588837915

`A182467(n)%A176449(n)`
-/

namespace A048491.P14054092395588837915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182467 n) (A176449 n)

end

end A048491.P14054092395588837915

namespace A048491

/-- `A182467(n)%A176449(n)` -/
def P14054092395588837915.Spec : Prop :=
  ∀ n, P14054092395588837915.a n = A048491 n

end A048491

/-! ## A048491.P5727872131973606671

`A196657(n)%A168596(n)`
-/

namespace A048491.P5727872131973606671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196657 n) (A168596 n)

end

end A048491.P5727872131973606671

namespace A048491

/-- `A196657(n)%A168596(n)` -/
def P5727872131973606671.Spec : Prop :=
  ∀ n, P5727872131973606671.a n = A048491 n

end A048491

/-! ## A048491.P275746162666457539

`A048487(n)*A053209(n)/A131051(n+1)`
-/

namespace A048491.P275746162666457539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048487 n * A053209 n : ℚ) / (A131051 (n + 1) : ℚ)

end

end A048491.P275746162666457539

namespace A048491

/-- `A048487(n)*A053209(n)/A131051(n+1)` -/
def P275746162666457539.Spec : Prop :=
  ∀ n, P275746162666457539.a n = (A048491 n : ℚ)

end A048491

/-!
# A048492: a(n) = (8*(2^n) - n^2 - 3*n - 6)/2.

The programs for A048492, the canonical program `A048492.P6116617801645238228` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048492 has offset 0).

The definition of A048492 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(8*2^n-n²-3*n-6)/2` (program `A048492.P14660346037505912182`, by `A048492.P14660346037505912182.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048492.P6116617801645238228

`a(n-1)+2^(n+1)-(n+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048492

/-- `a(n-1)+2^(n+1)-(n+1)` -/
def P6116617801645238228.Spec : Prop :=
  ∀ n, P6116617801645238228.a n = A048492 n

theorem P6116617801645238228.correct : P6116617801645238228.Spec := by
  intro n
  simp only [A048492]

end A048492

/-! ## A048492.P6102480853958357619

`ogf((1-2x+2x^2)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A048492.P6102480853958357619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2] [1, -5, 9, -7, 2] n

end

end A048492.P6102480853958357619

namespace A048492

/-- `ogf((1-2x+2x^2)/(1-5x+9x^2-7x^3+2x^4))` -/
def P6102480853958357619.Spec : Prop :=
  ∀ n, P6102480853958357619.a n = A048492 n

/-- Found by the tactic `generating_function`. -/
theorem P6102480853958357619.correct : P6102480853958357619.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048492, Nat.add_sub_cancel, A048492.P6102480853958357619.a, A048492.P6116617801645238228.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A048492

/-! ## A048492.P14660346037505912182

`(8*2^n-n²-3*n-6)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048492.P14660346037505912182
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 * 2 ^ n : ℤ) - (n ^ 2 : ℤ) - (3 * n : ℤ) - 6 : ℚ) / 2

end

end A048492.P14660346037505912182

namespace A048492

/-- `(8*2^n-n²-3*n-6)/2` -/
def P14660346037505912182.Spec : Prop :=
  ∀ n, P14660346037505912182.a n = (A048492 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14660346037505912182.correct : P14660346037505912182.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048492, Nat.add_sub_cancel, A048492.P14660346037505912182.a, A048492.P6116617801645238228.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048492, Nat.add_sub_cancel, A048492.P14660346037505912182.a, A048492.P6116617801645238228.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048492

/-! ## A048492.P13093918190800818053

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=3, a(2)=8, a(3)=20`
-/

namespace A048492.P13093918190800818053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 8, 20] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A048492.P13093918190800818053

namespace A048492

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P13093918190800818053.Spec : Prop :=
  ∀ n, P13093918190800818053.a n = A048492 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13093918190800818053.correct : P13093918190800818053.Spec := by
  sequence_tactic Tactics.keepers_merged [A048492] [A048492.P13093918190800818053.a, A048492.P6116617801645238228.a] []

end A048492

/-! ## A048492.P12244247813582782851

`∑[xor(∑[2^n], n)]`
-/

namespace A048492.P12244247813582782851
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (∑ j ∈ Finset.range (n + 1), f2 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048492.P12244247813582782851

namespace A048492

/-- `∑[xor(∑[2^n], n)]` -/
def P12244247813582782851.Spec : Prop :=
  ∀ n, (P12244247813582782851.a n : ℤ) = A048492 n

end A048492

/-! ## A048492.P13749026412169137446

`∑[∑[or(1, 2^n-1)]]`
-/

namespace A048492.P13749026412169137446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((2 ^ n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048492.P13749026412169137446

namespace A048492

/-- `∑[∑[or(1, 2^n-1)]]` -/
def P13749026412169137446.Spec : Prop :=
  ∀ n, P13749026412169137446.a n = A048492 n

end A048492

/-! ## A048492.P7938280983969496872

`∑[ogf(1/(1-3x+2x^2))]-∑[n]`
-/

namespace A048492.P7938280983969496872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, 2] n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A048492.P7938280983969496872

namespace A048492

/-- `∑[ogf(1/(1-3x+2x^2))]-∑[n]` -/
def P7938280983969496872.Spec : Prop :=
  ∀ n, P7938280983969496872.a n = A048492 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7938280983969496872.correct : P7938280983969496872.Spec := by
  sequence_tactic Tactics.keepers_merged [A048492] [A048492.P7938280983969496872.f1, A048492.P7938280983969496872.f2, A048492.P7938280983969496872.a, A048492.P6116617801645238228.a] []

end A048492

/-! ## A048492.P8097774745917815341

`∑[∑[ogf((1-2x+2x^2)/(1-3x+2x^2))]]`
-/

namespace A048492.P8097774745917815341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2] [1, -3, 2] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048492.P8097774745917815341

namespace A048492

/-- `∑[∑[ogf((1-2x+2x^2)/(1-3x+2x^2))]]` -/
def P8097774745917815341.Spec : Prop :=
  ∀ n, P8097774745917815341.a n = A048492 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8097774745917815341.correct : P8097774745917815341.Spec := by
  sequence_tactic Tactics.keepers_merged [A048492] [A048492.P8097774745917815341.f2, A048492.P8097774745917815341.f1, A048492.P8097774745917815341.a, A048492.P6116617801645238228.a] []

end A048492

/-! ## A048492.P3162153602345376825

`∑[∑[2*a(n-1)]-n]` with `a(0)=1`
-/

namespace A048492.P3162153602345376825
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048492.P3162153602345376825

namespace A048492

/-- `∑[∑[2*a(n-1)]-n]` -/
def P3162153602345376825.Spec : Prop :=
  ∀ n, P3162153602345376825.a n = A048492 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3162153602345376825.correct : P3162153602345376825.Spec := by
  sequence_tactic Tactics.keepers_merged [A048492] [A048492.P3162153602345376825.f2, A048492.P3162153602345376825.f1, A048492.P3162153602345376825.a, A048492.P6116617801645238228.a] []

end A048492

/-! ## A048492.P12470028967328226320

`-∑[or(n+1, -2^(n+1))]`
-/

namespace A048492.P12470028967328226320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 1 : ℤ) (-(2 ^ (n + 1) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A048492.P12470028967328226320

namespace A048492

/-- `-∑[or(n+1, -2^(n+1))]` -/
def P12470028967328226320.Spec : Prop :=
  ∀ n, P12470028967328226320.a n = A048492 n

end A048492

/-! ## A048492.P14113647616762688666

`C(n, 2)+2*a(n-1)+1` with `a(0)=1`
-/

namespace A048492.P14113647616762688666
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose n 2 + 2 * a (n - 1) + 1

end

end A048492.P14113647616762688666

namespace A048492

/-- `C(n, 2)+2*a(n-1)+1` -/
def P14113647616762688666.Spec : Prop :=
  ∀ n, (P14113647616762688666.a n : ℤ) = A048492 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14113647616762688666.correct : P14113647616762688666.Spec := by
  sequence_tactic Tactics.keepers_merged [A048492] [A048492.P14113647616762688666.a, A048492.P6116617801645238228.a] []

end A048492

/-! ## A048492.P10659250142053331316

`∑[∑[lcm(2, a(n-1))+1]]+1` with `a(0)=0, a(1)=2`
-/

namespace A048492.P10659250142053331316
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f2 =>
  Nat.lcm 2 (f2 (n - 1)) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A048492.P10659250142053331316

namespace A048492

/-- `∑[∑[lcm(2, a(n-1))+1]]+1` -/
def P10659250142053331316.Spec : Prop :=
  ∀ n, (P10659250142053331316.a n : ℤ) = A048492 n

end A048492

/-! ## A048492.P6086095814280710700

`∑[∑[a(n-1)+a(n-1)+1]]` with `a(0)=1, a(1)=1`
-/

namespace A048492.P6086095814280710700
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048492.P6086095814280710700

namespace A048492

/-- `∑[∑[a(n-1)+a(n-1)+1]]` -/
def P6086095814280710700.Spec : Prop :=
  ∀ n, (P6086095814280710700.a n : ℤ) = A048492 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P6086095814280710700.correct : P6086095814280710700.Spec := by
  sequence_tactic Tactics.offset_window_closers [A048492] [A048492.P6086095814280710700.f2, A048492.P6086095814280710700.f1, A048492.P6086095814280710700.a, A048492.P6116617801645238228.a] []

end A048492

/-! ## A048492.P5942857482188469418

`∑[n-(1-a(n-1)-a(n-1))]` with `a(0)=1`
-/

namespace A048492.P5942857482188469418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (n : ℤ) - (1 - f1 (n - 1) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048492.P5942857482188469418

namespace A048492

/-- `∑[n-(1-a(n-1)-a(n-1))]` -/
def P5942857482188469418.Spec : Prop :=
  ∀ n, P5942857482188469418.a n = A048492 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5942857482188469418.correct : P5942857482188469418.Spec := by
  sequence_tactic Tactics.keepers_merged [A048492] [A048492.P5942857482188469418.f1, A048492.P5942857482188469418.a, A048492.P6116617801645238228.a] []

end A048492

/-! ## A048492.P16234339814843290063

`∑[∑[A255047(n)]]`
-/

namespace A048492.P16234339814843290063
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048492.P16234339814843290063

namespace A048492

/-- `∑[∑[A255047(n)]]` -/
def P16234339814843290063.Spec : Prop :=
  ∀ n, P16234339814843290063.a n = A048492 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16234339814843290063.correct : P16234339814843290063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048492] [A048492.P16234339814843290063.f2, A048492.P16234339814843290063.f1, A048492.P16234339814843290063.a, A048492.P6116617801645238228.a] [A255047, A255047.P15151361186674472798.a]

end A048492

/-! ## A048492.P17812914390326812828

`∑[A000325(n+1)]`
-/

namespace A048492.P17812914390326812828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000325 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048492.P17812914390326812828

namespace A048492

/-- `∑[A000325(n+1)]` -/
def P17812914390326812828.Spec : Prop :=
  ∀ n, P17812914390326812828.a n = A048492 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17812914390326812828.correct : P17812914390326812828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048492] [A048492.P17812914390326812828.f1, A048492.P17812914390326812828.a, A048492.P6116617801645238228.a] [A000325, A000325.P17729744711211405807.a]

end A048492

/-! ## A048492.P16373917524433710581

`A084634(n+1)-1`
-/

namespace A048492.P16373917524433710581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084634 (n + 1) - 1

end

end A048492.P16373917524433710581

namespace A048492

/-- `A084634(n+1)-1` -/
def P16373917524433710581.Spec : Prop :=
  ∀ n, P16373917524433710581.a n = A048492 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16373917524433710581.correct : P16373917524433710581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048492] [A048492.P16373917524433710581.a, A048492.P6116617801645238228.a] [A084634, A084634.P2714212107151663742.a]

end A048492

/-! ## A048492.P5735159873402474244

`A014844(n+2)-2`
-/

namespace A048492.P5735159873402474244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014844 (n + 2) - 2

end

end A048492.P5735159873402474244

namespace A048492

/-- `A014844(n+2)-2` -/
def P5735159873402474244.Spec : Prop :=
  ∀ n, P5735159873402474244.a n = A048492 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5735159873402474244.correct : P5735159873402474244.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048492] [A048492.P5735159873402474244.a, A048492.P6116617801645238228.a] [A014844, A014844.P9751159147757894953.a]

end A048492

/-! ## A048492.P16703645132104796560

`A080522(n+2)-2`
-/

namespace A048492.P16703645132104796560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080522 (n + 2) - 2

end

end A048492.P16703645132104796560

namespace A048492

/-- `A080522(n+2)-2` -/
def P16703645132104796560.Spec : Prop :=
  ∀ n, P16703645132104796560.a n = A048492 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16703645132104796560.correct : P16703645132104796560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048492] [A048492.P16703645132104796560.a, A048492.P6116617801645238228.a] [A080522, A080522.P8175323926790393655.a]

end A048492

/-! ## A048492.P15590918831002625385

`A130104(n+1)+n`
-/

namespace A048492.P15590918831002625385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130104 (n + 1) + (n : ℤ)

end

end A048492.P15590918831002625385

namespace A048492

/-- `A130104(n+1)+n` -/
def P15590918831002625385.Spec : Prop :=
  ∀ n, P15590918831002625385.a n = A048492 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15590918831002625385.correct : P15590918831002625385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048492] [A048492.P15590918831002625385.a, A048492.P6116617801645238228.a] [A130104, A130104.P8211149211931435039.a]

end A048492

/-!
# A048493: a(n) = (n+1)*2^n - n.

The programs for A048493, the canonical program `A048493.P18254336596332643479` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048493 has offset 0).

The definition of A048493 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*2^n-n` (program `A048493.P18254336596332643479`, by `A048493.P18254336596332643479.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048493.P18254336596332643479

`(n+1)*2^n-n`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048493

/-- `(n+1)*2^n-n` -/
def P18254336596332643479.Spec : Prop :=
  ∀ n, P18254336596332643479.a n = A048493 n

theorem P18254336596332643479.correct : P18254336596332643479.Spec := by
  intro n
  simp only [A048493]

end A048493

/-! ## A048493.P4389030652429062072

`ogf((1-3x+5x^2-4x^3)/(1-6x+13x^2-12x^3+4x^4))`
-/

namespace A048493.P4389030652429062072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 5, -4] [1, -6, 13, -12, 4] n

end

end A048493.P4389030652429062072

namespace A048493

/-- `ogf((1-3x+5x^2-4x^3)/(1-6x+13x^2-12x^3+4x^4))` -/
def P4389030652429062072.Spec : Prop :=
  ∀ n, P4389030652429062072.a n = A048493 n

/-- Found by the tactic `generating_function`. -/
theorem P4389030652429062072.correct : P4389030652429062072.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048493, Nat.add_sub_cancel, A048493.P4389030652429062072.a, A048493.P18254336596332643479.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048493

/-! ## A048493.P3888618163490980531

`6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=3, a(2)=10, a(3)=29`
-/

namespace A048493.P3888618163490980531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 10, 29] fun n a =>
  6 * a (n - 1) - 13 * a (n - 2) + 12 * a (n - 3) - 4 * a (n - 4)

end

end A048493.P3888618163490980531

namespace A048493

/-- `6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` -/
def P3888618163490980531.Spec : Prop :=
  ∀ n, P3888618163490980531.a n = A048493 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3888618163490980531.correct : P3888618163490980531.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A048493, Nat.add_sub_cancel, A048493.P3888618163490980531.a, A048493.P18254336596332643479.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A048493, Nat.add_sub_cancel, A048493.P3888618163490980531.a, A048493.P18254336596332643479.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048493

/-! ## A048493.P8664444327612950048

`-xor(-(2^n*(n+1)), n)`
-/

namespace A048493.P8664444327612950048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (-(2 ^ n * (n + 1) : ℤ)) (n : ℤ)

end

end A048493.P8664444327612950048

namespace A048493

/-- `-xor(-(2^n*(n+1)), n)` -/
def P8664444327612950048.Spec : Prop :=
  ∀ n, P8664444327612950048.a n = A048493 n

end A048493

/-! ## A048493.P8224978346441714704

`record[or(1, n*2^(n-1))-n]`
-/

namespace A048493.P8224978346441714704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (SequenceMachineLib.roundAway ((n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A048493.P8224978346441714704

namespace A048493

/-- `record[or(1, n*2^(n-1))-n]` -/
def P8224978346441714704.Spec : Prop :=
  ∀ n, P8224978346441714704.a n = A048493 n

end A048493

/-! ## A048493.P13882687554065954575

`(n+1)*∑[2*a(n-1)]+1` with `a(0)=0, a(1)=1`
-/

namespace A048493.P13882687554065954575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A048493.P13882687554065954575

namespace A048493

/-- `(n+1)*∑[2*a(n-1)]+1` -/
def P13882687554065954575.Spec : Prop :=
  ∀ n, (P13882687554065954575.a n : ℤ) = A048493 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13882687554065954575.correct : P13882687554065954575.Spec := by
  sequence_tactic Tactics.keepers_merged [A048493] [A048493.P13882687554065954575.f1, A048493.P13882687554065954575.a, A048493.P18254336596332643479.a] []

end A048493

/-! ## A048493.P9891264808414137501

`∑[4*(a(n-1)-a(n-2))]-n` with `a(0)=1, a(1)=3`
-/

namespace A048493.P9891264808414137501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  4 * (f1 (n - 1) - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A048493.P9891264808414137501

namespace A048493

/-- `∑[4*(a(n-1)-a(n-2))]-n` -/
def P9891264808414137501.Spec : Prop :=
  ∀ n, P9891264808414137501.a n = A048493 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9891264808414137501.correct : P9891264808414137501.Spec := by
  sequence_tactic Tactics.keepers_merged [A048493] [A048493.P9891264808414137501.f1, A048493.P9891264808414137501.a, A048493.P18254336596332643479.a] []

end A048493

/-! ## A048493.P11703039686422856331

`4*(a(n-1)+1-a(n-2))-n` with `a(0)=1, a(1)=3`
-/

namespace A048493.P11703039686422856331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  4 * (a (n - 1) + 1 - a (n - 2)) - (n : ℤ)

end

end A048493.P11703039686422856331

namespace A048493

/-- `4*(a(n-1)+1-a(n-2))-n` -/
def P11703039686422856331.Spec : Prop :=
  ∀ n, P11703039686422856331.a n = A048493 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11703039686422856331.correct : P11703039686422856331.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048493, Nat.add_sub_cancel, A048493.P11703039686422856331.a, A048493.P18254336596332643479.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048493, Nat.add_sub_cancel, A048493.P11703039686422856331.a, A048493.P18254336596332643479.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048493

/-! ## A048493.P18326730922112975241

`n-2*((1-a(n-1))/n-a(n-1))` with `a(0)=1`
-/

namespace A048493.P18326730922112975241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℚ) - 2 * ((1 - a (n - 1)) / (n : ℚ) - a (n - 1))

end

end A048493.P18326730922112975241

namespace A048493

/-- `n-2*((1-a(n-1))/n-a(n-1))` -/
def P18326730922112975241.Spec : Prop :=
  ∀ n, P18326730922112975241.a n = (A048493 n : ℚ)

end A048493

/-! ## A048493.P15260048499641908817

`∑[abs(2-A132750(n))]`
-/

namespace A048493.P15260048499641908817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A132750 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048493.P15260048499641908817

namespace A048493

/-- `∑[abs(2-A132750(n))]` -/
def P15260048499641908817.Spec : Prop :=
  ∀ n, P15260048499641908817.a n = A048493 n

end A048493

/-! ## A048493.P6965454090294241535

`abs(n-∑[A001792(n)])`
-/

namespace A048493.P6965454090294241535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A048493.P6965454090294241535

namespace A048493

/-- `abs(n-∑[A001792(n)])` -/
def P6965454090294241535.Spec : Prop :=
  ∀ n, P6965454090294241535.a n = A048493 n

end A048493

/-! ## A048493.P582622888320748138

`∑[A339032(n)+n²]`
-/

namespace A048493.P582622888320748138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339032 n + (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048493.P582622888320748138

namespace A048493

/-- `∑[A339032(n)+n²]` -/
def P582622888320748138.Spec : Prop :=
  ∀ n, P582622888320748138.a n = A048493 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P582622888320748138.correct : P582622888320748138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048493] [A048493.P582622888320748138.f1, A048493.P582622888320748138.a, A048493.P18254336596332643479.a] [A339032, A339032.P11354904030216077510.a]

end A048493

/-! ## A048493.P18368722894425397838

`abs(n-(A087323(n)+1))`
-/

namespace A048493.P18368722894425397838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - (A087323 n + 1)|

end

end A048493.P18368722894425397838

namespace A048493

/-- `abs(n-(A087323(n)+1))` -/
def P18368722894425397838.Spec : Prop :=
  ∀ n, P18368722894425397838.a n = A048493 n

end A048493

/-! ## A048493.P15825818082187304027

`abs(n+1-A005183(n+1))`
-/

namespace A048493.P15825818082187304027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n + 1 : ℤ) - A005183 (n + 1)|

end

end A048493.P15825818082187304027

namespace A048493

/-- `abs(n+1-A005183(n+1))` -/
def P15825818082187304027.Spec : Prop :=
  ∀ n, P15825818082187304027.a n = A048493 n

end A048493

/-! ## A048493.P9645456313771311793

`∑[(n+2)*A011782(n)-1]`
-/

namespace A048493.P9645456313771311793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A011782 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048493.P9645456313771311793

namespace A048493

/-- `∑[(n+2)*A011782(n)-1]` -/
def P9645456313771311793.Spec : Prop :=
  ∀ n, P9645456313771311793.a n = A048493 n

end A048493

/-! ## A048493.P3895868965645257911

`xor(A000325(n), A036289(n))`
-/

namespace A048493.P3895868965645257911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000325 n) (A036289 n)

end

end A048493.P3895868965645257911

namespace A048493

/-- `xor(A000325(n), A036289(n))` -/
def P3895868965645257911.Spec : Prop :=
  ∀ n, P3895868965645257911.a n = A048493 n

end A048493

/-! ## A048493.P958509878277717850

`∑[A057428(n)+A001792(n)]`
-/

namespace A048493.P958509878277717850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A001792 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048493.P958509878277717850

namespace A048493

/-- `∑[A057428(n)+A001792(n)]` -/
def P958509878277717850.Spec : Prop :=
  ∀ n, P958509878277717850.a n = A048493 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P958509878277717850.correct : P958509878277717850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048493] [A048493.P958509878277717850.f1, A048493.P958509878277717850.a, A048493.P18254336596332643479.a] [A001792, A001792.P8277491211121309808.a, A057428, A057428.P8574537373872850588.a]

end A048493

/-! ## A048493.P10069543500890695346

`∑[A255047(n)+A001787(n)]`
-/

namespace A048493.P10069543500890695346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n + A001787 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048493.P10069543500890695346

namespace A048493

/-- `∑[A255047(n)+A001787(n)]` -/
def P10069543500890695346.Spec : Prop :=
  ∀ n, P10069543500890695346.a n = A048493 n

end A048493

/-! ## A048493.P2790992599536583701

`∑[A001792(n)-A057427(n)]`
-/

namespace A048493.P2790992599536583701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 n - A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048493.P2790992599536583701

namespace A048493

/-- `∑[A001792(n)-A057427(n)]` -/
def P2790992599536583701.Spec : Prop :=
  ∀ n, P2790992599536583701.a n = A048493 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2790992599536583701.correct : P2790992599536583701.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048493] [A048493.P2790992599536583701.f1, A048493.P2790992599536583701.a, A048493.P18254336596332643479.a] [A001792, A001792.P8277491211121309808.a, A057427, A057427.P17645173493419391152.a]

end A048493

/-! ## A048493.P13897889460507771914

`∑[A001792(n)-A019425(2*n)]`
-/

namespace A048493.P13897889460507771914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 n - A019425 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048493.P13897889460507771914

namespace A048493

/-- `∑[A001792(n)-A019425(2*n)]` -/
def P13897889460507771914.Spec : Prop :=
  ∀ n, P13897889460507771914.a n = A048493 n

end A048493

/-!
# A048494: Array T(k,n) read by antidiagonals: T(n,k) = 2^(n-1) * ((k+1)*n - 2k) + k + 1.

The programs for A048494, the canonical program `A048494.P4398259365061714998` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048494 has offset 0).

The definition of A048494 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A048494.P4398259365061714998

`2^(row(n)-col(n)-1)*((col(n)+1)*(row(n)-col(n))-2*col(n))+col(n)+1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048494

/-- `2^(row(n)-col(n)-1)*((col(n)+1)*(row(n)-col(n))-2*col(n))+col(n)+1` -/
def P4398259365061714998.Spec : Prop :=
  ∀ n, P4398259365061714998.a n = (A048494 n : ℚ)

end A048494

/-! ## A048494.P3057663888358335791

`A338006(A110135(n))`
-/

namespace A048494.P3057663888358335791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338006 (A110135 n).toNat

end

end A048494.P3057663888358335791

namespace A048494

/-- `A338006(A110135(n))` -/
def P3057663888358335791.Spec : Prop :=
  ∀ n, P3057663888358335791.a n = A048494 n

end A048494

/-! ## A048494.P1687914459516023157

`A118065(A186020(n)+A130321(n))`
-/

namespace A048494.P1687914459516023157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118065 (A186020 n + A130321 n).toNat

end

end A048494.P1687914459516023157

namespace A048494

/-- `A118065(A186020(n)+A130321(n))` -/
def P1687914459516023157.Spec : Prop :=
  ∀ n, P1687914459516023157.a n = A048494 n

end A048494

/-! ## A048494.P14362145568563537318

`A047858(n)-A047895(A047909(n+1))`
-/

namespace A048494.P14362145568563537318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047858 n - A047895 (A047909 (n + 1)).toNat

end

end A048494.P14362145568563537318

namespace A048494

/-- `A047858(n)-A047895(A047909(n+1))` -/
def P14362145568563537318.Spec : Prop :=
  ∀ n, P14362145568563537318.a n = A048494 n

end A048494

/-! ## A048494.P7623399159392082067

`A053219(n+1)-(A091264(n)+A047895(A047909(n+1)))`
-/

namespace A048494.P7623399159392082067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053219 (n + 1) - (A091264 n + A047895 (A047909 (n + 1)).toNat)

end

end A048494.P7623399159392082067

namespace A048494

/-- `A053219(n+1)-(A091264(n)+A047895(A047909(n+1)))` -/
def P7623399159392082067.Spec : Prop :=
  ∀ n, P7623399159392082067.a n = A048494 n

end A048494

/-!
# A048495: a(n) = (n-1)*2^n + 2.

The programs for A048495, the canonical program `A048495.P13601989703998276379` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048495 has offset 0).

The definition of A048495 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n-1)*2^n+2` (program `A048495.P13601989703998276379`, by `A048495.P13601989703998276379.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048495.P13601989703998276379

`(n-1)*2^n+2`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048495

/-- `(n-1)*2^n+2` -/
def P13601989703998276379.Spec : Prop :=
  ∀ n, P13601989703998276379.a n = A048495 n

theorem P13601989703998276379.correct : P13601989703998276379.Spec := by
  intro n
  simp only [A048495]

end A048495

/-! ## A048495.P16660083447962821462

`ogf((1-3x+4x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048495.P16660083447962821462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 4] [1, -5, 8, -4] n

end

end A048495.P16660083447962821462

namespace A048495

/-- `ogf((1-3x+4x^2)/(1-5x+8x^2-4x^3))` -/
def P16660083447962821462.Spec : Prop :=
  ∀ n, P16660083447962821462.a n = A048495 n

/-- Found by the tactic `generating_function`. -/
theorem P16660083447962821462.correct : P16660083447962821462.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048495, Nat.add_sub_cancel, A048495.P16660083447962821462.a, A048495.P13601989703998276379.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048495

/-! ## A048495.P652869531737083861

`∑[ogf((1-3x+4x^2)/(1-4x+4x^2))]`
-/

namespace A048495.P652869531737083861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 4] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048495.P652869531737083861

namespace A048495

/-- `∑[ogf((1-3x+4x^2)/(1-4x+4x^2))]` -/
def P652869531737083861.Spec : Prop :=
  ∀ n, P652869531737083861.a n = A048495 n

/-- Found by the tactic `keepers_merged`. -/
theorem P652869531737083861.correct : P652869531737083861.Spec := by
  sequence_tactic Tactics.keepers_merged [A048495] [A048495.P652869531737083861.f1, A048495.P652869531737083861.a, A048495.P13601989703998276379.a] []

end A048495

/-! ## A048495.P12399368853733681617

`abs(or(2, (n-1)*2^n))`
-/

namespace A048495.P12399368853733681617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 2 (((n : ℤ) - 1) * (2 ^ n : ℤ))|

end

end A048495.P12399368853733681617

namespace A048495

/-- `abs(or(2, (n-1)*2^n))` -/
def P12399368853733681617.Spec : Prop :=
  ∀ n, P12399368853733681617.a n = A048495 n

end A048495

/-! ## A048495.P4254274444902742897

`abs(xor((n-1)*2^n, -2))`
-/

namespace A048495.P4254274444902742897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (((n : ℤ) - 1) * (2 ^ n : ℤ)) (-2)|

end

end A048495.P4254274444902742897

namespace A048495

/-- `abs(xor((n-1)*2^n, -2))` -/
def P4254274444902742897.Spec : Prop :=
  ∀ n, P4254274444902742897.a n = A048495 n

end A048495

/-! ## A048495.P15786185378603293879

`∑[gcd(n*2^(n-1), floor(acot(n)))]`
-/

namespace A048495.P15786185378603293879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) ⌊SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048495.P15786185378603293879

namespace A048495

/-- `∑[gcd(n*2^(n-1), floor(acot(n)))]` -/
def P15786185378603293879.Spec : Prop :=
  ∀ n, (P15786185378603293879.a n : ℤ) = A048495 n

end A048495

/-! ## A048495.P15307434360730998950

`2^n-2*(1-a(n-1))` with `a(0)=1`
-/

namespace A048495.P15307434360730998950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n : ℤ) - 2 * (1 - a (n - 1))

end

end A048495.P15307434360730998950

namespace A048495

/-- `2^n-2*(1-a(n-1))` -/
def P15307434360730998950.Spec : Prop :=
  ∀ n, P15307434360730998950.a n = A048495 n

/-- Found by the tactic `recursion_induction`. -/
theorem P15307434360730998950.correct : P15307434360730998950.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048495, Nat.add_sub_cancel, A048495.P15307434360730998950.a, A048495.P13601989703998276379.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048495, Nat.add_sub_cancel, A048495.P15307434360730998950.a, A048495.P13601989703998276379.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048495

/-! ## A048495.P5410181902914161743

`∑[(n*2^(n-1))^ceil(abs(sin(n)))]`
-/

namespace A048495.P5410181902914161743
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)) ^ (⌈|Real.sin (n : ℝ)|⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048495.P5410181902914161743

namespace A048495

/-- `∑[(n*2^(n-1))^ceil(abs(sin(n)))]` -/
def P5410181902914161743.Spec : Prop :=
  ∀ n, P5410181902914161743.a n = (A048495 n : ℚ)

end A048495

/-! ## A048495.P9945716486387378803

`4*(a(n-1)-a(n-2))+2` with `a(0)=1, a(1)=2`
-/

namespace A048495.P9945716486387378803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * (a (n - 1) - a (n - 2)) + 2

end

end A048495.P9945716486387378803

namespace A048495

/-- `4*(a(n-1)-a(n-2))+2` -/
def P9945716486387378803.Spec : Prop :=
  ∀ n, P9945716486387378803.a n = A048495 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9945716486387378803.correct : P9945716486387378803.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048495, Nat.add_sub_cancel, A048495.P9945716486387378803.a, A048495.P13601989703998276379.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048495, Nat.add_sub_cancel, A048495.P9945716486387378803.a, A048495.P13601989703998276379.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048495

/-! ## A048495.P18141911587792665986

`∑[4*(a(n-1)-a(n-2))]` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A048495.P18141911587792665986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 4] fun n f1 =>
  4 * (f1 (n - 1) - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048495.P18141911587792665986

namespace A048495

/-- `∑[4*(a(n-1)-a(n-2))]` -/
def P18141911587792665986.Spec : Prop :=
  ∀ n, P18141911587792665986.a n = A048495 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18141911587792665986.correct : P18141911587792665986.Spec := by
  sequence_tactic Tactics.keepers_merged [A048495] [A048495.P18141911587792665986.f1, A048495.P18141911587792665986.a, A048495.P13601989703998276379.a] []

end A048495

/-! ## A048495.P7451289343863653898

`2-floor(4*(a(n-2)-a(n-1)))` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A048495.P7451289343863653898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 - 4 * (a (n - 2) - a (n - 1))

end

end A048495.P7451289343863653898

namespace A048495

/-- `2-floor(4*(a(n-2)-a(n-1)))` -/
def P7451289343863653898.Spec : Prop :=
  ∀ n, P7451289343863653898.a n = A048495 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7451289343863653898.correct : P7451289343863653898.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048495, Nat.add_sub_cancel, A048495.P7451289343863653898.a, A048495.P13601989703998276379.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048495, Nat.add_sub_cancel, A048495.P7451289343863653898.a, A048495.P13601989703998276379.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048495

/-! ## A048495.P4852231422264677021

`2*(1-2*(a(n-2)-a(n-1)))` with `a(0)=1, a(1)=2`
-/

namespace A048495.P4852231422264677021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * (1 - 2 * (a (n - 2) - a (n - 1)))

end

end A048495.P4852231422264677021

namespace A048495

/-- `2*(1-2*(a(n-2)-a(n-1)))` -/
def P4852231422264677021.Spec : Prop :=
  ∀ n, P4852231422264677021.a n = A048495 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4852231422264677021.correct : P4852231422264677021.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048495, Nat.add_sub_cancel, A048495.P4852231422264677021.a, A048495.P13601989703998276379.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048495, Nat.add_sub_cancel, A048495.P4852231422264677021.a, A048495.P13601989703998276379.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048495

/-! ## A048495.P12656231836637952318

`abs(n-∑[A005183(n)])`
-/

namespace A048495.P12656231836637952318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005183 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A048495.P12656231836637952318

namespace A048495

/-- `abs(n-∑[A005183(n)])` -/
def P12656231836637952318.Spec : Prop :=
  ∀ n, P12656231836637952318.a n = A048495 n

end A048495

/-! ## A048495.P5642546098635529783

`∑[abs(Δ[(n-2)*A011782(n)])]`
-/

namespace A048495.P5642546098635529783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2) * A011782 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048495.P5642546098635529783

namespace A048495

/-- `∑[abs(Δ[(n-2)*A011782(n)])]` -/
def P5642546098635529783.Spec : Prop :=
  ∀ n, P5642546098635529783.a n = A048495 n

end A048495

/-! ## A048495.P8816302140002781556

`xor(A000337(n), A122553(n))`
-/

namespace A048495.P8816302140002781556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000337 n) (A122553 n)

end

end A048495.P8816302140002781556

namespace A048495

/-- `xor(A000337(n), A122553(n))` -/
def P8816302140002781556.Spec : Prop :=
  ∀ n, P8816302140002781556.a n = A048495 n

end A048495

/-! ## A048495.P1101313329007155999

`∑[A001787(A000007(n)+n)]`
-/

namespace A048495.P1101313329007155999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048495.P1101313329007155999

namespace A048495

/-- `∑[A001787(A000007(n)+n)]` -/
def P1101313329007155999.Spec : Prop :=
  ∀ n, P1101313329007155999.a n = A048495 n

end A048495

/-! ## A048495.P9152916591088628465

`∑[A011782(n)*A028310(n)]`
-/

namespace A048495.P9152916591088628465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048495.P9152916591088628465

namespace A048495

/-- `∑[A011782(n)*A028310(n)]` -/
def P9152916591088628465.Spec : Prop :=
  ∀ n, P9152916591088628465.a n = A048495 n

end A048495

/-! ## A048495.P1711864660949161133

`∑[A001787(or(n, A000007(n)))]`
-/

namespace A048495.P1711864660949161133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (Int.lor (n : ℤ) (A000007 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048495.P1711864660949161133

namespace A048495

/-- `∑[A001787(or(n, A000007(n)))]` -/
def P1711864660949161133.Spec : Prop :=
  ∀ n, P1711864660949161133.a n = A048495 n

end A048495

/-! ## A048495.P4179365548937707162

`∑[(A000007(n)+n)*A011782(n)]`
-/

namespace A048495.P4179365548937707162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 n + (n : ℤ)) * A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048495.P4179365548937707162

namespace A048495

/-- `∑[(A000007(n)+n)*A011782(n)]` -/
def P4179365548937707162.Spec : Prop :=
  ∀ n, P4179365548937707162.a n = A048495 n

end A048495

/-! ## A048495.P8403261823336418445

`(A088578(n)+1)/2`
-/

namespace A048495.P8403261823336418445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A088578 n + 1 : ℚ) / 2

end

end A048495.P8403261823336418445

namespace A048495

/-- `(A088578(n)+1)/2` -/
def P8403261823336418445.Spec : Prop :=
  ∀ n, P8403261823336418445.a n = (A048495 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8403261823336418445.correct : P8403261823336418445.Spec := by
  intro n
  simp only [A048495, Nat.add_sub_cancel, A048495.P8403261823336418445.a, A048495.P13601989703998276379.a, A088578, A088578.P14643201218299381926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A048495

/-!
# A048496: a(n) = 2^(n-1)*(3*n-4) + 3.

The programs for A048496, the canonical program `A048496.P10038668049760122665` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048496 has offset 0).

The definition of A048496 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A048496.anchor (n : ℕ) : (A048496 n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((3 * n : ℤ) - 4 : ℚ) + 3` in `Proof.A048.A048496`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048496.P10038668049760122665

`2^(n-1)*(3*n-4)+3`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048496

/-- `2^(n-1)*(3*n-4)+3` -/
def P10038668049760122665.Spec : Prop :=
  ∀ n, P10038668049760122665.a n = (A048496 n : ℚ)

end A048496

/-! ## A048496.P1386726376774118069

`ogf((1-3x+5x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048496.P1386726376774118069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 5] [1, -5, 8, -4] n

end

end A048496.P1386726376774118069

namespace A048496

/-- `ogf((1-3x+5x^2)/(1-5x+8x^2-4x^3))` -/
def P1386726376774118069.Spec : Prop :=
  ∀ n, P1386726376774118069.a n = A048496 n

end A048496

/-! ## A048496.P781268849610658105

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A048496.P781268849610658105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A048496.P781268849610658105

namespace A048496

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P781268849610658105.Spec : Prop :=
  ∀ n, P781268849610658105.a n = A048496 n

end A048496

/-! ## A048496.P10308624656798643468

`∑[ogf((1-3x+5x^2)/(1-4x+4x^2))]`
-/

namespace A048496.P10308624656798643468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 5] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048496.P10308624656798643468

namespace A048496

/-- `∑[ogf((1-3x+5x^2)/(1-4x+4x^2))]` -/
def P10308624656798643468.Spec : Prop :=
  ∀ n, P10308624656798643468.a n = A048496 n

end A048496

/-! ## A048496.P5299465846265811119

`xor(3, abs((3*n-4)*2^(n-1)))`
-/

namespace A048496.P5299465846265811119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (SequenceMachineLib.roundAway |((3 * n : ℤ) - 4 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)|)

end

end A048496.P5299465846265811119

namespace A048496

/-- `xor(3, abs((3*n-4)*2^(n-1)))` -/
def P5299465846265811119.Spec : Prop :=
  ∀ n, P5299465846265811119.a n = A048496 n

end A048496

/-! ## A048496.P3869421157409400169

`4*(a(n-1)-a(n-2))+3` with `a(0)=1, a(1)=2`
-/

namespace A048496.P3869421157409400169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * (a (n - 1) - a (n - 2)) + 3

end

end A048496.P3869421157409400169

namespace A048496

/-- `4*(a(n-1)-a(n-2))+3` -/
def P3869421157409400169.Spec : Prop :=
  ∀ n, P3869421157409400169.a n = A048496 n

end A048496

/-! ## A048496.P1893365040208286856

`3-4*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A048496.P1893365040208286856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  3 - 4 * (a (n - 2) - a (n - 1))

end

end A048496.P1893365040208286856

namespace A048496

/-- `3-4*(a(n-2)-a(n-1))` -/
def P1893365040208286856.Spec : Prop :=
  ∀ n, P1893365040208286856.a n = A048496 n

end A048496

/-! ## A048496.P11648001218998199933

`A053220(n)+a(n-1)` with `a(0)=1`
-/

namespace A048496.P11648001218998199933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053220 n + a (n - 1)

end

end A048496.P11648001218998199933

namespace A048496

/-- `A053220(n)+a(n-1)` -/
def P11648001218998199933.Spec : Prop :=
  ∀ n, P11648001218998199933.a n = A048496 n

end A048496

/-! ## A048496.P5197990108376125203

`∑[A097067(n+1)+A097067(n)]`
-/

namespace A048496.P5197990108376125203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097067 (n + 1) + A097067 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048496.P5197990108376125203

namespace A048496

/-- `∑[A097067(n+1)+A097067(n)]` -/
def P5197990108376125203.Spec : Prop :=
  ∀ n, P5197990108376125203.a n = A048496 n

end A048496

/-! ## A048496.P10768662206105843070

`∑[A084858(n)-2*A131577(n)]`
-/

namespace A048496.P10768662206105843070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084858 n - 2 * A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048496.P10768662206105843070

namespace A048496

/-- `∑[A084858(n)-2*A131577(n)]` -/
def P10768662206105843070.Spec : Prop :=
  ∀ n, P10768662206105843070.a n = A048496 n

end A048496

/-! ## A048496.P16112486545059850580

`(A048499(n)+A000079(n))/2`
-/

namespace A048496.P16112486545059850580
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048499 n + A000079 n : ℚ) / 2

end

end A048496.P16112486545059850580

namespace A048496

/-- `(A048499(n)+A000079(n))/2` -/
def P16112486545059850580.Spec : Prop :=
  ∀ n, P16112486545059850580.a n = (A048496 n : ℚ)

end A048496

/-! ## A048496.P4227737788882300709

`(A048498(n)+A005183(n))/2`
-/

namespace A048496.P4227737788882300709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048498 n + A005183 n : ℚ) / 2

end

end A048496.P4227737788882300709

namespace A048496

/-- `(A048498(n)+A005183(n))/2` -/
def P4227737788882300709.Spec : Prop :=
  ∀ n, P4227737788882300709.a n = (A048496 n : ℚ)

end A048496

/-! ## A048496.P16735286305610245235

`(A048497(n)+A048495(n))/2`
-/

namespace A048496.P16735286305610245235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048497 n + A048495 n : ℚ) / 2

end

end A048496.P16735286305610245235

namespace A048496

/-- `(A048497(n)+A048495(n))/2` -/
def P16735286305610245235.Spec : Prop :=
  ∀ n, P16735286305610245235.a n = (A048496 n : ℚ)

end A048496

/-! ## A048496.P3239646500201888855

`ceil(∑[abs(1-3*n)*2^n]/4)%A056469(n)²`
-/

namespace A048496.P3239646500201888855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (3 * n : ℤ)| * (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4⌉ (A056469 n ^ 2)

end

end A048496.P3239646500201888855

namespace A048496

/-- `ceil(∑[abs(1-3*n)*2^n]/4)%A056469(n)²` -/
def P3239646500201888855.Spec : Prop :=
  ∀ n, P3239646500201888855.a n = A048496 n

end A048496

/-! ## A048496.P8255988460877425595

`∑[A193724(∑[n]+1)]`
-/

namespace A048496.P8255988460877425595
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193724 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048496.P8255988460877425595

namespace A048496

/-- `∑[A193724(∑[n]+1)]` -/
def P8255988460877425595.Spec : Prop :=
  ∀ n, P8255988460877425595.a n = A048496 n

end A048496

/-! ## A048496.P738284903280044248

`A048494(∑[n+2]+3)`
-/

namespace A048496.P738284903280044248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048494 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A048496.P738284903280044248

namespace A048496

/-- `A048494(∑[n+2]+3)` -/
def P738284903280044248.Spec : Prop :=
  ∀ n, P738284903280044248.a n = A048496 n

end A048496

/-!
# A048497: a(n) = 2^(n-1)*(4*n-6) + 4.

The programs for A048497, the canonical program `A048497.P101763577909907180` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048497 has offset 0).

The definition of A048497 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n-1)*(4*n-6)+4` (program `A048497.P6171237933817663214`, by `A048497.P6171237933817663214.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048497.P10319921609716580253

`ogf((1-3x+6x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048497.P10319921609716580253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 6] [1, -5, 8, -4] n

end

end A048497.P10319921609716580253

namespace A048497

/-- `ogf((1-3x+6x^2)/(1-5x+8x^2-4x^3))` -/
def P10319921609716580253.Spec : Prop :=
  ∀ n, P10319921609716580253.a n = A048497 n

/-- Found by the tactic `generating_function`. -/
theorem P10319921609716580253.correct : P10319921609716580253.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048497, Nat.add_sub_cancel, A048497.P10319921609716580253.a, A048497.P101763577909907180.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A048497

/-! ## A048497.P6171237933817663214

`2^(n-1)*(4*n-6)+4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048497.P6171237933817663214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((4 * n : ℤ) - 6 : ℚ) + 4

end

end A048497.P6171237933817663214

namespace A048497

/-- `2^(n-1)*(4*n-6)+4` -/
def P6171237933817663214.Spec : Prop :=
  ∀ n, P6171237933817663214.a n = (A048497 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P6171237933817663214.correct : P6171237933817663214.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048497, Nat.add_sub_cancel, A048497.P6171237933817663214.a, A048497.P101763577909907180.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048497, Nat.add_sub_cancel, A048497.P6171237933817663214.a, A048497.P101763577909907180.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A048497

/-! ## A048497.P11083188262529782845

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=8`
-/

namespace A048497.P11083188262529782845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 8] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A048497.P11083188262529782845

namespace A048497

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P11083188262529782845.Spec : Prop :=
  ∀ n, P11083188262529782845.a n = A048497 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11083188262529782845.correct : P11083188262529782845.Spec := by
  sequence_tactic Tactics.keepers_merged [A048497] [A048497.P11083188262529782845.a, A048497.P101763577909907180.a] []

end A048497

/-! ## A048497.P13474930226739375143

`∑[ogf((1-3x+6x^2)/(1-4x+4x^2))]`
-/

namespace A048497.P13474930226739375143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 6] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048497.P13474930226739375143

namespace A048497

/-- `∑[ogf((1-3x+6x^2)/(1-4x+4x^2))]` -/
def P13474930226739375143.Spec : Prop :=
  ∀ n, P13474930226739375143.a n = A048497 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13474930226739375143.correct : P13474930226739375143.Spec := by
  sequence_tactic Tactics.keepers_merged [A048497] [A048497.P13474930226739375143.f1, A048497.P13474930226739375143.a, A048497.P101763577909907180.a] []

end A048497

/-! ## A048497.P101763577909907180

`2*(2^n-(2-a(n-1)))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048497

/-- `2*(2^n-(2-a(n-1)))` -/
def P101763577909907180.Spec : Prop :=
  ∀ n, P101763577909907180.a n = A048497 n

theorem P101763577909907180.correct : P101763577909907180.Spec := by
  intro n
  simp only [A048497]

end A048497

/-! ## A048497.P10491882566454901012

`∑[lcm(2*n-1, ceil(2^(n-1)))]`
-/

namespace A048497.P10491882566454901012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((2 * n : ℤ) - 1) ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048497.P10491882566454901012

namespace A048497

/-- `∑[lcm(2*n-1, ceil(2^(n-1)))]` -/
def P10491882566454901012.Spec : Prop :=
  ∀ n, (P10491882566454901012.a n : ℤ) = A048497 n

end A048497

/-! ## A048497.P3205102970771475100

`4*(a(n-1)+1-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A048497.P3205102970771475100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * (a (n - 1) + 1 - a (n - 2))

end

end A048497.P3205102970771475100

namespace A048497

/-- `4*(a(n-1)+1-a(n-2))` -/
def P3205102970771475100.Spec : Prop :=
  ∀ n, P3205102970771475100.a n = A048497 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3205102970771475100.correct : P3205102970771475100.Spec := by
  sequence_tactic Tactics.keepers_merged [A048497] [A048497.P3205102970771475100.a, A048497.P101763577909907180.a] []

end A048497

/-! ## A048497.P7609555043911913204

`4-4*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A048497.P7609555043911913204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 - 4 * (a (n - 2) - a (n - 1))

end

end A048497.P7609555043911913204

namespace A048497

/-- `4-4*(a(n-2)-a(n-1))` -/
def P7609555043911913204.Spec : Prop :=
  ∀ n, P7609555043911913204.a n = A048497 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7609555043911913204.correct : P7609555043911913204.Spec := by
  sequence_tactic Tactics.keepers_merged [A048497] [A048497.P7609555043911913204.a, A048497.P101763577909907180.a] []

end A048497

/-! ## A048497.P9117181064205390821

`∑[a(n-1)+a(n-1)+2^n]` with `a(0)=1, a(1)=1`
-/

namespace A048497.P9117181064205390821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 2 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048497.P9117181064205390821

namespace A048497

/-- `∑[a(n-1)+a(n-1)+2^n]` -/
def P9117181064205390821.Spec : Prop :=
  ∀ n, (P9117181064205390821.a n : ℤ) = A048497 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9117181064205390821.correct : P9117181064205390821.Spec := by
  sequence_tactic Tactics.offset_window_closers [A048497] [A048497.P9117181064205390821.f1, A048497.P9117181064205390821.a, A048497.P101763577909907180.a] []

end A048497

/-! ## A048497.P9598158289864686020

`∑[abs(A011782(n)-n*2^n)]`
-/

namespace A048497.P9598158289864686020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A011782 n - (n * 2 ^ n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048497.P9598158289864686020

namespace A048497

/-- `∑[abs(A011782(n)-n*2^n)]` -/
def P9598158289864686020.Spec : Prop :=
  ∀ n, P9598158289864686020.a n = A048497 n

end A048497

/-! ## A048497.P13959260691880770420

`∑[A000079(n)+2*a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A048497.P13959260691880770420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A000079 n + 2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048497.P13959260691880770420

namespace A048497

/-- `∑[A000079(n)+2*a(n-1)]` -/
def P13959260691880770420.Spec : Prop :=
  ∀ n, P13959260691880770420.a n = A048497 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13959260691880770420.correct : P13959260691880770420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048497] [A048497.P13959260691880770420.f1, A048497.P13959260691880770420.a, A048497.P101763577909907180.a] [A000079, A000079.P10855139691139572931.a]

end A048497

/-! ## A048497.P17966425765085617666

`∑[2*a(n-1)+A000051(n)-1]` with `a(0)=1, a(1)=1`
-/

namespace A048497.P17966425765085617666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * f1 (n - 1) + (A000051 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048497.P17966425765085617666

namespace A048497

/-- `∑[2*a(n-1)+A000051(n)-1]` -/
def P17966425765085617666.Spec : Prop :=
  ∀ n, P17966425765085617666.a n = A048497 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17966425765085617666.correct : P17966425765085617666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048497] [A048497.P17966425765085617666.f1, A048497.P17966425765085617666.a, A048497.P101763577909907180.a] [A000051, A000051.P14067217022188782580.a]

end A048497

/-! ## A048497.P6415612017386329872

`∑[∑[A005408(n)*A034008(n)]]`
-/

namespace A048497.P6415612017386329872
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n * A034008 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048497.P6415612017386329872

namespace A048497

/-- `∑[∑[A005408(n)*A034008(n)]]` -/
def P6415612017386329872.Spec : Prop :=
  ∀ n, P6415612017386329872.a n = A048497 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6415612017386329872.correct : P6415612017386329872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048497] [A048497.P6415612017386329872.f2, A048497.P6415612017386329872.f1, A048497.P6415612017386329872.a, A048497.P101763577909907180.a] [A005408, A005408.P17437947328870227736.a, A034008, A034008.P3865077651518371232.a]

end A048497

/-! ## A048497.P12736264738205967039

`(A048500(n)+A005183(n))/2`
-/

namespace A048497.P12736264738205967039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048500 n + A005183 n : ℚ) / 2

end

end A048497.P12736264738205967039

namespace A048497

/-- `(A048500(n)+A005183(n))/2` -/
def P12736264738205967039.Spec : Prop :=
  ∀ n, P12736264738205967039.a n = (A048497 n : ℚ)

end A048497

/-! ## A048497.P14951930248663727883

`(A048498(n)+A048496(n))/2`
-/

namespace A048497.P14951930248663727883
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048498 n + A048496 n : ℚ) / 2

end

end A048497.P14951930248663727883

namespace A048497

/-- `(A048498(n)+A048496(n))/2` -/
def P14951930248663727883.Spec : Prop :=
  ∀ n, P14951930248663727883.a n = (A048497 n : ℚ)

end A048497

/-! ## A048497.P15259220989826884879

`(A048499(n)+A048495(n))/2`
-/

namespace A048497.P15259220989826884879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048499 n + A048495 n : ℚ) / 2

end

end A048497.P15259220989826884879

namespace A048497

/-- `(A048499(n)+A048495(n))/2` -/
def P15259220989826884879.Spec : Prop :=
  ∀ n, P15259220989826884879.a n = (A048497 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P15259220989826884879.correct : P15259220989826884879.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A048497, Nat.add_sub_cancel, A048497.P15259220989826884879.a, A048497.P101763577909907180.a, A048495, A048495.P13601989703998276379.a, A048499, A048499.P8624477115388381497.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A048497, Nat.add_sub_cancel, A048497.P15259220989826884879.a, A048497.P101763577909907180.a, A048495, A048495.P13601989703998276379.a, A048499, A048499.P8624477115388381497.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A048497

/-! ## A048497.P15693401487288235885

`A048494(A167614(n+2))`
-/

namespace A048497.P15693401487288235885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048494 (A167614 (n + 2)).toNat

end

end A048497.P15693401487288235885

namespace A048497

/-- `A048494(A167614(n+2))` -/
def P15693401487288235885.Spec : Prop :=
  ∀ n, P15693401487288235885.a n = A048497 n

end A048497

/-!
# A048498: a(n) = 2^(n-1)*(5*n-8) + 5.

The programs for A048498, the canonical program `A048498.P12645167656800031907` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048498 has offset 0).

The definition of A048498 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A048498.anchor (n : ℕ) : (A048498 n : ℚ) = (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((5 * n : ℤ) - 8 : ℚ) + 5` in `Proof.A048.A048498`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048498.P12645167656800031907

`2^(n-1)*(5*n-8)+5`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048498

/-- `2^(n-1)*(5*n-8)+5` -/
def P12645167656800031907.Spec : Prop :=
  ∀ n, P12645167656800031907.a n = (A048498 n : ℚ)

end A048498

/-! ## A048498.P2098141229716644640

`ogf((1-3x+7x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048498.P2098141229716644640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 7] [1, -5, 8, -4] n

end

end A048498.P2098141229716644640

namespace A048498

/-- `ogf((1-3x+7x^2)/(1-5x+8x^2-4x^3))` -/
def P2098141229716644640.Spec : Prop :=
  ∀ n, P2098141229716644640.a n = A048498 n

end A048498

/-! ## A048498.P17508574134523986773

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=9`
-/

namespace A048498.P17508574134523986773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 9] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A048498.P17508574134523986773

namespace A048498

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P17508574134523986773.Spec : Prop :=
  ∀ n, P17508574134523986773.a n = A048498 n

end A048498

/-! ## A048498.P10406329191850815537

`∑[ogf((1-3x+7x^2)/(1-4x+4x^2))]`
-/

namespace A048498.P10406329191850815537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 7] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048498.P10406329191850815537

namespace A048498

/-- `∑[ogf((1-3x+7x^2)/(1-4x+4x^2))]` -/
def P10406329191850815537.Spec : Prop :=
  ∀ n, P10406329191850815537.a n = A048498 n

end A048498

/-! ## A048498.P11774959419355913952

`4*(a(n-1)-a(n-2))+5` with `a(0)=1, a(1)=2`
-/

namespace A048498.P11774959419355913952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * (a (n - 1) - a (n - 2)) + 5

end

end A048498.P11774959419355913952

namespace A048498

/-- `4*(a(n-1)-a(n-2))+5` -/
def P11774959419355913952.Spec : Prop :=
  ∀ n, P11774959419355913952.a n = A048498 n

end A048498

/-! ## A048498.P14921405438705924570

`5-4*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A048498.P14921405438705924570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  5 - 4 * (a (n - 2) - a (n - 1))

end

end A048498.P14921405438705924570

namespace A048498

/-- `5-4*(a(n-2)-a(n-1))` -/
def P14921405438705924570.Spec : Prop :=
  ∀ n, P14921405438705924570.a n = A048498 n

end A048498

/-! ## A048498.P14168703648019379415

`A048494(A000217(n+4)+4)`
-/

namespace A048498.P14168703648019379415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048494 (A000217 (n + 4) + 4).toNat

end

end A048498.P14168703648019379415

namespace A048498

/-- `A048494(A000217(n+4)+4)` -/
def P14168703648019379415.Spec : Prop :=
  ∀ n, P14168703648019379415.a n = A048498 n

end A048498

/-!
# A048499: a(n) = 2^(n-1)*(6*n-10)+6.

The programs for A048499, the canonical program `A048499.P8624477115388381497` is in `Seq.B000.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A048499 has offset 0).

The definition of A048499 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n-1)*(6*n-10)+6` (program `A048499.P16576829052140968126`, by `A048499.P16576829052140968126.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A048499.P8624477115388381497

`2^n*(3*n-5)+6`

The canonical program, it is in `Seq.B000.C010`.
-/

namespace A048499

/-- `2^n*(3*n-5)+6` -/
def P8624477115388381497.Spec : Prop :=
  ∀ n, P8624477115388381497.a n = A048499 n

theorem P8624477115388381497.correct : P8624477115388381497.Spec := by
  intro n
  simp only [A048499]

end A048499

/-! ## A048499.P16576829052140968126

`2^(n-1)*(6*n-10)+6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A048499.P16576829052140968126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((6 * n : ℤ) - 10 : ℚ) + 6

end

end A048499.P16576829052140968126

namespace A048499

/-- `2^(n-1)*(6*n-10)+6` -/
def P16576829052140968126.Spec : Prop :=
  ∀ n, P16576829052140968126.a n = (A048499 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16576829052140968126.correct : P16576829052140968126.Spec := by
  intro n
  simp only [A048499, Nat.add_sub_cancel, A048499.P16576829052140968126.a, A048499.P8624477115388381497.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A048499

/-! ## A048499.P9378731769454183254

`ogf((1-3x+8x^2)/(1-5x+8x^2-4x^3))`
-/

namespace A048499.P9378731769454183254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 8] [1, -5, 8, -4] n

end

end A048499.P9378731769454183254

namespace A048499

/-- `ogf((1-3x+8x^2)/(1-5x+8x^2-4x^3))` -/
def P9378731769454183254.Spec : Prop :=
  ∀ n, P9378731769454183254.a n = A048499 n

/-- Found by the tactic `generating_function`. -/
theorem P9378731769454183254.correct : P9378731769454183254.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A048499, Nat.add_sub_cancel, A048499.P9378731769454183254.a, A048499.P8624477115388381497.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A048499

/-! ## A048499.P13890812061422939476

`5*a(n-1)-8*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=10`
-/

namespace A048499.P13890812061422939476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 10] fun n a =>
  5 * a (n - 1) - 8 * a (n - 2) + 4 * a (n - 3)

end

end A048499.P13890812061422939476

namespace A048499

/-- `5*a(n-1)-8*a(n-2)+4*a(n-3)` -/
def P13890812061422939476.Spec : Prop :=
  ∀ n, P13890812061422939476.a n = A048499 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13890812061422939476.correct : P13890812061422939476.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A048499, Nat.add_sub_cancel, A048499.P13890812061422939476.a, A048499.P8624477115388381497.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A048499, Nat.add_sub_cancel, A048499.P13890812061422939476.a, A048499.P8624477115388381497.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048499

/-! ## A048499.P13764567336595703755

`∑[ogf((1-3x+8x^2)/(1-4x+4x^2))]`
-/

namespace A048499.P13764567336595703755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 8] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048499.P13764567336595703755

namespace A048499

/-- `∑[ogf((1-3x+8x^2)/(1-4x+4x^2))]` -/
def P13764567336595703755.Spec : Prop :=
  ∀ n, P13764567336595703755.a n = A048499 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13764567336595703755.correct : P13764567336595703755.Spec := by
  sequence_tactic Tactics.keepers_merged [A048499] [A048499.P13764567336595703755.f1, A048499.P13764567336595703755.a, A048499.P8624477115388381497.a] []

end A048499

/-! ## A048499.P17955021667471931986

`4*(a(n-1)-a(n-2))+6` with `a(0)=1, a(1)=2`
-/

namespace A048499.P17955021667471931986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * (a (n - 1) - a (n - 2)) + 6

end

end A048499.P17955021667471931986

namespace A048499

/-- `4*(a(n-1)-a(n-2))+6` -/
def P17955021667471931986.Spec : Prop :=
  ∀ n, P17955021667471931986.a n = A048499 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17955021667471931986.correct : P17955021667471931986.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048499, Nat.add_sub_cancel, A048499.P17955021667471931986.a, A048499.P8624477115388381497.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048499, Nat.add_sub_cancel, A048499.P17955021667471931986.a, A048499.P8624477115388381497.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048499

/-! ## A048499.P12512947378190159341

`6-4*(a(n-2)-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A048499.P12512947378190159341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  6 - 4 * (a (n - 2) - a (n - 1))

end

end A048499.P12512947378190159341

namespace A048499

/-- `6-4*(a(n-2)-a(n-1))` -/
def P12512947378190159341.Spec : Prop :=
  ∀ n, P12512947378190159341.a n = A048499 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12512947378190159341.correct : P12512947378190159341.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A048499, Nat.add_sub_cancel, A048499.P12512947378190159341.a, A048499.P8624477115388381497.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A048499, Nat.add_sub_cancel, A048499.P12512947378190159341.a, A048499.P8624477115388381497.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A048499

/-! ## A048499.P8011184452410150266

`∑[∑[(3*n+1)*A034008(n)]]`
-/

namespace A048499.P8011184452410150266
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 1 : ℤ) * A034008 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048499.P8011184452410150266

namespace A048499

/-- `∑[∑[(3*n+1)*A034008(n)]]` -/
def P8011184452410150266.Spec : Prop :=
  ∀ n, P8011184452410150266.a n = A048499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8011184452410150266.correct : P8011184452410150266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048499] [A048499.P8011184452410150266.f2, A048499.P8011184452410150266.f1, A048499.P8011184452410150266.a, A048499.P8624477115388381497.a] [A034008, A034008.P3865077651518371232.a]

end A048499

/-! ## A048499.P4059828051349018268

`abs(A028399(n+2)-A027992(n))`
-/

namespace A048499.P4059828051349018268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A028399 (n + 2) - A027992 n|

end

end A048499.P4059828051349018268

namespace A048499

/-- `abs(A028399(n+2)-A027992(n))` -/
def P4059828051349018268.Spec : Prop :=
  ∀ n, P4059828051349018268.a n = A048499 n

end A048499

/-! ## A048499.P13990511870711112598

`∑[(A111284(n+1)-n)*A011782(n)]`
-/

namespace A048499.P13990511870711112598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A111284 (n + 1) - (n : ℤ)) * A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048499.P13990511870711112598

namespace A048499

/-- `∑[(A111284(n+1)-n)*A011782(n)]` -/
def P13990511870711112598.Spec : Prop :=
  ∀ n, P13990511870711112598.a n = A048499 n

end A048499

/-! ## A048499.P5041850419549434481

`2*(a(n-1)+A131130(n)-A154117(n))` with `a(0)=1`
-/

namespace A048499.P5041850419549434481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + (A131130 n - A154117 n))

end

end A048499.P5041850419549434481

namespace A048499

/-- `2*(a(n-1)+A131130(n)-A154117(n))` -/
def P5041850419549434481.Spec : Prop :=
  ∀ n, P5041850419549434481.a n = A048499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5041850419549434481.correct : P5041850419549434481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048499] [A048499.P5041850419549434481.a, A048499.P8624477115388381497.a] [A131130, A131130.P10997269673454646675.a, A154117, A154117.P13320697860926190376.a]

end A048499

/-! ## A048499.P11351678302620513383

`(A048500(n)+A048498(n))/2`
-/

namespace A048499.P11351678302620513383
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048500 n + A048498 n : ℚ) / 2

end

end A048499.P11351678302620513383

namespace A048499

/-- `(A048500(n)+A048498(n))/2` -/
def P11351678302620513383.Spec : Prop :=
  ∀ n, P11351678302620513383.a n = (A048499 n : ℚ)

end A048499

/-! ## A048499.P14532047388063861627

`(A048501(n)+A048497(n))/2`
-/

namespace A048499.P14532047388063861627
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048501 n + A048497 n : ℚ) / 2

end

end A048499.P14532047388063861627

namespace A048499

/-- `(A048501(n)+A048497(n))/2` -/
def P14532047388063861627.Spec : Prop :=
  ∀ n, P14532047388063861627.a n = (A048499 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14532047388063861627.correct : P14532047388063861627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A048499] [A048499.P14532047388063861627.a, A048499.P8624477115388381497.a] [A048497, A048497.P101763577909907180.a, A048501, A048501.P10291390508317095551.a]

end A048499

/-! ## A048499.P16137751575403794236

`(A048502(n)+A048496(n))/2`
-/

namespace A048499.P16137751575403794236
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048502 n + A048496 n : ℚ) / 2

end

end A048499.P16137751575403794236

namespace A048499

/-- `(A048502(n)+A048496(n))/2` -/
def P16137751575403794236.Spec : Prop :=
  ∀ n, P16137751575403794236.a n = (A048499 n : ℚ)

end A048499

/-! ## A048499.P9023853861192902655

`∑[A011782(n)*A202676(A179865(n+1))]`
-/

namespace A048499.P9023853861192902655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A202676 (A179865 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A048499.P9023853861192902655

namespace A048499

/-- `∑[A011782(n)*A202676(A179865(n+1))]` -/
def P9023853861192902655.Spec : Prop :=
  ∀ n, P9023853861192902655.a n = A048499 n

end A048499

