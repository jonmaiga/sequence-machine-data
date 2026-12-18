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
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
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
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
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
# A367600: Numbers that are not the comma-successor of any number.

The programs for A367600, there is no canonical definition to state claims against.
-/

/-! ## A367600.P10090408902600977236

`record[A367366(n+1)]`
-/

namespace A367600.P10090408902600977236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367366 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367600.P10090408902600977236

/-! ## A367600.P13249565287619228272

`record[n-A367614(n+1)]`
-/

namespace A367600.P13249565287619228272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A367614 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367600.P13249565287619228272

/-! ## A367600.P16657741889886046059

`comp[A367340(n+1)-1]+1`
-/

namespace A367600.P16657741889886046059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367340 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A367600.P16657741889886046059

/-! ## A367600.P5893100539785056352

`lt[A367614(n+1), A000007(n)]+1`
-/

namespace A367600.P5893100539785056352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A367600.P5893100539785056352

/-! ## A367600.P6770519876639080062

`lt[A367614(n+1), A354920(n+1)]+1`
-/

namespace A367600.P6770519876639080062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354920 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A367600.P6770519876639080062

/-! ## A367600.P8880473936361921712

`lt[A367614(n+1), A015142(n)]+1`
-/

namespace A367600.P8880473936361921712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015142 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A367600.P8880473936361921712

/-! ## A367600.P6209374792205121574

`∪[A109597(n), A367611(n+1)]`
-/

namespace A367600.P6209374792205121574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109597 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367600.P6209374792205121574

/-! ## A367600.P9155549141601580991

`∪[A028440(n+1), A367611(n+1)]`
-/

namespace A367600.P9155549141601580991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028440 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367600.P9155549141601580991

/-! ## A367600.P11487833813861592115

`∪[A032571(n+1), A367611(n+1)]`
-/

namespace A367600.P11487833813861592115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032571 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367600.P11487833813861592115

/-! ## A367600.P7650234295543726123

`∪[A037124(n+1), A367611(n+1)]`
-/

namespace A367600.P7650234295543726123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037124 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367600.P7650234295543726123

/-!
# A367611: Numbers that are not the comma-child of any positive number.

The programs for A367611, there is no canonical definition to state claims against.
-/

/-! ## A367611.P2392513443995451617

`record[A367617(1+n)]`
-/

namespace A367611.P2392513443995451617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367617 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367611.P2392513443995451617

/-! ## A367611.P16041433022061322608

`lt[A367616(1+n), 0]+1`
-/

namespace A367611.P16041433022061322608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A367611.P16041433022061322608

/-! ## A367611.P13879131634827066715

`lt[n, A367617(n+1)]+1`
-/

namespace A367611.P13879131634827066715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367617 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A367611.P13879131634827066715

/-! ## A367611.P7663767811707955053

`comp[A367612(n+1)-1]+1`
-/

namespace A367611.P7663767811707955053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367612 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A367611.P7663767811707955053

/-! ## A367611.P7311146957768388842

`eq[1, 2+A367616(n+1)]+1`
-/

namespace A367611.P7311146957768388842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A367616 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A367611.P7311146957768388842

/-! ## A367611.P4487262866031036304

`eq[n, A367617(A028310(n))]`
-/

namespace A367611.P4487262866031036304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367617 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A367611.P4487262866031036304

/-! ## A367611.P7287745793497949519

`∩[A023779(n+1), A367600(n+1)]`
-/

namespace A367611.P7287745793497949519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023779 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367600 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A367611.P7287745793497949519

/-! ## A367611.P5242022022922133947

`record[and(A367366(n+1), A367616(n+1))]`
-/

namespace A367611.P5242022022922133947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A367366 (n + 1)) (A367616 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367611.P5242022022922133947

/-! ## A367611.P15316490724366111532

`eq[A000027(n+1), A367617(n+1)]+1`
-/

namespace A367611.P15316490724366111532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367617 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A367611.P15316490724366111532

/-! ## A367611.P7920971507769645296

`lt[A064458(A023805(n+1)), A190599(n)]`
-/

namespace A367611.P7920971507769645296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064458 (A023805 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190599 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367611.P7920971507769645296

/-!
# A367612: Numbers that are the comma-child of exactly one positive number.

The programs for A367612, there is no canonical definition to state claims against.
-/

/-! ## A367612.P14735031265520798274

`lt[A400003(2*n+1), A367616(n+1)]+1`
-/

namespace A367612.P14735031265520798274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400003 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A367612.P14735031265520798274

/-! ## A367612.P13994372429031304351

`lt[A189008(C(n, 2)+1), A367616(n+1)]+1`
-/

namespace A367612.P13994372429031304351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189008 (Nat.choose n 2 + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A367612.P13994372429031304351

/-! ## A367612.P11764206412202891073

`lt[A400003(2*(n+3)), A367616(A028310(n))]`
-/

namespace A367612.P11764206412202891073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400003 (2 * (n + 3))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367612.P11764206412202891073

/-! ## A367612.P11521768967301104812

`lt[A033999(A005384(n+1)), A367616(n+1)]+1`
-/

namespace A367612.P11521768967301104812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A005384 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A367612.P11521768967301104812

/-! ## A367612.P15497645089660494451

`lt[A033999(A062326(n+1)), A367616(n+1)]+1`
-/

namespace A367612.P15497645089660494451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A062326 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A367612.P15497645089660494451

/-! ## A367612.P2164488342460875690

`A020725(lt[A400003(2*n+1), A367616(n+1)])`
-/

namespace A367612.P2164488342460875690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400003 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A367612.P2164488342460875690

/-! ## A367612.P7586321288202493817

`A153152(lt[A400003(2*n+1), A367616(n+1)])`
-/

namespace A367612.P7586321288202493817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400003 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A367612.P7586321288202493817

/-! ## A367612.P4700011590139397409

`lt[A004086(A098488(n)), A118759(n)]`
-/

namespace A367612.P4700011590139397409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A098488 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367612.P4700011590139397409

/-!
# A367613: Numbers with exactly one comma-child.

The programs for A367613, there is no canonical definition to state claims against.
-/

/-! ## A367613.P16007302850790995768

`eq[1, A367622(1+n)]+1`
-/

namespace A367613.P16007302850790995768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367622 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A367613.P16007302850790995768

/-! ## A367613.P6185523810684887970

`lt[A118793(n), A223000(2*n+1)]`
-/

namespace A367613.P6185523810684887970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118793 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223000 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367613.P6185523810684887970

/-! ## A367613.P16593081473682067399

`lt[A244122(n), A220070(2*n+1)]`
-/

namespace A367613.P16593081473682067399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244122 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220070 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367613.P16593081473682067399

/-! ## A367613.P14134920180273643923

`lt[A256116(n), A220070(2*n+3)]+1`
-/

namespace A367613.P14134920180273643923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256116 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220070 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A367613.P14134920180273643923

/-! ## A367613.P15324022634352420626

`lt[A325166(n+1), A105084(2*(n+1))]+1`
-/

namespace A367613.P15324022634352420626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105084 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A367613.P15324022634352420626

/-!
# A367614: a(n) is the unique k such that n is the comma-successor of k, or -1 if k does not exist.

The programs for A367614, there is no canonical definition to state claims against.
-/

/-! ## A367614.P748186383643037352

`A367616(n+1)%A230694(n+1)`
-/

namespace A367614.P748186383643037352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367616 (n + 1)) (A230694 (n + 1))

end

end A367614.P748186383643037352

/-! ## A367614.P14612472086635563367

`A367616(n+1)*A367622(A299277(n))`
-/

namespace A367614.P14612472086635563367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1) * A367622 (A299277 n).toNat

end

end A367614.P14612472086635563367

/-! ## A367614.P16486674226218786090

`A367616(1+n)/A367622(A299277(n))`
-/

namespace A367614.P16486674226218786090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A367616 (1 + n) : ℚ) / (A367622 (A299277 n).toNat : ℚ)

end

end A367614.P16486674226218786090

/-! ## A367614.P12419870361278719445

`A367616(n+1)%A106605(A102541(n))`
-/

namespace A367614.P12419870361278719445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367616 (n + 1)) (A106605 (A102541 n).toNat)

end

end A367614.P12419870361278719445

/-! ## A367614.P3218729057631871328

`A367616(n+1)+A000007(A001263(n+1))`
-/

namespace A367614.P3218729057631871328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1) + A000007 (A001263 (n + 1)).toNat

end

end A367614.P3218729057631871328

/-! ## A367614.P4712873980555188597

`A367616(n+1)+A000007(A367584(n+1))`
-/

namespace A367614.P4712873980555188597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1) + A000007 (A367584 (n + 1)).toNat

end

end A367614.P4712873980555188597

/-! ## A367614.P2801536056517116458

`A367616(n+1)+A000038(A007635(n+2))`
-/

namespace A367614.P2801536056517116458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1) + A000038 (A007635 (n + 2)).toNat

end

end A367614.P2801536056517116458

/-! ## A367614.P12444692963726697213

`A367616(n+1)*A367622(A324763(n+2))`
-/

namespace A367614.P12444692963726697213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1) * A367622 (A324763 (n + 2)).toNat

end

end A367614.P12444692963726697213

/-! ## A367614.P5467212340034881088

`or(A000122(A196157(n+1)), A367616(n+1))`
-/

namespace A367614.P5467212340034881088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000122 (A196157 (n + 1)).toNat) (A367616 (n + 1))

end

end A367614.P5467212340034881088

/-! ## A367614.P18330220382066307788

`A367616(n+1)+A010815(A137871(2*n+1))`
-/

namespace A367614.P18330220382066307788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367616 (n + 1) + A010815 (A137871 (2 * n + 1)).toNat

end

end A367614.P18330220382066307788

/-!
# A367615: Numbers that have a comma-successor.

The programs for A367615, the canonical program `A367615.P17739915292752621124` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367615 has offset 1).

The definition of A367615 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367615.P17739915292752621124

`comp[A367341(1+n)-1]+1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A367615

/-- `comp[A367341(1+n)-1]+1` -/
def P17739915292752621124.Spec : Prop :=
  ∀ n, (P17739915292752621124.a n : ℤ) = A367615 (n + 1)

theorem P17739915292752621124.correct : P17739915292752621124.Spec := by
  intro n
  simp only [A367615, Nat.add_sub_cancel]

end A367615

/-! ## A367615.P7273557682598528973

`∪[A367346(n+1), A367613(n+1)]`
-/

namespace A367615.P7273557682598528973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367346 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367613 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367615.P7273557682598528973

namespace A367615

/-- `∪[A367346(n+1), A367613(n+1)]` -/
def P7273557682598528973.Spec : Prop :=
  ∀ n, (P7273557682598528973.a n : ℤ) = A367615 (n + 1)

end A367615

/-! ## A367615.P5759434124641520955

`lt[0, A367338(1+n)]+1`
-/

namespace A367615.P5759434124641520955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367338 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A367615.P5759434124641520955

namespace A367615

/-- `lt[0, A367338(1+n)]+1` -/
def P5759434124641520955.Spec : Prop :=
  ∀ n, (P5759434124641520955.a n : ℤ) = A367615 (n + 1)

end A367615

/-! ## A367615.P16029646237574028149

`lt[0, A367339(n+1)]+1`
-/

namespace A367615.P16029646237574028149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367339 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A367615.P16029646237574028149

namespace A367615

/-- `lt[0, A367339(n+1)]+1` -/
def P16029646237574028149.Spec : Prop :=
  ∀ n, (P16029646237574028149.a n : ℤ) = A367615 (n + 1)

end A367615

/-! ## A367615.P17938381960788067934

`lt[0, A367622(n+1)]+1`
-/

namespace A367615.P17938381960788067934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367622 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A367615.P17938381960788067934

namespace A367615

/-- `lt[0, A367622(n+1)]+1` -/
def P17938381960788067934.Spec : Prop :=
  ∀ n, (P17938381960788067934.a n : ℤ) = A367615 (n + 1)

end A367615

/-! ## A367615.P6429238434988299646

`lt[A343321(A256756(n)), A255594(n)]`
-/

namespace A367615.P6429238434988299646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343321 (A256756 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255594 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367615.P6429238434988299646

namespace A367615

/-- `lt[A343321(A256756(n)), A255594(n)]` -/
def P6429238434988299646.Spec : Prop :=
  ∀ n, (P6429238434988299646.a n : ℤ) = A367615 (n + 1)

end A367615

/-! ## A367615.P1061177170792547520

`lt[A113019(A113019(n)), A169707(n+1)]`
-/

namespace A367615.P1061177170792547520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113019 (A113019 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169707 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367615.P1061177170792547520

namespace A367615

/-- `lt[A113019(A113019(n)), A169707(n+1)]` -/
def P1061177170792547520.Spec : Prop :=
  ∀ n, (P1061177170792547520.a n : ℤ) = A367615 (n + 1)

end A367615

/-! ## A367615.P14473238509642476683

`lt[A053735(A112344(2*n+1)), A030102(n)]`
-/

namespace A367615.P14473238509642476683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 (A112344 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030102 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367615.P14473238509642476683

namespace A367615

/-- `lt[A053735(A112344(2*n+1)), A030102(n)]` -/
def P14473238509642476683.Spec : Prop :=
  ∀ n, (P14473238509642476683.a n : ℤ) = A367615 (n + 1)

end A367615

/-! ## A367615.P12600236900029638504

`comp[9*A116505(col(n)+1)]`
-/

namespace A367615.P12600236900029638504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A116505 (SequenceMachineLib.triCol n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A367615.P12600236900029638504

namespace A367615

/-- `comp[9*A116505(col(n)+1)]` -/
def P12600236900029638504.Spec : Prop :=
  ∀ n, (P12600236900029638504.a n : ℤ) = A367615 (n + 1)

end A367615

/-! ## A367615.P1765844572569547276

`comp[9*(n+1)%A289429(n)]`
-/

namespace A367615.P1765844572569547276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * Int.tmod (n + 1 : ℤ) (A289429 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A367615.P1765844572569547276

namespace A367615

/-- `comp[9*(n+1)%A289429(n)]` -/
def P1765844572569547276.Spec : Prop :=
  ∀ n, (P1765844572569547276.a n : ℤ) = A367615 (n + 1)

end A367615

/-! ## A367615.P7724546982790960124

`comp[9*fp[n!]]`
-/

namespace A367615.P7724546982790960124
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * SequenceMachineLib.nth (fun j => n < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A367615.P7724546982790960124

namespace A367615

/-- `comp[9*fp[n!]]` -/
def P7724546982790960124.Spec : Prop :=
  ∀ n, (P7724546982790960124.a n : ℤ) = A367615 (n + 1)

end A367615

/-!
# A367617: a(n) is the most remote positive ancestor of n in the comma-child graph.

The programs for A367617, there is no canonical definition to state claims against.
-/

/-! ## A367617.P14420303277609626506

`A367366(n+1)%A230694(n+1)`
-/

namespace A367617.P14420303277609626506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367366 (n + 1)) (A230694 (n + 1))

end

end A367617.P14420303277609626506

/-! ## A367617.P10681017865198320314

`A367366(n+1)%A106605(A102541(n))`
-/

namespace A367617.P10681017865198320314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367366 (n + 1)) (A106605 (A102541 n).toNat)

end

end A367617.P10681017865198320314

/-! ## A367617.P15117517530663469227

`A367366(n+1)+A000007(A063108(n+1))`
-/

namespace A367617.P15117517530663469227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367366 (n + 1) + A000007 (A063108 (n + 1)).toNat

end

end A367617.P15117517530663469227

/-! ## A367617.P12881696679471526371

`A367366(n+1)+A079260(A001263(n+1))`
-/

namespace A367617.P12881696679471526371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367366 (n + 1) + A079260 (A001263 (n + 1)).toNat

end

end A367617.P12881696679471526371

/-! ## A367617.P11283193496967943329

`A005131(A165334(n+1))*A367366(n+1)`
-/

namespace A367617.P11283193496967943329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005131 (A165334 (n + 1)).toNat * A367366 (n + 1)

end

end A367617.P11283193496967943329

/-! ## A367617.P3820732386737248845

`A367366(n+1)^A367622(A102541(3*n))`
-/

namespace A367617.P3820732386737248845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A367366 (n + 1) : ℚ) ^ (A367622 (A102541 (3 * n)).toNat : ℤ)

end

end A367617.P3820732386737248845

/-! ## A367617.P1775988935446664288

`A327401(A051377(n+1)+1)%2*A367366(n+1)`
-/

namespace A367617.P1775988935446664288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327401 (A051377 (n + 1) + 1).toNat) 2 * A367366 (n + 1)

end

end A367617.P1775988935446664288

/-! ## A367617.P16833819170560860669

`A367366(n+1)+A000007(A136259(n+1))`
-/

namespace A367617.P16833819170560860669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367366 (n + 1) + A000007 (A136259 (n + 1)).toNat

end

end A367617.P16833819170560860669

/-! ## A367617.P12027019275425721497

`A367366(n+1)+A281302(A141558(n+1))`
-/

namespace A367617.P12027019275425721497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367366 (n + 1) + A281302 (A141558 (n + 1)).toNat

end

end A367617.P12027019275425721497

/-! ## A367617.P2242222654563274762

`A367366(n+1)+A128407(A340045(n+1))`
-/

namespace A367617.P2242222654563274762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367366 (n + 1) + A128407 (A340045 (n + 1)).toNat

end

end A367617.P2242222654563274762

/-!
# A367620: The unique infinite sequence of positive numbers in which each term is a comma-child of the previous term.

The programs for A367620, there is no canonical definition to state claims against.
-/

/-! ## A367620.P14940412986639829552

`A367338(a(n-1))` with `a(0)=20`
-/

namespace A367620.P14940412986639829552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [20] fun n a =>
  A367338 (a (n - 1)).toNat

end

end A367620.P14940412986639829552

/-! ## A367620.P659701079901758668

`eq[20, A367366(n+1)]+1`
-/

namespace A367620.P659701079901758668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367366 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A367620.P659701079901758668

/-! ## A367620.P1827624861050370602

`eq[20, A367366(A028310(n))]`
-/

namespace A367620.P1827624861050370602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367366 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A367620.P1827624861050370602

/-! ## A367620.P3438032710159362624

`A020725(eq[20, A367366(n+1)])`
-/

namespace A367620.P3438032710159362624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367366 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A367620.P3438032710159362624

/-!
# A367622: Number of comma-children of n in base 10.

The programs for A367622, there is no canonical definition to state claims against.
-/

/-! ## A367622.P349343260700825379

`A054635(n)^A059058(A107430(n))`
-/

namespace A367622.P349343260700825379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054635 n : ℚ) ^ (A059058 (A107430 n).toNat : ℤ)

end

end A367622.P349343260700825379

/-! ## A367622.P7375993466502673976

`A151899(A215561(n)+2)`
-/

namespace A367622.P7375993466502673976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151899 (A215561 n + 2).toNat

end

end A367622.P7375993466502673976

/-! ## A367622.P2086621888522365002

`A214269(gcd(∏{p}[1+n, -#], A054760(n)))`
-/

namespace A367622.P2086621888522365002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214269 (Int.gcd (∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ))) (A054760 n))

end

end A367622.P2086621888522365002

/-! ## A367622.P17440590442282581936

`A000161(A000161(n)*A264379(n+1))`
-/

namespace A367622.P17440590442282581936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 (A000161 n * A264379 (n + 1)).toNat

end

end A367622.P17440590442282581936

/-! ## A367622.P15769412204752535805

`A091602(gcd(A352541(n), A367225(2*(n+1))))`
-/

namespace A367622.P15769412204752535805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091602 (Int.gcd (A352541 n) (A367225 (2 * (n + 1))))

end

end A367622.P15769412204752535805

/-!
# A367623: Number of comma-children of n in base 3.

The programs for A367623, the canonical program `A367623.P16011491054001822898` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367623 has offset 1).

The definition of A367623 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9995 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367623.P10055668968949043038

`A000122(C(2, A277749(5+n)))`
-/

namespace A367623.P10055668968949043038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (Nat.choose 2 (A277749 (5 + n)).toNat)

end

end A367623.P10055668968949043038

namespace A367623

/-- `A000122(C(2, A277749(5+n)))` -/
def P10055668968949043038.Spec : Prop :=
  ∀ n, P10055668968949043038.a n = A367623 (n + 1)

end A367623

/-! ## A367623.P10597219210406896911

`2-A349465(C(2, A277749(n+5)))`
-/

namespace A367623.P10597219210406896911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A349465 (Nat.choose 2 (A277749 (n + 5)).toNat)

end

end A367623.P10597219210406896911

namespace A367623

/-- `2-A349465(C(2, A277749(n+5)))` -/
def P10597219210406896911.Spec : Prop :=
  ∀ n, P10597219210406896911.a n = A367623 (n + 1)

end A367623

/-! ## A367623.P16011491054001822898

`Δ[A122586(n+5)]+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A367623

/-- `Δ[A122586(n+5)]+1` -/
def P16011491054001822898.Spec : Prop :=
  ∀ n, P16011491054001822898.a n = A367623 (n + 1)

theorem P16011491054001822898.correct : P16011491054001822898.Spec := by
  intro n
  simp only [A367623, Nat.add_sub_cancel]

end A367623

/-! ## A367623.P15160679696563441911

`Δ[A003137(A030335(n+5))]+1`
-/

namespace A367623.P15160679696563441911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (A030335 (n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A367623.P15160679696563441911

namespace A367623

/-- `Δ[A003137(A030335(n+5))]+1` -/
def P15160679696563441911.Spec : Prop :=
  ∀ n, P15160679696563441911.a n = A367623 (n + 1)

end A367623

/-! ## A367623.P14015888618808195308

`Δ[A030363(A030367(n+5))]+1`
-/

namespace A367623.P14015888618808195308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030363 (A030367 (n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A367623.P14015888618808195308

namespace A367623

/-- `Δ[A030363(A030367(n+5))]+1` -/
def P14015888618808195308.Spec : Prop :=
  ∀ n, P14015888618808195308.a n = A367623 (n + 1)

end A367623

/-!
# A367624: 2-adic valuation of A123581(2*n).

The programs for A367624, the canonical program `A367624.P11733907382784255420` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367624 has offset 1).

The definition of A367624 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367624.P11733907382784255420

`val(A123581(2*(1+n)), 2)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A367624

/-- `val(A123581(2*(1+n)), 2)` -/
def P11733907382784255420.Spec : Prop :=
  ∀ n, (P11733907382784255420.a n : ℤ) = A367624 (n + 1)

theorem P11733907382784255420.correct : P11733907382784255420.Spec := by
  intro n
  simp only [A367624, Nat.add_sub_cancel]

end A367624

/-! ## A367624.P16876765745289254395

`val(A076271(2*(2+n)), 2)`
-/

namespace A367624.P16876765745289254395
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A076271 (2 * (2 + n))).toNat 2

end

end A367624.P16876765745289254395

namespace A367624

/-- `val(A076271(2*(2+n)), 2)` -/
def P16876765745289254395.Spec : Prop :=
  ∀ n, (P16876765745289254395.a n : ℤ) = A367624 (n + 1)

end A367624

/-! ## A367624.P11702854803744383362

`val(A036441(2*n+3), 2)`
-/

namespace A367624.P11702854803744383362
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A036441 (2 * n + 3)).toNat 2

end

end A367624.P11702854803744383362

namespace A367624

/-- `val(A036441(2*n+3), 2)` -/
def P11702854803744383362.Spec : Prop :=
  ∀ n, (P11702854803744383362.a n : ℤ) = A367624 (n + 1)

end A367624

/-! ## A367624.P1332090075085886605

`val(A367504(2*n+3)/2, 2)`
-/

namespace A367624.P1332090075085886605
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((A367504 (2 * n + 3) : ℚ) / 2)).toNat 2

end

end A367624.P1332090075085886605

namespace A367624

/-- `val(A367504(2*n+3)/2, 2)` -/
def P1332090075085886605.Spec : Prop :=
  ∀ n, (P1332090075085886605.a n : ℤ) = A367624 (n + 1)

end A367624

/-! ## A367624.P11593115865390245268

`val(A180107(A000265(2*n+5)), 2)`
-/

namespace A367624.P11593115865390245268
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A180107 (A000265 (2 * n + 5)).toNat).toNat 2

end

end A367624.P11593115865390245268

namespace A367624

/-- `val(A180107(A000265(2*n+5)), 2)` -/
def P11593115865390245268.Spec : Prop :=
  ∀ n, (P11593115865390245268.a n : ℤ) = A367624 (n + 1)

end A367624

/-! ## A367624.P16324263738513079736

`val(A180107(Δ[A032742(2*(n+2))²]), 2)`
-/

namespace A367624.P16324263738513079736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (2 * (n + 2)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A180107 (f1 (n + 1) - f1 n).toNat).toNat 2

end

end A367624.P16324263738513079736

namespace A367624

/-- `val(A180107(Δ[A032742(2*(n+2))²]), 2)` -/
def P16324263738513079736.Spec : Prop :=
  ∀ n, (P16324263738513079736.a n : ℤ) = A367624 (n + 1)

end A367624

/-! ## A367624.P14701347837982916921

`A005361(gcd(A011782(3*n+2), A036441(2*n+3)))`
-/

namespace A367624.P14701347837982916921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (Int.gcd (A011782 (3 * n + 2)) (A036441 (2 * n + 3)))

end

end A367624.P14701347837982916921

namespace A367624

/-- `A005361(gcd(A011782(3*n+2), A036441(2*n+3)))` -/
def P14701347837982916921.Spec : Prop :=
  ∀ n, P14701347837982916921.a n = A367624 (n + 1)

end A367624

/-! ## A367624.P9150413012370834973

`A007814(A123581(2*(n+1)))`
-/

namespace A367624.P9150413012370834973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A123581 (2 * (n + 1))).toNat

end

end A367624.P9150413012370834973

namespace A367624

/-- `A007814(A123581(2*(n+1)))` -/
def P9150413012370834973.Spec : Prop :=
  ∀ n, P9150413012370834973.a n = A367624 (n + 1)

end A367624

/-!
# A367625: (A036991(n)-1)/2.

The programs for A367625, there is no canonical definition to state claims against.
-/

/-! ## A367625.P7895906783302925385

`(A036991(n+2)-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A367625.P7895906783302925385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036991 (n + 2) - 1 : ℚ) / 2

end

end A367625.P7895906783302925385

/-! ## A367625.P8140424130369349529

`floor(A036991(n+2)/2)`
-/

namespace A367625.P8140424130369349529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A036991 (n + 2) : ℚ) / 2⌋

end

end A367625.P8140424130369349529

/-! ## A367625.P5605568461826395095

`∑[floor(A367626(n+1)/2)]`
-/

namespace A367625.P5605568461826395095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A367626 (n + 1) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367625.P5605568461826395095

/-! ## A367625.P4330438173115780259

`∑[A243071(A367626(n+1))]`
-/

namespace A367625.P4330438173115780259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243071 (A367626 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367625.P4330438173115780259

/-! ## A367625.P9889670973664008539

`A014682(A036991(n+2)-1)`
-/

namespace A367625.P9889670973664008539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A036991 (n + 2) - 1).toNat

end

end A367625.P9889670973664008539

/-! ## A367625.P14301479683388484270

`∑[A051953(Δ[A036991(n+1)])]`
-/

namespace A367625.P14301479683388484270
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036991 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367625.P14301479683388484270

/-! ## A367625.P10826612288763693561

`record[and(n, A343049(n))]`
-/

namespace A367625.P10826612288763693561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (A343049 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367625.P10826612288763693561

/-! ## A367625.P5626984739747409644

`A004524(A036991(n+2))`
-/

namespace A367625.P5626984739747409644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A036991 (n + 2)).toNat

end

end A367625.P5626984739747409644

/-! ## A367625.P769731307910622818

`A002265(A036994(n+2))`
-/

namespace A367625.P769731307910622818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A036994 (n + 2)).toNat

end

end A367625.P769731307910622818

/-! ## A367625.P7451461667911647926

`lt[A000217(n), A016921(A342603(n))]`
-/

namespace A367625.P7451461667911647926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 (A342603 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367625.P7451461667911647926

/-!
# A367626: First differences of A036991.

The programs for A367626, there is no canonical definition to state claims against.
-/

/-! ## A367626.P14941695187912614615

`Δ[A036991(1+n)]`
-/

namespace A367626.P14941695187912614615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036991 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A367626.P14941695187912614615

/-! ## A367626.P8328039888539056705

`2^A367627(1+n)`
-/

namespace A367626.P8328039888539056705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A367627 (1 + n) : ℤ)

end

end A367626.P8328039888539056705

/-! ## A367626.P7342187977086552616

`Δ[lt[n, 2^A114567(n)]]`
-/

namespace A367626.P7342187977086552616
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A114567 n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℚ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A367626.P7342187977086552616

/-! ## A367626.P6450237568534247934

`A036991(n+2)-A036991(n+1)`
-/

namespace A367626.P6450237568534247934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036991 (n + 2) - A036991 (n + 1)

end

end A367626.P6450237568534247934

/-! ## A367626.P7983657303468134111

`Δ[A036994(n+1)/2]`
-/

namespace A367626.P7983657303468134111
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036994 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A367626.P7983657303468134111

/-! ## A367626.P13370901994130344250

`A000010(Δ[A036994(n+1)])`
-/

namespace A367626.P13370901994130344250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (f1 (n + 1) - f1 n).toNat

end

end A367626.P13370901994130344250

/-! ## A367626.P14927151608204540345

`runs[fp[A036991(n+1)]]`
-/

namespace A367626.P14927151608204540345
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036991 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A367626.P14927151608204540345

/-!
# A367627: a(n) = log_2(A367626(n)).

The programs for A367627, there is no canonical definition to state claims against.
-/

/-! ## A367627.P5306845521194806203

`log2(A367626(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A367627.P5306845521194806203
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A367626 (n + 1) : ℝ)

end

end A367627.P5306845521194806203

/-! ## A367627.P17851420654233829563

`val(A367626(1+n), 2)`
-/

namespace A367627.P17851420654233829563
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A367626 (1 + n)).toNat 2

end

end A367627.P17851420654233829563

/-! ## A367627.P17990314765487400722

`log2(Δ[A036991(1+n)])`
-/

namespace A367627.P17990314765487400722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036991 (1 + n)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ)

end

end A367627.P17990314765487400722

/-! ## A367627.P4101129361633766475

`val(Δ[A036991(n+1)], 2)`
-/

namespace A367627.P4101129361633766475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036991 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A367627.P4101129361633766475

/-! ## A367627.P14038224900525685154

`log2(Δ[lt[n, 2^A114567(n)]])`
-/

namespace A367627.P14038224900525685154
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A114567 n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℚ) < f3 j) n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ)

end

end A367627.P14038224900525685154

/-! ## A367627.P15038668471151433804

`A001222(Δ[A036991(n+1)])`
-/

namespace A367627.P15038668471151433804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (f1 (n + 1) - f1 n).toNat

end

end A367627.P15038668471151433804

/-! ## A367627.P6723920748136047280

`A056239(Δ[A036991(n+1)])`
-/

namespace A367627.P6723920748136047280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (f1 (n + 1) - f1 n).toNat

end

end A367627.P6723920748136047280

/-! ## A367627.P12434118033045130727

`A000120(A367626(n+1)-1)`
-/

namespace A367627.P12434118033045130727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A367626 (n + 1) - 1).toNat

end

end A367627.P12434118033045130727

/-! ## A367627.P1405184787140554362

`A064918(A367626(n+1)+2)`
-/

namespace A367627.P1405184787140554362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064918 (A367626 (n + 1) + 2).toNat

end

end A367627.P1405184787140554362

/-! ## A367627.P9925575418760093304

`log2(Δ[A036994(1+n)])-1`
-/

namespace A367627.P9925575418760093304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036994 (1 + n)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ) - 1

end

end A367627.P9925575418760093304

/-! ## A367627.P12733980017114401949

`log2(Δ[A036994(n+1)/2])`
-/

namespace A367627.P12733980017114401949
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036994 (n + 1) : ℚ) / 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ)

end

end A367627.P12733980017114401949

/-!
# A367628: Sum of the divisors of n <= tau(n).

The programs for A367628, there is no canonical definition to state claims against.
-/

/-! ## A367628.P13339548698966675436

`A126212(n+1)/A368025(A368025(n))`
-/

namespace A367628.P13339548698966675436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126212 (n + 1) : ℚ) / (A368025 (A368025 n).toNat : ℚ)

end

end A367628.P13339548698966675436

/-!
# A367629: a(n) = 2^2^(n + 1) - 2^(n + 2).

The programs for A367629, there is no canonical definition to state claims against.
-/

/-! ## A367629.P5530415991553905167

`A000325(A000079(n+2))-A000079(n+2)`
-/

namespace A367629.P5530415991553905167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000325 (A000079 (n + 2)).toNat - A000079 (n + 2)

end

end A367629.P5530415991553905167

/-!
# A367630: Numbers k such that at least one 3-smooth number with k prime factors (counted with multiplicity) is the average of a twin prime pair.

The programs for A367630, there is no canonical definition to state claims against.
-/

/-! ## A367630.P10787187677390002136

`A038179(n+1)-A108498(A296952(n+1))`
-/

namespace A367630.P10787187677390002136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038179 (n + 1) - A108498 (A296952 (n + 1)).toNat

end

end A367630.P10787187677390002136

/-! ## A367630.P17290072701302112536

`A327528(A219045(n+1))+A005153(n+1)`
-/

namespace A367630.P17290072701302112536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327528 (A219045 (n + 1)).toNat + A005153 (n + 1)

end

end A367630.P17290072701302112536

/-! ## A367630.P4781845092518237160

`A229489(n+1)-A000122(A011782(n)+1)+1`
-/

namespace A367630.P4781845092518237160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229489 (n + 1) - A000122 (A011782 n + 1).toNat + 1

end

end A367630.P4781845092518237160

/-! ## A367630.P7681048070723667572

`A378660(A334829(n+1))+A005153(n+1)`
-/

namespace A367630.P7681048070723667572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378660 (A334829 (n + 1)).toNat + A005153 (n + 1)

end

end A367630.P7681048070723667572

/-! ## A367630.P3043942936242588358

`lt[A018783(n), A253580(A084938(n+3)+n)]`
-/

namespace A367630.P3043942936242588358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253580 (A084938 (n + 3) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367630.P3043942936242588358

/-!
# A367632: Numbers k with at least one pair of adjacent divisors i,j of k with i < j such that i' > j'. Here, n' denotes the arithmetic derivative of n.

The programs for A367632, there is no canonical definition to state claims against.
-/

/-! ## A367632.P14311629059135393215

`∪[A137428(1+n), A173547(n)]`
-/

namespace A367632.P14311629059135393215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137428 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173547 (n + 15)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367632.P14311629059135393215

/-! ## A367632.P6419506833242867298

`∪[A137428(n+1), A169644(n+1)]`
-/

namespace A367632.P6419506833242867298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169644 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367632.P6419506833242867298

/-! ## A367632.P5890184084254252396

`∪[A137428(n+1), A328149(n+1)]`
-/

namespace A367632.P5890184084254252396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328149 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367632.P5890184084254252396

/-! ## A367632.P2686221541031683817

`∪[A137428(n+1), A330893(n+1)]`
-/

namespace A367632.P2686221541031683817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330893 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367632.P2686221541031683817

/-! ## A367632.P14773061967526642314

`∪[A137428(n+1), A369333(n+1)]`
-/

namespace A367632.P14773061967526642314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369333 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367632.P14773061967526642314

/-! ## A367632.P6863591771612807767

`∪[A137428(n+1), A369334(n+1)]`
-/

namespace A367632.P6863591771612807767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369334 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367632.P6863591771612807767

/-! ## A367632.P18425093576745774734

`∪[A137428(n+1), A137883(n+3)]`
-/

namespace A367632.P18425093576745774734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137883 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367632.P18425093576745774734

/-! ## A367632.P15568517873052696468

`∪[A137428(n+1), A173727(n+8)]`
-/

namespace A367632.P15568517873052696468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137428 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173727 (n + 8)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A367632.P15568517873052696468

/-!
# A367633: Sum of the nontrivial divisors of n whose arithmetic derivative is coprime to n.

The programs for A367633, there is no canonical definition to state claims against.
-/

/-! ## A367633.P9886617393868239791

`A053616(A130883(2*n+3)-A048250(n+1))`
-/

namespace A367633.P9886617393868239791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053616 (A130883 (2 * n + 3) - A048250 (n + 1)).toNat

end

end A367633.P9886617393868239791

/-! ## A367633.P14847213517996239196

`A319057(∏{d}[∏{p}[n+1, #], #])`
-/

namespace A367633.P14847213517996239196
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319057 (∏ d ∈ Nat.divisors (f1 n), d)

end

end A367633.P14847213517996239196

/-! ## A367633.P10271264426752600727

`A072088(∏{p}[n+1, #+1])-1`
-/

namespace A367633.P10271264426752600727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (∏ p ∈ Nat.primeFactors (f1 n), (p + 1)) - 1

end

end A367633.P10271264426752600727

/-! ## A367633.P14027305839851800804

`A089867(∏{p}[n+1, #+1]-1)`
-/

namespace A367633.P14027305839851800804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 (∏ p ∈ Nat.primeFactors (f1 n), (p + 1) - 1)

end

end A367633.P14027305839851800804

/-! ## A367633.P1010978164598552388

`A161980(∏{p}[n+1, #+1])-1`
-/

namespace A367633.P1010978164598552388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161980 (∏ p ∈ Nat.primeFactors (f1 n), (p + 1)) - 1

end

end A367633.P1010978164598552388

/-!
# A367634: Array read by descending antidiagonals, where row n=0 lists the natural numbers and where each new row n=1,2,... is found by taking the number n in the previous row, and "leaping" it over the next n terms to its right, keeping the other numbers fixed (see example).

The programs for A367634, there is no canonical definition to state claims against.
-/

/-! ## A367634.P9629069886859359886

`A091222(A382429(n)+A165122(3*n+1))`
-/

namespace A367634.P9629069886859359886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091222 (A382429 n + A165122 (3 * n + 1)).toNat

end

end A367634.P9629069886859359886

/-! ## A367634.P10677798001432551933

`A374998(A230435(n))`
-/

namespace A367634.P10677798001432551933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374998 (A230435 n).toNat

end

end A367634.P10677798001432551933

/-! ## A367634.P626792694328239667

`A195663(n)-A070204(A282366(n))`
-/

namespace A367634.P626792694328239667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195663 n - A070204 (A282366 n).toNat

end

end A367634.P626792694328239667

/-! ## A367634.P1939961969436069249

`A195663(n)/A003557(A099901(n))`
-/

namespace A367634.P1939961969436069249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A195663 n : ℚ) / (A003557 (A099901 n).toNat : ℚ)

end

end A367634.P1939961969436069249

/-! ## A367634.P2782514732584111037

`gcd(A195663(n), A234007(A245397(n)))`
-/

namespace A367634.P2782514732584111037
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A195663 n) (A234007 (A245397 n).toNat)

end

end A367634.P2782514732584111037

/-!
# A367635: Variation of the "Comma sequence" A121805: allow one or more digits from both a(n-1) and a(n) to form the magnitude of the difference |a(n) - a(n-1)|, always choosing the minimum possible distinct value for a(n).

The programs for A367635, there is no canonical definition to state claims against.
-/

/-! ## A367635.P13369897718842948062

`A367645(A099145(n+1)+1)`
-/

namespace A367635.P13369897718842948062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367645 (A099145 (n + 1) + 1).toNat

end

end A367635.P13369897718842948062

/-!
# A367636: a(n) is the number of distinct combinations that can be created by painting the sections on a shape with n divisions that rotates around its center and consists of 4 identical arms at 90-degree intervals.

The programs for A367636, the canonical program `A367636.P8465079246902685910` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367636 has offset 1).

The definition of A367636 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367636.P8465079246902685910

`ogf((2-32x+84x^2)/(1-22x+104x^2-128x^3))`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A367636

/-- `ogf((2-32x+84x^2)/(1-22x+104x^2-128x^3))` -/
def P8465079246902685910.Spec : Prop :=
  ∀ n, P8465079246902685910.a n = A367636 (n + 1)

theorem P8465079246902685910.correct : P8465079246902685910.Spec := by
  intro n
  simp only [A367636, Nat.add_sub_cancel]

end A367636

/-! ## A367636.P11897931582823307290

`2^(4*(n+1)-5)+2^(2*(n+1)-3)+2^n`
-/

namespace A367636.P11897931582823307290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((4 * (n + 1) : ℤ) - 5 : ℤ) + (2 : ℚ) ^ ((2 * (n + 1) : ℤ) - 3 : ℤ) + (2 ^ n : ℚ)

end

end A367636.P11897931582823307290

namespace A367636

/-- `2^(4*(n+1)-5)+2^(2*(n+1)-3)+2^n` -/
def P11897931582823307290.Spec : Prop :=
  ∀ n, P11897931582823307290.a n = (A367636 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11897931582823307290.correct : P11897931582823307290.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A367636, Nat.add_sub_cancel, A367636.P11897931582823307290.a, A367636.P8465079246902685910.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A367636

/-! ## A367636.P11206046677423416586

`(A081342(n)+1)*2^n`
-/

namespace A367636.P11206046677423416586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A081342 n + 1) * (2 ^ n : ℤ)

end

end A367636.P11206046677423416586

namespace A367636

/-- `(A081342(n)+1)*2^n` -/
def P11206046677423416586.Spec : Prop :=
  ∀ n, P11206046677423416586.a n = A367636 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11206046677423416586.correct : P11206046677423416586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A367636] [A367636.P11206046677423416586.a, A367636.P8465079246902685910.a] [A081342, A081342.P16740611869168890339.a]

end A367636

/-! ## A367636.P2042060363745614682

`A007582(n)*A170939(n)`
-/

namespace A367636.P2042060363745614682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007582 n * A170939 n

end

end A367636.P2042060363745614682

namespace A367636

/-- `A007582(n)*A170939(n)` -/
def P2042060363745614682.Spec : Prop :=
  ∀ n, P2042060363745614682.a n = A367636 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2042060363745614682.correct : P2042060363745614682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A367636] [A367636.P2042060363745614682.a, A367636.P8465079246902685910.a] [A007582, A007582.P14418958717774849752.a, A170939, A170939.P5981676099895761958.a]

end A367636

/-! ## A367636.P12078954344496181009

`A134169(n)*A161168(n)`
-/

namespace A367636.P12078954344496181009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134169 n * A161168 n

end

end A367636.P12078954344496181009

namespace A367636

/-- `A134169(n)*A161168(n)` -/
def P12078954344496181009.Spec : Prop :=
  ∀ n, P12078954344496181009.a n = A367636 (n + 1)

end A367636

/-! ## A367636.P4241018225996942072

`lcm(A161168(n), A170939(n))`
-/

namespace A367636.P4241018225996942072
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A161168 n) (A170939 n)

end

end A367636.P4241018225996942072

namespace A367636

/-- `lcm(A161168(n), A170939(n))` -/
def P4241018225996942072.Spec : Prop :=
  ∀ n, (P4241018225996942072.a n : ℤ) = A367636 (n + 1)

end A367636

/-! ## A367636.P13527488958715299676

`(A020515(n)+1)*A007582(n)`
-/

namespace A367636.P13527488958715299676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020515 n + 1) * A007582 n

end

end A367636.P13527488958715299676

namespace A367636

/-- `(A020515(n)+1)*A007582(n)` -/
def P13527488958715299676.Spec : Prop :=
  ∀ n, P13527488958715299676.a n = A367636 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13527488958715299676.correct : P13527488958715299676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A367636] [A367636.P13527488958715299676.a, A367636.P8465079246902685910.a] [A007582, A007582.P14418958717774849752.a, A020515, A020515.P9986950794544563724.a]

end A367636

/-! ## A367636.P1303998368851607850

`(A006516(n)+1)*A161168(n)`
-/

namespace A367636.P1303998368851607850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006516 n + 1) * A161168 n

end

end A367636.P1303998368851607850

namespace A367636

/-- `(A006516(n)+1)*A161168(n)` -/
def P1303998368851607850.Spec : Prop :=
  ∀ n, P1303998368851607850.a n = A367636 (n + 1)

end A367636

/-! ## A367636.P9357183092828823547

`(A020522(n)+2)*A007582(n)`
-/

namespace A367636.P9357183092828823547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020522 n + 2) * A007582 n

end

end A367636.P9357183092828823547

namespace A367636

/-- `(A020522(n)+2)*A007582(n)` -/
def P9357183092828823547.Spec : Prop :=
  ∀ n, P9357183092828823547.a n = A367636 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9357183092828823547.correct : P9357183092828823547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A367636] [A367636.P9357183092828823547.a, A367636.P8465079246902685910.a] [A007582, A007582.P14418958717774849752.a, A020522, A020522.P10227953348410881457.a]

end A367636

/-! ## A367636.P1036060768323248360

`(A006516(n)+A000079(n))*A170939(n)`
-/

namespace A367636.P1036060768323248360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006516 n + A000079 n) * A170939 n

end

end A367636.P1036060768323248360

namespace A367636

/-- `(A006516(n)+A000079(n))*A170939(n)` -/
def P1036060768323248360.Spec : Prop :=
  ∀ n, P1036060768323248360.a n = A367636 (n + 1)

end A367636

/-!
# A367637: G.f. A(x) satisfies A(x) = 1 / (1 - x * A(x^6)).

The programs for A367637, there is no canonical definition to state claims against.
-/

/-! ## A367637.P14300883175625567233

`A028310(Δ[A005708(n+4)])`
-/

namespace A367637.P14300883175625567233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005708 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (f1 (n + 1) - f1 n).toNat

end

end A367637.P14300883175625567233

/-! ## A367637.P3775282251579998399

`A000720(A000040(a(n-1)+a(n-6)))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=1, a(6)=1`
-/

namespace A367637.P3775282251579998399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1, 1, 1] fun n a =>
  A000720 (A000040 (a (n - 1) + a (n - 6)).toNat).toNat

end

end A367637.P3775282251579998399

/-! ## A367637.P5881252580011807853

`A026262(A026262(a(n-1)+a(n-6)))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=1, a(6)=1`
-/

namespace A367637.P5881252580011807853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1, 1, 1] fun n a =>
  A026262 (A026262 (a (n - 1) + a (n - 6)).toNat).toNat

end

end A367637.P5881252580011807853

/-! ## A367637.P18106225302305337510

`A370655(A370655(a(n-1)+a(n-6)))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=1, a(6)=1`
-/

namespace A367637.P18106225302305337510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 1, 1, 1] fun n a =>
  A370655 (A370655 (a (n - 1) + a (n - 6)).toNat).toNat

end

end A367637.P18106225302305337510

/-!
# A367639: G.f. A(x) satisfies A(x) = (1 + x)^2 + x*A(x)^2 / (1 + x).

The programs for A367639, the canonical program `A367639.P17701169513123455368` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367639 has offset 0).

The definition of A367639 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367639.P17701169513123455368

`∑{#}[n, C(#+2, n-#)*C(2*#, #)/(#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A367639

/-- `∑{#}[n, C(#+2, n-#)*C(2*#, #)/(#+1)]` -/
def P17701169513123455368.Spec : Prop :=
  ∀ n, P17701169513123455368.a n = (A367639 n : ℚ)

end A367639

/-! ## A367639.P17908952057911943072

`A025227(1+n)+A025227(n)`
-/

namespace A367639.P17908952057911943072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025227 (1 + n) + A025227 n

end

end A367639.P17908952057911943072

namespace A367639

/-- `A025227(1+n)+A025227(n)` -/
def P17908952057911943072.Spec : Prop :=
  ∀ n, P17908952057911943072.a n = A367639 n

end A367639

/-! ## A367639.P692385002995442440

`abs(Δ[A025227(n)*A033999(n)])`
-/

namespace A367639.P692385002995442440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025227 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A367639.P692385002995442440

namespace A367639

/-- `abs(Δ[A025227(n)*A033999(n)])` -/
def P692385002995442440.Spec : Prop :=
  ∀ n, P692385002995442440.a n = A367639 n

end A367639

/-! ## A367639.P4960251233884566417

`A179190(n+1)-Δ[floor(A179190(n)/2)]`
-/

namespace A367639.P4960251233884566417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A179190 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179190 (n + 1) - (f1 (n + 1) - f1 n)

end

end A367639.P4960251233884566417

namespace A367639

/-- `A179190(n+1)-Δ[floor(A179190(n)/2)]` -/
def P4960251233884566417.Spec : Prop :=
  ∀ n, P4960251233884566417.a n = A367639 n

end A367639

/-!
# A367640: G.f. A(x) satisfies A(x) = (1 + x)^2 + x*A(x)^3 / (1 + x)^2.

The programs for A367640, the canonical program `A367640.P9628808967965583752` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367640 has offset 0).

The definition of A367640 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367640.P9628808967965583752

`∑{#}[n, C(2*#+2, n-#)*C(3*#, #)/(2*#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A367640

/-- `∑{#}[n, C(2*#+2, n-#)*C(3*#, #)/(2*#+1)]` -/
def P9628808967965583752.Spec : Prop :=
  ∀ n, P9628808967965583752.a n = (A367640 n : ℚ)

end A367640

/-!
# A367641: G.f. A(x) satisfies A(x) = (1 + x)^2 + x*A(x)^4 / (1 + x)^3.

The programs for A367641, the canonical program `A367641.P7785021633844178911` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367641 has offset 0).

The definition of A367641 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367641.P7785021633844178911

`∑{#}[n, C(3*#+2, n-#)*C(4*#, #)/(3*#+1)]`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A367641

/-- `∑{#}[n, C(3*#+2, n-#)*C(4*#, #)/(3*#+1)]` -/
def P7785021633844178911.Spec : Prop :=
  ∀ n, P7785021633844178911.a n = (A367641 n : ℚ)

end A367641

/-! ## A367641.P8476788602416179083

`A381939(n)-a(n-1)` with `a(0)=1`
-/

namespace A367641.P8476788602416179083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A381939 n - a (n - 1)

end

end A367641.P8476788602416179083

namespace A367641

/-- `A381939(n)-a(n-1)` -/
def P8476788602416179083.Spec : Prop :=
  ∀ n, P8476788602416179083.a n = A367641 n

end A367641

/-!
# A367643: Number of equivalence classes of degree n integer polynomials whose discriminants are powers of 2 (in absolute value).

The programs for A367643, there is no canonical definition to state claims against.
-/

/-! ## A367643.P14214094974963434313

`∑{d}[n+1, A193621(#-1)*A317930((n+1)/#)]`
-/

namespace A367643.P14214094974963434313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A193621 (d - 1) * A317930 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A367643.P14214094974963434313

/-!
# A367644: Number of maximal independent vertex sets and minimal vertex covers in the n-trapezohedral graph.

The programs for A367644, the canonical program `A367644.P4056610644672707707` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367644 has offset 1).

The definition of A367644 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367644.P14362960759510793441

`ogf((3-6x+6x^2-4x^3)/(1-3x+3x^2-2x^3+x^4))`
-/

namespace A367644.P14362960759510793441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -6, 6, -4] [1, -3, 3, -2, 1] n

end

end A367644.P14362960759510793441

namespace A367644

/-- `ogf((3-6x+6x^2-4x^3)/(1-3x+3x^2-2x^3+x^4))` -/
def P14362960759510793441.Spec : Prop :=
  ∀ n, P14362960759510793441.a n = A367644 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14362960759510793441.correct : P14362960759510793441.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A367644, Nat.add_sub_cancel, A367644.P14362960759510793441.a, A367644.P4056610644672707707.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A367644

/-! ## A367644.P8488610238331337963

`A001608(2*(n+1))+1`
-/

namespace A367644.P8488610238331337963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001608 (2 * (n + 1)) + 1

end

end A367644.P8488610238331337963

namespace A367644

/-- `A001608(2*(n+1))+1` -/
def P8488610238331337963.Spec : Prop :=
  ∀ n, P8488610238331337963.a n = A367644 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8488610238331337963.correct : P8488610238331337963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A367644] [A367644.P8488610238331337963.a, A367644.P4056610644672707707.a] [A001608, A001608.P2790496269249641655.a]

end A367644

/-! ## A367644.P4056610644672707707

`3*a(n-1)-3*a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=3, a(1)=3, a(2)=6, a(3)=11`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A367644

/-- `3*a(n-1)-3*a(n-2)+2*a(n-3)-a(n-4)` -/
def P4056610644672707707.Spec : Prop :=
  ∀ n, P4056610644672707707.a n = A367644 (n + 1)

theorem P4056610644672707707.correct : P4056610644672707707.Spec := by
  intro n
  simp only [A367644, Nat.add_sub_cancel]

end A367644

/-! ## A367644.P17805211693752014837

`A259967(1+n)+1`
-/

namespace A367644.P17805211693752014837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259967 (1 + n) + 1

end

end A367644.P17805211693752014837

namespace A367644

/-- `A259967(1+n)+1` -/
def P17805211693752014837.Spec : Prop :=
  ∀ n, P17805211693752014837.a n = A367644 (n + 1)

end A367644

/-! ## A367644.P12101682662356072365

`A007391(2*(n+1))+3`
-/

namespace A367644.P12101682662356072365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007391 (2 * (n + 1)) + 3

end

end A367644.P12101682662356072365

namespace A367644

/-- `A007391(2*(n+1))+3` -/
def P12101682662356072365.Spec : Prop :=
  ∀ n, P12101682662356072365.a n = A367644 (n + 1)

end A367644

/-! ## A367644.P17608174684609364775

`A001641(n+1)+A010673(n+1)`
-/

namespace A367644.P17608174684609364775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001641 (n + 1) + A010673 (n + 1)

end

end A367644.P17608174684609364775

namespace A367644

/-- `A001641(n+1)+A010673(n+1)` -/
def P17608174684609364775.Spec : Prop :=
  ∀ n, P17608174684609364775.a n = A367644 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17608174684609364775.correct : P17608174684609364775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A367644] [A367644.P17608174684609364775.a, A367644.P4056610644672707707.a] [A001641, A001641.P5017674011108188133.a, A010673, A010673.P315411129155871031.a]

end A367644

/-! ## A367644.P9340959467360520703

`A001641(n+1)+A033999(n)+1`
-/

namespace A367644.P9340959467360520703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001641 (n + 1) + (A033999 n + 1)

end

end A367644.P9340959467360520703

namespace A367644

/-- `A001641(n+1)+A033999(n)+1` -/
def P9340959467360520703.Spec : Prop :=
  ∀ n, P9340959467360520703.a n = A367644 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9340959467360520703.correct : P9340959467360520703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A367644] [A367644.P9340959467360520703.a, A367644.P4056610644672707707.a] [A001641, A001641.P5017674011108188133.a, A033999, A033999.P17703899380244199787.a]

end A367644

/-! ## A367644.P14662041929617928007

`A276477(2*n)+A052954(2*n+1)`
-/

namespace A367644.P14662041929617928007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276477 (2 * n) + A052954 (2 * n + 1)

end

end A367644.P14662041929617928007

namespace A367644

/-- `A276477(2*n)+A052954(2*n+1)` -/
def P14662041929617928007.Spec : Prop :=
  ∀ n, P14662041929617928007.a n = A367644 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14662041929617928007.correct : P14662041929617928007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A367644] [A367644.P14662041929617928007.a, A367644.P4056610644672707707.a] [A052954, A052954.P2225336564007639036.a, A276477, A276477.P3135533398953981008.a]

end A367644

/-! ## A367644.P10770356631875598144

`Δ[A290612(2*(n+2))]+1`
-/

namespace A367644.P10770356631875598144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290612 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A367644.P10770356631875598144

namespace A367644

/-- `Δ[A290612(2*(n+2))]+1` -/
def P10770356631875598144.Spec : Prop :=
  ∀ n, P10770356631875598144.a n = A367644 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10770356631875598144.correct : P10770356631875598144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A367644] [A367644.P10770356631875598144.f1, A367644.P10770356631875598144.a, A367644.P4056610644672707707.a] [A290612, A290612.P15556737993705798272.a]

end A367644

/-! ## A367644.P8772297123073292798

`ceil(sqrt(A303226(2*(n+1))))`
-/

namespace A367644.P8772297123073292798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A303226 (2 * (n + 1)) : ℝ)⌉

end

end A367644.P8772297123073292798

namespace A367644

/-- `ceil(sqrt(A303226(2*(n+1))))` -/
def P8772297123073292798.Spec : Prop :=
  ∀ n, P8772297123073292798.a n = A367644 (n + 1)

end A367644

/-!
# A367647: Irregular triangle read by rows in which row n lists the positive values k such that there are no primes between k*n and k*(n + 1), or -1 if no such k exists.

The programs for A367647, there is no canonical definition to state claims against.
-/

/-! ## A367647.P11022066382263589094

`A040832(A215326(n+1))`
-/

namespace A367647.P11022066382263589094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040832 (A215326 (n + 1)).toNat

end

end A367647.P11022066382263589094

/-! ## A367647.P3218998917539971029

`A114538(A060791(2*n+3))%5`
-/

namespace A367647.P3218998917539971029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A114538 (A060791 (2 * n + 3)).toNat) 5

end

end A367647.P3218998917539971029

/-! ## A367647.P13212408425632418857

`A338898(or(A249716(n), A327185(n+1)))`
-/

namespace A367647.P13212408425632418857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338898 (Int.lor (A249716 n) (A327185 (n + 1))).toNat

end

end A367647.P13212408425632418857

/-! ## A367647.P10853827544673656120

`A027750(A281751(n))%A054055(3*(n+1))`
-/

namespace A367647.P10853827544673656120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027750 (A281751 n).toNat) (A054055 (3 * (n + 1)))

end

end A367647.P10853827544673656120

/-! ## A367647.P17967926054026424160

`A057515(A000203(3*n+1)*A019538(n+1))`
-/

namespace A367647.P17967926054026424160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057515 (A000203 (3 * n + 1) * A019538 (n + 1)).toNat

end

end A367647.P17967926054026424160

/-!
# A367648: Primes p such that the multiplicative order of 3 modulo p is a power of 3.

The programs for A367648, there is no canonical definition to state claims against.
-/

/-! ## A367648.P14720720021018434028

`p?[A367265(n+1)]`
-/

namespace A367648.P14720720021018434028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A367648.P14720720021018434028

/-! ## A367648.P13201181887909646447

`filter[A367265(n+1), A010051(#)]`
-/

namespace A367648.P13201181887909646447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A367648.P13201181887909646447

/-! ## A367648.P7322522672705364624

`filter[A367265(n+1), A069513(#)]`
-/

namespace A367648.P7322522672705364624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A367648.P7322522672705364624

/-! ## A367648.P12312445652167237183

`filter[A367265(n+1), A354817(#)]`
-/

namespace A367648.P12312445652167237183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354817 (f1 j).toNat = 1) n)

end

end A367648.P12312445652167237183

/-! ## A367648.P596500134277469126

`filter[A367265(n+1), A358751(#)]`
-/

namespace A367648.P596500134277469126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358751 (f1 j).toNat = 1) n)

end

end A367648.P596500134277469126

/-!
# A367649: Primes p such that the multiplicative order of 3 modulo p is 2 times a power of 3.

The programs for A367649, there is no canonical definition to state claims against.
-/

/-! ## A367649.P6887758858903355594

`p?[A367266(n+3)]`
-/

namespace A367649.P6887758858903355594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367266 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A367649.P6887758858903355594

/-! ## A367649.P5478347955062556974

`filter[A367266(n+1), A257531(#)]`
-/

namespace A367649.P5478347955062556974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257531 (f1 j).toNat = 1) n)

end

end A367649.P5478347955062556974

/-! ## A367649.P15107865215036984262

`filter[A367266(n+3), A010051(#)]`
-/

namespace A367649.P15107865215036984262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367266 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A367649.P15107865215036984262

/-! ## A367649.P10593262215465601871

`filter[A367266(n+3), A174897(#)]`
-/

namespace A367649.P10593262215465601871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367266 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A367649.P10593262215465601871

/-! ## A367649.P9678653302518452504

`filter[A367266(n+3), A327861(#)]`
-/

namespace A367649.P9678653302518452504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367266 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327861 (f1 j).toNat = 1) n)

end

end A367649.P9678653302518452504

/-!
# A367651: Inverse of permutation of A160079.

The programs for A367651, the canonical program `A367651.P12333181412027928543` is in `Seq.B000.C049`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367651 has offset 0).

The definition of A367651 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A367651.P12333181412027928543

`ogf((x+3x^2+4x^3+x^4+2x^5+4x^6+5x^7+x^8+4x^9+x^10+2x^11)/(1-x^3-x^9+x^12))`

The canonical program, it is in `Seq.B000.C049`.
-/

namespace A367651

/-- `ogf((x+3x^2+4x^3+x^4+2x^5+4x^6+5x^7+x^8+4x^9+x^10+2x^11)/(1-x^3-x^9+x^12))` -/
def P12333181412027928543.Spec : Prop :=
  ∀ n, P12333181412027928543.a n = A367651 n

theorem P12333181412027928543.correct : P12333181412027928543.Spec := by
  intro n
  simp only [A367651]

end A367651

/-! ## A367651.P3416610843033566997

`fo[A160079(n)]`
-/

namespace A367651.P3416610843033566997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160079 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A367651.P3416610843033566997

namespace A367651

/-- `fo[A160079(n)]` -/
def P3416610843033566997.Spec : Prop :=
  ∀ n, (P3416610843033566997.a n : ℤ) = A367651 n

end A367651

/-!
# A367652: G.f. A(x) satisfies A(x) = 1 / (1 - x * (1 + x + x^2) * A(x^3)).

The programs for A367652, there is no canonical definition to state claims against.
-/

/-! ## A367652.P16187997149357671556

`A100196(A179176(n))`
-/

namespace A367652.P16187997149357671556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A179176 n).toNat

end

end A367652.P16187997149357671556

/-! ## A367652.P6591159483968468365

`A249728(A289591(n+1))`
-/

namespace A367652.P6591159483968468365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249728 (A289591 (n + 1)).toNat

end

end A367652.P6591159483968468365

/-! ## A367652.P15864652368059519603

`A163563(row(A215340(2*n)))`
-/

namespace A367652.P15864652368059519603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163563 (SequenceMachineLib.triRow (A215340 (2 * n)).toNat)

end

end A367652.P15864652368059519603

/-! ## A367652.P12272196376201233733

`A011782(n)+A000120(A143402(n))`
-/

namespace A367652.P12272196376201233733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + A000120 (A143402 n).toNat

end

end A367652.P12272196376201233733

/-! ## A367652.P2926477026022554968

`A137579(A109662(n+1))+A011782(n)`
-/

namespace A367652.P2926477026022554968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137579 (A109662 (n + 1)).toNat + A011782 n

end

end A367652.P2926477026022554968

/-!
# A367653: G.f. A(x) satisfies A(x) = 1 / (1 - x * (1 + x + x^2 + x^3) * A(x^4)).

The programs for A367653, there is no canonical definition to state claims against.
-/

/-! ## A367653.P16764978209038706844

`A002266(A295146(n))+1`
-/

namespace A367653.P16764978209038706844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A295146 n).toNat + 1

end

end A367653.P16764978209038706844

/-! ## A367653.P11678240717793136663

`A105805(A322298(n))+ceil(2^(n-1))`
-/

namespace A367653.P11678240717793136663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105805 (A322298 n).toNat + ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A367653.P11678240717793136663

/-! ## A367653.P13326602079704284013

`A307598(A137360(n))+ceil(2^(n-1))`
-/

namespace A367653.P13326602079704284013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307598 (A137360 n).toNat + ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A367653.P13326602079704284013

/-! ## A367653.P3318812951836168158

`A046660(A006966(n))+A011782(n)`
-/

namespace A367653.P3318812951836168158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (A006966 n).toNat + A011782 n

end

end A367653.P3318812951836168158

/-! ## A367653.P4563140320115413381

`A025465(A049606(n))+A011782(n)`
-/

namespace A367653.P4563140320115413381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025465 (A049606 n).toNat + A011782 n

end

end A367653.P4563140320115413381

/-!
# A367654: G.f. A(x) satisfies A(x) = 1 / (1 - x * (1 + x + x^2 + x^3 + x^4) * A(x^5)).

The programs for A367654, there is no canonical definition to state claims against.
-/

/-! ## A367654.P6593487764385962921

`A083890(A005703(n))+A011782(n)`
-/

namespace A367654.P6593487764385962921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083890 (A005703 n).toNat + A011782 n

end

end A367654.P6593487764385962921

/-! ## A367654.P17318967597830269335

`A302828(n)+A035327(A003945(n))`
-/

namespace A367654.P17318967597830269335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302828 n + A035327 (A003945 n).toNat

end

end A367654.P17318967597830269335

/-! ## A367654.P1234543867017250132

`A035327(A003945(n)-A302828(n))`
-/

namespace A367654.P1234543867017250132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035327 (A003945 n - A302828 n).toNat

end

end A367654.P1234543867017250132

/-! ## A367654.P9358573421140235817

`A011782(n)+A000120(A185213(n+1))`
-/

namespace A367654.P9358573421140235817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + A000120 (A185213 (n + 1)).toNat

end

end A367654.P9358573421140235817

/-! ## A367654.P14492759352543291092

`A011782(n)+A004198(A258018(n+1))`
-/

namespace A367654.P14492759352543291092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + A004198 (A258018 (n + 1)).toNat

end

end A367654.P14492759352543291092

/-!
# A367655: G.f. A(x) satisfies A(x) = 1 / (1 - x - x * (1 + x) * A(x^2)).

The programs for A367655, there is no canonical definition to state claims against.
-/

/-! ## A367655.P2639124534325396833

`A060384(A018042(n+1))`
-/

namespace A367655.P2639124534325396833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060384 (A018042 (n + 1)).toNat

end

end A367655.P2639124534325396833

/-! ## A367655.P1581898645636191672

`A187188(A002426(n+3)-A212804(n+1))`
-/

namespace A367655.P1581898645636191672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187188 (A002426 (n + 3) - A212804 (n + 1)).toNat

end

end A367655.P1581898645636191672

/-!
# A367656: G.f. A(x) satisfies A(x) = 1 / (1 - x - x * (1 + x + x^2) * A(x^3)).

The programs for A367656, there is no canonical definition to state claims against.
-/

/-! ## A367656.P9638118791552951186

`A369715(A271898(n))`
-/

namespace A367656.P9638118791552951186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369715 (A271898 n).toNat

end

end A367656.P9638118791552951186

/-! ## A367656.P7685375793712664658

`A226762(A037128(n+1))`
-/

namespace A367656.P7685375793712664658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (A037128 (n + 1)).toNat

end

end A367656.P7685375793712664658

/-! ## A367656.P6746430187223638131

`A243284(A149997(n+1))`
-/

namespace A367656.P6746430187223638131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243284 (A149997 (n + 1)).toNat

end

end A367656.P6746430187223638131

/-!
# A367657: G.f. A(x) satisfies A(x) = 1 / (1 - x - x * (1 + x + x^2 + x^3) * A(x^4)).

The programs for A367657, there is no canonical definition to state claims against.
-/

/-! ## A367657.P5446141553158228370

`A357589(A367658(n+1))`
-/

namespace A367657.P5446141553158228370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357589 (A367658 (n + 1)).toNat

end

end A367657.P5446141553158228370

/-! ## A367657.P13298447111791145935

`Δ[A357589(∑[A367658(n)])]`
-/

namespace A367657.P13298447111791145935
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367658 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357589 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A367657.P13298447111791145935

/-! ## A367657.P13307950894410733019

`A248227(A017926(n))`
-/

namespace A367657.P13307950894410733019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248227 (A017926 n).toNat

end

end A367657.P13307950894410733019

/-!
# A367658: G.f. A(x) satisfies A(x) = 1 / (1 - x - x * (1 + x + x^2 + x^3 + x^4) * A(x^5)).

The programs for A367658, there is no canonical definition to state claims against.
-/

/-! ## A367658.P12416824828966316840

`A274162(A033034(n+1))`
-/

namespace A367658.P12416824828966316840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274162 (A033034 (n + 1)).toNat

end

end A367658.P12416824828966316840

/-! ## A367658.P2160072849939588306

`A256662(A141448(n+1))`
-/

namespace A367658.P2160072849939588306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256662 (A141448 (n + 1)).toNat

end

end A367658.P2160072849939588306

/-! ## A367658.P18216442470074566673

`A100196(A370891(n))`
-/

namespace A367658.P18216442470074566673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A370891 n).toNat

end

end A367658.P18216442470074566673

/-!
# A367659: G.f. A(x) satisfies A(x) = 1 / (1 - x - x * A(x^3)).

The programs for A367659, there is no canonical definition to state claims against.
-/

/-! ## A367659.P8317082547475434342

`floor(root(A340360(3*n+1), 5))`
-/

namespace A367659.P8317082547475434342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A340360 (3 * n + 1) : ℝ) ^ (1 / (5 : ℝ))⌋

end

end A367659.P8317082547475434342

/-! ## A367659.P9863223206865068537

`A023190(A026597(n))`
-/

namespace A367659.P9863223206865068537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023190 (A026597 n).toNat

end

end A367659.P9863223206865068537

/-! ## A367659.P6760335929522164336

`A249728(A150153(n))`
-/

namespace A367659.P6760335929522164336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249728 (A150153 n).toNat

end

end A367659.P6760335929522164336

/-! ## A367659.P14527558736255067524

`A257839(A218982(n))`
-/

namespace A367659.P14527558736255067524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257839 (A218982 n).toNat

end

end A367659.P14527558736255067524

/-!
# A367660: G.f. A(x) satisfies A(x) = 1 / (1 - x - x * A(x^4)).

The programs for A367660, there is no canonical definition to state claims against.
-/

/-! ## A367660.P17538729676952670575

`∑[A055086(A137952(n))]`
-/

namespace A367660.P17538729676952670575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A137952 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367660.P17538729676952670575

/-! ## A367660.P15649818609232220876

`A115352(A367661(n+1))`
-/

namespace A367660.P15649818609232220876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115352 (A367661 (n + 1)).toNat

end

end A367660.P15649818609232220876

/-! ## A367660.P2268644399735551483

`A157271(A243084(n)+A111297(n))`
-/

namespace A367660.P2268644399735551483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A243084 n + A111297 n).toNat

end

end A367660.P2268644399735551483

/-! ## A367660.P3046682454476493860

`round(root(A011790(n), 3))`
-/

namespace A367660.P3046682454476493860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A011790 n : ℝ) ^ (1 / (3 : ℝ)))

end

end A367660.P3046682454476493860

/-!
# A367661: G.f. A(x) satisfies A(x) = 1 / (1 - x - x * A(x^5)).

The programs for A367661, there is no canonical definition to state claims against.
-/

/-! ## A367661.P8513617393896871596

`∑[A055086(A033321(n))]`
-/

namespace A367661.P8513617393896871596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A033321 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367661.P8513617393896871596

/-! ## A367661.P8274462543651864902

`A185283(A270913(n+1))`
-/

namespace A367661.P8274462543651864902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185283 (A270913 (n + 1)).toNat

end

end A367661.P8274462543651864902

/-! ## A367661.P10512621290999445787

`A001462(A186236(n)*A194974(n+1))`
-/

namespace A367661.P10512621290999445787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A186236 n * A194974 (n + 1)).toNat

end

end A367661.P10512621290999445787

/-! ## A367661.P5783230350272963431

`record[A006207(2*n+1)-A308995(A075199(n+1))]`
-/

namespace A367661.P5783230350272963431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006207 (2 * n + 1) - A308995 (A075199 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367661.P5783230350272963431

/-!
# A367662: Number of regions formed in a hexagon by straight line segments when connecting the n-1 points between each corner that divide each edge into n equal parts to the n-1 points on the edge on the opposite side of the hexagon.

The programs for A367662, there is no canonical definition to state claims against.
-/

/-! ## A367662.P520213849428157794

`A367664(n+1)-A367663(n+1)+1`
-/

namespace A367662.P520213849428157794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367664 (n + 1) - A367663 (n + 1) + 1

end

end A367662.P520213849428157794

/-! ## A367662.P15937786829173670768

`A367664(n+1)+1-A367663(n+1)`
-/

namespace A367662.P15937786829173670768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367664 (n + 1) + 1 - A367663 (n + 1)

end

end A367662.P15937786829173670768

/-! ## A367662.P10452317478737233799

`A367664(n+1)-A010848(A367663(n+1))`
-/

namespace A367662.P10452317478737233799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367664 (n + 1) - A010848 (A367663 (n + 1)).toNat

end

end A367662.P10452317478737233799

/-! ## A367662.P15827067637630360853

`A015906(A367664(n+1)-A367663(n+1))`
-/

namespace A367662.P15827067637630360853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015906 (A367664 (n + 1) - A367663 (n + 1)).toNat

end

end A367662.P15827067637630360853

/-!
# A367663: Number of vertices formed in a hexagon by straight line segments when connecting the n-1 points between each corner that divide each edge into n equal parts to the n-1 points on the edge on the opposite side of the hexagon.

The programs for A367663, there is no canonical definition to state claims against.
-/

/-! ## A367663.P9304411996018911356

`A367664(n+1)-A367662(n+1)+1`
-/

namespace A367663.P9304411996018911356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367664 (n + 1) - A367662 (n + 1) + 1

end

end A367663.P9304411996018911356

/-! ## A367663.P5710654289267109606

`A367664(n+1)+1-A367662(n+1)`
-/

namespace A367663.P5710654289267109606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367664 (n + 1) + 1 - A367662 (n + 1)

end

end A367663.P5710654289267109606

/-! ## A367663.P6568479834399196098

`A367664(n+1)-A199969(A367662(n+1))`
-/

namespace A367663.P6568479834399196098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367664 (n + 1) - A199969 (A367662 (n + 1)).toNat

end

end A367663.P6568479834399196098

/-!
# A367664: Number of edges formed in a hexagon by straight line segments when connecting the n-1 points between each corner that divide each edge into n equal parts to the n-1 points on the edge on the opposite side of the hexagon.

The programs for A367664, there is no canonical definition to state claims against.
-/

/-! ## A367664.P1597094515440241761

`A367662(n+1)+A367663(n+1)-1`
-/

namespace A367664.P1597094515440241761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367662 (n + 1) + A367663 (n + 1) - 1

end

end A367664.P1597094515440241761

/-! ## A367664.P5167787045908852674

`A367662(n+1)+A010848(A367663(n+1))`
-/

namespace A367664.P5167787045908852674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367662 (n + 1) + A010848 (A367663 (n + 1)).toNat

end

end A367664.P5167787045908852674

/-! ## A367664.P14593014563584120944

`A185048(A367663(n+1)+A367662(n+1))`
-/

namespace A367664.P14593014563584120944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185048 (A367663 (n + 1) + A367662 (n + 1)).toNat

end

end A367664.P14593014563584120944

/-!
# A367666: G.f. A(x) satisfies A(x) = 1 / (1 - x - x^2 * A(x^3)).

The programs for A367666, there is no canonical definition to state claims against.
-/

/-! ## A367666.P14931595233849467145

`A071860(A292211(n+1))`
-/

namespace A367666.P14931595233849467145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071860 (A292211 (n + 1)).toNat

end

end A367666.P14931595233849467145

/-! ## A367666.P15620990699104337824

`A257639(A316779(n+1))`
-/

namespace A367666.P15620990699104337824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A316779 (n + 1)).toNat

end

end A367666.P15620990699104337824

/-! ## A367666.P16229788858283560691

`A003056(A370169(n)+A056965(n))`
-/

namespace A367666.P16229788858283560691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A370169 n + A056965 n).toNat

end

end A367666.P16229788858283560691

/-! ## A367666.P155784863928105043

`A166155(A240733(n))`
-/

namespace A367666.P155784863928105043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166155 (A240733 n).toNat

end

end A367666.P155784863928105043

/-!
# A367667: G.f. A(x) satisfies A(x) = 1 / (1 - x - x^3 * A(x^3)).

The programs for A367667, there is no canonical definition to state claims against.
-/

/-! ## A367667.P3099334482575336091

`A185284(A030059(n+1))+A113435(n)`
-/

namespace A367667.P3099334482575336091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A030059 (n + 1)).toNat + A113435 n

end

end A367667.P3099334482575336091

/-! ## A367667.P10753785477758744512

`A374051(A205541(n+2))+A113435(n)`
-/

namespace A367667.P10753785477758744512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374051 (A205541 (n + 2)).toNat + A113435 n

end

end A367667.P10753785477758744512

/-! ## A367667.P9419363901667297905

`or(A010051(A078168(n+1)), A113435(n))`
-/

namespace A367667.P9419363901667297905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010051 (A078168 (n + 1)).toNat) (A113435 n)

end

end A367667.P9419363901667297905

/-!
# A367669: Number of degree 3 number fields unramified outside the first n prime numbers.

The programs for A367669, there is no canonical definition to state claims against.
-/

/-! ## A367669.P13397120085262405709

`n*A342733(A051440(n))`
-/

namespace A367669.P13397120085262405709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A342733 (A051440 n).toNat

end

end A367669.P13397120085262405709

/-!
# A367672: a(n) is the denominator of the probability that the free polyomino with binary code A246521(n+1) appears in the version of the Eden growth model described in A367671 when n square cells have been added.

The programs for A367672, there is no canonical definition to state claims against.
-/

/-! ## A367672.P4547462843289490669

`A367671(n+1)/(A367675(n+1)/A367676(n+1)*A335573(n+2))`
-/

namespace A367672.P4547462843289490669
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A367671 (n + 1) : ℚ) / ((A367675 (n + 1) : ℚ) / (A367676 (n + 1) : ℚ) * (A335573 (n + 2) : ℚ))

end

end A367672.P4547462843289490669

/-!
# A367673: Numerator of the greatest probability that a particular free polyomino with n cells appears in the version of the Eden growth model described in A367671.

The programs for A367673, there is no canonical definition to state claims against.
-/

/-! ## A367673.P12936395149805760430

`A367671(A268701(n)+A124754(n))`
-/

namespace A367673.P12936395149805760430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367671 (A268701 n + A124754 n).toNat

end

end A367673.P12936395149805760430

/-!
# A367674: Denominator of the greatest probability that a particular free polyomino with n cells appears in the version of the Eden growth model described in A367671.

The programs for A367674, there is no canonical definition to state claims against.
-/

/-! ## A367674.P9977842669681551465

`A367672(A261132(n)+A030266(n))`
-/

namespace A367674.P9977842669681551465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367672 (A261132 n + A030266 n).toNat

end

end A367674.P9977842669681551465

/-!
# A367675: a(n) is the numerator of the probability that a particular one of the A335573(n+1) fixed polyominoes corresponding to the free polyomino with binary code A246521(n+1) appears in the version of the Eden growth model described in A367671 when n square cells have been added.

The programs for A367675, there is no canonical definition to state claims against.
-/

/-! ## A367675.P10319296509067318808

`A367671(∏{p}[n+1, lcm(n+1, #²)/(n+1)]^A304274(n+1))`
-/

namespace A367675.P10319296509067318808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367671 (SequenceMachineLib.roundAway ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.lcm (n + 1) (p ^ 2) : ℚ) / (n + 1 : ℚ)) ^ (A304274 (n + 1) : ℤ))).toNat

end

end A367675.P10319296509067318808

/-! ## A367675.P15950915287745322969

`A367671(n+1)^A331436(A331436(3*n+1))`
-/

namespace A367675.P15950915287745322969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A367671 (n + 1) : ℚ) ^ (A331436 (A331436 (3 * n + 1)).toNat : ℤ)

end

end A367675.P15950915287745322969

/-!
# A367676: a(n) is the denominator of the probability that a particular one of the A335573(n+1) fixed polyominoes corresponding to the free polyomino with binary code A246521(n+1) appears in the version of the Eden growth model described in A367671 when n square cells have been added.

The programs for A367676, there is no canonical definition to state claims against.
-/

/-! ## A367676.P3162038910453257956

`A197465(n^col(n)+n)`
-/

namespace A367676.P3162038910453257956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197465 (n ^ SequenceMachineLib.triCol n + n)

end

end A367676.P3162038910453257956

/-!
# A367677: Numerator of the greatest probability that a particular fixed polyomino with n cells appears in the version of the Eden growth model described in A367671.

The programs for A367677, there is no canonical definition to state claims against.
-/

/-! ## A367677.P7095849560076400270

`A074229((2-(a(n-2)+1)²)²)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A367677.P7095849560076400270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n a =>
  A074229 ((2 - (a (n - 2) + 1) ^ 2) ^ 2).toNat

end

end A367677.P7095849560076400270

/-! ## A367677.P9733646436102358796

`A137285(A191349(n))`
-/

namespace A367677.P9733646436102358796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137285 (A191349 n).toNat

end

end A367677.P9733646436102358796

/-!
# A367678: Denominator of the greatest probability that a particular fixed polyomino with n cells appears in the version of the Eden growth model described in A367671.

The programs for A367678, there is no canonical definition to state claims against.
-/

/-! ## A367678.P15249015162100153755

`A367676(A007580(n)*A251138(3*n+4))`
-/

namespace A367678.P15249015162100153755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367676 (A007580 n * A251138 (3 * n + 4)).toNat

end

end A367678.P15249015162100153755

/-!
# A367680: Number of integer compositions x1+x2+...+xk of n such that each xj has exactly j bits set.

The programs for A367680, there is no canonical definition to state claims against.
-/

/-! ## A367680.P4877729899902501963

`A373241(A139590(n+1)-A373241(2*(n+1)))`
-/

namespace A367680.P4877729899902501963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373241 (A139590 (n + 1) - A373241 (2 * (n + 1))).toNat

end

end A367680.P4877729899902501963

/-! ## A367680.P883340278951133971

`A001511(A352818(n+1))-A010815(n+4)`
-/

namespace A367680.P883340278951133971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A352818 (n + 1)).toNat - A010815 (n + 4)

end

end A367680.P883340278951133971

/-! ## A367680.P491090672359423883

`gcd(A355739(A004215(n+1)), A355739(n+1))`
-/

namespace A367680.P491090672359423883
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A355739 (A004215 (n + 1)).toNat) (A355739 (n + 1))

end

end A367680.P491090672359423883

/-! ## A367680.P4801232228479576019

`A276004(or(A061978(n+1), A317090(n+1)))`
-/

namespace A367680.P4801232228479576019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276004 (Int.lor (A061978 (n + 1)) (A317090 (n + 1))).toNat

end

end A367680.P4801232228479576019

/-!
# A367683: Numbers whose sorted prime signature is the same as the multiset multiplicity kernel of their prime indices.

The programs for A367683, there is no canonical definition to state claims against.
-/

/-! ## A367683.P14866565457589942821

`eq[A001222(n+1), A367581(n+1)]+1`
-/

namespace A367683.P14866565457589942821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367581 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A367683.P14866565457589942821

/-! ## A367683.P11007786441241799077

`A325706(lt[A005711(n), A064413(n+1)])`
-/

namespace A367683.P11007786441241799077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005711 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064413 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325706 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A367683.P11007786441241799077

/-! ## A367683.P1830871259918248466

`A325706(n+1)+A224447(A228166(n))`
-/

namespace A367683.P1830871259918248466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325706 (n + 1) + A224447 (A228166 n).toNat

end

end A367683.P1830871259918248466

/-!
# A367684: Number of integer partitions of n whose multiset multiplicity kernel is a submultiset.

The programs for A367684, there is no canonical definition to state claims against.
-/

/-! ## A367684.P12787084267272010149

`A056556(A185251(n)+A000219(n))`
-/

namespace A367684.P12787084267272010149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (A185251 n + A000219 n).toNat

end

end A367684.P12787084267272010149

/-! ## A367684.P1763409037825337133

`A342023(A000108(n))+A323092(n)`
-/

namespace A367684.P1763409037825337133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342023 (A000108 n).toNat + A323092 n

end

end A367684.P1763409037825337133

/-! ## A367684.P17859810559295765698

`A339824(A034347(n+1))+A323092(n)`
-/

namespace A367684.P17859810559295765698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339824 (A034347 (n + 1)).toNat + A323092 n

end

end A367684.P17859810559295765698

/-! ## A367684.P12617101272363014120

`A385343(A091885(n+1))+A323092(n)`
-/

namespace A367684.P12617101272363014120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385343 (A091885 (n + 1)).toNat + A323092 n

end

end A367684.P12617101272363014120

/-!
# A367685: Numbers divisible by their multiset multiplicity kernel.

The programs for A367685, there is no canonical definition to state claims against.
-/

/-! ## A367685.P1668676101490787110

`lt[∑{e}[n², n/#], n]`
-/

namespace A367685.P1668676101490787110
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), (n : ℚ) / (Nat.factorization (f2 n) p : ℚ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℚ)) n

end

end A367685.P1668676101490787110

/-! ## A367685.P137583648886774131

`lt[∏{e}[n, n/#], ∑[n+1]]`
-/

namespace A367685.P137583648886774131
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (n : ℚ) / (Nat.factorization (f2 n) p : ℚ)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℚ)) n

end

end A367685.P137583648886774131

/-! ## A367685.P7589005743106661230

`lt[-(2*n), ∑{e}[n, #-(n+1)]]`
-/

namespace A367685.P7589005743106661230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(2 * n : ℤ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), ((Nat.factorization (f3 n) p : ℤ) - (n + 1 : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A367685.P7589005743106661230

/-! ## A367685.P9124924970310044035

`eq[1, A392065(n+1)]+1`
-/

namespace A367685.P9124924970310044035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392065 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A367685.P9124924970310044035

/-! ## A367685.P3035513184674074452

`lt[A231122(n+1), 1]+1`
-/

namespace A367685.P3035513184674074452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231122 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A367685.P3035513184674074452

/-! ## A367685.P12041796565797820896

`lt[A050326(1+n), 2]+1`
-/

namespace A367685.P12041796565797820896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050326 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A367685.P12041796565797820896

/-! ## A367685.P9027287421306190184

`lt[A056169(n+1), 2]+1`
-/

namespace A367685.P9027287421306190184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056169 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A367685.P9027287421306190184

/-! ## A367685.P10401822671505823562

`lt[A339742(n+1), 2]+1`
-/

namespace A367685.P10401822671505823562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339742 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A367685.P10401822671505823562

/-! ## A367685.P9909656435232128819

`lt[A361205(n+1), 2]+1`
-/

namespace A367685.P9909656435232128819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361205 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A367685.P9909656435232128819

/-!
# A367689: Smallest prime number p such that x^n + y^n mod p does not take all values on Z/pZ.

The programs for A367689, there is no canonical definition to state claims against.
-/

/-! ## A367689.P3257994321694545586

`A368055(lcm(2, n+3))`
-/

namespace A367689.P3257994321694545586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368055 (Nat.lcm 2 (n + 3))

end

end A367689.P3257994321694545586

/-!
# A367690: Total number of steps of Euclid's GCD algorithm to calculate gcd(x,y) for all pairs x,y in the range 1 <= x,y <= n.

The programs for A367690, there is no canonical definition to state claims against.
-/

/-! ## A367690.P7845532477241081159

`a(n-1)+n+1+A049826(n+1)*2` with `a(0)=1`
-/

namespace A367690.P7845532477241081159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 1 : ℤ) + A049826 (n + 1) * 2

end

end A367690.P7845532477241081159

/-! ## A367690.P17405559007861141129

`A367954(n+1)+A367892(n+1)`
-/

namespace A367690.P17405559007861141129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367954 (n + 1) + A367892 (n + 1)

end

end A367690.P17405559007861141129

/-! ## A367690.P16670945237061399780

`A080956(n)+2*A367954(n+1)`
-/

namespace A367690.P16670945237061399780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080956 n + 2 * A367954 (n + 1)

end

end A367690.P16670945237061399780

/-! ## A367690.P16333259551275370809

`2*A367892(n+1)-A080956(n)`
-/

namespace A367690.P16333259551275370809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A367892 (n + 1) - A080956 n

end

end A367690.P16333259551275370809

/-! ## A367690.P13582569208280543083

`∑[n+1+A049826(n+1)+A049826(n+1)]`
-/

namespace A367690.P13582569208280543083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A049826 (n + 1) + A049826 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367690.P13582569208280543083

/-!
# A367691: G.f. A(x) satisfies A(x) = 1 / ((1 - x) * (1 - x * A(x^3))).

The programs for A367691, there is no canonical definition to state claims against.
-/

/-! ## A367691.P8761022008705924456

`∑[A373654(A004896(n+1))]`
-/

namespace A367691.P8761022008705924456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373654 (A004896 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367691.P8761022008705924456

/-! ## A367691.P14870475668460999810

`∑[A373654(A004907(n+1))]`
-/

namespace A367691.P14870475668460999810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373654 (A004907 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367691.P14870475668460999810

/-! ## A367691.P5649170780639010311

`∑[A373654(A004918(n+1))]`
-/

namespace A367691.P5649170780639010311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373654 (A004918 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367691.P5649170780639010311

/-! ## A367691.P15669217403560704381

`∑{#}[A004896(n+1), A373654(#)]`
-/

namespace A367691.P15669217403560704381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004896 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A373654 k

end

end A367691.P15669217403560704381

/-! ## A367691.P9862584978071674979

`∑{#}[A004907(n+1), A373654(#)]`
-/

namespace A367691.P9862584978071674979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004907 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A373654 k

end

end A367691.P9862584978071674979

/-!
# A367692: G.f. A(x) satisfies A(x) = 1 / ((1 - x) * (1 - x * A(x^4))).

The programs for A367692, there is no canonical definition to state claims against.
-/

/-! ## A367692.P8773238111733686582

`∑[A399166(n)%A056054(n+1)]`
-/

namespace A367692.P8773238111733686582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A399166 n) (A056054 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367692.P8773238111733686582

/-! ## A367692.P16184017975115673558

`A291146(2*n*A363749(2*n))+a(n-1)` with `a(0)=1`
-/

namespace A367692.P16184017975115673558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A291146 ((2 * n : ℤ) * A363749 (2 * n)).toNat + a (n - 1)

end

end A367692.P16184017975115673558

/-! ## A367692.P4318941083746142226

`∑[A005710(A036288(ceil(2^(n-1))))]`
-/

namespace A367692.P4318941083746142226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005710 (A036288 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367692.P4318941083746142226

/-! ## A367692.P17463116596099724459

`A158366(A211696(n+1))`
-/

namespace A367692.P17463116596099724459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158366 (A211696 (n + 1)).toNat

end

end A367692.P17463116596099724459

/-!
# A367693: G.f. A(x) satisfies A(x) = 1 / ((1 + x) * (1 - x * A(x^3))).

The programs for A367693, there is no canonical definition to state claims against.
-/

/-! ## A367693.P16861747361556390522

`A000120(and(A147215(n+1), A346668(n)))`
-/

namespace A367693.P16861747361556390522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Int.land (A147215 (n + 1)) (A346668 n)).toNat

end

end A367693.P16861747361556390522

/-! ## A367693.P11179300894525365916

`∑[(-((A178432(n)+2)%2))^n]`
-/

namespace A367693.P11179300894525365916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-Int.tmod (A178432 n + 2) 2) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367693.P11179300894525365916

/-! ## A367693.P8814801529304701533

`A001222(∏{p}[170+5*a(n-1), #])` with `a(0)=4, a(1)=1, a(2)=4, a(3)=1, a(4)=4, a(5)=1, a(6)=7, a(7)=27, a(8)=75`
-/

namespace A367693.P8814801529304701533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 1, 4, 1, 4, 1, 7, 27, 75] fun n f1 =>
  170 + 5 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A367693.P8814801529304701533

/-! ## A367693.P18164573741753288974

`A390256(A350695(n))`
-/

namespace A367693.P18164573741753288974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390256 (A350695 n).toNat

end

end A367693.P18164573741753288974

/-! ## A367693.P16791472620011161299

`∑[A106510(A286740(n))]`
-/

namespace A367693.P16791472620011161299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106510 (A286740 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367693.P16791472620011161299

/-!
# A367694: G.f. A(x) satisfies A(x) = 1 / ((1 + x) * (1 - x * A(x^4))).

The programs for A367694, there is no canonical definition to state claims against.
-/

/-! ## A367694.P2325912849625815130

`ceil(abs((1-n)/2))-A001069(A038085(n+1))`
-/

namespace A367694.P2325912849625815130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|(1 - (n : ℤ) : ℚ) / 2|⌉ - A001069 (A038085 (n + 1)).toNat

end

end A367694.P2325912849625815130

/-! ## A367694.P3073555772356136467

`∑[A000035(3*n+1)-A010051(A277867(n))]`
-/

namespace A367694.P3073555772356136467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (3 * n + 1) - A010051 (A277867 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367694.P3073555772356136467

/-! ## A367694.P18001204441004560063

`A139351(A087079(n+1))`
-/

namespace A367694.P18001204441004560063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 (A087079 (n + 1)).toNat

end

end A367694.P18001204441004560063

/-! ## A367694.P2888092472308808357

`∑[val(A195264(n+5)+n, 16)]+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A367694.P2888092472308808357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A195264 (n + 5) + (n : ℤ)).toNat 16

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A367694.P2888092472308808357

/-! ## A367694.P4984983258002876747

`∑[A131729(∑[A134941(n+1)])]`
-/

namespace A367694.P4984983258002876747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134941 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131729 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A367694.P4984983258002876747

/-!
# A367695: Numbers k such that k and k+1 are both exponentially odd numbers (A268335).

The programs for A367695, the canonical program `A367695.P14319411982053900779` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367695 has offset 1).

The definition of A367695 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6705 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367695.P1327486843542975209

`eq[A351572(n+1), A351572(n+2)]+1`
-/

namespace A367695.P1327486843542975209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351572 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351572 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A367695.P1327486843542975209

namespace A367695

/-- `eq[A351572(n+1), A351572(n+2)]+1` -/
def P1327486843542975209.Spec : Prop :=
  ∀ n, (P1327486843542975209.a n : ℤ) = A367695 (n + 1)

end A367695

/-! ## A367695.P14319411982053900779

`A268335(comp[comp[A268335(n+1)]-n])`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A367695

/-- `A268335(comp[comp[A268335(n+1)]-n])` -/
def P14319411982053900779.Spec : Prop :=
  ∀ n, P14319411982053900779.a n = A367695 (n + 1)

theorem P14319411982053900779.correct : P14319411982053900779.Spec := by
  intro n
  simp only [A367695, Nat.add_sub_cancel]

end A367695

/-! ## A367695.P9572364978779397954

`eq[0, Δ[A071974(n+1)]]+1`
-/

namespace A367695.P9572364978779397954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A367695.P9572364978779397954

namespace A367695

/-- `eq[0, Δ[A071974(n+1)]]+1` -/
def P9572364978779397954.Spec : Prop :=
  ∀ n, (P9572364978779397954.a n : ℤ) = A367695 (n + 1)

end A367695

/-! ## A367695.P1457757492218384606

`record[A350390(n+1)/A351568(n+2)]`
-/

namespace A367695.P1457757492218384606
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350390 (n + 1) : ℚ) / (A351568 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367695.P1457757492218384606

namespace A367695

/-- `record[A350390(n+1)/A351568(n+2)]` -/
def P1457757492218384606.Spec : Prop :=
  ∀ n, P1457757492218384606.a n = (A367695 (n + 1) : ℚ)

end A367695

/-! ## A367695.P8483447107592574474

`record[root(A331737(n+1), A056624(n+2))]`
-/

namespace A367695.P8483447107592574474
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A331737 (n + 1) : ℝ) ^ (1 / (A056624 (n + 2) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367695.P8483447107592574474

namespace A367695

/-- `record[root(A331737(n+1), A056624(n+2))]` -/
def P8483447107592574474.Spec : Prop :=
  ∀ n, P8483447107592574474.a n = (A367695 (n + 1) : ℝ)

end A367695

/-! ## A367695.P3009336068611144535

`record[A350389(n+1)%A350389(n+2)]`
-/

namespace A367695.P3009336068611144535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A350389 (n + 1)) (A350389 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367695.P3009336068611144535

namespace A367695

/-- `record[A350389(n+1)%A350389(n+2)]` -/
def P3009336068611144535.Spec : Prop :=
  ∀ n, P3009336068611144535.a n = A367695 (n + 1)

end A367695

/-! ## A367695.P7531868063812464639

`record[A350390(n+1)%A350390(n+2)]`
-/

namespace A367695.P7531868063812464639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A350390 (n + 1)) (A350390 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367695.P7531868063812464639

namespace A367695

/-- `record[A350390(n+1)%A350390(n+2)]` -/
def P7531868063812464639.Spec : Prop :=
  ∀ n, P7531868063812464639.a n = A367695 (n + 1)

end A367695

/-!
# A367696: Numbers k such that k and k+1 are both exponentially odious numbers (A270428).

The programs for A367696, the canonical program `A367696.P4831548240618922370` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A367696 has offset 1).

The definition of A367696 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8685 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A367696.P11043586979749247158

`eq[A270419(n+1), A270419(n+2)]+1`
-/

namespace A367696.P11043586979749247158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270419 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A367696.P11043586979749247158

namespace A367696

/-- `eq[A270419(n+1), A270419(n+2)]+1` -/
def P11043586979749247158.Spec : Prop :=
  ∀ n, (P11043586979749247158.a n : ℤ) = A367696 (n + 1)

end A367696

/-! ## A367696.P4831548240618922370

`∩[A270428(n+1)-1, A270428(n+1)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A367696

/-- `∩[A270428(n+1)-1, A270428(n+1)]` -/
def P4831548240618922370.Spec : Prop :=
  ∀ n, (P4831548240618922370.a n : ℤ) = A367696 (n + 1)

theorem P4831548240618922370.correct : P4831548240618922370.Spec := by
  intro n
  simp only [A367696, Nat.add_sub_cancel]

end A367696

/-! ## A367696.P13736410585165446975

`record[A355825(n+2)*A367514(n+1)]`
-/

namespace A367696.P13736410585165446975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355825 (n + 2) * A367514 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A367696.P13736410585165446975

namespace A367696

/-- `record[A355825(n+2)*A367514(n+1)]` -/
def P13736410585165446975.Spec : Prop :=
  ∀ n, P13736410585165446975.a n = A367696 (n + 1)

end A367696

/-! ## A367696.P8136245467726458812

`eq[A367513(n+1), A367513(n+2)]+1`
-/

namespace A367696.P8136245467726458812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367513 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367513 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A367696.P8136245467726458812

namespace A367696

/-- `eq[A367513(n+1), A367513(n+2)]+1` -/
def P8136245467726458812.Spec : Prop :=
  ∀ n, (P8136245467726458812.a n : ℤ) = A367696 (n + 1)

end A367696

/-! ## A367696.P5636848506994622590

`eq[A367698(n+1), A367698(n+2)]+1`
-/

namespace A367696.P5636848506994622590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367698 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367698 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A367696.P5636848506994622590

namespace A367696

/-- `eq[A367698(n+1), A367698(n+2)]+1` -/
def P5636848506994622590.Spec : Prop :=
  ∀ n, (P5636848506994622590.a n : ℤ) = A367696 (n + 1)

end A367696

/-!
# A367698: The smallest divisor d of n such that n/d is an exponentially odious number (A270428).

The programs for A367698, there is no canonical definition to state claims against.
-/

/-! ## A367698.P16098656417928115253

`(n+1)/A366905(n+1)`
-/

namespace A367698.P16098656417928115253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A366905 (n + 1) : ℚ)

end

end A367698.P16098656417928115253

/-! ## A367698.P11687694519821842027

`A367931(A366905(n+1)*A367931(n+1))`
-/

namespace A367698.P11687694519821842027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367931 (A366905 (n + 1) * A367931 (n + 1)).toNat

end

end A367698.P11687694519821842027

/-! ## A367698.P12270959157165839050

`A308993(A270419(n+1)²)`
-/

namespace A367698.P12270959157165839050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308993 (A270419 (n + 1) ^ 2).toNat

end

end A367698.P12270959157165839050

/-! ## A367698.P8264676173883015765

`A365685(A367931(n+1)*A372329(n+1))`
-/

namespace A367698.P8264676173883015765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365685 (A367931 (n + 1) * A372329 (n + 1)).toNat

end

end A367698.P8264676173883015765

/-! ## A367698.P2192133033525352648

`gcd(A180799(n+1), A270419(n+1))`
-/

namespace A367698.P2192133033525352648
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A180799 (n + 1)) (A270419 (n + 1))

end

end A367698.P2192133033525352648

/-! ## A367698.P14854679491036779439

`A308993(A270419((n+1)²))`
-/

namespace A367698.P14854679491036779439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308993 (A270419 ((n + 1) ^ 2)).toNat

end

end A367698.P14854679491036779439

/-! ## A367698.P334215862927800095

`A076942(A076942(n+1)*A353897(n+1))`
-/

namespace A367698.P334215862927800095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076942 (A076942 (n + 1) * A353897 (n + 1)).toNat

end

end A367698.P334215862927800095

/-! ## A367698.P8789501914780861342

`A000189(lcm(n+1, ∏{p}[n+1, #²]))/A019555(n+1)`
-/

namespace A367698.P8789501914780861342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000189 (Nat.lcm (n + 1) (∏ p ∈ Nat.primeFactors (f1 n), p ^ 2)) : ℚ) / (A019555 (n + 1) : ℚ)

end

end A367698.P8789501914780861342

/-! ## A367698.P13152270086487204668

`A197863(n+1)/A353897(A197863(n+1))`
-/

namespace A367698.P13152270086487204668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A197863 (n + 1) : ℚ) / (A353897 (A197863 (n + 1)).toNat : ℚ)

end

end A367698.P13152270086487204668

/-! ## A367698.P13446560082630130977

`A270419(n+1)%A078571(A078544(2*n+1))`
-/

namespace A367698.P13446560082630130977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A270419 (n + 1)) (A078571 (A078544 (2 * n + 1)).toNat)

end

end A367698.P13446560082630130977

/-! ## A367698.P16956101436228662509

`A365297((n+1)/A055229(n+1)^3*A350389(n+1))`
-/

namespace A367698.P16956101436228662509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365297 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A055229 (n + 1) ^ 3 : ℚ) * (A350389 (n + 1) : ℚ))).toNat

end

end A367698.P16956101436228662509

/-!
# A367699: The smallest divisor d of n such that n/d is an exponentially evil number (A262675).

The programs for A367699, there is no canonical definition to state claims against.
-/

/-! ## A367699.P8052968763784294209

`(n+1)/A366906(n+1)`
-/

namespace A367699.P8052968763784294209
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A366906 (n + 1) : ℚ)

end

end A367699.P8052968763784294209

/-! ## A367699.P5738498370738597416

`A048798(A331738(n+1))*A331738(A048798(n+1))`
-/

namespace A367699.P5738498370738597416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048798 (A331738 (n + 1)).toNat * A331738 (A048798 (n + 1)).toNat

end

end A367699.P5738498370738597416

/-! ## A367699.P13136658229372692504

`A367514((n+1)*A368167(n+1))/A008834(A372328(n+1))`
-/

namespace A367699.P13136658229372692504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A367514 ((n + 1 : ℤ) * A368167 (n + 1)).toNat : ℚ) / (A008834 (A372328 (n + 1)).toNat : ℚ)

end

end A367699.P13136658229372692504

/-! ## A367699.P16190959734321444089

`A048798(A048798(n+1)*A366906(n+1))`
-/

namespace A367699.P16190959734321444089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048798 (A048798 (n + 1) * A366906 (n + 1)).toNat

end

end A367699.P16190959734321444089

/-! ## A367699.P6026047997395246873

`A360541(A360541(n+1))*A365685(n+1)`
-/

namespace A367699.P6026047997395246873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360541 (A360541 (n + 1)).toNat * A365685 (n + 1)

end

end A367699.P6026047997395246873

/-! ## A367699.P11214378109081461628

`A365298(A365685(n+1)*A367932(n+1))`
-/

namespace A367699.P11214378109081461628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365298 (A365685 (n + 1) * A367932 (n + 1)).toNat

end

end A367699.P11214378109081461628

/-! ## A367699.P1756438470733930504

`A367932(A365685(n+1)*A367932(n+1))`
-/

namespace A367699.P1756438470733930504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367932 (A365685 (n + 1) * A367932 (n + 1)).toNat

end

end A367699.P1756438470733930504

/-! ## A367699.P11719780686911217685

`A360541(((n+1)/A000188(n+1)²)²*A000189(n+1))`
-/

namespace A367699.P11719780686911217685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360541 (SequenceMachineLib.roundAway (((n + 1 : ℚ) / (A000188 (n + 1) ^ 2 : ℚ)) ^ 2 * (A000189 (n + 1) : ℚ))).toNat

end

end A367699.P11719780686911217685

/-! ## A367699.P12970960652163682091

`A056622(A056622(n+1))*A360541(A360541(n+1))`
-/

namespace A367699.P12970960652163682091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056622 (A056622 (n + 1)).toNat * A360541 (A360541 (n + 1)).toNat

end

end A367699.P12970960652163682091

