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
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A028800: Nonsquares mod 87.

The programs for A028800, there is no canonical definition to state claims against.
-/

/-! ## A028800.P5465670200734595640

`lt[acot(A011587(n)), A116373(n+1)]`
-/

namespace A028800.P5465670200734595640
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A011587 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116373 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A028800.P5465670200734595640

/-! ## A028800.P8519283683980434640

`lt[acot(A011587(n)), A116376(n+1)]`
-/

namespace A028800.P8519283683980434640
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A011587 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116376 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A028800.P8519283683980434640

/-! ## A028800.P17615466420291975741

`lt[A011587(n), A324863(A078689(2*n+3))]`
-/

namespace A028800.P17615466420291975741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011587 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324863 (A078689 (2 * n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A028800.P17615466420291975741

/-! ## A028800.P18176058769664188806

`comp[A010448(n+1)]`
-/

namespace A028800.P18176058769664188806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010448 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028800.P18176058769664188806

/-! ## A028800.P4044647519169277825

`comp[record[A010448(A158416(n))]]`
-/

namespace A028800.P4044647519169277825
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010448 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028800.P4044647519169277825

/-! ## A028800.P16151954014773624050

`comp[record[A010448(A236858(n))]]`
-/

namespace A028800.P16151954014773624050
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010448 (A236858 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028800.P16151954014773624050

/-! ## A028800.P1594631902911503975

`comp[record[A010448(A329048(n))]]`
-/

namespace A028800.P1594631902911503975
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010448 (A329048 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028800.P1594631902911503975

/-! ## A028800.P4927095564790089193

`eq[char[A010448(n+1)], A063667(n)]`
-/

namespace A028800.P4927095564790089193
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010448 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063667 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A028800.P4927095564790089193

/-! ## A028800.P5451958101251889331

`eq[char[A010448(n+1)], char[A016948(n+1)]]`
-/

namespace A028800.P5451958101251889331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010448 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016948 (n + 1)

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A028800.P5451958101251889331

/-!
# A028801: Nonsquares mod 88.

The programs for A028801, there is no canonical definition to state claims against.
-/

/-! ## A028801.P14441487887005011963

`∪[A047586(1+n), A267541(n)]`
-/

namespace A028801.P14441487887005011963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047586 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267541 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028801.P14441487887005011963

/-! ## A028801.P16736889659052197452

`comp[A010449(1+n)]`
-/

namespace A028801.P16736889659052197452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010449 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028801.P16736889659052197452

/-! ## A028801.P765818289590156076

`comp[record[A010449(A065648(n))]]`
-/

namespace A028801.P765818289590156076
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010449 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028801.P765818289590156076

/-! ## A028801.P1676719589222698989

`comp[record[A010449(A133310(n))]]`
-/

namespace A028801.P1676719589222698989
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010449 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028801.P1676719589222698989

/-! ## A028801.P18034614388413820024

`comp[record[A010449(A324347(n))]]`
-/

namespace A028801.P18034614388413820024
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010449 (A324347 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028801.P18034614388413820024

/-!
# A028802: Nonsquares mod 89.

The programs for A028802, there is no canonical definition to state claims against.
-/

/-! ## A028802.P13155925031580207823

`comp[n-(n²+n)%89]`
-/

namespace A028802.P13155925031580207823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (((n ^ 2 + n) % 89 : ℕ) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028802.P13155925031580207823

/-! ## A028802.P5932097952412894223

`comp[A010450(n+1)]`
-/

namespace A028802.P5932097952412894223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010450 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028802.P5932097952412894223

/-! ## A028802.P15377984798170866544

`comp[n*A011601(n)]`
-/

namespace A028802.P15377984798170866544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A011601 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028802.P15377984798170866544

/-! ## A028802.P6710458499939251014

`lt[A011601(2*n), sin(n)]`
-/

namespace A028802.P6710458499939251014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011601 (2 * n)

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sin (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A028802.P6710458499939251014

/-! ## A028802.P9349486425669586234

`eq[A011601(n), A260196(n)]`
-/

namespace A028802.P9349486425669586234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011601 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028802.P9349486425669586234

/-!
# A028803: Nonsquares mod 90.

The programs for A028803, there is no canonical definition to state claims against.
-/

/-! ## A028803.P16885991003223668564

`comp[(n²-n)%(-90)+n]`
-/

namespace A028803.P16885991003223668564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n ^ 2 : ℤ) - (n : ℤ)) (-90) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028803.P16885991003223668564

/-! ## A028803.P10145857995940647731

`comp[46*(round(sqrt(n+1))²-n)+n]`
-/

namespace A028803.P10145857995940647731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  46 * (SequenceMachineLib.roundAway (Real.sqrt (n + 1 : ℝ)) ^ 2 - (n : ℤ)) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028803.P10145857995940647731

/-! ## A028803.P9532077587914269563

`∪[A047221(n+1), A268226(n+1)]`
-/

namespace A028803.P9532077587914269563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268226 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028803.P9532077587914269563

/-! ## A028803.P5269561463308563036

`∪[A233998(n+1), A268226(n+1)]`
-/

namespace A028803.P5269561463308563036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268226 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028803.P5269561463308563036

/-! ## A028803.P4524391997024967283

`∪[A268226(n+1), A329783(n+1)]`
-/

namespace A028803.P4524391997024967283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268226 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329783 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028803.P4524391997024967283

/-!
# A028804: Nonsquares mod 91.

The programs for A028804, there is no canonical definition to state claims against.
-/

/-! ## A028804.P6390379982932025968

`comp[A010452(1+n)]`
-/

namespace A028804.P6390379982932025968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010452 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028804.P6390379982932025968

/-! ## A028804.P15588253431640002844

`comp[record[A010452(A038569(n))]]`
-/

namespace A028804.P15588253431640002844
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010452 (A038569 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028804.P15588253431640002844

/-! ## A028804.P11053999476684843648

`comp[A010452(A038569(n))-A000007(n)]`
-/

namespace A028804.P11053999476684843648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010452 (A038569 n).toNat - A000007 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028804.P11053999476684843648

/-! ## A028804.P15064228563387333337

`comp[Δ[A010452(A158416(n))]]`
-/

namespace A028804.P15064228563387333337
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010452 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028804.P15064228563387333337

/-! ## A028804.P11164577910464376383

`eq[A000122(n), A226728(A213500(n+1))]`
-/

namespace A028804.P11164577910464376383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226728 (A213500 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028804.P11164577910464376383

/-!
# A028805: Nonsquares mod 92.

The programs for A028805, there is no canonical definition to state claims against.
-/

/-! ## A028805.P3467276488072274161

`∪[A042964(n+1), A278579(n+1)]`
-/

namespace A028805.P3467276488072274161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042964 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278579 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028805.P3467276488072274161

/-! ## A028805.P4198122843281766514

`∪[A278579(n+1), A338064(n+1)]`
-/

namespace A028805.P4198122843281766514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278579 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338064 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028805.P4198122843281766514

/-! ## A028805.P18363259772037192748

`lt[A011586(n), A183063(A166136(n+6)+1)]`
-/

namespace A028805.P18363259772037192748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011586 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (A166136 (n + 6) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A028805.P18363259772037192748

/-! ## A028805.P3892329634712506577

`comp[A010453(1+n)]`
-/

namespace A028805.P3892329634712506577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010453 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028805.P3892329634712506577

/-! ## A028805.P18357418100470199785

`comp[Δ[A010453(A158416(n))]]`
-/

namespace A028805.P18357418100470199785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010453 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028805.P18357418100470199785

/-!
# A028806: Nonsquares mod 93.

The programs for A028806, there is no canonical definition to state claims against.
-/

/-! ## A028806.P4808250473012777819

`lt[A011588(n), A038500(n+1)-1]`
-/

namespace A028806.P4808250473012777819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038500 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A028806.P4808250473012777819

/-! ## A028806.P16372853569682588521

`lt[A011588(n), A000720(A038500(n+1))]`
-/

namespace A028806.P16372853569682588521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A038500 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A028806.P16372853569682588521

/-! ## A028806.P4146519309120359627

`lt[A011588(n), A077896(A047400(n+1))]`
-/

namespace A028806.P4146519309120359627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077896 (A047400 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A028806.P4146519309120359627

/-! ## A028806.P11016624111253201966

`lt[A011588(n), A259825(A042968(n+1))]`
-/

namespace A028806.P11016624111253201966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011588 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259825 (A042968 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A028806.P11016624111253201966

/-! ## A028806.P8935455970468944767

`comp[A010454(n+1)]`
-/

namespace A028806.P8935455970468944767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010454 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028806.P8935455970468944767

/-! ## A028806.P17115917774148997283

`comp[record[A010454(A065648(n))]]`
-/

namespace A028806.P17115917774148997283
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010454 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028806.P17115917774148997283

/-! ## A028806.P4829821976433502746

`comp[record[A010454(A117910(n))]]`
-/

namespace A028806.P4829821976433502746
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010454 (A117910 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028806.P4829821976433502746

/-! ## A028806.P8523916285475780855

`comp[record[A010454(A328399(n))]]`
-/

namespace A028806.P8523916285475780855
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010454 (A328399 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028806.P8523916285475780855

/-!
# A028807: Nonsquares mod 94.

The programs for A028807, there is no canonical definition to state claims against.
-/

/-! ## A028807.P6785905973794947202

`lt[n*A011592(n), 0]`
-/

namespace A028807.P6785905973794947202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A011592 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A028807.P6785905973794947202

/-! ## A028807.P15688574732586033428

`eq[A011592(n), A260196(n)]`
-/

namespace A028807.P15688574732586033428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011592 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028807.P15688574732586033428

/-! ## A028807.P9866118581257284921

`lt[A011592(n), A025465(n)]`
-/

namespace A028807.P9866118581257284921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011592 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025465 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A028807.P9866118581257284921

/-! ## A028807.P5993097823438255707

`lt[A011592(n), A339051(n)]`
-/

namespace A028807.P5993097823438255707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011592 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339051 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A028807.P5993097823438255707

/-! ## A028807.P3732531179806747295

`lt[A011592(A136602(n+1)), 0]`
-/

namespace A028807.P3732531179806747295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011592 (A136602 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A028807.P3732531179806747295

/-!
# A028808: Nonsquares mod 95.

The programs for A028808, there is no canonical definition to state claims against.
-/

/-! ## A028808.P1667622603230409253

`comp[A010456(1+n)]`
-/

namespace A028808.P1667622603230409253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010456 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028808.P1667622603230409253

/-! ## A028808.P13335563978593432555

`eq[0, char[A010456(n+1)]]`
-/

namespace A028808.P13335563978593432555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010456 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028808.P13335563978593432555

/-! ## A028808.P4393667381487369735

`lt[char[A010456(n+2)], n/(n+1)]`
-/

namespace A028808.P4393667381487369735
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010456 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f3 j) n

end

end A028808.P4393667381487369735

/-! ## A028808.P7144441199648596088

`lt[char[A010456(n+1)]*A108153(n), n]`
-/

namespace A028808.P7144441199648596088
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010456 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A108153 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A028808.P7144441199648596088

/-! ## A028808.P3395398390606046435

`comp[Δ[A010456(A158416(n))]]`
-/

namespace A028808.P3395398390606046435
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010456 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028808.P3395398390606046435

/-!
# A028809: Nonsquares mod 96.

The programs for A028809, there is no canonical definition to state claims against.
-/

/-! ## A028809.P4714018575090405928

`comp[n²%A265026(n+1)]`
-/

namespace A028809.P4714018575090405928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n ^ 2 : ℤ) (A265026 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028809.P4714018575090405928

/-! ## A028809.P13746939391366796267

`comp[A000290(n)%A280510(n+2)]`
-/

namespace A028809.P13746939391366796267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000290 n) (A280510 (n + 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028809.P13746939391366796267

/-! ## A028809.P12481886481181072382

`comp[A010457(n+1)]`
-/

namespace A028809.P12481886481181072382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010457 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028809.P12481886481181072382

/-! ## A028809.P7778878408869490334

`eq[A010052(n), A102460(A345919(n+1))]`
-/

namespace A028809.P7778878408869490334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102460 (A345919 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028809.P7778878408869490334

/-!
# A028810: Nonsquares mod 97.

The programs for A028810, there is no canonical definition to state claims against.
-/

/-! ## A028810.P15294627866367492518

`comp[A010458(n+1)]`
-/

namespace A028810.P15294627866367492518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010458 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028810.P15294627866367492518

/-! ## A028810.P11985009191320265267

`comp[n*A011602(n)]`
-/

namespace A028810.P11985009191320265267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A011602 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028810.P11985009191320265267

/-! ## A028810.P1581925526119244653

`lt[n*A011602(3*n), 0]`
-/

namespace A028810.P1581925526119244653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A011602 (3 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A028810.P1581925526119244653

/-! ## A028810.P4291807448646076838

`eq[n, A011602(2*n)+1+n]`
-/

namespace A028810.P4291807448646076838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011602 (2 * n) + 1 + (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028810.P4291807448646076838

/-! ## A028810.P8517112647234360222

`eq[A011602(n), A260196(n)]`
-/

namespace A028810.P8517112647234360222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011602 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028810.P8517112647234360222

/-!
# A028811: Nonsquares mod 98.

The programs for A028811, there is no canonical definition to state claims against.
-/

/-! ## A028811.P7993114699270015135

`comp[n²%A165828(n+1)]`
-/

namespace A028811.P7993114699270015135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n ^ 2 : ℤ) (A165828 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028811.P7993114699270015135

/-! ## A028811.P1956522706794286162

`comp[A233999(1+n)-1]+1`
-/

namespace A028811.P1956522706794286162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233999 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A028811.P1956522706794286162

/-! ## A028811.P2209618801663100618

`A047328(A160546(n+2))`
-/

namespace A028811.P2209618801663100618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047328 (A160546 (n + 2)).toNat

end

end A028811.P2209618801663100618

/-! ## A028811.P16982054313260006716

`filter[A047328(n+2), A049240(#)]`
-/

namespace A028811.P16982054313260006716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047328 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A028811.P16982054313260006716

/-! ## A028811.P7770497322948773867

`filter[A047328(n+2), A267635(#)]`
-/

namespace A028811.P7770497322948773867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047328 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267635 (f1 j).toNat = 1) n)

end

end A028811.P7770497322948773867

/-! ## A028811.P13582348025018079618

`∩[A000037(n+1), A047328(n+1)]`
-/

namespace A028811.P13582348025018079618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028811.P13582348025018079618

/-! ## A028811.P9804781573803868619

`∩[A028983(n+1), A047328(n+1)]`
-/

namespace A028811.P9804781573803868619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028811.P9804781573803868619

/-! ## A028811.P14974200243407718240

`∩[A047328(n+1), A164514(n+1)]`
-/

namespace A028811.P14974200243407718240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028811.P14974200243407718240

/-! ## A028811.P3734403451230358965

`∩[A047328(n+1), A183292(n+1)]`
-/

namespace A028811.P3734403451230358965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028811.P3734403451230358965

/-! ## A028811.P5448486651880477051

`∩[A047328(n+1), A213367(n+1)]`
-/

namespace A028811.P5448486651880477051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213367 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028811.P5448486651880477051

/-!
# A028812: Nonsquares mod 99.

The programs for A028812, there is no canonical definition to state claims against.
-/

/-! ## A028812.P6843080982593939785

`∪[A268226(1+n), A267541(n)]`
-/

namespace A028812.P6843080982593939785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268226 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267541 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028812.P6843080982593939785

/-! ## A028812.P16078164923812181805

`∪[A016051(n+1), A028779(n+1)]`
-/

namespace A028812.P16078164923812181805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028812.P16078164923812181805

/-! ## A028812.P16875991174232501981

`∪[A028779(n+1), A070790(n+1)]`
-/

namespace A028812.P16875991174232501981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028779 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070790 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028812.P16875991174232501981

/-! ## A028812.P8344833756769828898

`∪[A028779(n+1), A114614(n+1)]`
-/

namespace A028812.P8344833756769828898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028779 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114614 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028812.P8344833756769828898

/-! ## A028812.P5069408082172001288

`∪[A028779(n+1), A268226(n+1)]`
-/

namespace A028812.P5069408082172001288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028779 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268226 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028812.P5069408082172001288

/-!
# A028813: Nonsquares mod 100.

The programs for A028813, there is no canonical definition to state claims against.
-/

/-! ## A028813.P3426515789527281923

`comp[A316347(n+7)]`
-/

namespace A028813.P3426515789527281923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316347 (n + 7)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028813.P3426515789527281923

/-! ## A028813.P16159565763208667815

`comp[∪[A238712(n+6), n²]]`
-/

namespace A028813.P16159565763208667815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238712 (n + 6)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A028813.P16159565763208667815

/-! ## A028813.P184690989104052300

`comp[A002015(n)^val(n+1, 3)]`
-/

namespace A028813.P184690989104052300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002015 n ^ SequenceMachineLib.valuation (n + 1) 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028813.P184690989104052300

/-! ## A028813.P2382866561027565647

`comp[n²%(10^(4/2))*A095831(n+1)]`
-/

namespace A028813.P2382866561027565647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n ^ 2 : ℤ) (SequenceMachineLib.roundAway ((10 : ℝ) ^ ((4 : ℚ) / 2 : ℝ))) * A095831 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028813.P2382866561027565647

/-! ## A028813.P11852029963193346543

`comp[gcd(4*n-1, comp[4*(n+1)])*A002015(n+1)]`
-/

namespace A028813.P11852029963193346543
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd ((4 * n : ℤ) - 1) (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) : ℤ) * A002015 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028813.P11852029963193346543

/-! ## A028813.P4084926606349320490

`comp[A010461(n+1)]`
-/

namespace A028813.P4084926606349320490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010461 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028813.P4084926606349320490

/-! ## A028813.P3658968205650615583

`∪[A041050(n), A246448(n+1)]`
-/

namespace A028813.P3658968205650615583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041050 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246448 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028813.P3658968205650615583

/-! ## A028813.P4613545409665605292

`∪[A041052(n), A246448(n+1)]`
-/

namespace A028813.P4613545409665605292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041052 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246448 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028813.P4613545409665605292

/-! ## A028813.P8855450427173174549

`∪[A041054(n), A246448(n+1)]`
-/

namespace A028813.P8855450427173174549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041054 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246448 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028813.P8855450427173174549

/-! ## A028813.P17134359096496114779

`∪[A041058(n), A246448(n+1)]`
-/

namespace A028813.P17134359096496114779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041058 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246448 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028813.P17134359096496114779

/-!
# A028814: Expansion of (1-2*x)/((1-x)^3*(1-4*x)).

The programs for A028814, the canonical program `A028814.P18071831500218476697` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028814 has offset 0).

The definition of A028814 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-7x+15x^2-13x^3+4x^4))` (program `A028814.P18071831500218476697`, by `A028814.P18071831500218476697.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028814.P18071831500218476697

`ogf((1-2x)/(1-7x+15x^2-13x^3+4x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028814

/-- `ogf((1-2x)/(1-7x+15x^2-13x^3+4x^4))` -/
def P18071831500218476697.Spec : Prop :=
  ∀ n, P18071831500218476697.a n = A028814 n

theorem P18071831500218476697.correct : P18071831500218476697.Spec := by
  intro n
  simp only [A028814]

end A028814

/-! ## A028814.P3698331104977267745

`∑[∑[record[∑[(-2)^n]]]]`
-/

namespace A028814.P3698331104977267745
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028814.P3698331104977267745

namespace A028814

/-- `∑[∑[record[∑[(-2)^n]]]]` -/
def P3698331104977267745.Spec : Prop :=
  ∀ n, P3698331104977267745.a n = A028814 n

end A028814

/-! ## A028814.P1013022132059167007

`∑[∑[∑[ceil(4^n/2)]]]`
-/

namespace A028814.P1013022132059167007
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(4 ^ n : ℚ) / 2⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028814.P1013022132059167007

namespace A028814

/-- `∑[∑[∑[ceil(4^n/2)]]]` -/
def P1013022132059167007.Spec : Prop :=
  ∀ n, P1013022132059167007.a n = A028814 n

end A028814

/-! ## A028814.P171667680798398903

`∑[∑[∑[lcm(2, 4^n)]]]/2`
-/

namespace A028814.P171667680798398903
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (4 ^ n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2

end

end A028814.P171667680798398903

namespace A028814

/-- `∑[∑[∑[lcm(2, 4^n)]]]/2` -/
def P171667680798398903.Spec : Prop :=
  ∀ n, P171667680798398903.a n = (A028814 n : ℚ)

end A028814

/-! ## A028814.P13785706404146979871

`∑[∑[4*a(n-1)-1]]` with `a(0)=1`
-/

namespace A028814.P13785706404146979871
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  4 * f2 (n - 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028814.P13785706404146979871

namespace A028814

/-- `∑[∑[4*a(n-1)-1]]` -/
def P13785706404146979871.Spec : Prop :=
  ∀ n, P13785706404146979871.a n = A028814 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13785706404146979871.correct : P13785706404146979871.Spec := by
  sequence_tactic Tactics.keepers_merged [A028814] [A028814.P13785706404146979871.f2, A028814.P13785706404146979871.f1, A028814.P13785706404146979871.a, A028814.P18071831500218476697.a] []

end A028814

/-! ## A028814.P18301870615388738150

`4*a(n-1)+1-C(n, 2)` with `a(0)=1`
-/

namespace A028814.P18301870615388738150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) + 1 - (Nat.choose n 2 : ℤ)

end

end A028814.P18301870615388738150

namespace A028814

/-- `4*a(n-1)+1-C(n, 2)` -/
def P18301870615388738150.Spec : Prop :=
  ∀ n, P18301870615388738150.a n = A028814 n

/-- Found by the tactic `generating_function`. -/
theorem P18301870615388738150.correct : P18301870615388738150.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028814, Nat.add_sub_cancel, A028814.P18301870615388738150.a, A028814.P18071831500218476697.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A028814

/-! ## A028814.P16564617349290054352

`∑[∑[a(n-1)+4^n/2]]` with `a(0)=1`
-/

namespace A028814.P16564617349290054352
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + (4 ^ n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028814.P16564617349290054352

namespace A028814

/-- `∑[∑[a(n-1)+4^n/2]]` -/
def P16564617349290054352.Spec : Prop :=
  ∀ n, P16564617349290054352.a n = (A028814 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16564617349290054352.correct : P16564617349290054352.Spec := by
  sequence_tactic Tactics.offset_window_closers [A028814] [A028814.P16564617349290054352.f2, A028814.P16564617349290054352.f1, A028814.P16564617349290054352.a, A028814.P18071831500218476697.a] []

end A028814

/-! ## A028814.P14199253239316620074

`A160156(n)+a(n-1)` with `a(0)=1`
-/

namespace A028814.P14199253239316620074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A160156 n + a (n - 1)

end

end A028814.P14199253239316620074

namespace A028814

/-- `A160156(n)+a(n-1)` -/
def P14199253239316620074.Spec : Prop :=
  ∀ n, P14199253239316620074.a n = A028814 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14199253239316620074.correct : P14199253239316620074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028814] [A028814.P14199253239316620074.a, A028814.P18071831500218476697.a] [A160156, A160156.P5560240215093798645.a]

end A028814

/-! ## A028814.P17552738844464230324

`∑[∑[A047849(n+1)]]/2`
-/

namespace A028814.P17552738844464230324
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047849 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A028814.P17552738844464230324

namespace A028814

/-- `∑[∑[A047849(n+1)]]/2` -/
def P17552738844464230324.Spec : Prop :=
  ∀ n, P17552738844464230324.a n = (A028814 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17552738844464230324.correct : P17552738844464230324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028814] [A028814.P17552738844464230324.f2, A028814.P17552738844464230324.f1, A028814.P17552738844464230324.a, A028814.P18071831500218476697.a] [A047849, A047849.P12708568966129117375.a]

end A028814

/-! ## A028814.P11140063185341797487

`∑[A103196(2*n+1)]/2`
-/

namespace A028814.P11140063185341797487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103196 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A028814.P11140063185341797487

namespace A028814

/-- `∑[A103196(2*n+1)]/2` -/
def P11140063185341797487.Spec : Prop :=
  ∀ n, P11140063185341797487.a n = (A028814 n : ℚ)

end A028814

/-! ## A028814.P12183568284026297003

`A034299(2*n)+a(n-1)` with `a(0)=1`
-/

namespace A028814.P12183568284026297003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A034299 (2 * n) + a (n - 1)

end

end A028814.P12183568284026297003

namespace A028814

/-- `A034299(2*n)+a(n-1)` -/
def P12183568284026297003.Spec : Prop :=
  ∀ n, P12183568284026297003.a n = A028814 n

end A028814

/-! ## A028814.P10624647502156019772

`∑[∑[A014113(2*n+1)]]/2`
-/

namespace A028814.P10624647502156019772
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014113 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A028814.P10624647502156019772

namespace A028814

/-- `∑[∑[A014113(2*n+1)]]/2` -/
def P10624647502156019772.Spec : Prop :=
  ∀ n, P10624647502156019772.a n = (A028814 n : ℚ)

end A028814

/-! ## A028814.P3336314468375838953

`∑[∑[A135231(2*n+1)]]/2`
-/

namespace A028814.P3336314468375838953
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135231 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A028814.P3336314468375838953

namespace A028814

/-- `∑[∑[A135231(2*n+1)]]/2` -/
def P3336314468375838953.Spec : Prop :=
  ∀ n, P3336314468375838953.a n = (A028814 n : ℚ)

end A028814

/-! ## A028814.P17101800599346422783

`∑[∑[A081294(n)]]+a(n-1)` with `a(0)=1`
-/

namespace A028814.P17101800599346422783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081294 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A028814.P17101800599346422783

namespace A028814

/-- `∑[∑[A081294(n)]]+a(n-1)` -/
def P17101800599346422783.Spec : Prop :=
  ∀ n, P17101800599346422783.a n = A028814 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17101800599346422783.correct : P17101800599346422783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028814] [A028814.P17101800599346422783.f2, A028814.P17101800599346422783.f1, A028814.P17101800599346422783.a, A028814.P18071831500218476697.a] [A081294, A081294.P14054507065107062197.a]

end A028814

/-! ## A028814.P9823931829082787948

`∑[∑[record[A077925(n)]]-1]+n+1`
-/

namespace A028814.P9823931829082787948
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077925 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A028814.P9823931829082787948

namespace A028814

/-- `∑[∑[record[A077925(n)]]-1]+n+1` -/
def P9823931829082787948.Spec : Prop :=
  ∀ n, P9823931829082787948.a n = A028814 n

end A028814

/-! ## A028814.P9171005740086117427

`∑[A001045(n+1+n)]+a(n-1)` with `a(0)=1`
-/

namespace A028814.P9171005740086117427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1 + n)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A028814.P9171005740086117427

namespace A028814

/-- `∑[A001045(n+1+n)]+a(n-1)` -/
def P9171005740086117427.Spec : Prop :=
  ∀ n, P9171005740086117427.a n = A028814 n

end A028814

/-! ## A028814.P15557432514853400235

`A052161(n)-A389373(2*n)`
-/

namespace A028814.P15557432514853400235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052161 n - A389373 (2 * n)

end

end A028814.P15557432514853400235

namespace A028814

/-- `A052161(n)-A389373(2*n)` -/
def P15557432514853400235.Spec : Prop :=
  ∀ n, P15557432514853400235.a n = A028814 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15557432514853400235.correct : P15557432514853400235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028814] [A028814.P15557432514853400235.a, A028814.P18071831500218476697.a] [A052161, A052161.P17942717720509901001.a, A389373, A389373.P11873220984344781085.a]

end A028814

/-! ## A028814.P15778203109204918441

`A045900(n+2)-A000041(n+2)`
-/

namespace A028814.P15778203109204918441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045900 (n + 2) - A000041 (n + 2)

end

end A028814.P15778203109204918441

namespace A028814

/-- `A045900(n+2)-A000041(n+2)` -/
def P15778203109204918441.Spec : Prop :=
  ∀ n, P15778203109204918441.a n = A028814 n

end A028814

/-! ## A028814.P156300475006011077

`A389373(2*n)+A000217(n+1)`
-/

namespace A028814.P156300475006011077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389373 (2 * n) + A000217 (n + 1)

end

end A028814.P156300475006011077

namespace A028814

/-- `A389373(2*n)+A000217(n+1)` -/
def P156300475006011077.Spec : Prop :=
  ∀ n, P156300475006011077.a n = A028814 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P156300475006011077.correct : P156300475006011077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028814] [A028814.P156300475006011077.a, A028814.P18071831500218476697.a] [A000217, A000217.P10269402890581615239.a, A389373, A389373.P11873220984344781085.a]

end A028814

/-! ## A028814.P2058620815833067130

`A389373(2*n+1)-A389373(2*n)`
-/

namespace A028814.P2058620815833067130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389373 (2 * n + 1) - A389373 (2 * n)

end

end A028814.P2058620815833067130

namespace A028814

/-- `A389373(2*n+1)-A389373(2*n)` -/
def P2058620815833067130.Spec : Prop :=
  ∀ n, P2058620815833067130.a n = A028814 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2058620815833067130.correct : P2058620815833067130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028814] [A028814.P2058620815833067130.a, A028814.P18071831500218476697.a] [A389373, A389373.P11873220984344781085.a]

end A028814

/-!
# A028815: a(n) = prime(n) + 1 (starting with 1).

The programs for A028815, the canonical program `A028815.P810525423351225743` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028815 has offset 0).

The definition of A028815 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A028815.anchor (n : ℕ) : A028815 n = if n = 0 then 2 else (Nat.nth Nat.Prime (n - 1) : ℤ) + 1` in `Proof.A028.A028815`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028815.P810525423351225743

`A008578(n+1)+1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A028815

/-- `A008578(n+1)+1` -/
def P810525423351225743.Spec : Prop :=
  ∀ n, P810525423351225743.a n = A028815 n

theorem P810525423351225743.correct : P810525423351225743.Spec := by
  intro n
  simp only [A028815]

end A028815

/-! ## A028815.P1869010199203387680

`A090178(1+n)-n`
-/

namespace A028815.P1869010199203387680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090178 (1 + n) - (n : ℤ)

end

end A028815.P1869010199203387680

namespace A028815

/-- `A090178(1+n)-n` -/
def P1869010199203387680.Spec : Prop :=
  ∀ n, P1869010199203387680.a n = A028815 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1869010199203387680.correct : P1869010199203387680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028815] [A028815.P1869010199203387680.a, A028815.P810525423351225743.a] [A008578, A008578.P3639467937083264764.a, A090178, A090178.P3922482968985292774.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A028815

/-! ## A028815.P6997101575853036551

`1+sqrt(A280076(1+n))`
-/

namespace A028815.P6997101575853036551
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  1 + Real.sqrt (A280076 (1 + n) : ℝ)

end

end A028815.P6997101575853036551

namespace A028815

/-- `1+sqrt(A280076(1+n))` -/
def P6997101575853036551.Spec : Prop :=
  ∀ n, P6997101575853036551.a n = (A028815 n : ℝ)

end A028815

/-! ## A028815.P15188373079323077130

`record[A259153(n+1)+1]`
-/

namespace A028815.P15188373079323077130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259153 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028815.P15188373079323077130

namespace A028815

/-- `record[A259153(n+1)+1]` -/
def P15188373079323077130.Spec : Prop :=
  ∀ n, P15188373079323077130.a n = A028815 n

end A028815

/-! ## A028815.P3193214495316585638

`ceil(cosh(log(A001747(n+1))))`
-/

namespace A028815.P3193214495316585638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (A001747 (n + 1) : ℝ))⌉

end

end A028815.P3193214495316585638

namespace A028815

/-- `ceil(cosh(log(A001747(n+1))))` -/
def P3193214495316585638.Spec : Prop :=
  ∀ n, P3193214495316585638.a n = A028815 n

end A028815

/-! ## A028815.P155329819167852364

`A112773(n+1)/3+1`
-/

namespace A028815.P155329819167852364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112773 (n + 1) : ℚ) / 3 + 1

end

end A028815.P155329819167852364

namespace A028815

/-- `A112773(n+1)/3+1` -/
def P155329819167852364.Spec : Prop :=
  ∀ n, P155329819167852364.a n = (A028815 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P155329819167852364.correct : P155329819167852364.Spec := by
  intro n
  simp only [A028815, Nat.add_sub_cancel, A028815.P155329819167852364.a, A028815.P810525423351225743.a, A008578, A008578.P3639467937083264764.a, A112773, A112773.P44553575666953962.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028815

/-! ## A028815.P10901540877292630734

`(A076274(n+1)+3)/2`
-/

namespace A028815.P10901540877292630734
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076274 (n + 1) + 3 : ℚ) / 2

end

end A028815.P10901540877292630734

namespace A028815

/-- `(A076274(n+1)+3)/2` -/
def P10901540877292630734.Spec : Prop :=
  ∀ n, P10901540877292630734.a n = (A028815 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10901540877292630734.correct : P10901540877292630734.Spec := by
  intro n
  simp only [A028815, Nat.add_sub_cancel, A028815.P10901540877292630734.a, A028815.P810525423351225743.a, A008578, A008578.P3639467937083264764.a, A076274, A076274.P12157437344970773243.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028815

/-! ## A028815.P17898693569998397664

`(A176003(n+1)+5)/3`
-/

namespace A028815.P17898693569998397664
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176003 (n + 1) + 5 : ℚ) / 3

end

end A028815.P17898693569998397664

namespace A028815

/-- `(A176003(n+1)+5)/3` -/
def P17898693569998397664.Spec : Prop :=
  ∀ n, P17898693569998397664.a n = (A028815 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17898693569998397664.correct : P17898693569998397664.Spec := by
  intro n
  simp only [A028815, Nat.add_sub_cancel, A028815.P17898693569998397664.a, A028815.P810525423351225743.a, A008578, A008578.P3639467937083264764.a, A176003, A176003.P16816734743549634336.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028815

/-! ## A028815.P16534789476776060890

`A162177(n+1)+2+n`
-/

namespace A028815.P16534789476776060890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162177 (n + 1) + 2 + (n : ℤ)

end

end A028815.P16534789476776060890

namespace A028815

/-- `A162177(n+1)+2+n` -/
def P16534789476776060890.Spec : Prop :=
  ∀ n, P16534789476776060890.a n = A028815 n

/-- Found by the tactic `unfold_references`. -/
theorem P16534789476776060890.correct : P16534789476776060890.Spec := by
  intro n
  simp only [A028815, Nat.add_sub_cancel, A028815.P16534789476776060890.a, A028815.P810525423351225743.a, A008578, A008578.P3639467937083264764.a, A162177, A162177.P8282933836838632122.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028815

/-! ## A028815.P17770734515201727263

`A167136(n+1)+1-n`
-/

namespace A028815.P17770734515201727263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167136 (n + 1) + (1 - (n : ℤ))

end

end A028815.P17770734515201727263

namespace A028815

/-- `A167136(n+1)+1-n` -/
def P17770734515201727263.Spec : Prop :=
  ∀ n, P17770734515201727263.a n = A028815 n

/-- Found by the tactic `unfold_references`. -/
theorem P17770734515201727263.correct : P17770734515201727263.Spec := by
  intro n
  simp only [A028815, Nat.add_sub_cancel, A028815.P17770734515201727263.a, A028815.P810525423351225743.a, A008578, A008578.P3639467937083264764.a, A167136, A167136.P17162096113252504066.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028815

/-! ## A028815.P12762121842743745053

`A054541(n)+a(n-1)` with `a(0)=2, a(1)=3`
-/

namespace A028815.P12762121842743745053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  A054541 n + a (n - 1)

end

end A028815.P12762121842743745053

namespace A028815

/-- `A054541(n)+a(n-1)` -/
def P12762121842743745053.Spec : Prop :=
  ∀ n, P12762121842743745053.a n = A028815 n

end A028815

/-! ## A028815.P15978071549459737390

`A125266(n)+a(n-1)` with `a(0)=2, a(1)=3`
-/

namespace A028815.P15978071549459737390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  A125266 n + a (n - 1)

end

end A028815.P15978071549459737390

namespace A028815

/-- `A125266(n)+a(n-1)` -/
def P15978071549459737390.Spec : Prop :=
  ∀ n, P15978071549459737390.a n = A028815 n

end A028815

/-! ## A028815.P8397822026289717966

`A164931(n+1)/(n+1)+1`
-/

namespace A028815.P8397822026289717966
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164931 (n + 1) : ℚ) / (n + 1 : ℚ) + 1

end

end A028815.P8397822026289717966

namespace A028815

/-- `A164931(n+1)/(n+1)+1` -/
def P8397822026289717966.Spec : Prop :=
  ∀ n, P8397822026289717966.a n = (A028815 n : ℚ)

end A028815

/-! ## A028815.P3817863356515023604

`A000040(n%a(n-1))+1` with `a(0)=2`
-/

namespace A028815.P3817863356515023604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A000040 (Int.tmod (n : ℤ) (a (n - 1))).toNat + 1

end

end A028815.P3817863356515023604

namespace A028815

/-- `A000040(n%a(n-1))+1` -/
def P3817863356515023604.Spec : Prop :=
  ∀ n, P3817863356515023604.a n = A028815 n

end A028815

/-! ## A028815.P2565789813868440237

`A000040(gcd(n, n*a(n-1)))+1` with `a(0)=2`
-/

namespace A028815.P2565789813868440237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A000040 (Int.gcd (n : ℤ) ((n : ℤ) * a (n - 1))) + 1

end

end A028815.P2565789813868440237

namespace A028815

/-- `A000040(gcd(n, n*a(n-1)))+1` -/
def P2565789813868440237.Spec : Prop :=
  ∀ n, P2565789813868440237.a n = A028815 n

end A028815

/-! ## A028815.P16113675666906294896

`A000040(C(n, a(n-1))+n)+1` with `a(0)=2`
-/

namespace A028815.P16113675666906294896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A000040 (Nat.choose n (a (n - 1)).toNat + n) + 1

end

end A028815.P16113675666906294896

namespace A028815

/-- `A000040(C(n, a(n-1))+n)+1` -/
def P16113675666906294896.Spec : Prop :=
  ∀ n, P16113675666906294896.a n = A028815 n

end A028815

/-! ## A028815.P15452049028601168712

`Δ[A000040(n-1)+a(n-1)]+1` with `a(0)=1, a(1)=2`
-/

namespace A028815.P15452049028601168712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A000040 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A028815.P15452049028601168712

namespace A028815

/-- `Δ[A000040(n-1)+a(n-1)]+1` -/
def P15452049028601168712.Spec : Prop :=
  ∀ n, P15452049028601168712.a n = A028815 n

end A028815

/-! ## A028815.P18033157721690249830

`A093515(A004280(n+1))`
-/

namespace A028815.P18033157721690249830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (A004280 (n + 1)).toNat

end

end A028815.P18033157721690249830

namespace A028815

/-- `A093515(A004280(n+1))` -/
def P18033157721690249830.Spec : Prop :=
  ∀ n, P18033157721690249830.a n = A028815 n

end A028815

/-! ## A028815.P16307898643087270548

`A182986(n+1)+A054977(n)`
-/

namespace A028815.P16307898643087270548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1) + A054977 n

end

end A028815.P16307898643087270548

namespace A028815

/-- `A182986(n+1)+A054977(n)` -/
def P16307898643087270548.Spec : Prop :=
  ∀ n, P16307898643087270548.a n = A028815 n

end A028815

/-! ## A028815.P971998374893665069

`A299763(n+1)+A000007(n)`
-/

namespace A028815.P971998374893665069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299763 (n + 1) + A000007 n

end

end A028815.P971998374893665069

namespace A028815

/-- `A299763(n+1)+A000007(n)` -/
def P971998374893665069.Spec : Prop :=
  ∀ n, P971998374893665069.a n = A028815 n

end A028815

/-! ## A028815.P17309594230890231218

`record[∑{p}[n, #-1]+2]`
-/

namespace A028815.P17309594230890231218
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028815.P17309594230890231218

namespace A028815

/-- `record[∑{p}[n, #-1]+2]` -/
def P17309594230890231218.Spec : Prop :=
  ∀ n, P17309594230890231218.a n = A028815 n

end A028815

/-!
# A028816: Numbers k such that k^2 is a palindrome with an odd number of digits.

The programs for A028816, there is no canonical definition to state claims against.
-/

/-! ## A028816.P13704999570418250282

`A002778(A347457(n+1)%A230997(2*n+1))`
-/

namespace A028816.P13704999570418250282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002778 (Int.tmod (A347457 (n + 1)) (A230997 (2 * n + 1))).toNat

end

end A028816.P13704999570418250282

/-! ## A028816.P1291884544059924016

`A004086(record[A004086(A002778(n+1))])`
-/

namespace A028816.P1291884544059924016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A002778 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A028816.P1291884544059924016

/-! ## A028816.P3955047706575387600

`∩[A002778(n+1), A288657(n+1)]`
-/

namespace A028816.P3955047706575387600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002778 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288657 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028816.P3955047706575387600

/-!
# A028817: Palindromic squares with an odd number of digits.

The programs for A028817, there is no canonical definition to state claims against.
-/

/-! ## A028817.P9187366941836821824

`A028816(2+n)²`
-/

namespace A028817.P9187366941836821824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028816 (2 + n) ^ 2

end

end A028817.P9187366941836821824

/-! ## A028817.P11497001079435200208

`A028816(n+2)^2`
-/

namespace A028817.P11497001079435200208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028816 (n + 2) ^ 2

end

end A028817.P11497001079435200208

/-! ## A028817.P15395001800419828520

`A028816(A000027(n+2))*A028816(n+2)`
-/

namespace A028817.P15395001800419828520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028816 (A000027 (n + 2)).toNat * A028816 (n + 2)

end

end A028817.P15395001800419828520

/-! ## A028817.P3179842516814111544

`∩[n², A056525(n+1)]`
-/

namespace A028817.P3179842516814111544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028817.P3179842516814111544

/-! ## A028817.P11532327422521660030

`A000290(A028816(n+2))`
-/

namespace A028817.P11532327422521660030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A028816 (n + 2)).toNat

end

end A028817.P11532327422521660030

/-!
# A028818: Palindromic squares with odd number of digits and non-palindromic and "non-core" square roots.

The programs for A028818, there is no canonical definition to state claims against.
-/

/-! ## A028818.P12003164950604858742

`A016106(1+n)²`
-/

namespace A028818.P12003164950604858742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016106 (1 + n) ^ 2

end

end A028818.P12003164950604858742

/-! ## A028818.P2909198223771986434

`A016106(A000027(n+1))^2`
-/

namespace A028818.P2909198223771986434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016106 (A000027 (n + 1)).toNat ^ 2

end

end A028818.P2909198223771986434

/-! ## A028818.P6773673849274091231

`A059744(comp[A279262(n+1)])²`
-/

namespace A028818.P6773673849274091231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279262 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059744 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) ^ 2

end

end A028818.P6773673849274091231

/-! ## A028818.P1397501604253853391

`A016106(n+1)*A016106(n+1)`
-/

namespace A028818.P1397501604253853391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016106 (n + 1) * A016106 (n + 1)

end

end A028818.P1397501604253853391

/-! ## A028818.P4801028498156797757

`A016106(n+1)^dr(A083513(n+1))`
-/

namespace A028818.P4801028498156797757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016106 (n + 1) ^ SequenceMachineLib.digitalRoot (A083513 (n + 1))

end

end A028818.P4801028498156797757

/-!
# A028819: Numbers whose square has its digits in nondecreasing order.

The programs for A028819, there is no canonical definition to state claims against.
-/

/-! ## A028819.P15620715287158495973

`sqrt(A028820(n+1))`
-/

namespace A028819.P15620715287158495973
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A028820 (n + 1) : ℝ)

end

end A028819.P15620715287158495973

/-! ## A028819.P3432624268993392337

`A028820(n+1)^(2/A040002(n))`
-/

namespace A028819.P3432624268993392337
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A028820 (n + 1) : ℝ) ^ (2 / (A040002 n : ℚ) : ℝ)

end

end A028819.P3432624268993392337

/-! ## A028819.P647396781094038193

`∑{p}[A034444(n+1), root(A028820(n+1), #)]`
-/

namespace A028819.P647396781094038193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (A028820 (n + 1) : ℝ) ^ (1 / (p : ℝ))

end

end A028819.P647396781094038193

/-! ## A028819.P5276121603777770519

`eq[n², A028907(n)]`
-/

namespace A028819.P5276121603777770519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028907 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028819.P5276121603777770519

/-!
# A028820: Squares with digits in nondecreasing order.

The programs for A028820, there is no canonical definition to state claims against.
-/

/-! ## A028820.P4891353653103684878

`A028819(n+1)²`
-/

namespace A028820.P4891353653103684878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028819 (n + 1) ^ 2

end

end A028820.P4891353653103684878

/-! ## A028820.P18231735311246975284

`A028819(1+n)^2`
-/

namespace A028820.P18231735311246975284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028819 (1 + n) ^ 2

end

end A028820.P18231735311246975284

/-! ## A028820.P6777363904975693228

`record[A028819(A328399(n))²]`
-/

namespace A028820.P6777363904975693228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028819 (A328399 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028820.P6777363904975693228

/-! ## A028820.P3227698275198893513

`record[A028819(A328399(n))]*A028819(n+1)`
-/

namespace A028820.P3227698275198893513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028819 (A328399 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A028819 (n + 1)

end

end A028820.P3227698275198893513

/-! ## A028820.P1105498152201037204

`A028819(n+1)*A028819(A069782(n+1))`
-/

namespace A028820.P1105498152201037204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028819 (n + 1) * A028819 (A069782 (n + 1)).toNat

end

end A028820.P1105498152201037204

/-!
# A028821: Numbers k such that k^2 has digits in nonincreasing order.

The programs for A028821, there is no canonical definition to state claims against.
-/

/-! ## A028821.P12808210836967381827

`sqrt(A028822(n+1))`
-/

namespace A028821.P12808210836967381827
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A028822 (n + 1) : ℝ)

end

end A028821.P12808210836967381827

/-! ## A028821.P5939770236074529568

`A028822(n+1)^(1/A178815(n+1))`
-/

namespace A028821.P5939770236074529568
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A028822 (n + 1) : ℝ) ^ (1 / (A178815 (n + 1) : ℚ) : ℝ)

end

end A028821.P5939770236074529568

/-! ## A028821.P13508718262083887666

`A028822(n+1)^(1/A020639(A000010(n+2)))`
-/

namespace A028821.P13508718262083887666
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A028822 (n + 1) : ℝ) ^ (1 / (A020639 (A000010 (n + 2)).toNat : ℚ) : ℝ)

end

end A028821.P13508718262083887666

/-! ## A028821.P10987545266399193431

`eq[n², A028908(n)]`
-/

namespace A028821.P10987545266399193431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028908 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028821.P10987545266399193431

/-! ## A028821.P17969541789494669422

`eq[A028908(n), A174452(n)]`
-/

namespace A028821.P17969541789494669422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028908 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028821.P17969541789494669422

/-!
# A028822: Squares with digits in nonincreasing order.

The programs for A028822, there is no canonical definition to state claims against.
-/

/-! ## A028822.P9501746159298781614

`A028821(n+1)²`
-/

namespace A028822.P9501746159298781614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028821 (n + 1) ^ 2

end

end A028822.P9501746159298781614

/-! ## A028822.P9279286423901174388

`A028821(n+1)^gcd(2, A011782(n))`
-/

namespace A028822.P9279286423901174388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028821 (n + 1) ^ Int.gcd 2 (A011782 n)

end

end A028822.P9279286423901174388

/-! ## A028822.P4452494990264606853

`A028821(n+1)^A028832(∑[2*(n+1)])`
-/

namespace A028822.P4452494990264606853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028821 (n + 1) : ℚ) ^ (A028832 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)

end

end A028822.P4452494990264606853

/-! ## A028822.P11224345977986210890

`A028821(n+1)^A020639(A028815(n))`
-/

namespace A028822.P11224345977986210890
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028821 (n + 1) : ℚ) ^ (A020639 (A028815 n).toNat : ℤ)

end

end A028822.P11224345977986210890

/-! ## A028822.P280470525227940147

`A028821(n+1)*A028821(A005408(n)-n)`
-/

namespace A028822.P280470525227940147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028821 (n + 1) * A028821 (A005408 n - (n : ℤ)).toNat

end

end A028822.P280470525227940147

/-! ## A028822.P7104916041362994188

`A028821(n+1)^A014963(A039593(n+1))`
-/

namespace A028822.P7104916041362994188
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028821 (n + 1) : ℚ) ^ (A014963 (A039593 (n + 1)).toNat : ℤ)

end

end A028822.P7104916041362994188

/-!
# A028823: Numbers k such that k^2 + k + 17 is prime.

The programs for A028823, there is no canonical definition to state claims against.
-/

/-! ## A028823.P16476421669437155263

`floor(sqrt(A007635(1+n)-17))`
-/

namespace A028823.P16476421669437155263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A007635 (1 + n) - 17)

end

end A028823.P16476421669437155263

/-! ## A028823.P4592214865453221375

`round(sqrt(A007635(n+1)-17))`
-/

namespace A028823.P4592214865453221375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A007635 (n + 1) - 17 : ℝ))

end

end A028823.P4592214865453221375

/-! ## A028823.P13001691964090762772

`comp[A007636(n+1)]`
-/

namespace A028823.P13001691964090762772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028823.P13001691964090762772

/-! ## A028823.P17402912830772978556

`comp[A023459(A260678(n+1))]`
-/

namespace A028823.P17402912830772978556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023459 (A260678 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028823.P17402912830772978556

/-! ## A028823.P12030623864643189017

`eq[1, ∑{e}[2*(∑[n]+8)+1, #]]`
-/

namespace A028823.P12030623864643189017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f4 j + 8) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028823.P12030623864643189017

/-! ## A028823.P14344213101660531009

`eq[1, A062173(6+A048058(n))]`
-/

namespace A028823.P14344213101660531009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062173 (6 + A048058 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028823.P14344213101660531009

/-! ## A028823.P14703296630821655476

`eq[1, A001222(n²+17+n)]`
-/

namespace A028823.P14703296630821655476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n ^ 2 + 17 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028823.P14703296630821655476

/-! ## A028823.P17669370248606824032

`eq[2, A000005(n²+17+n)]`
-/

namespace A028823.P17669370248606824032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n ^ 2 + 17 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028823.P17669370248606824032

/-! ## A028823.P14568552159250719610

`lt[A001222(n²+n+17), 2]`
-/

namespace A028823.P14568552159250719610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n ^ 2 + n + 17)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A028823.P14568552159250719610

/-!
# A028824: Squarefree degrees of irreducible representations of Mathieu group M_24.

The programs for A028824, there is no canonical definition to state claims against.
-/

/-! ## A028824.P7976112186886819841

`record[∏{p}[A003859(n+1), #]]`
-/

namespace A028824.P7976112186886819841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003859 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028824.P7976112186886819841

/-! ## A028824.P2855853179082162493

`record[A056554(A003859(n+1))]`
-/

namespace A028824.P2855853179082162493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056554 (A003859 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028824.P2855853179082162493

/-!
# A028825: List of sizes of conjugacy classes of Mathieu simple group M_24 of order 244823040.

The programs for A028825, there is no canonical definition to state claims against.
-/

/-! ## A028825.P4599735448357525148

`∑[A008612(A122201(A067030(n)))]`
-/

namespace A028825.P4599735448357525148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (A122201 (A067030 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028825.P4599735448357525148

/-! ## A028825.P13765936657900657030

`A000523(record[A217670(n)+A005408(n)])`
-/

namespace A028825.P13765936657900657030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217670 n + A005408 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A028825.P13765936657900657030

/-! ## A028825.P15496345041278151813

`A003056(eq[A046854(n), A256252(n+1)])`
-/

namespace A028825.P15496345041278151813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046854 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A028825.P15496345041278151813

/-! ## A028825.P5223136647252569580

`A302478(n+4)-A070939(A052847(n+4))`
-/

namespace A028825.P5223136647252569580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302478 (n + 4) - A070939 (A052847 (n + 4)).toNat

end

end A028825.P5223136647252569580

/-!
# A028827: List of orders of elements of Conway simple group Co_3.

The programs for A028827, there is no canonical definition to state claims against.
-/

/-! ## A028827.P16559335624825503424

`∑[A135528(A211183(n)+A211178(n+1))]`
-/

namespace A028827.P16559335624825503424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135528 (A211183 n + A211178 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028827.P16559335624825503424

/-! ## A028827.P13476050842390612975

`∑[A286493(A020484(A046817(n)))]`
-/

namespace A028827.P13476050842390612975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286493 (A020484 (A046817 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028827.P13476050842390612975

/-! ## A028827.P14678777215161550494

`∑[A015997(A114151(n))^n]`
-/

namespace A028827.P14678777215161550494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015997 (A114151 n).toNat ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028827.P14678777215161550494

/-!
# A028831: Expansion of g.f. (1+2*x+3*x^2)/(1-x-x^2-x^3-x^4).

The programs for A028831, the canonical program `A028831.P2708137558607396571` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028831 has offset 0).

The definition of A028831 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x+3x^2)/(1-x-x^2-x^3-x^4))` (program `A028831.P2708137558607396571`, by `A028831.P2708137558607396571.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028831.P2708137558607396571

`ogf((1+2x+3x^2)/(1-x-x^2-x^3-x^4))`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028831

/-- `ogf((1+2x+3x^2)/(1-x-x^2-x^3-x^4))` -/
def P2708137558607396571.Spec : Prop :=
  ∀ n, P2708137558607396571.a n = A028831 n

theorem P2708137558607396571.correct : P2708137558607396571.Spec := by
  intro n
  simp only [A028831]

end A028831

/-! ## A028831.P2081911990552926782

`a(n-1)+a(n-2)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=11`
-/

namespace A028831.P2081911990552926782
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 7, 11] fun n a =>
  a (n - 1) + a (n - 2) + a (n - 3) + a (n - 4)

end

end A028831.P2081911990552926782

namespace A028831

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-4)` -/
def P2081911990552926782.Spec : Prop :=
  ∀ n, (P2081911990552926782.a n : ℤ) = A028831 n

/-- Found by the tactic `generating_function`. -/
theorem P2081911990552926782.correct : P2081911990552926782.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028831, Nat.add_sub_cancel, A028831.P2081911990552926782.a, A028831.P2708137558607396571.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A028831

/-! ## A028831.P10795368252084249567

`A251655(3+n)+A001631(n)`
-/

namespace A028831.P10795368252084249567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251655 (3 + n) + A001631 n

end

end A028831.P10795368252084249567

namespace A028831

/-- `A251655(3+n)+A001631(n)` -/
def P10795368252084249567.Spec : Prop :=
  ∀ n, P10795368252084249567.a n = A028831 n

end A028831

/-! ## A028831.P4186767422081482956

`A000288(n+3)-A251656(n+1)`
-/

namespace A028831.P4186767422081482956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000288 (n + 3) - A251656 (n + 1)

end

end A028831.P4186767422081482956

namespace A028831

/-- `A000288(n+3)-A251656(n+1)` -/
def P4186767422081482956.Spec : Prop :=
  ∀ n, P4186767422081482956.a n = A028831 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4186767422081482956.correct : P4186767422081482956.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A028831] [A028831.P4186767422081482956.a, A028831.P2708137558607396571.a] [A000288, A000288.P7474522399124431346.a, A251656, A251656.P5740695371282096240.a, A000078, A000078.P12373634374590648917.a]

end A028831

/-! ## A028831.P17092442398428630643

`A001648(n+1)-4*A000078(n)`
-/

namespace A028831.P17092442398428630643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001648 (n + 1) - 4 * A000078 n

end

end A028831.P17092442398428630643

namespace A028831

/-- `A001648(n+1)-4*A000078(n)` -/
def P17092442398428630643.Spec : Prop :=
  ∀ n, P17092442398428630643.a n = A028831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17092442398428630643.correct : P17092442398428630643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028831] [A028831.P17092442398428630643.a, A028831.P2708137558607396571.a] [A000078, A000078.P12373634374590648917.a, A001648, A001648.P2829229819997423137.a]

end A028831

/-! ## A028831.P489593599272999016

`∑[A100532(n+1)]-A001630(n+2)`
-/

namespace A028831.P489593599272999016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100532 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A001630 (n + 2)

end

end A028831.P489593599272999016

namespace A028831

/-- `∑[A100532(n+1)]-A001630(n+2)` -/
def P489593599272999016.Spec : Prop :=
  ∀ n, P489593599272999016.a n = A028831 n

end A028831

/-! ## A028831.P13240900471129764244

`A089074(n+1)+1-A000288(n+1)`
-/

namespace A028831.P13240900471129764244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089074 (n + 1) + (1 - A000288 (n + 1))

end

end A028831.P13240900471129764244

namespace A028831

/-- `A089074(n+1)+1-A000288(n+1)` -/
def P13240900471129764244.Spec : Prop :=
  ∀ n, P13240900471129764244.a n = A028831 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13240900471129764244.correct : P13240900471129764244.Spec := by
  sequence_tactic Tactics.window7_closers_references [A028831] [A028831.P13240900471129764244.a, A028831.P2708137558607396571.a] [A000288, A000288.P7474522399124431346.a, A089074, A089074.P15468089691723321055.a]

end A028831

/-! ## A028831.P18215085462259945911

`A100532(n+2)-2*A251705(n+1)`
-/

namespace A028831.P18215085462259945911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100532 (n + 2) - 2 * A251705 (n + 1)

end

end A028831.P18215085462259945911

namespace A028831

/-- `A100532(n+2)-2*A251705(n+1)` -/
def P18215085462259945911.Spec : Prop :=
  ∀ n, P18215085462259945911.a n = A028831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18215085462259945911.correct : P18215085462259945911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028831] [A028831.P18215085462259945911.a, A028831.P2708137558607396571.a] [A100532, A100532.P7492599170837734440.a, A251705, A251705.P9423670588151512269.a]

end A028831

/-! ## A028831.P12630678152787087212

`A001648(n+1)+A251705(n)-A000288(n+1)`
-/

namespace A028831.P12630678152787087212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001648 (n + 1) + (A251705 n - A000288 (n + 1))

end

end A028831.P12630678152787087212

namespace A028831

/-- `A001648(n+1)+A251705(n)-A000288(n+1)` -/
def P12630678152787087212.Spec : Prop :=
  ∀ n, P12630678152787087212.a n = A028831 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12630678152787087212.correct : P12630678152787087212.Spec := by
  sequence_tactic Tactics.window7_closers_references [A028831] [A028831.P12630678152787087212.a, A028831.P2708137558607396571.a] [A000288, A000288.P7474522399124431346.a, A001648, A001648.P2829229819997423137.a, A251705, A251705.P9423670588151512269.a]

end A028831

/-! ## A028831.P14630841607362053712

`A073817(n+1)+A251705(n)-A000288(n+1)`
-/

namespace A028831.P14630841607362053712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073817 (n + 1) + (A251705 n - A000288 (n + 1))

end

end A028831.P14630841607362053712

namespace A028831

/-- `A073817(n+1)+A251705(n)-A000288(n+1)` -/
def P14630841607362053712.Spec : Prop :=
  ∀ n, P14630841607362053712.a n = A028831 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14630841607362053712.correct : P14630841607362053712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028831] [A028831.P14630841607362053712.a, A028831.P2708137558607396571.a] [A000288, A000288.P7474522399124431346.a, A073817, A073817.P5848142379474078233.a, A251705, A251705.P9423670588151512269.a]

end A028831

/-! ## A028831.P5783907627565891677

`Δ[A089074(n+1)]-A251705(n+1)`
-/

namespace A028831.P5783907627565891677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089074 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A251705 (n + 1)

end

end A028831.P5783907627565891677

namespace A028831

/-- `Δ[A089074(n+1)]-A251705(n+1)` -/
def P5783907627565891677.Spec : Prop :=
  ∀ n, P5783907627565891677.a n = A028831 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5783907627565891677.correct : P5783907627565891677.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028831, Nat.add_sub_cancel, A028831.P5783907627565891677.f1, A028831.P5783907627565891677.a, A028831.P2708137558607396571.a, A089074, A089074.P15468089691723321055.a, A251705, A251705.P9423670588151512269.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 2, 3] [1, -1, -1, -1, -1] [1, -2, 0, 0, 0, 1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 1, 1, 1] [1, -2, 0, 0, 0, 1] [1, -1, -1, -1, -1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, 0, -1, -3] [1, -1, -1, -1, -1] [1, -2, 0, 0, 0, 1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 1, 1, 1] [1, -2, 0, 0, 0, 1] [1, -1, -1, -1, -1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028831

/-! ## A028831.P3833324080506685067

`(A001648(n+2)-A000288(n+1))/2`
-/

namespace A028831.P3833324080506685067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001648 (n + 2) - A000288 (n + 1) : ℚ) / 2

end

end A028831.P3833324080506685067

namespace A028831

/-- `(A001648(n+2)-A000288(n+1))/2` -/
def P3833324080506685067.Spec : Prop :=
  ∀ n, P3833324080506685067.a n = (A028831 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3833324080506685067.correct : P3833324080506685067.Spec := by
  sequence_tactic Tactics.window7_closers_references [A028831] [A028831.P3833324080506685067.a, A028831.P2708137558607396571.a] [A000288, A000288.P7474522399124431346.a, A001648, A001648.P2829229819997423137.a]

end A028831

/-! ## A028831.P17293622188582867391

`A135492(n+2)/2-A000288(n+1)`
-/

namespace A028831.P17293622188582867391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135492 (n + 2) : ℚ) / 2 - (A000288 (n + 1) : ℚ)

end

end A028831.P17293622188582867391

namespace A028831

/-- `A135492(n+2)/2-A000288(n+1)` -/
def P17293622188582867391.Spec : Prop :=
  ∀ n, P17293622188582867391.a n = (A028831 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17293622188582867391.correct : P17293622188582867391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028831] [A028831.P17293622188582867391.a, A028831.P2708137558607396571.a] [A000288, A000288.P7474522399124431346.a, A135492, A135492.P1248585203058143556.a]

end A028831

/-! ## A028831.P18375363732131547710

`A001648(n+2)-A135492(n+2)/2`
-/

namespace A028831.P18375363732131547710
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001648 (n + 2) : ℚ) - (A135492 (n + 2) : ℚ) / 2

end

end A028831.P18375363732131547710

namespace A028831

/-- `A001648(n+2)-A135492(n+2)/2` -/
def P18375363732131547710.Spec : Prop :=
  ∀ n, P18375363732131547710.a n = (A028831 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18375363732131547710.correct : P18375363732131547710.Spec := by
  sequence_tactic Tactics.window7_closers_references [A028831] [A028831.P18375363732131547710.a, A028831.P2708137558607396571.a] [A001648, A001648.P2829229819997423137.a, A135492, A135492.P1248585203058143556.a]

end A028831

/-! ## A028831.P17894831233706219121

`A001648(n+2)-(A251705(n)+A001648(n+1))`
-/

namespace A028831.P17894831233706219121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001648 (n + 2) - (A251705 n + A001648 (n + 1))

end

end A028831.P17894831233706219121

namespace A028831

/-- `A001648(n+2)-(A251705(n)+A001648(n+1))` -/
def P17894831233706219121.Spec : Prop :=
  ∀ n, P17894831233706219121.a n = A028831 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17894831233706219121.correct : P17894831233706219121.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028831, Nat.add_sub_cancel, A028831.P17894831233706219121.a, A028831.P2708137558607396571.a, A001648, A001648.P2829229819997423137.a, A251705, A251705.P9423670588151512269.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 2, 3] [1, -1, -1, -1, -1] [1, -2, 0, 0, 0, 1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 0, -1, -3] [1, -1, -1, -1, -1] [1, -2, 0, 0, 0, 1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028831

/-! ## A028831.P11140777316545107116

`Δ[Δ[A251654(n+4)]]`
-/

namespace A028831.P11140777316545107116
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251654 (n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028831.P11140777316545107116

namespace A028831

/-- `Δ[Δ[A251654(n+4)]]` -/
def P11140777316545107116.Spec : Prop :=
  ∀ n, P11140777316545107116.a n = A028831 n

end A028831

/-! ## A028831.P17008243084388913180

`Δ[Δ[A089074(n+1)]]-A251703(n+1)`
-/

namespace A028831.P17008243084388913180
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089074 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A251703 (n + 1)

end

end A028831.P17008243084388913180

namespace A028831

/-- `Δ[Δ[A089074(n+1)]]-A251703(n+1)` -/
def P17008243084388913180.Spec : Prop :=
  ∀ n, P17008243084388913180.a n = A028831 n

end A028831

/-! ## A028831.P15717708512649029814

`Δ[Δ[A107066(n+1)]]-A251705(n+1)`
-/

namespace A028831.P15717708512649029814
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107066 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A251705 (n + 1)

end

end A028831.P15717708512649029814

namespace A028831

/-- `Δ[Δ[A107066(n+1)]]-A251705(n+1)` -/
def P15717708512649029814.Spec : Prop :=
  ∀ n, P15717708512649029814.a n = A028831 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15717708512649029814.correct : P15717708512649029814.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028831, Nat.add_sub_cancel, A028831.P15717708512649029814.f2, A028831.P15717708512649029814.f1, A028831.P15717708512649029814.a, A028831.P2708137558607396571.a, A107066, A107066.P414598722604872096.a, A251705, A251705.P9423670588151512269.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 2, 3] [1, -1, -1, -1, -1] [1, -2, 0, 0, 0, 1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -2, 0, 0, 0, 1] [1, -1, -1, -1, -1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1] [1, -2, 0, 0, 0, 1] [1, -1, -1, -1, -1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, 0, -1, -3] [1, -1, -1, -1, -1] [1, -2, 0, 0, 0, 1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -2, 0, 0, 0, 1] [1, -1, -1, -1, -1] [1, -3, 1, 1, 1, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A028831

/-!
# A028832: Number of distinct integers in period of continued fraction for sqrt(n), or 0 if n is a square.

The programs for A028832, there is no canonical definition to state claims against.
-/

/-! ## A028832.P17031415833735547609

`A003285(1+n)-A028833(n+1)`
-/

namespace A028832.P17031415833735547609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (1 + n) - A028833 (n + 1)

end

end A028832.P17031415833735547609

/-! ## A028832.P12089453133028258783

`A067280(n+1)-(A028833(n+1)+1)`
-/

namespace A028832.P12089453133028258783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (n + 1) - (A028833 (n + 1) + 1)

end

end A028832.P12089453133028258783

/-! ## A028832.P4412893881979715877

`A023443(A067280(n+1)-A028833(n+1))`
-/

namespace A028832.P4412893881979715877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A067280 (n + 1) - A028833 (n + 1)).toNat

end

end A028832.P4412893881979715877

/-! ## A028832.P12523455057756525992

`A267069(A067280(n+1)-A028833(n+1))`
-/

namespace A028832.P12523455057756525992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267069 (A067280 (n + 1) - A028833 (n + 1)).toNat

end

end A028832.P12523455057756525992

/-! ## A028832.P10350883372660947184

`A003285(n+1)+A028833(n+1)*A057428(n)`
-/

namespace A028832.P10350883372660947184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) + A028833 (n + 1) * A057428 n

end

end A028832.P10350883372660947184

/-! ## A028832.P13131820998494297063

`A049240(n+1)*A097853(n+1)-A028833(n+1)`
-/

namespace A028832.P13131820998494297063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049240 (n + 1) * A097853 (n + 1) - A028833 (n + 1)

end

end A028832.P13131820998494297063

/-! ## A028832.P15923147226008248152

`A003285(A000027(n+1))+A001489(A028833(n+1))`
-/

namespace A028832.P15923147226008248152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (A000027 (n + 1)).toNat + A001489 (A028833 (n + 1)).toNat

end

end A028832.P15923147226008248152

/-! ## A028832.P1890672529547864940

`A096492(n+1)-Δ[floor(sqrt(n))]`
-/

namespace A028832.P1890672529547864940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096492 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A028832.P1890672529547864940

/-! ## A028832.P12307719306459475645

`log2(A275437(n))*A096492(n+1)`
-/

namespace A028832.P12307719306459475645
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A275437 n : ℝ) * (A096492 (n + 1) : ℝ)

end

end A028832.P12307719306459475645

/-! ## A028832.P10401226578994531309

`Δ[A028391(n)]*A096492(n+1)`
-/

namespace A028832.P10401226578994531309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A096492 (n + 1)

end

end A028832.P10401226578994531309

/-! ## A028832.P12126692907136668298

`lcm(Δ[A071028(n)], A096492(n+1))`
-/

namespace A028832.P12126692907136668298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071028 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A096492 (n + 1))

end

end A028832.P12126692907136668298

/-! ## A028832.P10110110074242051344

`A049240(n+1)*A096492(n+1)`
-/

namespace A028832.P10110110074242051344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049240 (n + 1) * A096492 (n + 1)

end

end A028832.P10110110074242051344

/-! ## A028832.P132415984488496287

`xor(A065803(n+1), A096492(n+1))`
-/

namespace A028832.P132415984488496287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A065803 (n + 1)) (A096492 (n + 1))

end

end A028832.P132415984488496287

/-! ## A028832.P3125021284068836925

`min(A003285(n+1), A096492(n+1))`
-/

namespace A028832.P3125021284068836925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A003285 (n + 1)) (A096492 (n + 1))

end

end A028832.P3125021284068836925

/-! ## A028832.P6078646209836080330

`A003285(A003285(n+1)²+1)*A096492(n+1)`
-/

namespace A028832.P6078646209836080330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (A003285 (n + 1) ^ 2 + 1).toNat * A096492 (n + 1)

end

end A028832.P6078646209836080330

/-!
# A028833: Index of redundancy in period of continued fraction for sqrt(n).

The programs for A028833, there is no canonical definition to state claims against.
-/

/-! ## A028833.P11076064706984215163

`A003285(n+1)-A028832(n+1)`
-/

namespace A028833.P11076064706984215163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) - A028832 (n + 1)

end

end A028833.P11076064706984215163

/-! ## A028833.P5459865484920045359

`A067280(n+1)-(A028832(n+1)+1)`
-/

namespace A028833.P5459865484920045359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067280 (n + 1) - (A028832 (n + 1) + 1)

end

end A028833.P5459865484920045359

/-! ## A028833.P15653972871267292671

`A023443(A067280(n+1)-A028832(n+1))`
-/

namespace A028833.P15653972871267292671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A067280 (n + 1) - A028832 (n + 1)).toNat

end

end A028833.P15653972871267292671

/-! ## A028833.P12139836263239378078

`A097853(n+1)-A028310(A028832(n+1))`
-/

namespace A028833.P12139836263239378078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (n + 1) - A028310 (A028832 (n + 1)).toNat

end

end A028833.P12139836263239378078

/-! ## A028833.P16072795845422698691

`A097853(n+1)-A098925(A028832(n+1)²)`
-/

namespace A028833.P16072795845422698691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (n + 1) - A098925 (A028832 (n + 1) ^ 2).toNat

end

end A028833.P16072795845422698691

/-! ## A028833.P6172958116593239488

`(A097853(n+1)-A028832(n+1))%A034867(n)`
-/

namespace A028833.P6172958116593239488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A097853 (n + 1) - A028832 (n + 1)) (A034867 n)

end

end A028833.P6172958116593239488

/-! ## A028833.P3260958786802942436

`A049240(n+1)*A097853(n+1)-A028832(n+1)`
-/

namespace A028833.P3260958786802942436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049240 (n + 1) * A097853 (n + 1) - A028832 (n + 1)

end

end A028833.P3260958786802942436

/-! ## A028833.P1258534108761477741

`A003285(A000027(n+1))+A001489(A028832(n+1))`
-/

namespace A028833.P1258534108761477741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (A000027 (n + 1)).toNat + A001489 (A028832 (n + 1)).toNat

end

end A028833.P1258534108761477741

/-! ## A028833.P616753743404010324

`(A028832(n+1)*A070198(n))%A097853(n+1)`
-/

namespace A028833.P616753743404010324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028832 (n + 1) * A070198 n) (A097853 (n + 1))

end

end A028833.P616753743404010324

/-! ## A028833.P7964620076621902460

`A097853(n+1)-A096492(n+1)`
-/

namespace A028833.P7964620076621902460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097853 (n + 1) - A096492 (n + 1)

end

end A028833.P7964620076621902460

/-! ## A028833.P14969662873110516780

`A028310(A003285(n+1))-A096492(n+1)`
-/

namespace A028833.P14969662873110516780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A003285 (n + 1)).toNat - A096492 (n + 1)

end

end A028833.P14969662873110516780

/-! ## A028833.P16253012347150039412

`A098925(A003285(n+1)²)-A096492(n+1)`
-/

namespace A028833.P16253012347150039412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098925 (A003285 (n + 1) ^ 2).toNat - A096492 (n + 1)

end

end A028833.P16253012347150039412

/-! ## A028833.P227460322028279191

`A137734(A003285(n+1)²)-A096492(n+1)`
-/

namespace A028833.P227460322028279191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137734 (A003285 (n + 1) ^ 2).toNat - A096492 (n + 1)

end

end A028833.P227460322028279191

/-! ## A028833.P1095920415059614405

`(A003285(n+1)-A096492(n+1))%A034867(n)`
-/

namespace A028833.P1095920415059614405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003285 (n + 1) - A096492 (n + 1)) (A034867 n)

end

end A028833.P1095920415059614405

/-! ## A028833.P13792024497533820487

`A003285(n+1)+A065803(n+1)-A096492(n+1)`
-/

namespace A028833.P13792024497533820487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) + (A065803 (n + 1) - A096492 (n + 1))

end

end A028833.P13792024497533820487

/-! ## A028833.P5193321508740481656

`A003285(n+1)-A049240(n+1)*A096492(n+1)`
-/

namespace A028833.P5193321508740481656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (n + 1) - A049240 (n + 1) * A096492 (n + 1)

end

end A028833.P5193321508740481656

/-!
# A028834: Numbers whose sum of digits is a prime.

The programs for A028834, there is no canonical definition to state claims against.
-/

/-! ## A028834.P12368292707266440014

`A129630(1+n)+1`
-/

namespace A028834.P12368292707266440014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129630 (1 + n) + 1

end

end A028834.P12368292707266440014

/-! ## A028834.P3511390805016087595

`∪[A046704(n+1), A141642(n+1)]`
-/

namespace A028834.P3511390805016087595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046704 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141642 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028834.P3511390805016087595

/-! ## A028834.P8025525150004728133

`A020725(A129630(n+1))`
-/

namespace A028834.P8025525150004728133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A129630 (n + 1)).toNat

end

end A028834.P8025525150004728133

/-! ## A028834.P3238330857669300520

`eq[1, ∑{e}[A007953(n), #]]`
-/

namespace A028834.P3238330857669300520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028834.P3238330857669300520

/-! ## A028834.P10402099346130464170

`eq[1, A032741(∑{digits}[n, #])]`
-/

namespace A028834.P10402099346130464170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P10402099346130464170

/-! ## A028834.P14838942026222487191

`eq[1, A105700(∑{digits}[n, #])]`
-/

namespace A028834.P14838942026222487191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P14838942026222487191

/-! ## A028834.P13799690087876972878

`eq[2, A005128(∑{digits}[n, #])]`
-/

namespace A028834.P13799690087876972878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005128 ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P13799690087876972878

/-! ## A028834.P17146479747788837547

`eq[2, A306509(n+1)]+1`
-/

namespace A028834.P17146479747788837547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306509 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A028834.P17146479747788837547

/-! ## A028834.P11553070232649885160

`eq[1, A054024(∑{digits}[n+1, #])]+1`
-/

namespace A028834.P11553070232649885160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054024 ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A028834.P11553070232649885160

/-! ## A028834.P9680190984116463853

`eq[2, A000005(∑{digits}[n+1, #])]+1`
-/

namespace A028834.P9680190984116463853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A028834.P9680190984116463853

/-! ## A028834.P9756964012597955088

`eq[1, A003415(A007953(n))]`
-/

namespace A028834.P9756964012597955088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P9756964012597955088

/-! ## A028834.P2265341800059907424

`eq[2, A074206(A118881(n))]`
-/

namespace A028834.P2265341800059907424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (A118881 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P2265341800059907424

/-! ## A028834.P15671956600133297094

`lt[1, A105700(A169805(n))]`
-/

namespace A028834.P15671956600133297094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (A169805 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A028834.P15671956600133297094

/-! ## A028834.P15624437192023002250

`eq[2, A306509(A028310(n))]`
-/

namespace A028834.P15624437192023002250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306509 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P15624437192023002250

/-! ## A028834.P9253985805388672409

`lt[0, A105700(A007953(n)²)]`
-/

namespace A028834.P9253985805388672409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A028834.P9253985805388672409

/-! ## A028834.P8326799188901140368

`eq[2, A032741(A007953(n)²)]`
-/

namespace A028834.P8326799188901140368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P8326799188901140368

/-! ## A028834.P6664081884343311214

`eq[2, A074206(A007953(n)²)]`
-/

namespace A028834.P6664081884343311214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P6664081884343311214

/-! ## A028834.P10762396692353657268

`eq[2, A078898(A007953(n)²)]`
-/

namespace A028834.P10762396692353657268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P10762396692353657268

/-! ## A028834.P15606068628096594384

`eq[2, A226378(A007953(n)²)]`
-/

namespace A028834.P15606068628096594384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226378 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P15606068628096594384

/-! ## A028834.P16124398623203775162

`eq[2, A284289(A007953(n)²)]`
-/

namespace A028834.P16124398623203775162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284289 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028834.P16124398623203775162

/-!
# A028835: Numbers whose iterated sum of digits is a prime.

The programs for A028835, the canonical program `A028835.P6058284817915427004` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028835 has offset 1).

The definition of A028835 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028835.P6058284817915427004

`9+a(n-4)` with `a(0)=2, a(1)=3, a(2)=5, a(3)=7`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028835

/-- `9+a(n-4)` -/
def P6058284817915427004.Spec : Prop :=
  ∀ n, (P6058284817915427004.a n : ℤ) = A028835 (n + 1)

theorem P6058284817915427004.correct : P6058284817915427004.Spec := by
  intro n
  simp only [A028835, Nat.add_sub_cancel]

end A028835

/-! ## A028835.P4663171006802537637

`∑[floor(a(n-4))]` with `a(0)=2, a(1)=1, a(2)=2, a(3)=2, a(4)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A028835.P4663171006802537637
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 2, 2, 4] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028835.P4663171006802537637

namespace A028835

/-- `∑[floor(a(n-4))]` -/
def P4663171006802537637.Spec : Prop :=
  ∀ n, (P4663171006802537637.a n : ℤ) = A028835 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4663171006802537637.correct : P4663171006802537637.Spec := by
  sequence_tactic Tactics.keepers_merged [A028835] [A028835.P4663171006802537637.f1, A028835.P4663171006802537637.a, A028835.P6058284817915427004.a] []

end A028835

/-! ## A028835.P12586590867843776698

`record[10%dr(n+1)+n+2]`
-/

namespace A028835.P12586590867843776698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 % SequenceMachineLib.digitalRoot (n + 1 : ℤ) + (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028835.P12586590867843776698

namespace A028835

/-- `record[10%dr(n+1)+n+2]` -/
def P12586590867843776698.Spec : Prop :=
  ∀ n, (P12586590867843776698.a n : ℤ) = A028835 (n + 1)

end A028835

/-! ## A028835.P1959535434410374117

`∑[gcd(4, a(n-4))]` with `a(0)=2, a(1)=1, a(2)=2, a(3)=2, a(4)=4`
-/

namespace A028835.P1959535434410374117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 2, 2, 4] fun n f1 =>
  Nat.gcd 4 (f1 (n - 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028835.P1959535434410374117

namespace A028835

/-- `∑[gcd(4, a(n-4))]` -/
def P1959535434410374117.Spec : Prop :=
  ∀ n, (P1959535434410374117.a n : ℤ) = A028835 (n + 1)

end A028835

/-! ## A028835.P18293826108789594025

`∑[a(n-4)%5]` with `a(0)=2, a(1)=1, a(2)=2, a(3)=2, a(4)=4`
-/

namespace A028835.P18293826108789594025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 2, 2, 4] fun n f1 =>
  f1 (n - 4) % 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028835.P18293826108789594025

namespace A028835

/-- `∑[a(n-4)%5]` -/
def P18293826108789594025.Spec : Prop :=
  ∀ n, (P18293826108789594025.a n : ℤ) = A028835 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18293826108789594025.correct : P18293826108789594025.Spec := by
  sequence_tactic Tactics.keepers_merged [A028835] [A028835.P18293826108789594025.f1, A028835.P18293826108789594025.a, A028835.P6058284817915427004.a] []

end A028835

/-! ## A028835.P10795920671798330700

`∑[∑[ogf((x+2x^2+2x^3+4x^4)/(1+x+x^2+x^3))]]+2`
-/

namespace A028835.P10795920671798330700
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 2, 4] [1, 1, 1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A028835.P10795920671798330700

namespace A028835

/-- `∑[∑[ogf((x+2x^2+2x^3+4x^4)/(1+x+x^2+x^3))]]+2` -/
def P10795920671798330700.Spec : Prop :=
  ∀ n, P10795920671798330700.a n = A028835 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10795920671798330700.correct : P10795920671798330700.Spec := by
  sequence_tactic Tactics.keepers_merged [A028835] [A028835.P10795920671798330700.f2, A028835.P10795920671798330700.f1, A028835.P10795920671798330700.a, A028835.P6058284817915427004.a] []

end A028835

/-! ## A028835.P13533275284390680652

`floor(A047300(n+1)+n/2)`
-/

namespace A028835.P13533275284390680652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A047300 (n + 1) : ℚ) + (n : ℚ) / 2⌋

end

end A028835.P13533275284390680652

namespace A028835

/-- `floor(A047300(n+1)+n/2)` -/
def P13533275284390680652.Spec : Prop :=
  ∀ n, P13533275284390680652.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P13763795841586809164

`A047372(n+1)+∑[char[2*n]]`
-/

namespace A028835.P13763795841586809164
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047372 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A028835.P13763795841586809164

namespace A028835

/-- `A047372(n+1)+∑[char[2*n]]` -/
def P13763795841586809164.Spec : Prop :=
  ∀ n, P13763795841586809164.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P9274782538969126233

`∑[∑[3*n+1]%2*A280193(n)]+2*n+1`
-/

namespace A028835.P9274782538969126233
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j) % 2 : ℕ) : ℤ) * A280193 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 * n + 1 : ℤ)

end

end A028835.P9274782538969126233

namespace A028835

/-- `∑[∑[3*n+1]%2*A280193(n)]+2*n+1` -/
def P9274782538969126233.Spec : Prop :=
  ∀ n, P9274782538969126233.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P14021079059830238409

`A047487(n+1)+A002265(n)`
-/

namespace A028835.P14021079059830238409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047487 (n + 1) + A002265 n

end

end A028835.P14021079059830238409

namespace A028835

/-- `A047487(n+1)+A002265(n)` -/
def P14021079059830238409.Spec : Prop :=
  ∀ n, P14021079059830238409.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P12961613315423940768

`A047300(n+1)+A004526(n)`
-/

namespace A028835.P12961613315423940768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047300 (n + 1) + A004526 n

end

end A028835.P12961613315423940768

namespace A028835

/-- `A047300(n+1)+A004526(n)` -/
def P12961613315423940768.Spec : Prop :=
  ∀ n, P12961613315423940768.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P18241301844903525294

`A047331(n+1)+A004524(n)`
-/

namespace A028835.P18241301844903525294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047331 (n + 1) + A004524 n

end

end A028835.P18241301844903525294

namespace A028835

/-- `A047331(n+1)+A004524(n)` -/
def P18241301844903525294.Spec : Prop :=
  ∀ n, P18241301844903525294.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P4334998351163396584

`A047411(n+1)+A008621(n)`
-/

namespace A028835.P4334998351163396584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047411 (n + 1) + A008621 n

end

end A028835.P4334998351163396584

namespace A028835

/-- `A047411(n+1)+A008621(n)` -/
def P4334998351163396584.Spec : Prop :=
  ∀ n, P4334998351163396584.a n = A028835 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4334998351163396584.correct : P4334998351163396584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028835] [A028835.P4334998351163396584.a, A028835.P6058284817915427004.a] [A008621, A008621.P16254263843810723736.a, A047411, A047411.P6697689027888198849.a]

end A028835

/-! ## A028835.P11585557110724185410

`A047415(n+1)+A008624(n)`
-/

namespace A028835.P11585557110724185410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047415 (n + 1) + A008624 n

end

end A028835.P11585557110724185410

namespace A028835

/-- `A047415(n+1)+A008624(n)` -/
def P11585557110724185410.Spec : Prop :=
  ∀ n, P11585557110724185410.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P17983127099348767086

`A047227(n+1)+A037915(n)`
-/

namespace A028835.P17983127099348767086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047227 (n + 1) + A037915 n

end

end A028835.P17983127099348767086

namespace A028835

/-- `A047227(n+1)+A037915(n)` -/
def P17983127099348767086.Spec : Prop :=
  ∀ n, P17983127099348767086.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P14749986162810081680

`A057353(n)+A047247(n+1)`
-/

namespace A028835.P14749986162810081680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057353 n + A047247 (n + 1)

end

end A028835.P14749986162810081680

namespace A028835

/-- `A057353(n)+A047247(n+1)` -/
def P14749986162810081680.Spec : Prop :=
  ∀ n, P14749986162810081680.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P15069340648102077488

`A130766(n)+A001651(n+1)`
-/

namespace A028835.P15069340648102077488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130766 n + A001651 (n + 1)

end

end A028835.P15069340648102077488

namespace A028835

/-- `A130766(n)+A001651(n+1)` -/
def P15069340648102077488.Spec : Prop :=
  ∀ n, P15069340648102077488.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P11930946569972654442

`A106249(n)+A047366(n+1)`
-/

namespace A028835.P11930946569972654442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106249 n + A047366 (n + 1)

end

end A028835.P11930946569972654442

namespace A028835

/-- `A106249(n)+A047366(n+1)` -/
def P11930946569972654442.Spec : Prop :=
  ∀ n, P11930946569972654442.a n = A028835 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11930946569972654442.correct : P11930946569972654442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028835] [A028835.P11930946569972654442.a, A028835.P6058284817915427004.a] [A047366, A047366.P18253139428526097178.a, A106249, A106249.P4109591685094578650.a]

end A028835

/-! ## A028835.P7541284571311698895

`A129756(n)+A047294(n+1)`
-/

namespace A028835.P7541284571311698895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129756 n + A047294 (n + 1)

end

end A028835.P7541284571311698895

namespace A028835

/-- `A129756(n)+A047294(n+1)` -/
def P7541284571311698895.Spec : Prop :=
  ∀ n, P7541284571311698895.a n = A028835 (n + 1)

end A028835

/-! ## A028835.P1721841071783312956

`A246552(n)+A047596(n+1)`
-/

namespace A028835.P1721841071783312956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246552 n + A047596 (n + 1)

end

end A028835.P1721841071783312956

namespace A028835

/-- `A246552(n)+A047596(n+1)` -/
def P1721841071783312956.Spec : Prop :=
  ∀ n, P1721841071783312956.a n = A028835 (n + 1)

end A028835

/-!
# A028836: Iterated sum of digits of n is a power of 2.

The programs for A028836, the canonical program `A028836.P10938607127916611061` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028836 has offset 1).

The definition of A028836 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028836.P10239987343702307508

`ogf((1+x+2x^2+4x^3+x^4)/(1-x-x^4+x^5))`
-/

namespace A028836.P10239987343702307508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 4, 1] [1, -1, 0, 0, -1, 1] n

end

end A028836.P10239987343702307508

namespace A028836

/-- `ogf((1+x+2x^2+4x^3+x^4)/(1-x-x^4+x^5))` -/
def P10239987343702307508.Spec : Prop :=
  ∀ n, P10239987343702307508.a n = A028836 (n + 1)

end A028836

/-! ## A028836.P6494476532856433041

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8, a(4)=10`
-/

namespace A028836.P6494476532856433041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 8, 10] fun n a =>
  a (n - 1) + a (n - 4) - a (n - 5)

end

end A028836.P6494476532856433041

namespace A028836

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P6494476532856433041.Spec : Prop :=
  ∀ n, P6494476532856433041.a n = A028836 (n + 1)

end A028836

/-! ## A028836.P10938607127916611061

`record[(n%9)!%5+n]`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028836

/-- `record[(n%9)!%5+n]` -/
def P10938607127916611061.Spec : Prop :=
  ∀ n, (P10938607127916611061.a n : ℤ) = A028836 (n + 1)

theorem P10938607127916611061.correct : P10938607127916611061.Spec := by
  intro n
  simp only [A028836, Nat.add_sub_cancel]

end A028836

/-! ## A028836.P7078645792942951223

`record[1-lcm(63, dr(n))+n]`
-/

namespace A028836.P7078645792942951223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.lcm 63 (SequenceMachineLib.digitalRoot (n : ℤ)) : ℤ) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028836.P7078645792942951223

namespace A028836

/-- `record[1-lcm(63, dr(n))+n]` -/
def P7078645792942951223.Spec : Prop :=
  ∀ n, P7078645792942951223.a n = A028836 (n + 1)

end A028836

/-! ## A028836.P3718671479694661827

`9+a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8`
-/

namespace A028836.P3718671479694661827
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 8] fun n a =>
  9 + a (n - 4)

end

end A028836.P3718671479694661827

namespace A028836

/-- `9+a(n-4)` -/
def P3718671479694661827.Spec : Prop :=
  ∀ n, (P3718671479694661827.a n : ℤ) = A028836 (n + 1)

end A028836

/-! ## A028836.P306404709526346672

`∑[4/a(n-2)]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A028836.P306404709526346672
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  4 / f1 (n - 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028836.P306404709526346672

namespace A028836

/-- `∑[4/a(n-2)]` -/
def P306404709526346672.Spec : Prop :=
  ∀ n, P306404709526346672.a n = (A028836 (n + 1) : ℚ)

end A028836

/-! ## A028836.P2224112797177132727

`floor(3*or(2, 3*n)/4)`
-/

namespace A028836.P2224112797177132727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((Nat.lor 2 (3 * n) : ℚ) / 4)⌋

end

end A028836.P2224112797177132727

namespace A028836

/-- `floor(3*or(2, 3*n)/4)` -/
def P2224112797177132727.Spec : Prop :=
  ∀ n, P2224112797177132727.a n = A028836 (n + 1)

end A028836

/-! ## A028836.P1994795770371562408

`∑[abs(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=2`
-/

namespace A028836.P1994795770371562408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 4, 2] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028836.P1994795770371562408

namespace A028836

/-- `∑[abs(a(n-4))]` -/
def P1994795770371562408.Spec : Prop :=
  ∀ n, (P1994795770371562408.a n : ℤ) = A028836 (n + 1)

end A028836

/-! ## A028836.P2746753520672868306

`∑[floor(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A028836.P2746753520672868306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 4, 2] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028836.P2746753520672868306

namespace A028836

/-- `∑[floor(a(n-4))]` -/
def P2746753520672868306.Spec : Prop :=
  ∀ n, (P2746753520672868306.a n : ℤ) = A028836 (n + 1)

end A028836

/-! ## A028836.P17112715095990258310

`record[n+1-32%dr(n+1)]`
-/

namespace A028836.P17112715095990258310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ((32 % SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028836.P17112715095990258310

namespace A028836

/-- `record[n+1-32%dr(n+1)]` -/
def P17112715095990258310.Spec : Prop :=
  ∀ n, P17112715095990258310.a n = A028836 (n + 1)

end A028836

/-! ## A028836.P7151813127430665445

`∑[gcd(4, a(n-4))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4, a(4)=2`
-/

namespace A028836.P7151813127430665445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 4, 2] fun n f1 =>
  Nat.gcd 4 (f1 (n - 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028836.P7151813127430665445

namespace A028836

/-- `∑[gcd(4, a(n-4))]` -/
def P7151813127430665445.Spec : Prop :=
  ∀ n, (P7151813127430665445.a n : ℤ) = A028836 (n + 1)

end A028836

/-! ## A028836.P18056568054508263090

`round(xor(2, n+1)/4+2*n)`
-/

namespace A028836.P18056568054508263090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 2 (n + 1) : ℚ) / 4 + (2 * n : ℚ))

end

end A028836.P18056568054508263090

namespace A028836

/-- `round(xor(2, n+1)/4+2*n)` -/
def P18056568054508263090.Spec : Prop :=
  ∀ n, P18056568054508263090.a n = A028836 (n + 1)

end A028836

/-! ## A028836.P15085262060330448066

`∑[3%(val(n+1, 2)+2)]+n`
-/

namespace A028836.P15085262060330448066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 % (SequenceMachineLib.valuation (n + 1) 2 + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A028836.P15085262060330448066

namespace A028836

/-- `∑[3%(val(n+1, 2)+2)]+n` -/
def P15085262060330448066.Spec : Prop :=
  ∀ n, (P15085262060330448066.a n : ℤ) = A028836 (n + 1)

end A028836

/-! ## A028836.P11258926283096008555

`round(xor(2, n+1)/4)+n+n`
-/

namespace A028836.P11258926283096008555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 2 (n + 1) : ℚ) / 4) + (n : ℤ) + (n : ℤ)

end

end A028836.P11258926283096008555

namespace A028836

/-- `round(xor(2, n+1)/4)+n+n` -/
def P11258926283096008555.Spec : Prop :=
  ∀ n, P11258926283096008555.a n = A028836 (n + 1)

end A028836

/-! ## A028836.P2203060029575067053

`∑[4*a(n-2)^(-1)]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A028836.P2203060029575067053
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  4 * f1 (n - 2) ^ (-1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028836.P2203060029575067053

namespace A028836

/-- `∑[4*a(n-2)^(-1)]` -/
def P2203060029575067053.Spec : Prop :=
  ∀ n, P2203060029575067053.a n = (A028836 (n + 1) : ℚ)

end A028836

/-! ## A028836.P16237306060206372103

`lt[n+3, dr((2*n+1)*(n+1))+n]`
-/

namespace A028836.P16237306060206372103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((2 * n + 1) * (n + 1) : ℤ) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A028836.P16237306060206372103

namespace A028836

/-- `lt[n+3, dr((2*n+1)*(n+1))+n]` -/
def P16237306060206372103.Spec : Prop :=
  ∀ n, (P16237306060206372103.a n : ℤ) = A028836 (n + 1)

end A028836

/-! ## A028836.P2566823914495253887

`A110659(n)+2*n`
-/

namespace A028836.P2566823914495253887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110659 n + (2 * n : ℤ)

end

end A028836.P2566823914495253887

namespace A028836

/-- `A110659(n)+2*n` -/
def P2566823914495253887.Spec : Prop :=
  ∀ n, P2566823914495253887.a n = A028836 (n + 1)

end A028836

/-! ## A028836.P16367026008737809929

`∑[A176895(a(n-2))]-1` with `a(0)=2, a(1)=1`
-/

namespace A028836.P16367026008737809929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  A176895 (f1 (n - 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A028836.P16367026008737809929

namespace A028836

/-- `∑[A176895(a(n-2))]-1` -/
def P16367026008737809929.Spec : Prop :=
  ∀ n, P16367026008737809929.a n = A028836 (n + 1)

end A028836

/-! ## A028836.P7904370573303608213

`∑[A000010(∑[ogf((1+x+3x^2+5x^3)/(1+x^2))])]`
-/

namespace A028836.P7904370573303608213
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3, 5] [1, 0, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028836.P7904370573303608213

namespace A028836

/-- `∑[A000010(∑[ogf((1+x+3x^2+5x^3)/(1+x^2))])]` -/
def P7904370573303608213.Spec : Prop :=
  ∀ n, P7904370573303608213.a n = A028836 (n + 1)

end A028836

/-! ## A028836.P393858736161243047

`∑[A000032(gcd(n+1, n-3)-1)]-1`
-/

namespace A028836.P393858736161243047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (Int.gcd (n + 1 : ℤ) ((n : ℤ) - 3) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A028836.P393858736161243047

namespace A028836

/-- `∑[A000032(gcd(n+1, n-3)-1)]-1` -/
def P393858736161243047.Spec : Prop :=
  ∀ n, P393858736161243047.a n = A028836 (n + 1)

end A028836

/-!
# A028837: Iterated sum of digits of n is a square.

The programs for A028837, the canonical program `A028837.P3532176170224365492` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028837 has offset 1).

The definition of A028837 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028837.P3532176170224365492

`a(n-3)+9` with `a(0)=1, a(1)=4, a(2)=9`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028837

/-- `a(n-3)+9` -/
def P3532176170224365492.Spec : Prop :=
  ∀ n, (P3532176170224365492.a n : ℤ) = A028837 (n + 1)

theorem P3532176170224365492.correct : P3532176170224365492.Spec := by
  intro n
  simp only [A028837, Nat.add_sub_cancel]

end A028837

/-! ## A028837.P6721691300149084168

`ogf((1+3x+5x^2)/(1-x-x^3+x^4))`
-/

namespace A028837.P6721691300149084168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 5] [1, -1, 0, -1, 1] n

end

end A028837.P6721691300149084168

namespace A028837

/-- `ogf((1+3x+5x^2)/(1-x-x^3+x^4))` -/
def P6721691300149084168.Spec : Prop :=
  ∀ n, P6721691300149084168.a n = A028837 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6721691300149084168.correct : P6721691300149084168.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028837, Nat.add_sub_cancel, A028837.P6721691300149084168.a, A028837.P3532176170224365492.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A028837

/-! ## A028837.P6807595822199939352

`∑[Δ[n²]%6]`
-/

namespace A028837.P6807595822199939352
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P6807595822199939352

namespace A028837

/-- `∑[Δ[n²]%6]` -/
def P6807595822199939352.Spec : Prop :=
  ∀ n, P6807595822199939352.a n = A028837 (n + 1)

end A028837

/-! ## A028837.P13464061857642329289

`∑[1+2*n%3]`
-/

namespace A028837.P13464061857642329289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * (n % 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P13464061857642329289

namespace A028837

/-- `∑[1+2*n%3]` -/
def P13464061857642329289.Spec : Prop :=
  ∀ n, (P13464061857642329289.a n : ℤ) = A028837 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13464061857642329289.correct : P13464061857642329289.Spec := by
  sequence_tactic Tactics.keepers_merged [A028837] [A028837.P13464061857642329289.f1, A028837.P13464061857642329289.a, A028837.P3532176170224365492.a] []

end A028837

/-! ## A028837.P17635373368293305136

`∑[or(1, (2*n)%6)]`
-/

namespace A028837.P17635373368293305136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * n % 6)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P17635373368293305136

namespace A028837

/-- `∑[or(1, (2*n)%6)]` -/
def P17635373368293305136.Spec : Prop :=
  ∀ n, (P17635373368293305136.a n : ℤ) = A028837 (n + 1)

end A028837

/-! ## A028837.P2484655082719092002

`∑[abs(a(n-3))]` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A028837.P2484655082719092002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P2484655082719092002

namespace A028837

/-- `∑[abs(a(n-3))]` -/
def P2484655082719092002.Spec : Prop :=
  ∀ n, (P2484655082719092002.a n : ℤ) = A028837 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2484655082719092002.correct : P2484655082719092002.Spec := by
  sequence_tactic Tactics.keepers_merged [A028837] [A028837.P2484655082719092002.f1, A028837.P2484655082719092002.a, A028837.P3532176170224365492.a] []

end A028837

/-! ## A028837.P4103701507017756455

`∑[dr(a(n-3))]` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A028837.P4103701507017756455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P4103701507017756455

namespace A028837

/-- `∑[dr(a(n-3))]` -/
def P4103701507017756455.Spec : Prop :=
  ∀ n, (P4103701507017756455.a n : ℤ) = A028837 (n + 1)

end A028837

/-! ## A028837.P1232477758074444346

`∑[floor(a(n-3))]` with `a(0)=1, a(1)=3, a(2)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A028837.P1232477758074444346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P1232477758074444346

namespace A028837

/-- `∑[floor(a(n-3))]` -/
def P1232477758074444346.Spec : Prop :=
  ∀ n, (P1232477758074444346.a n : ℤ) = A028837 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1232477758074444346.correct : P1232477758074444346.Spec := by
  sequence_tactic Tactics.keepers_merged [A028837] [A028837.P1232477758074444346.f1, A028837.P1232477758074444346.a, A028837.P3532176170224365492.a] []

end A028837

/-! ## A028837.P2473146494833680622

`∑[ceil(a(n-3))]` with `a(0)=1, a(1)=3, a(2)=5`

`ceil` is left out, it is the identity on integers.
-/

namespace A028837.P2473146494833680622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P2473146494833680622

namespace A028837

/-- `∑[ceil(a(n-3))]` -/
def P2473146494833680622.Spec : Prop :=
  ∀ n, (P2473146494833680622.a n : ℤ) = A028837 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2473146494833680622.correct : P2473146494833680622.Spec := by
  sequence_tactic Tactics.keepers_merged [A028837] [A028837.P2473146494833680622.f1, A028837.P2473146494833680622.a, A028837.P3532176170224365492.a] []

end A028837

/-! ## A028837.P17640154203566128901

`∑[round(a(n-3))]` with `a(0)=1, a(1)=3, a(2)=5`

`round` is left out, it is the identity on integers.
-/

namespace A028837.P17640154203566128901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P17640154203566128901

namespace A028837

/-- `∑[round(a(n-3))]` -/
def P17640154203566128901.Spec : Prop :=
  ∀ n, (P17640154203566128901.a n : ℤ) = A028837 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17640154203566128901.correct : P17640154203566128901.Spec := by
  sequence_tactic Tactics.keepers_merged [A028837] [A028837.P17640154203566128901.f1, A028837.P17640154203566128901.a, A028837.P3532176170224365492.a] []

end A028837

/-! ## A028837.P7155357533207374338

`gcd(3, n+1)+3*n`
-/

namespace A028837.P7155357533207374338
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 (n + 1) + 3 * n

end

end A028837.P7155357533207374338

namespace A028837

/-- `gcd(3, n+1)+3*n` -/
def P7155357533207374338.Spec : Prop :=
  ∀ n, (P7155357533207374338.a n : ℤ) = A028837 (n + 1)

end A028837

/-! ## A028837.P7008590462003833267

`∑[dr((n+1+n)%6)]`
-/

namespace A028837.P7008590462003833267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (((n + 1 + n) % 6 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P7008590462003833267

namespace A028837

/-- `∑[dr((n+1+n)%6)]` -/
def P7008590462003833267.Spec : Prop :=
  ∀ n, (P7008590462003833267.a n : ℤ) = A028837 (n + 1)

end A028837

/-! ## A028837.P11477072570334439780

`floor(∑[dr(3*(n+1))/2])`
-/

namespace A028837.P11477072570334439780
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (3 * (n + 1) : ℤ) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A028837.P11477072570334439780

namespace A028837

/-- `floor(∑[dr(3*(n+1))/2])` -/
def P11477072570334439780.Spec : Prop :=
  ∀ n, P11477072570334439780.a n = A028837 (n + 1)

end A028837

/-! ## A028837.P1482021080249587597

`∑[∑[ogf((1+3x+5x^2)/(1+x+x^2))]]`
-/

namespace A028837.P1482021080249587597
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 5] [1, 1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P1482021080249587597

namespace A028837

/-- `∑[∑[ogf((1+3x+5x^2)/(1+x+x^2))]]` -/
def P1482021080249587597.Spec : Prop :=
  ∀ n, P1482021080249587597.a n = A028837 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1482021080249587597.correct : P1482021080249587597.Spec := by
  sequence_tactic Tactics.keepers_merged [A028837] [A028837.P1482021080249587597.f2, A028837.P1482021080249587597.f1, A028837.P1482021080249587597.a, A028837.P3532176170224365492.a] []

end A028837

/-! ## A028837.P1072878458012013177

`∑[Δ[gcd(n, n+3)+n]+2]`
-/

namespace A028837.P1072878458012013177
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (n + 3) + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P1072878458012013177

namespace A028837

/-- `∑[Δ[gcd(n, n+3)+n]+2]` -/
def P1072878458012013177.Spec : Prop :=
  ∀ n, P1072878458012013177.a n = A028837 (n + 1)

end A028837

/-! ## A028837.P1144684559038494423

`∑[6-a(a(n-1))]` with `a(0)=1, a(1)=3, a(2)=5, a(3)=1`
-/

namespace A028837.P1144684559038494423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 5, 1] fun n f1 =>
  6 - f1 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P1144684559038494423

namespace A028837

/-- `∑[6-a(a(n-1))]` -/
def P1144684559038494423.Spec : Prop :=
  ∀ n, P1144684559038494423.a n = A028837 (n + 1)

end A028837

/-! ## A028837.P17237581873085274434

`record[n+2-dr((2*n+1)^4)]`
-/

namespace A028837.P17237581873085274434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (SequenceMachineLib.digitalRoot ((2 * n + 1) ^ 4 : ℤ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028837.P17237581873085274434

namespace A028837

/-- `record[n+2-dr((2*n+1)^4)]` -/
def P17237581873085274434.Spec : Prop :=
  ∀ n, P17237581873085274434.a n = A028837 (n + 1)

end A028837

/-! ## A028837.P13182027026520070982

`record[and(n+1, n+2)+2*n+1]-n`
-/

namespace A028837.P13182027026520070982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (n + 1) (n + 2) + (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - (n : ℤ)

end

end A028837.P13182027026520070982

namespace A028837

/-- `record[and(n+1, n+2)+2*n+1]-n` -/
def P13182027026520070982.Spec : Prop :=
  ∀ n, P13182027026520070982.a n = A028837 (n + 1)

end A028837

/-! ## A028837.P17312287051283026555

`3*n-(a(n-2)-a(n-1))%4` with `a(0)=1, a(1)=4`
-/

namespace A028837.P17312287051283026555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  (3 * n : ℤ) - Int.tmod (a (n - 2) - a (n - 1)) 4

end

end A028837.P17312287051283026555

namespace A028837

/-- `3*n-(a(n-2)-a(n-1))%4` -/
def P17312287051283026555.Spec : Prop :=
  ∀ n, P17312287051283026555.a n = A028837 (n + 1)

end A028837

/-! ## A028837.P15512452205641762088

`∑[A130793(n)]`
-/

namespace A028837.P15512452205641762088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130793 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028837.P15512452205641762088

namespace A028837

/-- `∑[A130793(n)]` -/
def P15512452205641762088.Spec : Prop :=
  ∀ n, P15512452205641762088.a n = A028837 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15512452205641762088.correct : P15512452205641762088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028837] [A028837.P15512452205641762088.f1, A028837.P15512452205641762088.a, A028837.P3532176170224365492.a] [A130793, A130793.P11760898417033162000.a]

end A028837

/-!
# A028838: Numbers whose sum of digits is a power of 2.

The programs for A028838, the canonical program `A028838.P7018118556481425172` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028838 has offset 1).

The definition of A028838 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 883 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028838.P7018118556481425172

`eq[1, A000120(A007953(n))]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A028838

/-- `eq[1, A000120(A007953(n))]` -/
def P7018118556481425172.Spec : Prop :=
  ∀ n, (P7018118556481425172.a n : ℤ) = A028838 (n + 1)

theorem P7018118556481425172.correct : P7018118556481425172.Spec := by
  intro n
  simp only [A028838, Nat.add_sub_cancel]

end A028838

/-! ## A028838.P12618055161160637460

`eq[1, A000120(A118881(n))]`
-/

namespace A028838.P12618055161160637460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A118881 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P12618055161160637460

namespace A028838

/-- `eq[1, A000120(A118881(n))]` -/
def P12618055161160637460.Spec : Prop :=
  ∀ n, (P12618055161160637460.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P6117687965127781470

`eq[1, A030103(A007953(n)²)]`
-/

namespace A028838.P6117687965127781470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030103 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P6117687965127781470

namespace A028838

/-- `eq[1, A030103(A007953(n)²)]` -/
def P6117687965127781470.Spec : Prop :=
  ∀ n, (P6117687965127781470.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P3571576373388400575

`eq[1, A038573(A007953(n)²)]`
-/

namespace A028838.P3571576373388400575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038573 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P3571576373388400575

namespace A028838

/-- `eq[1, A038573(A007953(n)²)]` -/
def P3571576373388400575.Spec : Prop :=
  ∀ n, (P3571576373388400575.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P445432395582595792

`eq[1, A053737(A007953(n)²)]`
-/

namespace A028838.P445432395582595792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053737 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P445432395582595792

namespace A028838

/-- `eq[1, A053737(A007953(n)²)]` -/
def P445432395582595792.Spec : Prop :=
  ∀ n, (P445432395582595792.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P6135728370971247282

`eq[1, A281392(A007953(n)²)]`
-/

namespace A028838.P6135728370971247282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281392 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P6135728370971247282

namespace A028838

/-- `eq[1, A281392(A007953(n)²)]` -/
def P6135728370971247282.Spec : Prop :=
  ∀ n, (P6135728370971247282.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P11109187786130669516

`eq[1, A319652(A007953(n)²)]`
-/

namespace A028838.P11109187786130669516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319652 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P11109187786130669516

namespace A028838

/-- `eq[1, A319652(A007953(n)²)]` -/
def P11109187786130669516.Spec : Prop :=
  ∀ n, (P11109187786130669516.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P17046016866052214911

`eq[2, A001316(A007953(n)²)]`
-/

namespace A028838.P17046016866052214911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P17046016866052214911

namespace A028838

/-- `eq[2, A001316(A007953(n)²)]` -/
def P17046016866052214911.Spec : Prop :=
  ∀ n, (P17046016866052214911.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P148416834429354388

`eq[1, A000120(log2(A329562(n)))]`
-/

namespace A028838.P148416834429354388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (SequenceMachineLib.roundAway (Real.logb 2 (A329562 n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P148416834429354388

namespace A028838

/-- `eq[1, A000120(log2(A329562(n)))]` -/
def P148416834429354388.Spec : Prop :=
  ∀ n, (P148416834429354388.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P10752878454594151318

`eq[1, A030101(2*A007953(n))]`
-/

namespace A028838.P10752878454594151318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (2 * A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P10752878454594151318

namespace A028838

/-- `eq[1, A030101(2*A007953(n))]` -/
def P10752878454594151318.Spec : Prop :=
  ∀ n, (P10752878454594151318.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P14289261847267840993

`eq[1, A038573(2*A007953(n))]`
-/

namespace A028838.P14289261847267840993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038573 (2 * A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P14289261847267840993

namespace A028838

/-- `eq[1, A038573(2*A007953(n))]` -/
def P14289261847267840993.Spec : Prop :=
  ∀ n, (P14289261847267840993.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P3065459720189261526

`eq[1, A281392(2*A007953(n))]`
-/

namespace A028838.P3065459720189261526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281392 (2 * A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P3065459720189261526

namespace A028838

/-- `eq[1, A281392(2*A007953(n))]` -/
def P3065459720189261526.Spec : Prop :=
  ∀ n, (P3065459720189261526.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P1179040982161409235

`eq[2, A001316(2*A007953(n))]`
-/

namespace A028838.P1179040982161409235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (2 * A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P1179040982161409235

namespace A028838

/-- `eq[2, A001316(2*A007953(n))]` -/
def P1179040982161409235.Spec : Prop :=
  ∀ n, (P1179040982161409235.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P5984748788121169921

`eq[2, A060632(2*A007953(n))]`
-/

namespace A028838.P5984748788121169921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (2 * A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P5984748788121169921

namespace A028838

/-- `eq[2, A060632(2*A007953(n))]` -/
def P5984748788121169921.Spec : Prop :=
  ∀ n, (P5984748788121169921.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P12524134391897389267

`eq[1, A000120(A062028(n)-n)]`
-/

namespace A028838.P12524134391897389267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A062028 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P12524134391897389267

namespace A028838

/-- `eq[1, A000120(A062028(n)-n)]` -/
def P12524134391897389267.Spec : Prop :=
  ∀ n, (P12524134391897389267.a n : ℤ) = A028838 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12524134391897389267.correct : P12524134391897389267.Spec := by
  intro n
  simp only [A028838, Nat.add_sub_cancel, A028838.P12524134391897389267.f1, A028838.P12524134391897389267.f2, A028838.P12524134391897389267.a, A028838.P7018118556481425172.f1, A028838.P7018118556481425172.f2, A028838.P7018118556481425172.a, A000120, A000120.P2816527436160941581.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A062028, A062028.P8420805724104474199.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028838

/-! ## A028838.P3174817451557979156

`lt[A006530(A007953(n+1)), 3]+1`
-/

namespace A028838.P3174817451557979156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A007953 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A028838.P3174817451557979156

namespace A028838

/-- `lt[A006530(A007953(n+1)), 3]+1` -/
def P3174817451557979156.Spec : Prop :=
  ∀ n, (P3174817451557979156.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P5982138412705323673

`eq[1, A000120(A180018(n)+A000120(n))]`
-/

namespace A028838.P5982138412705323673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A180018 n + A000120 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P5982138412705323673

namespace A028838

/-- `eq[1, A000120(A180018(n)+A000120(n))]` -/
def P5982138412705323673.Spec : Prop :=
  ∀ n, (P5982138412705323673.a n : ℤ) = A028838 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5982138412705323673.correct : P5982138412705323673.Spec := by
  intro n
  simp only [A028838, Nat.add_sub_cancel, A028838.P5982138412705323673.f1, A028838.P5982138412705323673.f2, A028838.P5982138412705323673.a, A028838.P7018118556481425172.f1, A028838.P7018118556481425172.f2, A028838.P7018118556481425172.a, A000120, A000120.P2816527436160941581.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A180018, A180018.P8181294393802451233.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028838

/-! ## A028838.P5900186340893530226

`eq[1, A000120(∑{digits}[n, #])]`
-/

namespace A028838.P5900186340893530226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P5900186340893530226

namespace A028838

/-- `eq[1, A000120(∑{digits}[n, #])]` -/
def P5900186340893530226.Spec : Prop :=
  ∀ n, (P5900186340893530226.a n : ℤ) = A028838 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5900186340893530226.correct : P5900186340893530226.Spec := by
  sequence_tactic Tactics.offset_window_closers [A028838] [A028838.P5900186340893530226.f1, A028838.P5900186340893530226.f3, A028838.P5900186340893530226.f2, A028838.P5900186340893530226.a, A028838.P7018118556481425172.f1, A028838.P7018118556481425172.f2, A028838.P7018118556481425172.a] []

end A028838

/-! ## A028838.P17116042649421689510

`eq[1, A002487(∑{digits}[n, #])]`
-/

namespace A028838.P17116042649421689510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P17116042649421689510

namespace A028838

/-- `eq[1, A002487(∑{digits}[n, #])]` -/
def P17116042649421689510.Spec : Prop :=
  ∀ n, (P17116042649421689510.a n : ℤ) = A028838 (n + 1)

end A028838

/-! ## A028838.P9590624590834608762

`eq[4, A169784(A169805(n))]`
-/

namespace A028838.P9590624590834608762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169784 (A169805 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028838.P9590624590834608762

namespace A028838

/-- `eq[4, A169784(A169805(n))]` -/
def P9590624590834608762.Spec : Prop :=
  ∀ n, (P9590624590834608762.a n : ℤ) = A028838 (n + 1)

end A028838

/-!
# A028839: Sum of digits of n is a square.

The programs for A028839, the canonical program `A028839.P5547678190636867317` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028839 has offset 1).

The definition of A028839 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1242 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028839.P14085438010765871654

`eq[1, A002828(A007953(n))]`
-/

namespace A028839.P14085438010765871654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028839.P14085438010765871654

namespace A028839

/-- `eq[1, A002828(A007953(n))]` -/
def P14085438010765871654.Spec : Prop :=
  ∀ n, (P14085438010765871654.a n : ℤ) = A028839 (n + 1)

end A028839

/-! ## A028839.P5547678190636867317

`eq[1, A053186(A007953(n)+1)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028839

/-- `eq[1, A053186(A007953(n)+1)]` -/
def P5547678190636867317.Spec : Prop :=
  ∀ n, (P5547678190636867317.a n : ℤ) = A028839 (n + 1)

theorem P5547678190636867317.correct : P5547678190636867317.Spec := by
  intro n
  simp only [A028839, Nat.add_sub_cancel]

end A028839

/-! ## A028839.P2615627636734483847

`eq[2, A249111(A007953(n)+1)]`
-/

namespace A028839.P2615627636734483847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249111 (A007953 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028839.P2615627636734483847

namespace A028839

/-- `eq[2, A249111(A007953(n)+1)]` -/
def P2615627636734483847.Spec : Prop :=
  ∀ n, (P2615627636734483847.a n : ℤ) = A028839 (n + 1)

end A028839

/-! ## A028839.P9842889642873424651

`eq[1, A049581(2*A007953(n))]`
-/

namespace A028839.P9842889642873424651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049581 (2 * A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028839.P9842889642873424651

namespace A028839

/-- `eq[1, A049581(2*A007953(n))]` -/
def P9842889642873424651.Spec : Prop :=
  ∀ n, (P9842889642873424651.a n : ℤ) = A028839 (n + 1)

end A028839

/-! ## A028839.P4427870921774678957

`eq[1, A002828(A062028(n)-n)]`
-/

namespace A028839.P4427870921774678957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (A062028 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028839.P4427870921774678957

namespace A028839

/-- `eq[1, A002828(A062028(n)-n)]` -/
def P4427870921774678957.Spec : Prop :=
  ∀ n, (P4427870921774678957.a n : ℤ) = A028839 (n + 1)

end A028839

/-! ## A028839.P12762945059047019542

`lt[1, A000122(A062028(n)-n)]`
-/

namespace A028839.P12762945059047019542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (A062028 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A028839.P12762945059047019542

namespace A028839

/-- `lt[1, A000122(A062028(n)-n)]` -/
def P12762945059047019542.Spec : Prop :=
  ∀ n, (P12762945059047019542.a n : ℤ) = A028839 (n + 1)

end A028839

/-! ## A028839.P10202318383505682262

`record[(n+1)/A002828(A007953(n+1))]`
-/

namespace A028839.P10202318383505682262
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A002828 (A007953 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028839.P10202318383505682262

namespace A028839

/-- `record[(n+1)/A002828(A007953(n+1))]` -/
def P10202318383505682262.Spec : Prop :=
  ∀ n, P10202318383505682262.a n = (A028839 (n + 1) : ℚ)

end A028839

/-! ## A028839.P7711194136431315530

`eq[A007953(n), A048760(A007953(n)+1)]`
-/

namespace A028839.P7711194136431315530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048760 (A007953 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028839.P7711194136431315530

namespace A028839

/-- `eq[A007953(n), A048760(A007953(n)+1)]` -/
def P7711194136431315530.Spec : Prop :=
  ∀ n, (P7711194136431315530.a n : ℤ) = A028839 (n + 1)

end A028839

/-! ## A028839.P12008884436092627752

`eq[1, A049581(A007953(n)+A007953(n))]`
-/

namespace A028839.P12008884436092627752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049581 (A007953 n + A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028839.P12008884436092627752

namespace A028839

/-- `eq[1, A049581(A007953(n)+A007953(n))]` -/
def P12008884436092627752.Spec : Prop :=
  ∀ n, (P12008884436092627752.a n : ℤ) = A028839 (n + 1)

end A028839

/-! ## A028839.P13439549650051873769

`eq[2, A033759(2*A169805(n))]`
-/

namespace A028839.P13439549650051873769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033759 (2 * A169805 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028839.P13439549650051873769

namespace A028839

/-- `eq[2, A033759(2*A169805(n))]` -/
def P13439549650051873769.Spec : Prop :=
  ∀ n, (P13439549650051873769.a n : ℤ) = A028839 (n + 1)

end A028839

/-! ## A028839.P7668092421698582346

`eq[2, A033759(A169805(n)/2)]`
-/

namespace A028839.P7668092421698582346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033759 (SequenceMachineLib.roundAway ((A169805 n : ℚ) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028839.P7668092421698582346

namespace A028839

/-- `eq[2, A033759(A169805(n)/2)]` -/
def P7668092421698582346.Spec : Prop :=
  ∀ n, (P7668092421698582346.a n : ℤ) = A028839 (n + 1)

end A028839

/-! ## A028839.P2500606271659644608

`eq[1, A053186(1-A066568(n)+n)]`
-/

namespace A028839.P2500606271659644608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (1 - A066568 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028839.P2500606271659644608

namespace A028839

/-- `eq[1, A053186(1-A066568(n)+n)]` -/
def P2500606271659644608.Spec : Prop :=
  ∀ n, (P2500606271659644608.a n : ℤ) = A028839 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2500606271659644608.correct : P2500606271659644608.Spec := by
  intro n
  simp only [A028839, Nat.add_sub_cancel, A028839.P2500606271659644608.f1, A028839.P2500606271659644608.f2, A028839.P2500606271659644608.a, A028839.P5547678190636867317.f1, A028839.P5547678190636867317.f2, A028839.P5547678190636867317.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A053186, A053186.P11336721340617541042.a, A066568, A066568.P9469533663660008085.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028839

/-! ## A028839.P10217994040111984912

`eq[1, A053186(A160939(n+1)-n)]`
-/

namespace A028839.P10217994040111984912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A160939 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028839.P10217994040111984912

namespace A028839

/-- `eq[1, A053186(A160939(n+1)-n)]` -/
def P10217994040111984912.Spec : Prop :=
  ∀ n, (P10217994040111984912.a n : ℤ) = A028839 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10217994040111984912.correct : P10217994040111984912.Spec := by
  intro n
  simp only [A028839, Nat.add_sub_cancel, A028839.P10217994040111984912.f1, A028839.P10217994040111984912.f2, A028839.P10217994040111984912.a, A028839.P5547678190636867317.f1, A028839.P5547678190636867317.f2, A028839.P5547678190636867317.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A053186, A053186.P11336721340617541042.a, A160939, A160939.P10335950988782502839.a, A062028, A062028.P8420805724104474199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028839

/-!
# A028840: Numbers k such that sum of digits of k is a Fibonacci number.

The programs for A028840, the canonical program `A028840.P997673951894890904` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028840 has offset 1).

The definition of A028840 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1339 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028840.P997673951894890904

`eq[0, A066628(A007953(n))]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A028840

/-- `eq[0, A066628(A007953(n))]` -/
def P997673951894890904.Spec : Prop :=
  ∀ n, (P997673951894890904.a n : ℤ) = A028840 (n + 1)

theorem P997673951894890904.correct : P997673951894890904.Spec := by
  intro n
  simp only [A028840, Nat.add_sub_cancel]

end A028840

/-! ## A028840.P3545194246896841125

`eq[A040000(n), A304101(A007953(n))]`
-/

namespace A028840.P3545194246896841125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304101 (A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028840.P3545194246896841125

namespace A028840

/-- `eq[A040000(n), A304101(A007953(n))]` -/
def P3545194246896841125.Spec : Prop :=
  ∀ n, (P3545194246896841125.a n : ℤ) = A028840 (n + 1)

end A028840

/-! ## A028840.P16298865768831168346

`eq[A118881(n), A286327(A118881(n))]`
-/

namespace A028840.P16298865768831168346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286327 (A118881 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028840.P16298865768831168346

namespace A028840

/-- `eq[A118881(n), A286327(A118881(n))]` -/
def P16298865768831168346.Spec : Prop :=
  ∀ n, (P16298865768831168346.a n : ℤ) = A028840 (n + 1)

end A028840

/-! ## A028840.P15869629583491775122

`eq[1, A010056(A180018(n)+A000120(n))]`
-/

namespace A028840.P15869629583491775122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010056 (A180018 n + A000120 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028840.P15869629583491775122

namespace A028840

/-- `eq[1, A010056(A180018(n)+A000120(n))]` -/
def P15869629583491775122.Spec : Prop :=
  ∀ n, (P15869629583491775122.a n : ℤ) = A028840 (n + 1)

end A028840

/-! ## A028840.P11099940366574974482

`eq[A007895(A007953(n)), A019429(2*n)]`
-/

namespace A028840.P11099940366574974482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A007953 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019429 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028840.P11099940366574974482

namespace A028840

/-- `eq[A007895(A007953(n)), A019429(2*n)]` -/
def P11099940366574974482.Spec : Prop :=
  ∀ n, (P11099940366574974482.a n : ℤ) = A028840 (n + 1)

end A028840

/-! ## A028840.P2305877250102776001

`eq[1, A010056(A160939(n+1)-(n+1))]`
-/

namespace A028840.P2305877250102776001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010056 (A160939 (n + 1) - (n + 1 : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028840.P2305877250102776001

namespace A028840

/-- `eq[1, A010056(A160939(n+1)-(n+1))]` -/
def P2305877250102776001.Spec : Prop :=
  ∀ n, (P2305877250102776001.a n : ℤ) = A028840 (n + 1)

end A028840

/-! ## A028840.P15780010632251178350

`eq[A007895(A007953(n)), A057427(n)]`
-/

namespace A028840.P15780010632251178350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A007953 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028840.P15780010632251178350

namespace A028840

/-- `eq[A007895(A007953(n)), A057427(n)]` -/
def P15780010632251178350.Spec : Prop :=
  ∀ n, (P15780010632251178350.a n : ℤ) = A028840 (n + 1)

end A028840

/-! ## A028840.P10839250175218987367

`eq[A007895(A007953(n)), A051904(n²+1)]`
-/

namespace A028840.P10839250175218987367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A007953 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (n ^ 2 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028840.P10839250175218987367

namespace A028840

/-- `eq[A007895(A007953(n)), A051904(n²+1)]` -/
def P10839250175218987367.Spec : Prop :=
  ∀ n, (P10839250175218987367.a n : ℤ) = A028840 (n + 1)

end A028840

/-!
# A028841: Iterated sum of digits of n is a Fibonacci number.

The programs for A028841, the canonical program `A028841.P12162786389410997314` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028841 has offset 1).

The definition of A028841 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028841.P12756693323766828861

`ogf((1+x+x^2+2x^3+3x^4+x^5)/(1-x-x^5+x^6))`
-/

namespace A028841.P12756693323766828861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 2, 3, 1] [1, -1, 0, 0, 0, -1, 1] n

end

end A028841.P12756693323766828861

namespace A028841

/-- `ogf((1+x+x^2+2x^3+3x^4+x^5)/(1-x-x^5+x^6))` -/
def P12756693323766828861.Spec : Prop :=
  ∀ n, P12756693323766828861.a n = A028841 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12756693323766828861.correct : P12756693323766828861.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028841, Nat.add_sub_cancel, A028841.P12756693323766828861.a, A028841.P12162786389410997314.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A028841

/-! ## A028841.P17713255964003770243

`a(n-1)+a(n-5)-a(n-6)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5, a(4)=8, a(5)=10`
-/

namespace A028841.P17713255964003770243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 5, 8, 10] fun n a =>
  a (n - 1) + a (n - 5) - a (n - 6)

end

end A028841.P17713255964003770243

namespace A028841

/-- `a(n-1)+a(n-5)-a(n-6)` -/
def P17713255964003770243.Spec : Prop :=
  ∀ n, P17713255964003770243.a n = A028841 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17713255964003770243.correct : P17713255964003770243.Spec := by
  sequence_tactic Tactics.keepers_merged [A028841] [A028841.P17713255964003770243.a, A028841.P12162786389410997314.a] []

end A028841

/-! ## A028841.P12162786389410997314

`a(n-5)+9` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5, a(4)=8`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028841

/-- `a(n-5)+9` -/
def P12162786389410997314.Spec : Prop :=
  ∀ n, (P12162786389410997314.a n : ℤ) = A028841 (n + 1)

theorem P12162786389410997314.correct : P12162786389410997314.Spec := by
  intro n
  simp only [A028841, Nat.add_sub_cancel]

end A028841

/-! ## A028841.P10451204154284419540

`∑[floor(a(n-5))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=3, a(5)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A028841.P10451204154284419540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 2, 3, 2] fun n f1 =>
  f1 (n - 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028841.P10451204154284419540

namespace A028841

/-- `∑[floor(a(n-5))]` -/
def P10451204154284419540.Spec : Prop :=
  ∀ n, (P10451204154284419540.a n : ℤ) = A028841 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10451204154284419540.correct : P10451204154284419540.Spec := by
  sequence_tactic Tactics.keepers_merged [A028841] [A028841.P10451204154284419540.f1, A028841.P10451204154284419540.a, A028841.P12162786389410997314.a] []

end A028841

/-! ## A028841.P11584250403296823214

`comp[record[(n%9)!%5+n]-4]`
-/

namespace A028841.P11584250403296823214
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n % 9) % 5 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ) - 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028841.P11584250403296823214

namespace A028841

/-- `comp[record[(n%9)!%5+n]-4]` -/
def P11584250403296823214.Spec : Prop :=
  ∀ n, (P11584250403296823214.a n : ℤ) = A028841 (n + 1)

end A028841

/-! ## A028841.P5192209486135118754

`record[round(n+1-log2(dr((n+1)²)))]`
-/

namespace A028841.P5192209486135118754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℝ) - Real.logb 2 (SequenceMachineLib.digitalRoot ((n + 1) ^ 2 : ℤ) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028841.P5192209486135118754

namespace A028841

/-- `record[round(n+1-log2(dr((n+1)²)))]` -/
def P5192209486135118754.Spec : Prop :=
  ∀ n, P5192209486135118754.a n = A028841 (n + 1)

end A028841

/-! ## A028841.P5462061389919867999

`∑[a(n-5)%4]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=3, a(5)=2`
-/

namespace A028841.P5462061389919867999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 2, 3, 2] fun n f1 =>
  f1 (n - 5) % 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028841.P5462061389919867999

namespace A028841

/-- `∑[a(n-5)%4]` -/
def P5462061389919867999.Spec : Prop :=
  ∀ n, (P5462061389919867999.a n : ℤ) = A028841 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5462061389919867999.correct : P5462061389919867999.Spec := by
  sequence_tactic Tactics.keepers_merged [A028841] [A028841.P5462061389919867999.f1, A028841.P5462061389919867999.a, A028841.P12162786389410997314.a] []

end A028841

/-! ## A028841.P18223203793962762886

`lt[dr((n+2)*(n+3))+n-1, n+3]`
-/

namespace A028841.P18223203793962762886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot ((n + 2) * (n + 3) : ℤ) : ℤ) + ((n : ℤ) - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A028841.P18223203793962762886

namespace A028841

/-- `lt[dr((n+2)*(n+3))+n-1, n+3]` -/
def P18223203793962762886.Spec : Prop :=
  ∀ n, (P18223203793962762886.a n : ℤ) = A028841 (n + 1)

end A028841

/-! ## A028841.P10744560180088589105

`comp[A028836(n+1)-4]`
-/

namespace A028841.P10744560180088589105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028836 (n + 1) - 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028841.P10744560180088589105

namespace A028841

/-- `comp[A028836(n+1)-4]` -/
def P10744560180088589105.Spec : Prop :=
  ∀ n, (P10744560180088589105.a n : ℤ) = A028841 (n + 1)

end A028841

/-! ## A028841.P17123138950898419704

`comp[A056527(n+1)-7]`
-/

namespace A028841.P17123138950898419704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056527 (n + 1) - 7

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A028841.P17123138950898419704

namespace A028841

/-- `comp[A056527(n+1)-7]` -/
def P17123138950898419704.Spec : Prop :=
  ∀ n, (P17123138950898419704.a n : ℤ) = A028841 (n + 1)

end A028841

/-! ## A028841.P7447897833657573219

`A076839(n)+a(n-1)` with `a(0)=1`
-/

namespace A028841.P7447897833657573219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A076839 n + a (n - 1)

end

end A028841.P7447897833657573219

namespace A028841

/-- `A076839(n)+a(n-1)` -/
def P7447897833657573219.Spec : Prop :=
  ∀ n, P7447897833657573219.a n = A028841 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7447897833657573219.correct : P7447897833657573219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028841] [A028841.P7447897833657573219.a, A028841.P12162786389410997314.a] [A076839, A076839.P1236699306668572076.a]

end A028841

/-! ## A028841.P7582330275282209213

`∪[A016789(n), A350667(n)]`
-/

namespace A028841.P7582330275282209213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350667 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028841.P7582330275282209213

namespace A028841

/-- `∪[A016789(n), A350667(n)]` -/
def P7582330275282209213.Spec : Prop :=
  ∀ n, (P7582330275282209213.a n : ℤ) = A028841 (n + 1)

end A028841

/-! ## A028841.P5989422791423006414

`∪[A350667(n), A402293(n)]`
-/

namespace A028841.P5989422791423006414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350667 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402293 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028841.P5989422791423006414

namespace A028841

/-- `∪[A350667(n), A402293(n)]` -/
def P5989422791423006414.Spec : Prop :=
  ∀ n, (P5989422791423006414.a n : ℤ) = A028841 (n + 1)

end A028841

/-! ## A028841.P2913941244896124870

`A173276(n)+A047287(n+1)`
-/

namespace A028841.P2913941244896124870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173276 n + A047287 (n + 1)

end

end A028841.P2913941244896124870

namespace A028841

/-- `A173276(n)+A047287(n+1)` -/
def P2913941244896124870.Spec : Prop :=
  ∀ n, P2913941244896124870.a n = A028841 (n + 1)

end A028841

/-! ## A028841.P7541698331936857944

`∪[A008585(n)+2, A350667(n)]`
-/

namespace A028841.P7541698331936857944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350667 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028841.P7541698331936857944

namespace A028841

/-- `∪[A008585(n)+2, A350667(n)]` -/
def P7541698331936857944.Spec : Prop :=
  ∀ n, (P7541698331936857944.a n : ℤ) = A028841 (n + 1)

end A028841

/-! ## A028841.P4381789844631927960

`∪[A055264(n)+2, A350667(n)]`
-/

namespace A028841.P4381789844631927960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055264 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350667 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028841.P4381789844631927960

namespace A028841

/-- `∪[A055264(n)+2, A350667(n)]` -/
def P4381789844631927960.Spec : Prop :=
  ∀ n, (P4381789844631927960.a n : ℤ) = A028841 (n + 1)

end A028841

/-! ## A028841.P16675980344437594961

`∪[A056020(n+1), A055264(n)+2]`
-/

namespace A028841.P16675980344437594961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056020 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055264 n + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028841.P16675980344437594961

namespace A028841

/-- `∪[A056020(n+1), A055264(n)+2]` -/
def P16675980344437594961.Spec : Prop :=
  ∀ n, (P16675980344437594961.a n : ℤ) = A028841 (n + 1)

end A028841

/-! ## A028841.P13766233214857607712

`∑[A076839(n+1)]+1-A076839(n+1)`
-/

namespace A028841.P13766233214857607712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076839 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A076839 (n + 1))

end

end A028841.P13766233214857607712

namespace A028841

/-- `∑[A076839(n+1)]+1-A076839(n+1)` -/
def P13766233214857607712.Spec : Prop :=
  ∀ n, P13766233214857607712.a n = A028841 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13766233214857607712.correct : P13766233214857607712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028841] [A028841.P13766233214857607712.f1, A028841.P13766233214857607712.a, A028841.P12162786389410997314.a] [A076839, A076839.P1236699306668572076.a]

end A028841

/-! ## A028841.P15717536445550891782

`A047373(n+2)-(n-A047373(n+1))`
-/

namespace A028841.P15717536445550891782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047373 (n + 2) - ((n : ℤ) - A047373 (n + 1))

end

end A028841.P15717536445550891782

namespace A028841

/-- `A047373(n+2)-(n-A047373(n+1))` -/
def P15717536445550891782.Spec : Prop :=
  ∀ n, P15717536445550891782.a n = A028841 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15717536445550891782.correct : P15717536445550891782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028841] [A028841.P15717536445550891782.a, A028841.P12162786389410997314.a] [A047373, A047373.P12421009453321775014.a]

end A028841

/-! ## A028841.P8013795257586761666

`A032796(n+1)+A005843(A002266(n+1))`
-/

namespace A028841.P8013795257586761666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032796 (n + 1) + A005843 (A002266 (n + 1)).toNat

end

end A028841.P8013795257586761666

namespace A028841

/-- `A032796(n+1)+A005843(A002266(n+1))` -/
def P8013795257586761666.Spec : Prop :=
  ∀ n, P8013795257586761666.a n = A028841 (n + 1)

end A028841

/-!
# A028842: Numbers whose product of digits is prime.

The programs for A028842, there is no canonical definition to state claims against.
-/

/-! ## A028842.P3361684213317072492

`A307714(comp[n*comp[2*(n+1)]]+1)`
-/

namespace A028842.P3361684213317072492
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307714 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A028842.P3361684213317072492

/-! ## A028842.P881958556236039441

`∩[A028843(n+1), A090274(n+1)]`
-/

namespace A028842.P881958556236039441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028843 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090274 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028842.P881958556236039441

/-! ## A028842.P16523230230805484447

`∩[A028843(n+1), A307714(n+1)]`
-/

namespace A028842.P16523230230805484447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028843 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307714 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028842.P16523230230805484447

/-! ## A028842.P4693281542270907761

`∩[A001742(n+1), A092620(n+1)]`
-/

namespace A028842.P4693281542270907761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001742 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092620 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028842.P4693281542270907761

/-! ## A028842.P17924928374747099773

`∩[A092620(n+1), A307714(n+1)]`
-/

namespace A028842.P17924928374747099773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307714 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028842.P17924928374747099773

/-! ## A028842.P347266138292182993

`eq[1, A105700(abs(A187844(n)))]`
-/

namespace A028842.P347266138292182993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 |A187844 n|.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028842.P347266138292182993

/-! ## A028842.P3060738034970328907

`∩[A028843(n+1), A062996(n+1)]`
-/

namespace A028842.P3060738034970328907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028843 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062996 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028842.P3060738034970328907

/-! ## A028842.P14716757546639816322

`∩[A028843(n+1), A090273(n+1)]`
-/

namespace A028842.P14716757546639816322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028843 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028842.P14716757546639816322

/-! ## A028842.P8562838788483813874

`∩[A118950(n+1), A307714(n+1)]`
-/

namespace A028842.P8562838788483813874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307714 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028842.P8562838788483813874

/-!
# A028843: Numbers whose iterated product of digits is a prime.

The programs for A028843, there is no canonical definition to state claims against.
-/

/-! ## A028843.P12638641533684707294

`eq[1, a(A171765(n))%A212216(n)]` with `a(0)=6, a(1)=-4, a(2)=1, a(3)=1, a(4)=3, a(5)=1, a(6)=-10, a(7)=1`
-/

namespace A028843.P12638641533684707294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [6, -4, 1, 1, 3, 1, -10, 1] fun n f2 =>
  Int.tmod (f2 (A171765 n).toNat) (A212216 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028843.P12638641533684707294

/-! ## A028843.P6872592914487516816

`lt[A185284(n), A047814(A007954(n))]`
-/

namespace A028843.P6872592914487516816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047814 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A028843.P6872592914487516816

/-! ## A028843.P8743430759297395430

`eq[or(1, A165190(n)), A193238(n)]`
-/

namespace A028843.P8743430759297395430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A165190 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193238 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028843.P8743430759297395430

/-! ## A028843.P15758889292910531244

`∑[A340101(Δ[A138697(3*n+4)])]`
-/

namespace A028843.P15758889292910531244
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138697 (3 * n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340101 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028843.P15758889292910531244

/-! ## A028843.P17190514354568708974

`eq[A000293(A165190(n)), A193238(n)]`
-/

namespace A028843.P17190514354568708974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000293 (A165190 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193238 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028843.P17190514354568708974

/-!
# A028845: Iterated product of digits of n is a nonzero square.

The programs for A028845, there is no canonical definition to state claims against.
-/

/-! ## A028845.P1058240883950312189

`∪[A034051(1+n), A050627(n+1)]`
-/

namespace A028845.P1058240883950312189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034051 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A028845.P1058240883950312189

/-! ## A028845.P4394088029233099072

`eq[0, a(A171765(n))%n]` with `a(0)=9, a(1)=0, a(2)=2, a(3)=8, a(4)=0, a(5)=8`
-/

namespace A028845.P4394088029233099072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [9, 0, 2, 8, 0, 8] fun n f2 =>
  f2 (A171765 n).toNat % n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028845.P4394088029233099072

/-! ## A028845.P992695866898303364

`A231015(A135332(2*n+1))`
-/

namespace A028845.P992695866898303364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231015 (A135332 (2 * n + 1)).toNat

end

end A028845.P992695866898303364

/-! ## A028845.P12487200739854931912

`∑[A060130(A315256((n+1)*Δ[n^3]))]`
-/

namespace A028845.P12487200739854931912
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 (A315256 ((n + 1 : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028845.P12487200739854931912

/-! ## A028845.P506511244898225865

`A312853(n)-A189718(A095603(n))`
-/

namespace A028845.P506511244898225865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312853 n - A189718 (A095603 n).toNat

end

end A028845.P506511244898225865

/-!
# A028846: Numbers whose product of digits is a power of 2.

The programs for A028846, the canonical program `A028846.P15659228676816560845` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028846 has offset 1).

The definition of A028846 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 724 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028846.P15659228676816560845

`A261189(A308496(1+n))`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A028846

/-- `A261189(A308496(1+n))` -/
def P15659228676816560845.Spec : Prop :=
  ∀ n, P15659228676816560845.a n = A028846 (n + 1)

theorem P15659228676816560845.correct : P15659228676816560845.Spec := by
  intro n
  simp only [A028846, Nat.add_sub_cancel]

end A028846

/-! ## A028846.P5870856368446059094

`eq[1, A000120(∏{digits}[n, #])]`
-/

namespace A028846.P5870856368446059094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).prod

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028846.P5870856368446059094

namespace A028846

/-- `eq[1, A000120(∏{digits}[n, #])]` -/
def P5870856368446059094.Spec : Prop :=
  ∀ n, (P5870856368446059094.a n : ℤ) = A028846 (n + 1)

end A028846

/-! ## A028846.P3532542742996632507

`eq[1, A002487(∏{digits}[n, #])]`
-/

namespace A028846.P3532542742996632507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).prod

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028846.P3532542742996632507

namespace A028846

/-- `eq[1, A002487(∏{digits}[n, #])]` -/
def P3532542742996632507.Spec : Prop :=
  ∀ n, (P3532542742996632507.a n : ℤ) = A028846 (n + 1)

end A028846

/-! ## A028846.P9590253540930551723

`eq[1, A000120(A007954(n))]`
-/

namespace A028846.P9590253540930551723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028846.P9590253540930551723

namespace A028846

/-- `eq[1, A000120(A007954(n))]` -/
def P9590253540930551723.Spec : Prop :=
  ∀ n, (P9590253540930551723.a n : ℤ) = A028846 (n + 1)

end A028846

/-! ## A028846.P13185217276106903638

`eq[2, A151572(2*A007954(n))]`
-/

namespace A028846.P13185217276106903638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151572 (2 * A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028846.P13185217276106903638

namespace A028846

/-- `eq[2, A151572(2*A007954(n))]` -/
def P13185217276106903638.Spec : Prop :=
  ∀ n, (P13185217276106903638.a n : ℤ) = A028846 (n + 1)

end A028846

/-!
# A028856: Number of prime unlabeled T_0 topologies (i.e., prime T_0 homeomorphism classes) on n points.

The programs for A028856, there is no canonical definition to state claims against.
-/

/-! ## A028856.P14852951228969141949

`A003963(9^n+C(n, n²)+1)`
-/

namespace A028856.P14852951228969141949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (9 ^ n + Nat.choose n (n ^ 2) + 1)

end

end A028856.P14852951228969141949

/-!
# A028857: Number of prime unlabeled connected topologies (i.e., prime connected homeomorphism classes) on n points.

The programs for A028857, there is no canonical definition to state claims against.
-/

/-! ## A028857.P11557603718267210396

`A233583(or(floor(3/4*5^n), floor(17^(n/2))))`
-/

namespace A028857.P11557603718267210396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (Int.lor ⌊(3 : ℚ) / 4 * (5 ^ n : ℚ)⌋ ⌊(17 : ℝ) ^ ((n : ℚ) / 2 : ℝ)⌋).toNat

end

end A028857.P11557603718267210396

/-!
# A028858: Number of prime unlabeled connected T_0 topologies (i.e., prime T_0 connected homeomorphism classes) on n points.

The programs for A028858, there is no canonical definition to state claims against.
-/

/-! ## A028858.P5097818902402227191

`A386803(A083707(n)+A002720(n))`
-/

namespace A028858.P5097818902402227191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386803 (A083707 n + A002720 n).toNat

end

end A028858.P5097818902402227191

/-! ## A028858.P4359156103979093467

`A103826(A003426(2*n+1)*A046022(n+1))`
-/

namespace A028858.P4359156103979093467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103826 (A003426 (2 * n + 1) * A046022 (n + 1)).toNat

end

end A028858.P4359156103979093467

/-!
# A028859: a(n+2) = 2*a(n+1) + 2*a(n); a(0) = 1, a(1) = 3.

The programs for A028859, the canonical program `A028859.P2844454633362135006` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028859 has offset 0).

The definition of A028859 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028859.P6360292536442743080

`ogf((1+x)/(1-2x-2x^2))`
-/

namespace A028859.P6360292536442743080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -2, -2] n

end

end A028859.P6360292536442743080

namespace A028859

/-- `ogf((1+x)/(1-2x-2x^2))` -/
def P6360292536442743080.Spec : Prop :=
  ∀ n, P6360292536442743080.a n = A028859 n

/-- Found by the tactic `generating_function`. -/
theorem P6360292536442743080.correct : P6360292536442743080.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028859, Nat.add_sub_cancel, A028859.P6360292536442743080.a, A028859.P2844454633362135006.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A028859

/-! ## A028859.P2844454633362135006

`2*a(n-1)+2*a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028859

/-- `2*a(n-1)+2*a(n-2)` -/
def P2844454633362135006.Spec : Prop :=
  ∀ n, (P2844454633362135006.a n : ℤ) = A028859 n

theorem P2844454633362135006.correct : P2844454633362135006.Spec := by
  intro n
  simp only [A028859]

end A028859

/-! ## A028859.P17373957378626021860

`a(n-1)+A052945(n)` with `a(0)=1`
-/

namespace A028859.P17373957378626021860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A052945 n

end

end A028859.P17373957378626021860

namespace A028859

/-- `a(n-1)+A052945(n)` -/
def P17373957378626021860.Spec : Prop :=
  ∀ n, P17373957378626021860.a n = A028859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17373957378626021860.correct : P17373957378626021860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028859] [A028859.P17373957378626021860.a, A028859.P2844454633362135006.a] [A052945, A052945.P3457878619843099141.a]

end A028859

/-! ## A028859.P13259830900242913984

`A002605(n+1)+A002605(n)`
-/

namespace A028859.P13259830900242913984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 (n + 1) + A002605 n

end

end A028859.P13259830900242913984

namespace A028859

/-- `A002605(n+1)+A002605(n)` -/
def P13259830900242913984.Spec : Prop :=
  ∀ n, P13259830900242913984.a n = A028859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13259830900242913984.correct : P13259830900242913984.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028859] [A028859.P13259830900242913984.a, A028859.P2844454633362135006.a] [A002605, A002605.P4908228614026404610.a]

end A028859

/-! ## A028859.P5616005353465103790

`3^n-A186244(n)`
-/

namespace A028859.P5616005353465103790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A186244 n

end

end A028859.P5616005353465103790

namespace A028859

/-- `3^n-A186244(n)` -/
def P5616005353465103790.Spec : Prop :=
  ∀ n, P5616005353465103790.a n = A028859 n

/-- Found by the tactic `unfold_references`. -/
theorem P5616005353465103790.correct : P5616005353465103790.Spec := by
  intro n
  simp only [A028859, Nat.add_sub_cancel, A028859.P5616005353465103790.a, A028859.P2844454633362135006.a, A186244, A186244.P14326985804142618526.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028859

/-! ## A028859.P5141829715274463530

`round((sqrt(3)+1)*a(n-1))` with `a(0)=1`
-/

namespace A028859.P5141829715274463530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (3 : ℝ) + 1) * (a (n - 1) : ℝ))

end

end A028859.P5141829715274463530

namespace A028859

/-- `round((sqrt(3)+1)*a(n-1))` -/
def P5141829715274463530.Spec : Prop :=
  ∀ n, P5141829715274463530.a n = A028859 n

end A028859

/-! ## A028859.P11678945447513547993

`2*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A028859.P11678945447513547993
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * (a (n - 1) + a (n - 2))

end

end A028859.P11678945447513547993

namespace A028859

/-- `2*(a(n-1)+a(n-2))` -/
def P11678945447513547993.Spec : Prop :=
  ∀ n, (P11678945447513547993.a n : ℤ) = A028859 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11678945447513547993.correct : P11678945447513547993.Spec := by
  intro n
  simp only [A028859, Nat.add_sub_cancel, A028859.P11678945447513547993.a, A028859.P2844454633362135006.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A028859

/-! ## A028859.P317766581285317369

`2*(a(n-1)-floor(-a(n-2)))` with `a(0)=1, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A028859.P317766581285317369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A028859.P317766581285317369

namespace A028859

/-- `2*(a(n-1)-floor(-a(n-2)))` -/
def P317766581285317369.Spec : Prop :=
  ∀ n, P317766581285317369.a n = A028859 n

/-- Found by the tactic `keepers_merged`. -/
theorem P317766581285317369.correct : P317766581285317369.Spec := by
  sequence_tactic Tactics.keepers_merged [A028859] [A028859.P317766581285317369.a, A028859.P2844454633362135006.a] []

end A028859

/-! ## A028859.P3511353449417268253

`2*(a(n-1)-ceil(-a(n-2)))` with `a(0)=1, a(1)=3`

`ceil` is left out, it is the identity on integers.
-/

namespace A028859.P3511353449417268253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A028859.P3511353449417268253

namespace A028859

/-- `2*(a(n-1)-ceil(-a(n-2)))` -/
def P3511353449417268253.Spec : Prop :=
  ∀ n, P3511353449417268253.a n = A028859 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3511353449417268253.correct : P3511353449417268253.Spec := by
  sequence_tactic Tactics.keepers_merged [A028859] [A028859.P3511353449417268253.a, A028859.P2844454633362135006.a] []

end A028859

/-! ## A028859.P13345002779381782158

`2*(a(n-1)-round(-a(n-2)))` with `a(0)=1, a(1)=3`

`round` is left out, it is the identity on integers.
-/

namespace A028859.P13345002779381782158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A028859.P13345002779381782158

namespace A028859

/-- `2*(a(n-1)-round(-a(n-2)))` -/
def P13345002779381782158.Spec : Prop :=
  ∀ n, P13345002779381782158.a n = A028859 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13345002779381782158.correct : P13345002779381782158.Spec := by
  sequence_tactic Tactics.keepers_merged [A028859] [A028859.P13345002779381782158.a, A028859.P2844454633362135006.a] []

end A028859

/-! ## A028859.P14714616325009960165

`∑{#}[n, C(n-#+1, #)*2^(n-#)]`
-/

namespace A028859.P14714616325009960165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose ((n : ℤ) - (k : ℤ) + 1).toNat k : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A028859.P14714616325009960165

namespace A028859

/-- `∑{#}[n, C(n-#+1, #)*2^(n-#)]` -/
def P14714616325009960165.Spec : Prop :=
  ∀ n, P14714616325009960165.a n = (A028859 n : ℚ)

end A028859

/-! ## A028859.P12336727697437661503

`2*(a(n-1)-(char[1]-a(n-2)))` with `a(0)=1, a(1)=3`
-/

namespace A028859.P12336727697437661503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * (a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2)))

end

end A028859.P12336727697437661503

namespace A028859

/-- `2*(a(n-1)-(char[1]-a(n-2)))` -/
def P12336727697437661503.Spec : Prop :=
  ∀ n, P12336727697437661503.a n = A028859 n

end A028859

/-! ## A028859.P6842813685563779147

`2-2*(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A028859.P6842813685563779147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 - 2 * (1 - a (n - 1) - a (n - 2))

end

end A028859.P6842813685563779147

namespace A028859

/-- `2-2*(1-a(n-1)-a(n-2))` -/
def P6842813685563779147.Spec : Prop :=
  ∀ n, P6842813685563779147.a n = A028859 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6842813685563779147.correct : P6842813685563779147.Spec := by
  sequence_tactic Tactics.keepers_merged [A028859] [A028859.P6842813685563779147.a, A028859.P2844454633362135006.a] []

end A028859

/-! ## A028859.P18176343978843056784

`(a(n-1)+a(n-2))/(1-1/2)` with `a(0)=1, a(1)=3`
-/

namespace A028859.P18176343978843056784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (a (n - 1) + a (n - 2)) / (1 - (1 : ℚ) / 2)

end

end A028859.P18176343978843056784

namespace A028859

/-- `(a(n-1)+a(n-2))/(1-1/2)` -/
def P18176343978843056784.Spec : Prop :=
  ∀ n, P18176343978843056784.a n = (A028859 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P18176343978843056784.correct : P18176343978843056784.Spec := by
  sequence_tactic Tactics.offset_window_closers [A028859] [A028859.P18176343978843056784.a, A028859.P2844454633362135006.a] []

end A028859

/-! ## A028859.P14622914275849477928

`a(n-1)+a(n-2)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A028859.P14622914275849477928
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + (a (n - 2) + (a (n - 1) + a (n - 2)))

end

end A028859.P14622914275849477928

namespace A028859

/-- `a(n-1)+a(n-2)+a(n-1)+a(n-2)` -/
def P14622914275849477928.Spec : Prop :=
  ∀ n, (P14622914275849477928.a n : ℤ) = A028859 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14622914275849477928.correct : P14622914275849477928.Spec := by
  intro n
  simp only [A028859, Nat.add_sub_cancel, A028859.P14622914275849477928.a, A028859.P2844454633362135006.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A028859

/-! ## A028859.P13812822405680829588

`∑[A052945(n)]`
-/

namespace A028859.P13812822405680829588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052945 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028859.P13812822405680829588

namespace A028859

/-- `∑[A052945(n)]` -/
def P13812822405680829588.Spec : Prop :=
  ∀ n, P13812822405680829588.a n = A028859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13812822405680829588.correct : P13812822405680829588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028859] [A028859.P13812822405680829588.f1, A028859.P13812822405680829588.a, A028859.P2844454633362135006.a] [A052945, A052945.P3457878619843099141.a]

end A028859

/-! ## A028859.P16867497854580406456

`A005666(n)+1`
-/

namespace A028859.P16867497854580406456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005666 n + 1

end

end A028859.P16867497854580406456

namespace A028859

/-- `A005666(n)+1` -/
def P16867497854580406456.Spec : Prop :=
  ∀ n, P16867497854580406456.a n = A028859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16867497854580406456.correct : P16867497854580406456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028859] [A028859.P16867497854580406456.a, A028859.P2844454633362135006.a] [A005666, A005666.P9289590962323084017.a]

end A028859

/-! ## A028859.P9812582384697432866

`A155020(n+1)`
-/

namespace A028859.P9812582384697432866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155020 (n + 1)

end

end A028859.P9812582384697432866

namespace A028859

/-- `A155020(n+1)` -/
def P9812582384697432866.Spec : Prop :=
  ∀ n, P9812582384697432866.a n = A028859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9812582384697432866.correct : P9812582384697432866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028859] [A028859.P9812582384697432866.a, A028859.P2844454633362135006.a] [A155020, A155020.P8513865519749884637.a]

end A028859

/-! ## A028859.P2010240251203186805

`A038508(n+1)-2^n`
-/

namespace A028859.P2010240251203186805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038508 (n + 1) - (2 ^ n : ℤ)

end

end A028859.P2010240251203186805

namespace A028859

/-- `A038508(n+1)-2^n` -/
def P2010240251203186805.Spec : Prop :=
  ∀ n, P2010240251203186805.a n = A028859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2010240251203186805.correct : P2010240251203186805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028859] [A028859.P2010240251203186805.a, A028859.P2844454633362135006.a] [A038508, A038508.P8474496301089087671.a]

end A028859

/-! ## A028859.P16908026317380361097

`A080040(n)+A028860(n)`
-/

namespace A028859.P16908026317380361097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 n + A028860 n

end

end A028859.P16908026317380361097

namespace A028859

/-- `A080040(n)+A028860(n)` -/
def P16908026317380361097.Spec : Prop :=
  ∀ n, P16908026317380361097.a n = A028859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16908026317380361097.correct : P16908026317380361097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028859] [A028859.P16908026317380361097.a, A028859.P2844454633362135006.a] [A028860, A028860.P5485938680263245250.a, A080040, A080040.P13554563392356567984.a]

end A028859

/-!
# A028860: a(n+2) = 2*a(n+1) + 2*a(n); a(0) = -1, a(1) = 1.

The programs for A028860, the canonical program `A028860.P5485938680263245250` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028860 has offset 0).

The definition of A028860 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028860.P7566815009052154633

`ogf((-1+3x)/(1-2x-2x^2))`
-/

namespace A028860.P7566815009052154633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 3] [1, -2, -2] n

end

end A028860.P7566815009052154633

namespace A028860

/-- `ogf((-1+3x)/(1-2x-2x^2))` -/
def P7566815009052154633.Spec : Prop :=
  ∀ n, P7566815009052154633.a n = A028860 n

/-- Found by the tactic `generating_function`. -/
theorem P7566815009052154633.correct : P7566815009052154633.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028860, Nat.add_sub_cancel, A028860.P7566815009052154633.a, A028860.P5485938680263245250.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A028860

/-! ## A028860.P5485938680263245250

`2*a(n-1)+2*a(n-2)` with `a(0)=-1, a(1)=1`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028860

/-- `2*a(n-1)+2*a(n-2)` -/
def P5485938680263245250.Spec : Prop :=
  ∀ n, P5485938680263245250.a n = A028860 n

theorem P5485938680263245250.correct : P5485938680263245250.Spec := by
  intro n
  simp only [A028860]

end A028860

/-! ## A028860.P11592914756517352705

`(2*sqrt(3)-3)/6*(1+sqrt(3))^n-(2*sqrt(3)+3)/6*(1-sqrt(3))^n`
-/

namespace A028860.P11592914756517352705
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * Real.sqrt (3 : ℝ) - 3) / 6 * (1 + Real.sqrt (3 : ℝ)) ^ n - (2 * Real.sqrt (3 : ℝ) + 3) / 6 * (1 - Real.sqrt (3 : ℝ)) ^ n

end

end A028860.P11592914756517352705

namespace A028860

/-- `(2*sqrt(3)-3)/6*(1+sqrt(3))^n-(2*sqrt(3)+3)/6*(1-sqrt(3))^n` -/
def P11592914756517352705.Spec : Prop :=
  ∀ n, P11592914756517352705.a n = (A028860 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P11592914756517352705.correct : P11592914756517352705.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A028860, Nat.add_sub_cancel, A028860.P11592914756517352705.a, A028860.P5485938680263245250.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A028860, Nat.add_sub_cancel, A028860.P11592914756517352705.a, A028860.P5485938680263245250.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A028860

/-! ## A028860.P3477255451750352995

`2*(a(n-1)+a(n-2))` with `a(0)=-1, a(1)=1`
-/

namespace A028860.P3477255451750352995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 1] fun n a =>
  2 * (a (n - 1) + a (n - 2))

end

end A028860.P3477255451750352995

namespace A028860

/-- `2*(a(n-1)+a(n-2))` -/
def P3477255451750352995.Spec : Prop :=
  ∀ n, P3477255451750352995.a n = A028860 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3477255451750352995.correct : P3477255451750352995.Spec := by
  intro n
  simp only [A028860, Nat.add_sub_cancel, A028860.P3477255451750352995.a, A028860.P5485938680263245250.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A028860

/-! ## A028860.P11738523735191171533

`2*(a(n-1)-floor(-a(n-2)))` with `a(0)=-1, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A028860.P11738523735191171533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 1] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A028860.P11738523735191171533

namespace A028860

/-- `2*(a(n-1)-floor(-a(n-2)))` -/
def P11738523735191171533.Spec : Prop :=
  ∀ n, P11738523735191171533.a n = A028860 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11738523735191171533.correct : P11738523735191171533.Spec := by
  intro n
  simp only [A028860, Nat.add_sub_cancel, A028860.P11738523735191171533.a, A028860.P5485938680263245250.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A028860

/-! ## A028860.P14612860620511211914

`2*(a(n-1)-ceil(-a(n-2)))` with `a(0)=-1, a(1)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A028860.P14612860620511211914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 1] fun n a =>
  2 * (a (n - 1) - (-a (n - 2)))

end

end A028860.P14612860620511211914

namespace A028860

/-- `2*(a(n-1)-ceil(-a(n-2)))` -/
def P14612860620511211914.Spec : Prop :=
  ∀ n, P14612860620511211914.a n = A028860 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14612860620511211914.correct : P14612860620511211914.Spec := by
  intro n
  simp only [A028860, Nat.add_sub_cancel, A028860.P14612860620511211914.a, A028860.P5485938680263245250.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A028860

/-! ## A028860.P7065093760908199862

`Δ[A052948(n)-A002605(n)]`
-/

namespace A028860.P7065093760908199862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052948 n - A002605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028860.P7065093760908199862

namespace A028860

/-- `Δ[A052948(n)-A002605(n)]` -/
def P7065093760908199862.Spec : Prop :=
  ∀ n, P7065093760908199862.a n = A028860 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7065093760908199862.correct : P7065093760908199862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028860] [A028860.P7065093760908199862.f1, A028860.P7065093760908199862.a, A028860.P5485938680263245250.a] [A002605, A002605.P4908228614026404610.a, A052948, A052948.P9538583579706595128.a]

end A028860

/-!
# A028861: a(n) = floor( tan(Fibonacci(n)) ).

The programs for A028861, the canonical program `A028861.P13692793023123417358` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028861 has offset 0).

The definition of A028861 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(tan(A000045(n)))` (program `A028861.P13692793023123417358`, by `A028861.P13692793023123417358.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028861.P13692793023123417358

`floor(tan(A000045(n)))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028861

/-- `floor(tan(A000045(n)))` -/
def P13692793023123417358.Spec : Prop :=
  ∀ n, P13692793023123417358.a n = A028861 n

theorem P13692793023123417358.correct : P13692793023123417358.Spec := by
  intro n
  simp only [A028861]

end A028861

/-! ## A028861.P14041219583281087358

`floor(tan(abs(A236191(n))))`
-/

namespace A028861.P14041219583281087358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (|A236191 n| : ℝ)⌋

end

end A028861.P14041219583281087358

namespace A028861

/-- `floor(tan(abs(A236191(n))))` -/
def P14041219583281087358.Spec : Prop :=
  ∀ n, P14041219583281087358.a n = A028861 n

end A028861

/-! ## A028861.P9673301596730997582

`floor(tan(A212804(n+1)))`
-/

namespace A028861.P9673301596730997582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (A212804 (n + 1) : ℝ)⌋

end

end A028861.P9673301596730997582

namespace A028861

/-- `floor(tan(A212804(n+1)))` -/
def P9673301596730997582.Spec : Prop :=
  ∀ n, P9673301596730997582.a n = A028861 n

end A028861

/-! ## A028861.P16189506769143407200

`floor(tan(A157726(n)-3))`
-/

namespace A028861.P16189506769143407200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (A157726 n - 3 : ℝ)⌋

end

end A028861.P16189506769143407200

namespace A028861

/-- `floor(tan(A157726(n)-3))` -/
def P16189506769143407200.Spec : Prop :=
  ∀ n, P16189506769143407200.a n = A028861 n

/-- Found by the tactic `unfold_references`. -/
theorem P16189506769143407200.correct : P16189506769143407200.Spec := by
  intro n
  simp only [A028861, Nat.add_sub_cancel, A028861.P16189506769143407200.a, A028861.P13692793023123417358.a, A000045, A000045.P11838749114346432762.a, A157726, A157726.P7037374530455403318.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028861

/-! ## A028861.P15171455000443639701

`floor(tan(A002062(n)-n))`
-/

namespace A028861.P15171455000443639701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (A002062 n - (n : ℤ) : ℝ)⌋

end

end A028861.P15171455000443639701

namespace A028861

/-- `floor(tan(A002062(n)-n))` -/
def P15171455000443639701.Spec : Prop :=
  ∀ n, P15171455000443639701.a n = A028861 n

/-- Found by the tactic `unfold_references`. -/
theorem P15171455000443639701.correct : P15171455000443639701.Spec := by
  intro n
  simp only [A028861, Nat.add_sub_cancel, A028861.P15171455000443639701.a, A028861.P13692793023123417358.a, A000045, A000045.P11838749114346432762.a, A002062, A002062.P4072436808255348786.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028861

/-! ## A028861.P4268829927226746941

`floor(tan(Δ[a(n-2)+a(n-1)]))` with `a(0)=1, a(1)=1`
-/

namespace A028861.P4268829927226746941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ)⌋

end

end A028861.P4268829927226746941

namespace A028861

/-- `floor(tan(Δ[a(n-2)+a(n-1)]))` -/
def P4268829927226746941.Spec : Prop :=
  ∀ n, P4268829927226746941.a n = A028861 n

end A028861

/-! ## A028861.P18138805884776469922

`floor(tan(Δ[A000071(n+1)]))`
-/

namespace A028861.P18138805884776469922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (f1 (n + 1) - f1 n : ℝ)⌋

end

end A028861.P18138805884776469922

namespace A028861

/-- `floor(tan(Δ[A000071(n+1)]))` -/
def P18138805884776469922.Spec : Prop :=
  ∀ n, P18138805884776469922.a n = A028861 n

end A028861

/-! ## A028861.P17481121232128508099

`floor(tan(sqrt(A007598(n))))`
-/

namespace A028861.P17481121232128508099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (Real.sqrt (A007598 n : ℝ))⌋

end

end A028861.P17481121232128508099

namespace A028861

/-- `floor(tan(sqrt(A007598(n))))` -/
def P17481121232128508099.Spec : Prop :=
  ∀ n, P17481121232128508099.a n = A028861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17481121232128508099.correct : P17481121232128508099.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028861] [A028861.P17481121232128508099.a, A028861.P13692793023123417358.a] [A000045, A000045.P11838749114346432762.a, A007598, A007598.P12226372241189459830.a]

end A028861

/-! ## A028861.P11010084316499802657

`floor(tan(A039913(∑[n])))`
-/

namespace A028861.P11010084316499802657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (A039913 (∑ j ∈ Finset.range (n + 1), f1 j) : ℝ)⌋

end

end A028861.P11010084316499802657

namespace A028861

/-- `floor(tan(A039913(∑[n])))` -/
def P11010084316499802657.Spec : Prop :=
  ∀ n, P11010084316499802657.a n = A028861 n

end A028861

/-!
# A028862: [ sin(Fibonacci(n)) ].

The programs for A028862, the canonical program `A028862.P6686684322383971846` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028862 has offset 0).

The definition of A028862 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 481 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028862.P6686684322383971846

`floor(sin(A000045(n)))`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028862

/-- `floor(sin(A000045(n)))` -/
def P6686684322383971846.Spec : Prop :=
  ∀ n, P6686684322383971846.a n = A028862 n

theorem P6686684322383971846.correct : P6686684322383971846.Spec := by
  intro n
  simp only [A028862]

end A028862

/-! ## A028862.P10661328301108192621

`floor(sin(abs(A236191(n))))`
-/

namespace A028862.P10661328301108192621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (|A236191 n| : ℝ)⌋

end

end A028862.P10661328301108192621

namespace A028862

/-- `floor(sin(abs(A236191(n))))` -/
def P10661328301108192621.Spec : Prop :=
  ∀ n, P10661328301108192621.a n = A028862 n

end A028862

/-! ## A028862.P6072942181542189641

`floor(sin(A001611(n)-1))`
-/

namespace A028862.P6072942181542189641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (A001611 n - 1 : ℝ)⌋

end

end A028862.P6072942181542189641

namespace A028862

/-- `floor(sin(A001611(n)-1))` -/
def P6072942181542189641.Spec : Prop :=
  ∀ n, P6072942181542189641.a n = A028862 n

/-- Found by the tactic `unfold_references`. -/
theorem P6072942181542189641.correct : P6072942181542189641.Spec := by
  intro n
  simp only [A028862, Nat.add_sub_cancel, A028862.P6072942181542189641.a, A028862.P6686684322383971846.a, A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028862

/-! ## A028862.P5810101381880257104

`floor(sin(A103609(2*n)))`
-/

namespace A028862.P5810101381880257104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (A103609 (2 * n) : ℝ)⌋

end

end A028862.P5810101381880257104

namespace A028862

/-- `floor(sin(A103609(2*n)))` -/
def P5810101381880257104.Spec : Prop :=
  ∀ n, P5810101381880257104.a n = A028862 n

end A028862

/-! ## A028862.P5212386126267769788

`floor(sin(Δ[a(n-2)+a(n-1)]))` with `a(0)=1, a(1)=1`
-/

namespace A028862.P5212386126267769788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ)⌋

end

end A028862.P5212386126267769788

namespace A028862

/-- `floor(sin(Δ[a(n-2)+a(n-1)]))` -/
def P5212386126267769788.Spec : Prop :=
  ∀ n, P5212386126267769788.a n = A028862 n

end A028862

/-! ## A028862.P11016809233856221355

`floor(sin(Δ[A000071(n+1)]))`
-/

namespace A028862.P11016809233856221355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (f1 (n + 1) - f1 n : ℝ)⌋

end

end A028862.P11016809233856221355

namespace A028862

/-- `floor(sin(Δ[A000071(n+1)]))` -/
def P11016809233856221355.Spec : Prop :=
  ∀ n, P11016809233856221355.a n = A028862 n

end A028862

/-! ## A028862.P7118087189520308176

`-ceil(sin(Δ[-A000045(n+1)]))`
-/

namespace A028862.P7118087189520308176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A000045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌈Real.sin (f1 (n + 1) - f1 n : ℝ)⌉

end

end A028862.P7118087189520308176

namespace A028862

/-- `-ceil(sin(Δ[-A000045(n+1)]))` -/
def P7118087189520308176.Spec : Prop :=
  ∀ n, P7118087189520308176.a n = A028862 n

end A028862

/-! ## A028862.P14220579997485342560

`floor(sin(A000071(n+2)-A000071(n+1)))`
-/

namespace A028862.P14220579997485342560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (A000071 (n + 2) - A000071 (n + 1) : ℝ)⌋

end

end A028862.P14220579997485342560

namespace A028862

/-- `floor(sin(A000071(n+2)-A000071(n+1)))` -/
def P14220579997485342560.Spec : Prop :=
  ∀ n, P14220579997485342560.a n = A028862 n

end A028862

/-! ## A028862.P3013863535419592488

`floor(sin(A022087(n)/4))`
-/

namespace A028862.P3013863535419592488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin ((A022087 n : ℚ) / 4 : ℝ)⌋

end

end A028862.P3013863535419592488

namespace A028862

/-- `floor(sin(A022087(n)/4))` -/
def P3013863535419592488.Spec : Prop :=
  ∀ n, P3013863535419592488.a n = A028862 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3013863535419592488.correct : P3013863535419592488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028862] [A028862.P3013863535419592488.a, A028862.P6686684322383971846.a] [A000045, A000045.P11838749114346432762.a, A022087, A022087.P15759272974687768527.a]

end A028862

/-! ## A028862.P8428484546493663227

`floor(sin(sqrt(A007598(n))))`
-/

namespace A028862.P8428484546493663227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (Real.sqrt (A007598 n : ℝ))⌋

end

end A028862.P8428484546493663227

namespace A028862

/-- `floor(sin(sqrt(A007598(n))))` -/
def P8428484546493663227.Spec : Prop :=
  ∀ n, P8428484546493663227.a n = A028862 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8428484546493663227.correct : P8428484546493663227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028862] [A028862.P8428484546493663227.a, A028862.P6686684322383971846.a] [A000045, A000045.P11838749114346432762.a, A007598, A007598.P12226372241189459830.a]

end A028862

/-!
# A028863: [ cos(Fibonacci(n)) ].

The programs for A028863, the canonical program `A028863.P15688465033488288216` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028863 has offset 0).

The definition of A028863 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 481 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028863.P15688465033488288216

`floor(cos(Δ[a(n-2)-a(n-1)]))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028863

/-- `floor(cos(Δ[a(n-2)-a(n-1)]))` -/
def P15688465033488288216.Spec : Prop :=
  ∀ n, P15688465033488288216.a n = A028863 n

theorem P15688465033488288216.correct : P15688465033488288216.Spec := by
  intro n
  simp only [A028863]

end A028863

/-! ## A028863.P1304113363746692028

`floor(cos(A000045(n)))`
-/

namespace A028863.P1304113363746692028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (A000045 n : ℝ)⌋

end

end A028863.P1304113363746692028

namespace A028863

/-- `floor(cos(A000045(n)))` -/
def P1304113363746692028.Spec : Prop :=
  ∀ n, P1304113363746692028.a n = A028863 n

end A028863

/-! ## A028863.P9131608191402313700

`floor(cos(A236191(n)))`
-/

namespace A028863.P9131608191402313700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (A236191 n : ℝ)⌋

end

end A028863.P9131608191402313700

namespace A028863

/-- `floor(cos(A236191(n)))` -/
def P9131608191402313700.Spec : Prop :=
  ∀ n, P9131608191402313700.a n = A028863 n

end A028863

/-! ## A028863.P4744321255280667917

`floor(cos(A212804(n+1)))`
-/

namespace A028863.P4744321255280667917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (A212804 (n + 1) : ℝ)⌋

end

end A028863.P4744321255280667917

namespace A028863

/-- `floor(cos(A212804(n+1)))` -/
def P4744321255280667917.Spec : Prop :=
  ∀ n, P4744321255280667917.a n = A028863 n

end A028863

/-! ## A028863.P12574635281257911770

`floor(cos(1-A001611(n)))`
-/

namespace A028863.P12574635281257911770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (1 - A001611 n : ℝ)⌋

end

end A028863.P12574635281257911770

namespace A028863

/-- `floor(cos(1-A001611(n)))` -/
def P12574635281257911770.Spec : Prop :=
  ∀ n, P12574635281257911770.a n = A028863 n

end A028863

/-! ## A028863.P12533060941239398319

`floor(cos(Δ[A000071(n+1)]))`
-/

namespace A028863.P12533060941239398319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (f1 (n + 1) - f1 n : ℝ)⌋

end

end A028863.P12533060941239398319

namespace A028863

/-- `floor(cos(Δ[A000071(n+1)]))` -/
def P12533060941239398319.Spec : Prop :=
  ∀ n, P12533060941239398319.a n = A028863 n

end A028863

/-! ## A028863.P12999586876375472726

`floor(cos(Δ[A337879(3*n+2)]))`
-/

namespace A028863.P12999586876375472726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337879 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (f1 (n + 1) - f1 n : ℝ)⌋

end

end A028863.P12999586876375472726

namespace A028863

/-- `floor(cos(Δ[A337879(3*n+2)]))` -/
def P12999586876375472726.Spec : Prop :=
  ∀ n, P12999586876375472726.a n = A028863 n

end A028863

/-! ## A028863.P6709399110628223211

`floor(cos(A000108(n)-A263986(n)))`
-/

namespace A028863.P6709399110628223211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (A000108 n - A263986 n : ℝ)⌋

end

end A028863.P6709399110628223211

namespace A028863

/-- `floor(cos(A000108(n)-A263986(n)))` -/
def P6709399110628223211.Spec : Prop :=
  ∀ n, P6709399110628223211.a n = A028863 n

end A028863

/-! ## A028863.P2935169872073173498

`floor(cos(A028304(2*n)-A263986(n)))`
-/

namespace A028863.P2935169872073173498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (A028304 (2 * n) - A263986 n : ℝ)⌋

end

end A028863.P2935169872073173498

namespace A028863

/-- `floor(cos(A028304(2*n)-A263986(n)))` -/
def P2935169872073173498.Spec : Prop :=
  ∀ n, P2935169872073173498.a n = A028863 n

end A028863

/-! ## A028863.P7831789833559202154

`floor(cos(A126120(2*n)-A263986(n)))`
-/

namespace A028863.P7831789833559202154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (A126120 (2 * n) - A263986 n : ℝ)⌋

end

end A028863.P7831789833559202154

namespace A028863

/-- `floor(cos(A126120(2*n)-A263986(n)))` -/
def P7831789833559202154.Spec : Prop :=
  ∀ n, P7831789833559202154.a n = A028863 n

end A028863

/-! ## A028863.P16923511424196831282

`floor(cos(A000984(n)/(n+1)-A263986(n)))`
-/

namespace A028863.P16923511424196831282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos ((A000984 n : ℚ) / (n + 1 : ℚ) - (A263986 n : ℚ) : ℝ)⌋

end

end A028863.P16923511424196831282

namespace A028863

/-- `floor(cos(A000984(n)/(n+1)-A263986(n)))` -/
def P16923511424196831282.Spec : Prop :=
  ∀ n, P16923511424196831282.a n = A028863 n

end A028863

/-!
# A028864: Primes with digits in nondecreasing order.

The programs for A028864, the canonical program `A028864.P18287955602640008245` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028864 has offset 1).

The definition of A028864 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 461 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028864.P8416088545122323532

`p?[A009994(n+1)]`
-/

namespace A028864.P8416088545122323532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028864.P8416088545122323532

namespace A028864

/-- `p?[A009994(n+1)]` -/
def P8416088545122323532.Spec : Prop :=
  ∀ n, P8416088545122323532.a n = A028864 (n + 1)

end A028864

/-! ## A028864.P11427090292104746855

`p?[A032524(n+1)]`
-/

namespace A028864.P11427090292104746855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032524 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028864.P11427090292104746855

namespace A028864

/-- `p?[A032524(n+1)]` -/
def P11427090292104746855.Spec : Prop :=
  ∀ n, P11427090292104746855.a n = A028864 (n + 1)

end A028864

/-! ## A028864.P8236677458388726020

`p?[A190221(n+1)]`
-/

namespace A028864.P8236677458388726020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028864.P8236677458388726020

namespace A028864

/-- `p?[A190221(n+1)]` -/
def P8236677458388726020.Spec : Prop :=
  ∀ n, P8236677458388726020.a n = A028864 (n + 1)

end A028864

/-! ## A028864.P5767000511146593363

`p?[A381509(n+1)]`
-/

namespace A028864.P5767000511146593363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381509 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028864.P5767000511146593363

namespace A028864

/-- `p?[A381509(n+1)]` -/
def P5767000511146593363.Spec : Prop :=
  ∀ n, P5767000511146593363.a n = A028864 (n + 1)

end A028864

/-! ## A028864.P9101112867217530487

`p?[floor(floor((A052223(n+1)-1)/3)/3)]`
-/

namespace A028864.P9101112867217530487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(A052223 (n + 1) - 1 : ℚ) / 3⌋ : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028864.P9101112867217530487

namespace A028864

/-- `p?[floor(floor((A052223(n+1)-1)/3)/3)]` -/
def P9101112867217530487.Spec : Prop :=
  ∀ n, P9101112867217530487.a n = A028864 (n + 1)

end A028864

/-! ## A028864.P144670923271905835

`∩[A009994(n+1), A211654(n+1)]`
-/

namespace A028864.P144670923271905835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211654 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P144670923271905835

namespace A028864

/-- `∩[A009994(n+1), A211654(n+1)]` -/
def P144670923271905835.Spec : Prop :=
  ∀ n, (P144670923271905835.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P15524938554386568453

`∩[A211654(n+1), A381509(n+1)]`
-/

namespace A028864.P15524938554386568453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211654 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P15524938554386568453

namespace A028864

/-- `∩[A211654(n+1), A381509(n+1)]` -/
def P15524938554386568453.Spec : Prop :=
  ∀ n, (P15524938554386568453.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P11189983868102612552

`∩[A009994(n+1), A052085(n+1)]`
-/

namespace A028864.P11189983868102612552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P11189983868102612552

namespace A028864

/-- `∩[A009994(n+1), A052085(n+1)]` -/
def P11189983868102612552.Spec : Prop :=
  ∀ n, (P11189983868102612552.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P4244811051509489857

`∩[A052085(n+1), A381509(n+1)]`
-/

namespace A028864.P4244811051509489857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P4244811051509489857

namespace A028864

/-- `∩[A052085(n+1), A381509(n+1)]` -/
def P4244811051509489857.Spec : Prop :=
  ∀ n, (P4244811051509489857.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P18287955602640008245

`∩[A038618(n+1), A179239(n)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A028864

/-- `∩[A038618(n+1), A179239(n)]` -/
def P18287955602640008245.Spec : Prop :=
  ∀ n, (P18287955602640008245.a n : ℤ) = A028864 (n + 1)

theorem P18287955602640008245.correct : P18287955602640008245.Spec := by
  intro n
  simp only [A028864, Nat.add_sub_cancel]

end A028864

/-! ## A028864.P14016028190759264743

`∩[A009994(n+1), A038618(n+1)]`
-/

namespace A028864.P14016028190759264743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P14016028190759264743

namespace A028864

/-- `∩[A009994(n+1), A038618(n+1)]` -/
def P14016028190759264743.Spec : Prop :=
  ∀ n, (P14016028190759264743.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P660490206245805440

`∩[A032524(n+1), A038618(n+1)]`
-/

namespace A028864.P660490206245805440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P660490206245805440

namespace A028864

/-- `∩[A032524(n+1), A038618(n+1)]` -/
def P660490206245805440.Spec : Prop :=
  ∀ n, (P660490206245805440.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P2748949631563645528

`∩[A038618(n+1), A381509(n+1)]`
-/

namespace A028864.P2748949631563645528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P2748949631563645528

namespace A028864

/-- `∩[A038618(n+1), A381509(n+1)]` -/
def P2748949631563645528.Spec : Prop :=
  ∀ n, (P2748949631563645528.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P10843977741349768126

`∩[A009994(n+1), A040179(n+1)]`
-/

namespace A028864.P10843977741349768126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P10843977741349768126

namespace A028864

/-- `∩[A009994(n+1), A040179(n+1)]` -/
def P10843977741349768126.Spec : Prop :=
  ∀ n, (P10843977741349768126.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P5950884403114568020

`∩[A032524(n+1), A040179(n+1)]`
-/

namespace A028864.P5950884403114568020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040179 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P5950884403114568020

namespace A028864

/-- `∩[A032524(n+1), A040179(n+1)]` -/
def P5950884403114568020.Spec : Prop :=
  ∀ n, (P5950884403114568020.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P17769765755608354390

`∩[A040179(n+1), A381509(n+1)]`
-/

namespace A028864.P17769765755608354390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381509 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P17769765755608354390

namespace A028864

/-- `∩[A040179(n+1), A381509(n+1)]` -/
def P17769765755608354390.Spec : Prop :=
  ∀ n, (P17769765755608354390.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P7865045863925090730

`∩[A009994(n+1), A040177(n+1)]`
-/

namespace A028864.P7865045863925090730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040177 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P7865045863925090730

namespace A028864

/-- `∩[A009994(n+1), A040177(n+1)]` -/
def P7865045863925090730.Spec : Prop :=
  ∀ n, (P7865045863925090730.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P13683488380728613794

`∩[A009994(n+1), A040184(n+1)]`
-/

namespace A028864.P13683488380728613794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040184 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P13683488380728613794

namespace A028864

/-- `∩[A009994(n+1), A040184(n+1)]` -/
def P13683488380728613794.Spec : Prop :=
  ∀ n, (P13683488380728613794.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P18206921844923909418

`∩[A009994(n+1), A040986(n+1)]`
-/

namespace A028864.P18206921844923909418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P18206921844923909418

namespace A028864

/-- `∩[A009994(n+1), A040986(n+1)]` -/
def P18206921844923909418.Spec : Prop :=
  ∀ n, (P18206921844923909418.a n : ℤ) = A028864 (n + 1)

end A028864

/-! ## A028864.P17124601567463420277

`∩[A009994(n+1), A040990(n+1)]`
-/

namespace A028864.P17124601567463420277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040990 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028864.P17124601567463420277

namespace A028864

/-- `∩[A009994(n+1), A040990(n+1)]` -/
def P17124601567463420277.Spec : Prop :=
  ∀ n, (P17124601567463420277.a n : ℤ) = A028864 (n + 1)

end A028864

/-!
# A028865: Primes that when squared gives numbers with digits in nondecreasing order.

The programs for A028865, there is no canonical definition to state claims against.
-/

/-! ## A028865.P12628768562018696001

`sqrt(A028866(n+1))`
-/

namespace A028865.P12628768562018696001
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A028866 (n + 1) : ℝ)

end

end A028865.P12628768562018696001

/-! ## A028865.P13303265951343667848

`root(A028866(n+1), p?[A278522(n)])`
-/

namespace A028865.P13303265951343667848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278522 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A028866 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A028865.P13303265951343667848

/-! ## A028865.P1767490439383681521

`root(A028866(n+1), p?[A060953(n+1)])`
-/

namespace A028865.P1767490439383681521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060953 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A028866 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A028865.P1767490439383681521

/-! ## A028865.P3795587223332734126

`p?[A028819(n+1)]`
-/

namespace A028865.P3795587223332734126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028819 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028865.P3795587223332734126

/-!
# A028866: Squares of primes having digits in nondecreasing order.

The programs for A028866, there is no canonical definition to state claims against.
-/

/-! ## A028866.P17211198517952532427

`A028865(1+n)²`
-/

namespace A028866.P17211198517952532427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028865 (1 + n) ^ 2

end

end A028866.P17211198517952532427

/-! ## A028866.P4659311431271552733

`A028865(n+1)^2`
-/

namespace A028866.P4659311431271552733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028865 (n + 1) ^ 2

end

end A028866.P4659311431271552733

/-! ## A028866.P16916230917498820887

`A028865(1+n)*A028865(n+1)`
-/

namespace A028866.P16916230917498820887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028865 (1 + n) * A028865 (n + 1)

end

end A028866.P16916230917498820887

/-! ## A028866.P5094842379122781360

`p?[A028819(n+1)]²`
-/

namespace A028866.P5094842379122781360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028819 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2

end

end A028866.P5094842379122781360

/-! ## A028866.P5343045807157784076

`∩[A028820(n+1), A052043(n+1)]`
-/

namespace A028866.P5343045807157784076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028820 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052043 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028866.P5343045807157784076

/-!
# A028867: Primes with digits in nonincreasing order.

The programs for A028867, the canonical program `A028867.P8487174198516197309` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028867 has offset 1).

The definition of A028867 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 646 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028867.P753783314690592632

`p?[A028912(n)]`
-/

namespace A028867.P753783314690592632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028867.P753783314690592632

namespace A028867

/-- `p?[A028912(n)]` -/
def P753783314690592632.Spec : Prop :=
  ∀ n, P753783314690592632.a n = A028867 (n + 1)

end A028867

/-! ## A028867.P8487174198516197309

`p?[A009996(n+1)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A028867

/-- `p?[A009996(n+1)]` -/
def P8487174198516197309.Spec : Prop :=
  ∀ n, P8487174198516197309.a n = A028867 (n + 1)

theorem P8487174198516197309.correct : P8487174198516197309.Spec := by
  intro n
  simp only [A028867, Nat.add_sub_cancel]

end A028867

/-! ## A028867.P2446171699908843829

`p?[A190220(n+1)]`
-/

namespace A028867.P2446171699908843829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190220 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028867.P2446171699908843829

namespace A028867

/-- `p?[A190220(n+1)]` -/
def P2446171699908843829.Spec : Prop :=
  ∀ n, P2446171699908843829.a n = A028867 (n + 1)

end A028867

/-! ## A028867.P8014457319422372556

`∩[A211655(n+1), A028912(n)]`
-/

namespace A028867.P8014457319422372556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211655 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P8014457319422372556

namespace A028867

/-- `∩[A211655(n+1), A028912(n)]` -/
def P8014457319422372556.Spec : Prop :=
  ∀ n, (P8014457319422372556.a n : ℤ) = A028867 (n + 1)

end A028867

/-! ## A028867.P10589818177492901523

`∩[A009996(n+1), A211655(n+1)]`
-/

namespace A028867.P10589818177492901523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009996 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P10589818177492901523

namespace A028867

/-- `∩[A009996(n+1), A211655(n+1)]` -/
def P10589818177492901523.Spec : Prop :=
  ∀ n, (P10589818177492901523.a n : ℤ) = A028867 (n + 1)

end A028867

/-! ## A028867.P13933047568995263553

`∩[A190220(n+1), A211655(n+1)]`
-/

namespace A028867.P13933047568995263553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190220 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211655 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P13933047568995263553

namespace A028867

/-- `∩[A190220(n+1), A211655(n+1)]` -/
def P13933047568995263553.Spec : Prop :=
  ∀ n, (P13933047568995263553.a n : ℤ) = A028867 (n + 1)

end A028867

/-! ## A028867.P1000279923869349250

`∩[A211655(n+1), A387938(n+1)]`
-/

namespace A028867.P1000279923869349250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211655 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387938 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P1000279923869349250

namespace A028867

/-- `∩[A211655(n+1), A387938(n+1)]` -/
def P1000279923869349250.Spec : Prop :=
  ∀ n, (P1000279923869349250.a n : ℤ) = A028867 (n + 1)

end A028867

/-! ## A028867.P2625405378928755252

`record[A006530(A028911(n))]`
-/

namespace A028867.P2625405378928755252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A028911 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028867.P2625405378928755252

namespace A028867

/-- `record[A006530(A028911(n))]` -/
def P2625405378928755252.Spec : Prop :=
  ∀ n, P2625405378928755252.a n = A028867 (n + 1)

end A028867

/-! ## A028867.P11158230240876771460

`filter[A028912(n), A010051(#)]`
-/

namespace A028867.P11158230240876771460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A028867.P11158230240876771460

namespace A028867

/-- `filter[A028912(n), A010051(#)]` -/
def P11158230240876771460.Spec : Prop :=
  ∀ n, P11158230240876771460.a n = A028867 (n + 1)

end A028867

/-! ## A028867.P589245211196772880

`record[A006530(A190220(n+2))]`
-/

namespace A028867.P589245211196772880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A190220 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028867.P589245211196772880

namespace A028867

/-- `record[A006530(A190220(n+2))]` -/
def P589245211196772880.Spec : Prop :=
  ∀ n, P589245211196772880.a n = A028867 (n + 1)

end A028867

/-! ## A028867.P15694836888667228845

`record[A006530(A009996(n+3))]`
-/

namespace A028867.P15694836888667228845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A009996 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028867.P15694836888667228845

namespace A028867

/-- `record[A006530(A009996(n+3))]` -/
def P15694836888667228845.Spec : Prop :=
  ∀ n, P15694836888667228845.a n = A028867 (n + 1)

end A028867

/-! ## A028867.P4594878753564896985

`filter[A190220(n+1), A010051(#)]`
-/

namespace A028867.P4594878753564896985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190220 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A028867.P4594878753564896985

namespace A028867

/-- `filter[A190220(n+1), A010051(#)]` -/
def P4594878753564896985.Spec : Prop :=
  ∀ n, P4594878753564896985.a n = A028867 (n + 1)

end A028867

/-! ## A028867.P15141764725977531146

`filter[A009996(n+2), A010051(#)]`
-/

namespace A028867.P15141764725977531146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009996 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A028867.P15141764725977531146

namespace A028867

/-- `filter[A009996(n+2), A010051(#)]` -/
def P15141764725977531146.Spec : Prop :=
  ∀ n, P15141764725977531146.a n = A028867 (n + 1)

end A028867

/-! ## A028867.P11851860005836735844

`∩[A000040(n+1), A028912(n)]`
-/

namespace A028867.P11851860005836735844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P11851860005836735844

namespace A028867

/-- `∩[A000040(n+1), A028912(n)]` -/
def P11851860005836735844.Spec : Prop :=
  ∀ n, (P11851860005836735844.a n : ℤ) = A028867 (n + 1)

end A028867

/-! ## A028867.P10646697371712958736

`∩[A008578(n+1), A028912(n)]`
-/

namespace A028867.P10646697371712958736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P10646697371712958736

namespace A028867

/-- `∩[A008578(n+1), A028912(n)]` -/
def P10646697371712958736.Spec : Prop :=
  ∀ n, (P10646697371712958736.a n : ℤ) = A028867 (n + 1)

end A028867

/-! ## A028867.P8702613373093042035

`∩[A028912(n), A033946(n+1)]`
-/

namespace A028867.P8702613373093042035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P8702613373093042035

namespace A028867

/-- `∩[A028912(n), A033946(n+1)]` -/
def P8702613373093042035.Spec : Prop :=
  ∀ n, (P8702613373093042035.a n : ℤ) = A028867 (n + 1)

end A028867

/-! ## A028867.P12099137828066439757

`∩[A028912(n), A038618(n+1)]`
-/

namespace A028867.P12099137828066439757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P12099137828066439757

namespace A028867

/-- `∩[A028912(n), A038618(n+1)]` -/
def P12099137828066439757.Spec : Prop :=
  ∀ n, (P12099137828066439757.a n : ℤ) = A028867 (n + 1)

end A028867

/-! ## A028867.P12865862967357591681

`∩[A028912(n), A042986(n+1)]`
-/

namespace A028867.P12865862967357591681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P12865862967357591681

namespace A028867

/-- `∩[A028912(n), A042986(n+1)]` -/
def P12865862967357591681.Spec : Prop :=
  ∀ n, (P12865862967357591681.a n : ℤ) = A028867 (n + 1)

end A028867

/-! ## A028867.P17252528699633532494

`∩[A028912(n), A046022(n+1)]`
-/

namespace A028867.P17252528699633532494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P17252528699633532494

namespace A028867

/-- `∩[A028912(n), A046022(n+1)]` -/
def P17252528699633532494.Spec : Prop :=
  ∀ n, (P17252528699633532494.a n : ℤ) = A028867 (n + 1)

end A028867

/-! ## A028867.P9608702508144850321

`∩[A028912(n), A051948(n+1)]`
-/

namespace A028867.P9608702508144850321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028912 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028867.P9608702508144850321

namespace A028867

/-- `∩[A028912(n), A051948(n+1)]` -/
def P9608702508144850321.Spec : Prop :=
  ∀ n, (P9608702508144850321.a n : ℤ) = A028867 (n + 1)

end A028867

/-!
# A028870: Numbers k such that k^2 - 2 is prime.

The programs for A028870, there is no canonical definition to state claims against.
-/

/-! ## A028870.P5090459803638259901

`sqrt(2+A028871(n+1))`
-/

namespace A028870.P5090459803638259901
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (2 + A028871 (n + 1) : ℝ)

end

end A028870.P5090459803638259901

/-! ## A028870.P15135170407178494713

`A089623(1+n)+1`
-/

namespace A028870.P15135170407178494713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089623 (1 + n) + 1

end

end A028870.P15135170407178494713

/-! ## A028870.P2335900713454611870

`ceil(sqrt(A028871(1+n)))`
-/

namespace A028870.P2335900713454611870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A028871 (1 + n) : ℝ)⌉

end

end A028870.P2335900713454611870

/-! ## A028870.P2551294101436892275

`record[A308085(1+n)+1+n]`
-/

namespace A028870.P2551294101436892275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308085 (1 + n) + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028870.P2551294101436892275

/-! ## A028870.P10222528993354345321

`record[A308085(A006949(n))+A006949(n)]`
-/

namespace A028870.P10222528993354345321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308085 (A006949 n).toNat + A006949 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028870.P10222528993354345321

/-! ## A028870.P10672588545624195781

`record[A308085(A005378(n))+A005378(n)]`
-/

namespace A028870.P10672588545624195781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308085 (A005378 n).toNat + A005378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028870.P10672588545624195781

/-! ## A028870.P1031567147662310053

`record[sqrt(A164314(n+2)+2)]`
-/

namespace A028870.P1031567147662310053
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A164314 (n + 2) + 2 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028870.P1031567147662310053

/-! ## A028870.P4802325617717768879

`A020725(A089623(n+1))`
-/

namespace A028870.P4802325617717768879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A089623 (n + 1)).toNat

end

end A028870.P4802325617717768879

/-! ## A028870.P354530289394819245

`record[A308085(A008619(n))+A008619(n)]`
-/

namespace A028870.P354530289394819245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308085 (A008619 n).toNat + A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028870.P354530289394819245

/-! ## A028870.P15975172012570350291

`eq[n+1, A056895(2*n+1)]+2`
-/

namespace A028870.P15975172012570350291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056895 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A028870.P15975172012570350291

/-! ## A028870.P4013779406899265843

`ceil(sqrt(p?[n²-2]))`
-/

namespace A028870.P4013779406899265843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ)⌉

end

end A028870.P4013779406899265843

/-! ## A028870.P10008576013441029658

`sqrt(p?[n²-2]+2)`
-/

namespace A028870.P10008576013441029658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2 : ℝ)

end

end A028870.P10008576013441029658

/-! ## A028870.P13836716530814856856

`ceil(sqrt(or(2, p?[n*(n+2)-1])))`
-/

namespace A028870.P13836716530814856856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (n + 2) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (Int.lor 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) : ℝ)⌉

end

end A028870.P13836716530814856856

/-! ## A028870.P13407532530436591460

`sqrt(or(2, p?[n*(n+2)-1])+2)`
-/

namespace A028870.P13407532530436591460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (n + 2) : ℤ) - 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Int.lor 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) + 2 : ℝ)

end

end A028870.P13407532530436591460

/-! ## A028870.P6039634216344438873

`floor(sqrt(p?[abs(1-n*(n+2))]+3))`
-/

namespace A028870.P6039634216344438873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n * (n + 2) : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 3)

end

end A028870.P6039634216344438873

/-! ## A028870.P11839848005188978880

`ceil(sqrt(p?[∑[2*n]+n-1]+1))`
-/

namespace A028870.P11839848005188978880
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) + ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1 : ℝ)⌉

end

end A028870.P11839848005188978880

/-! ## A028870.P18436535966944103981

`round(sqrt(p?[A181106(n+1)]))`
-/

namespace A028870.P18436535966944103981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181106 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A028870.P18436535966944103981

/-!
# A028871: Primes of the form k^2 - 2.

The programs for A028871, there is no canonical definition to state claims against.
-/

/-! ## A028871.P2843741715652167930

`A028870(n+1)²-2`
-/

namespace A028871.P2843741715652167930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028870 (n + 1) ^ 2 - 2

end

end A028871.P2843741715652167930

/-! ## A028871.P7923907517884425883

`(A089623(1+n)+1)²-2`
-/

namespace A028871.P7923907517884425883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A089623 (1 + n) + 1) ^ 2 - 2

end

end A028871.P7923907517884425883

/-! ## A028871.P12960027742575251380

`record[A164314(n+2)]`
-/

namespace A028871.P12960027742575251380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164314 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028871.P12960027742575251380

/-! ## A028871.P6799543168145934849

`record[or(2, A059772(n+2))]`
-/

namespace A028871.P6799543168145934849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A059772 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028871.P6799543168145934849

/-! ## A028871.P3422253945705673253

`A008865(A028870(n+1))`
-/

namespace A028871.P3422253945705673253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008865 (A028870 (n + 1)).toNat

end

end A028871.P3422253945705673253

/-! ## A028871.P13384691620967348048

`A000290(A089623(n+1)+1)-2`
-/

namespace A028871.P13384691620967348048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A089623 (n + 1) + 1).toNat - 2

end

end A028871.P13384691620967348048

/-! ## A028871.P18393567457648086757

`∩[A008865(n+1), A099228(n+1)]`
-/

namespace A028871.P18393567457648086757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099228 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P18393567457648086757

/-! ## A028871.P4803477648107987284

`∩[A008865(n+1), A113425(n+1)]`
-/

namespace A028871.P4803477648107987284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113425 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P4803477648107987284

/-! ## A028871.P9965643153920243828

`∩[A008865(n+1), A179273(n+1)]`
-/

namespace A028871.P9965643153920243828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P9965643153920243828

/-! ## A028871.P4095219390388181823

`∩[A113425(n+1), A179273(n+1)]`
-/

namespace A028871.P4095219390388181823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113425 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P4095219390388181823

/-! ## A028871.P2274509769165832460

`∩[A008865(n+1), A344990(n+1)]`
-/

namespace A028871.P2274509769165832460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344990 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P2274509769165832460

/-! ## A028871.P18367866387360208156

`2*A000096(A089623(n+1))-A028870(n+1)`
-/

namespace A028871.P18367866387360208156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000096 (A089623 (n + 1)).toNat - A028870 (n + 1)

end

end A028871.P18367866387360208156

/-! ## A028871.P558737616962032087

`∩[A008865(n+1), A094786(n+1)]`
-/

namespace A028871.P558737616962032087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008865 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P558737616962032087

/-! ## A028871.P17505791563976861859

`∩[A057897(n+1), A094786(n+1)]`
-/

namespace A028871.P17505791563976861859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057897 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P17505791563976861859

/-! ## A028871.P12453647501233852236

`∩[A094786(n+1), A099228(n+1)]`
-/

namespace A028871.P12453647501233852236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094786 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099228 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P12453647501233852236

/-! ## A028871.P11210361904394828153

`∩[A094786(n+1), A113425(n+1)]`
-/

namespace A028871.P11210361904394828153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094786 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113425 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P11210361904394828153

/-! ## A028871.P9493610209802261998

`∩[A094786(n+1), A179273(n+1)]`
-/

namespace A028871.P9493610209802261998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094786 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P9493610209802261998

/-! ## A028871.P2919106639067226352

`∩[A094786(n+1), A344990(n+1)]`
-/

namespace A028871.P2919106639067226352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094786 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344990 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P2919106639067226352

/-! ## A028871.P15841065718595308683

`∩[A014616(n+1), A094786(n+1)]`
-/

namespace A028871.P15841065718595308683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014616 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P15841065718595308683

/-! ## A028871.P15658805957445918816

`∩[A014616(n+1), A099228(n+1)]`
-/

namespace A028871.P15658805957445918816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014616 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099228 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028871.P15658805957445918816

/-! ## A028871.P484534770140570639

`p?[n²-2]`
-/

namespace A028871.P484534770140570639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028871.P484534770140570639

/-!
# A028872: a(n) = n^2 - 3.

The programs for A028872, the canonical program `A028872.P167608689240179094` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028872 has offset 2).

The definition of A028872 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+2)²-3` (program `A028872.P167608689240179094`, by `A028872.P167608689240179094.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028872.P167608689240179094

`(n+2)²-3`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028872

/-- `(n+2)²-3` -/
def P167608689240179094.Spec : Prop :=
  ∀ n, P167608689240179094.a n = A028872 (n + 2)

theorem P167608689240179094.correct : P167608689240179094.Spec := by
  intro n
  simp only [A028872, Nat.add_sub_cancel]

end A028872

/-! ## A028872.P5742524108644346397

`ogf((1+3x-2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A028872.P5742524108644346397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -2] [1, -3, 3, -1] n

end

end A028872.P5742524108644346397

namespace A028872

/-- `ogf((1+3x-2x^2)/(1-3x+3x^2-x^3))` -/
def P5742524108644346397.Spec : Prop :=
  ∀ n, P5742524108644346397.a n = A028872 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P5742524108644346397.correct : P5742524108644346397.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028872, Nat.add_sub_cancel, A028872.P5742524108644346397.a, A028872.P167608689240179094.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A028872

/-! ## A028872.P12155014035532824148

`a(n-1)+2*(n+2)-1` with `a(0)=1`
-/

namespace A028872.P12155014035532824148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (2 * (n + 2) : ℤ) - 1

end

end A028872.P12155014035532824148

namespace A028872

/-- `a(n-1)+2*(n+2)-1` -/
def P12155014035532824148.Spec : Prop :=
  ∀ n, P12155014035532824148.a n = A028872 (n + 2)

/-- Found by the tactic `induction_first_order`. -/
theorem P12155014035532824148.correct : P12155014035532824148.Spec := by
  intro n
  induction n with
  | zero => simp [A028872, A028872.P12155014035532824148.a, A028872.P167608689240179094.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028872, Nat.add_sub_cancel, A028872.P12155014035532824148.a, A028872.P167608689240179094.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028872

/-! ## A028872.P5814290455886735846

`record[(2-n)²-3]`
-/

namespace A028872.P5814290455886735846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (n : ℤ)) ^ 2 - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028872.P5814290455886735846

namespace A028872

/-- `record[(2-n)²-3]` -/
def P5814290455886735846.Spec : Prop :=
  ∀ n, P5814290455886735846.a n = A028872 (n + 2)

end A028872

/-! ## A028872.P696113330143445191

`abs(xor((n+4)*n, -1))`
-/

namespace A028872.P696113330143445191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor ((n + 4) * n : ℤ) (-1)|

end

end A028872.P696113330143445191

namespace A028872

/-- `abs(xor((n+4)*n, -1))` -/
def P696113330143445191.Spec : Prop :=
  ∀ n, P696113330143445191.a n = A028872 (n + 2)

end A028872

/-! ## A028872.P6068894004409845248

`∑[2+a(n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A028872.P6068894004409845248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  2 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028872.P6068894004409845248

namespace A028872

/-- `∑[2+a(n-1)]` -/
def P6068894004409845248.Spec : Prop :=
  ∀ n, (P6068894004409845248.a n : ℤ) = A028872 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P6068894004409845248.correct : P6068894004409845248.Spec := by
  sequence_tactic Tactics.keepers_merged [A028872] [A028872.P6068894004409845248.f1, A028872.P6068894004409845248.a, A028872.P167608689240179094.a] []

end A028872

/-! ## A028872.P5776448803677711663

`-xor((4+n)*n, -1)`
-/

namespace A028872.P5776448803677711663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ((4 + n) * n : ℤ) (-1)

end

end A028872.P5776448803677711663

namespace A028872

/-- `-xor((4+n)*n, -1)` -/
def P5776448803677711663.Spec : Prop :=
  ∀ n, P5776448803677711663.a n = A028872 (n + 2)

end A028872

/-! ## A028872.P13997673812206598275

`∑[ogf((1+3x-2x^2)/(1-2x+x^2))]`
-/

namespace A028872.P13997673812206598275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -2] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028872.P13997673812206598275

namespace A028872

/-- `∑[ogf((1+3x-2x^2)/(1-2x+x^2))]` -/
def P13997673812206598275.Spec : Prop :=
  ∀ n, P13997673812206598275.a n = A028872 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P13997673812206598275.correct : P13997673812206598275.Spec := by
  sequence_tactic Tactics.keepers_merged [A028872] [A028872.P13997673812206598275.f1, A028872.P13997673812206598275.a, A028872.P167608689240179094.a] []

end A028872

/-! ## A028872.P5901258614467476550

`((n+3)^4)%(n+4)²`
-/

namespace A028872.P5901258614467476550
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) ^ 4 % (n + 4) ^ 2

end

end A028872.P5901258614467476550

namespace A028872

/-- `((n+3)^4)%(n+4)²` -/
def P5901258614467476550.Spec : Prop :=
  ∀ n, (P5901258614467476550.a n : ℤ) = A028872 (n + 2)

end A028872

/-! ## A028872.P6086578290136633718

`abs(xor(-1, (n+2)²)+4)`
-/

namespace A028872.P6086578290136633718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (-1) ((n + 2) ^ 2 : ℤ) + 4|

end

end A028872.P6086578290136633718

namespace A028872

/-- `abs(xor(-1, (n+2)²)+4)` -/
def P6086578290136633718.Spec : Prop :=
  ∀ n, P6086578290136633718.a n = A028872 (n + 2)

end A028872

/-! ## A028872.P3846250490507302277

`-(xor(-1, (n+2)²)+4)`
-/

namespace A028872.P3846250490507302277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Int.xor (-1) ((n + 2) ^ 2 : ℤ) + 4)

end

end A028872.P3846250490507302277

namespace A028872

/-- `-(xor(-1, (n+2)²)+4)` -/
def P3846250490507302277.Spec : Prop :=
  ∀ n, P3846250490507302277.a n = A028872 (n + 2)

end A028872

/-! ## A028872.P12271469073819648518

`-or(2, ∑[-(2*n+3)])`
-/

namespace A028872.P12271469073819648518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(2 * n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A028872.P12271469073819648518

namespace A028872

/-- `-or(2, ∑[-(2*n+3)])` -/
def P12271469073819648518.Spec : Prop :=
  ∀ n, P12271469073819648518.a n = A028872 (n + 2)

end A028872

/-! ## A028872.P14751966329540367086

`∑[∪[2*n+5, 5^n]]`
-/

namespace A028872.P14751966329540367086
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 5

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028872.P14751966329540367086

namespace A028872

/-- `∑[∪[2*n+5, 5^n]]` -/
def P14751966329540367086.Spec : Prop :=
  ∀ n, (P14751966329540367086.a n : ℤ) = A028872 (n + 2)

end A028872

/-! ## A028872.P5243902183190003835

`∑[record[gcd(2, n+1)²+n]]`
-/

namespace A028872.P5243902183190003835
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1) ^ 2 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028872.P5243902183190003835

namespace A028872

/-- `∑[record[gcd(2, n+1)²+n]]` -/
def P5243902183190003835.Spec : Prop :=
  ∀ n, (P5243902183190003835.a n : ℤ) = A028872 (n + 2)

end A028872

/-! ## A028872.P17907405336374998694

`∑[comp[∪[2*n, ∏[n+3]]]]`
-/

namespace A028872.P17907405336374998694
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = x) ∨ ∃ j, f4 j = x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028872.P17907405336374998694

namespace A028872

/-- `∑[comp[∪[2*n, ∏[n+3]]]]` -/
def P17907405336374998694.Spec : Prop :=
  ∀ n, (P17907405336374998694.a n : ℤ) = A028872 (n + 2)

end A028872

/-! ## A028872.P2767246572590797357

`a(n-1)+2*n+3` with `a(0)=1`
-/

namespace A028872.P2767246572590797357
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (2 * n + 3)

end

end A028872.P2767246572590797357

namespace A028872

/-- `a(n-1)+2*n+3` -/
def P2767246572590797357.Spec : Prop :=
  ∀ n, (P2767246572590797357.a n : ℤ) = A028872 (n + 2)

/-- Found by the tactic `induction_first_order`. -/
theorem P2767246572590797357.correct : P2767246572590797357.Spec := by
  intro n
  induction n with
  | zero => simp [A028872, A028872.P2767246572590797357.a, A028872.P167608689240179094.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028872, Nat.add_sub_cancel, A028872.P2767246572590797357.a, A028872.P167608689240179094.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028872

/-! ## A028872.P12723683710594252335

`abs(or(2, -((n+1)*(n+3))))`
-/

namespace A028872.P12723683710594252335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 2 (-((n + 1) * (n + 3) : ℤ))|

end

end A028872.P12723683710594252335

namespace A028872

/-- `abs(or(2, -((n+1)*(n+3))))` -/
def P12723683710594252335.Spec : Prop :=
  ∀ n, P12723683710594252335.a n = A028872 (n + 2)

end A028872

/-! ## A028872.P6648750270239056397

`abs(2-record[(n-1)*(n-3)])`
-/

namespace A028872.P6648750270239056397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((n : ℤ) - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A028872.P6648750270239056397

namespace A028872

/-- `abs(2-record[(n-1)*(n-3)])` -/
def P6648750270239056397.Spec : Prop :=
  ∀ n, P6648750270239056397.a n = A028872 (n + 2)

end A028872

/-! ## A028872.P14713720778387091596

`floor((n+1)*(n+3-acot(n)))`
-/

namespace A028872.P14713720778387091596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * ((n + 3 : ℝ) - SequenceMachineLib.acot (n : ℝ))⌋

end

end A028872.P14713720778387091596

namespace A028872

/-- `floor((n+1)*(n+3-acot(n)))` -/
def P14713720778387091596.Spec : Prop :=
  ∀ n, P14713720778387091596.a n = A028872 (n + 2)

end A028872

/-! ## A028872.P12929316142350492558

`floor((n+1)/acot(n+3)-ϕ)`
-/

namespace A028872.P12929316142350492558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / SequenceMachineLib.acot (n + 3 : ℝ) - Real.goldenRatio⌋

end

end A028872.P12929316142350492558

namespace A028872

/-- `floor((n+1)/acot(n+3)-ϕ)` -/
def P12929316142350492558.Spec : Prop :=
  ∀ n, P12929316142350492558.a n = A028872 (n + 2)

end A028872

/-!
# A028873: Numbers k such that k^2 - 3 is prime.

The programs for A028873, there is no canonical definition to state claims against.
-/

/-! ## A028873.P6363870938968291667

`sqrt(A028874(n+1)+3)`
-/

namespace A028873.P6363870938968291667
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A028874 (n + 1) + 3 : ℝ)

end

end A028873.P6363870938968291667

/-! ## A028873.P516079674893505079

`A162860(1+n)+2`
-/

namespace A028873.P516079674893505079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162860 (1 + n) + 2

end

end A028873.P516079674893505079

/-! ## A028873.P16400919273809933445

`2*A083022(n+1)`
-/

namespace A028873.P16400919273809933445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A083022 (n + 1)

end

end A028873.P16400919273809933445

/-! ## A028873.P7513943857581791153

`ceil(sqrt(A028874(n+1)))`
-/

namespace A028873.P7513943857581791153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A028874 (n + 1) : ℝ)⌉

end

end A028873.P7513943857581791153

/-! ## A028873.P3351768682445256143

`A083022(A000027(n+1))+A083022(n+1)`
-/

namespace A028873.P3351768682445256143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083022 (A000027 (n + 1)).toNat + A083022 (n + 1)

end

end A028873.P3351768682445256143

/-! ## A028873.P7548132190843812553

`A083022(gcd(n+1, A219209(n+1)))+A083022(n+1)`
-/

namespace A028873.P7548132190843812553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083022 (Int.gcd (n + 1 : ℤ) (A219209 (n + 1))) + A083022 (n + 1)

end

end A028873.P7548132190843812553

/-! ## A028873.P3837174018583948523

`A004277(A083022(n+1))`
-/

namespace A028873.P3837174018583948523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A083022 (n + 1)).toNat

end

end A028873.P3837174018583948523

/-! ## A028873.P13514259667701097927

`A004275(A083022(n+1)+1)`
-/

namespace A028873.P13514259667701097927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A083022 (n + 1) + 1).toNat

end

end A028873.P13514259667701097927

/-! ## A028873.P2066671915883998389

`A005843(A083022(1-(n-A005843(n))))`
-/

namespace A028873.P2066671915883998389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A083022 (1 - ((n : ℤ) - A005843 n)).toNat).toNat

end

end A028873.P2066671915883998389

/-! ## A028873.P2397794548267598615

`A009056(A162860(n+1))`
-/

namespace A028873.P2397794548267598615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (A162860 (n + 1)).toNat

end

end A028873.P2397794548267598615

/-! ## A028873.P7714539975729647897

`ceil(sqrt(p?[n²-3]))`
-/

namespace A028873.P7714539975729647897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ)⌉

end

end A028873.P7714539975729647897

/-! ## A028873.P13790894934964964803

`round(sqrt(p?[n²-3]))`
-/

namespace A028873.P13790894934964964803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A028873.P13790894934964964803

/-! ## A028873.P12345798160632950698

`sqrt(p?[n²-3]+3)`
-/

namespace A028873.P12345798160632950698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 3

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 3 : ℝ)

end

end A028873.P12345798160632950698

/-! ## A028873.P12870583021358228074

`ceil(sqrt(p?[(n+2)*(n-2)+1]+2))`
-/

namespace A028873.P12870583021358228074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * ((n : ℤ) - 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2 : ℝ)⌉

end

end A028873.P12870583021358228074

/-!
# A028874: Primes of form k^2 - 3.

The programs for A028874, there is no canonical definition to state claims against.
-/

/-! ## A028874.P7935375394448893096

`A028873(n+1)²-3`
-/

namespace A028874.P7935375394448893096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028873 (n + 1) ^ 2 - 3

end

end A028874.P7935375394448893096

/-! ## A028874.P10926174108740024065

`(2*A083022(n+1))²-3`
-/

namespace A028874.P10926174108740024065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A083022 (n + 1)) ^ 2 - 3

end

end A028874.P10926174108740024065

/-! ## A028874.P3654539667650409367

`A082109(A083022(1+n)-1)`
-/

namespace A028874.P3654539667650409367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082109 (A083022 (1 + n) - 1).toNat

end

end A028874.P3654539667650409367

/-! ## A028874.P17340192869960725325

`∩[(n+2)²-3, A053001(n+3)]`
-/

namespace A028874.P17340192869960725325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 : ℤ) - 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053001 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P17340192869960725325

/-! ## A028874.P2446099823059488562

`A028872(A028873(n+1))`
-/

namespace A028874.P2446099823059488562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028872 (A028873 (n + 1)).toNat

end

end A028874.P2446099823059488562

/-! ## A028874.P5972230628591738897

`A245906(A162860(n+1))`
-/

namespace A028874.P5972230628591738897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245906 (A162860 (n + 1)).toNat

end

end A028874.P5972230628591738897

/-! ## A028874.P10616489912632595423

`∩[A053001(n+2), A082109(n)]`
-/

namespace A028874.P10616489912632595423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053001 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082109 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P10616489912632595423

/-! ## A028874.P14854576849783095219

`∩[A053001(n+2), A267874(n)]`
-/

namespace A028874.P14854576849783095219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053001 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267874 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P14854576849783095219

/-! ## A028874.P5329758417275185260

`A053001(A028873(2*n+1-n))`
-/

namespace A028874.P5329758417275185260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053001 (A028873 (2 * n + 1 - n)).toNat

end

end A028874.P5329758417275185260

/-! ## A028874.P15403723698810540587

`∩[A053001(n+2), A123968(n+1)]`
-/

namespace A028874.P15403723698810540587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053001 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123968 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P15403723698810540587

/-! ## A028874.P999374653712184027

`∩[A053001(n+2), A245906(n+1)]`
-/

namespace A028874.P999374653712184027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053001 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245906 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P999374653712184027

/-! ## A028874.P9509237320121517911

`∩[A053001(n+2), A292116(n+1)]`
-/

namespace A028874.P9509237320121517911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053001 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292116 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P9509237320121517911

/-! ## A028874.P9027318977116388695

`∩[A379154(n+1), A082109(n)]`
-/

namespace A028874.P9027318977116388695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379154 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082109 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P9027318977116388695

/-! ## A028874.P5861758733823501845

`∩[A379154(n+1), A267874(n)]`
-/

namespace A028874.P5861758733823501845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379154 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267874 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P5861758733823501845

/-! ## A028874.P392503042773819589

`∩[A123968(n+1), A379154(n+1)]`
-/

namespace A028874.P392503042773819589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123968 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379154 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P392503042773819589

/-! ## A028874.P9174010487489875493

`∩[A245906(n+1), A379154(n+1)]`
-/

namespace A028874.P9174010487489875493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245906 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379154 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P9174010487489875493

/-! ## A028874.P5420317845404763062

`∩[A292116(n+1), A379154(n+1)]`
-/

namespace A028874.P5420317845404763062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379154 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P5420317845404763062

/-! ## A028874.P4882783829625817263

`∩[A028872(n+2), A379154(n+1)]`
-/

namespace A028874.P4882783829625817263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028872 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379154 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P4882783829625817263

/-! ## A028874.P17956627607633983800

`∩[A079524(n), A379154(n+1)]`
-/

namespace A028874.P17956627607633983800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079524 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379154 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P17956627607633983800

/-! ## A028874.P3120547412909538768

`∩[A053001(n+2), A079524(n)]`
-/

namespace A028874.P3120547412909538768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053001 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079524 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028874.P3120547412909538768

/-! ## A028874.P2857140856340855043

`p?[n²-3]`
-/

namespace A028874.P2857140856340855043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028874.P2857140856340855043

/-!
# A028875: a(n) = n^2 - 5.

The programs for A028875, the canonical program `A028875.P8156869436290036666` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028875 has offset 0).

The definition of A028875 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²-5` (program `A028875.P8156869436290036666`, by `A028875.P8156869436290036666.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028875.P8156869436290036666

`n²-5`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028875

/-- `n²-5` -/
def P8156869436290036666.Spec : Prop :=
  ∀ n, P8156869436290036666.a n = A028875 n

theorem P8156869436290036666.correct : P8156869436290036666.Spec := by
  intro n
  simp only [A028875]

end A028875

/-!
# A028876: Numbers k such that k^2 - 5 is prime.

The programs for A028876, there is no canonical definition to state claims against.
-/

/-! ## A028876.P7353322502440048634

`2*A352804(1+n)`
-/

namespace A028876.P7353322502440048634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A352804 (1 + n)

end

end A028876.P7353322502440048634

/-! ## A028876.P9649790738237184195

`ceil(sqrt(A028877(1+n)))`
-/

namespace A028876.P9649790738237184195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A028877 (1 + n) : ℝ)⌉

end

end A028876.P9649790738237184195

/-! ## A028876.P12076215111618495174

`sqrt(A028877(n+1)+5)`
-/

namespace A028876.P12076215111618495174
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A028877 (n + 1) + 5 : ℝ)

end

end A028876.P12076215111618495174

/-! ## A028876.P7135695853214547978

`2/A352804(n+1)^(-1)`
-/

namespace A028876.P7135695853214547978
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A352804 (n + 1) : ℚ) ^ (-1 : ℤ)

end

end A028876.P7135695853214547978

/-! ## A028876.P1674664791343260532

`A352804(A000027(n+1))+A352804(n+1)`
-/

namespace A028876.P1674664791343260532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352804 (A000027 (n + 1)).toNat + A352804 (n + 1)

end

end A028876.P1674664791343260532

/-! ## A028876.P9913005662350437009

`A004277(A352804(n+1))`
-/

namespace A028876.P9913005662350437009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A352804 (n + 1)).toNat

end

end A028876.P9913005662350437009

/-! ## A028876.P10886217184702489862

`A014681(floor(root(A028877(n+1), 2)))`
-/

namespace A028876.P10886217184702489862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 ⌊(A028877 (n + 1) : ℝ) ^ (1 / (2 : ℝ))⌋.toNat

end

end A028876.P10886217184702489862

/-! ## A028876.P13008884609043347193

`ceil(sqrt(p?[n²-5]))`
-/

namespace A028876.P13008884609043347193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ)⌉

end

end A028876.P13008884609043347193

/-! ## A028876.P1661250274235747602

`sqrt(p?[n²-5]+5)`
-/

namespace A028876.P1661250274235747602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 5

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 5 : ℝ)

end

end A028876.P1661250274235747602

/-! ## A028876.P12916133723055160415

`ceil(root(p?[n²-5], 2))`
-/

namespace A028876.P12916133723055160415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ) ^ (1 / (2 : ℝ))⌉

end

end A028876.P12916133723055160415

/-! ## A028876.P9444002304028828578

`floor(sqrt(p?[n*n%a(n-1)-5]+5))` with `a(0)=1`
-/

namespace A028876.P9444002304028828578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  (n : ℤ) * Int.tmod (n : ℤ) (f1 (n - 1)) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 5)

end

end A028876.P9444002304028828578

/-!
# A028877: Primes of form k^2 - 5.

The programs for A028877, there is no canonical definition to state claims against.
-/

/-! ## A028877.P4662937270778545237

`A028875(A028876(n+1))`
-/

namespace A028877.P4662937270778545237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028875 (A028876 (n + 1)).toNat

end

end A028877.P4662937270778545237

/-! ## A028877.P6903048855379262107

`A028876(1+n)²-5`
-/

namespace A028877.P6903048855379262107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028876 (1 + n) ^ 2 - 5

end

end A028877.P6903048855379262107

/-! ## A028877.P15755973105425760455

`(2*A352804(1+n))²-5`
-/

namespace A028877.P15755973105425760455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A352804 (1 + n)) ^ 2 - 5

end

end A028877.P15755973105425760455

/-! ## A028877.P10142369269143086142

`record[A363347(n+3)]`
-/

namespace A028877.P10142369269143086142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363347 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028877.P10142369269143086142

/-! ## A028877.P6402368303023554899

`A363347(A028876(n+1)-1)`
-/

namespace A028877.P6402368303023554899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363347 (A028876 (n + 1) - 1).toNat

end

end A028877.P6402368303023554899

/-! ## A028877.P486134632306118353

`p?[n²-5]`
-/

namespace A028877.P486134632306118353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028877.P486134632306118353

/-! ## A028877.P944698428149628158

`or(1, p?[n^2-5])`
-/

namespace A028877.P944698428149628158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A028877.P944698428149628158

/-! ## A028877.P9924416834188163043

`record[p?[A229525(n+1)]]`
-/

namespace A028877.P9924416834188163043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229525 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028877.P9924416834188163043

/-! ## A028877.P16743095390977564520

`∩[A122869(n+1), A028875(n)]`
-/

namespace A028877.P16743095390977564520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122869 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028875 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028877.P16743095390977564520

/-! ## A028877.P950209594828168911

`∩[A028875(n), A053032(n+1)]`
-/

namespace A028877.P950209594828168911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028875 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053032 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028877.P950209594828168911

/-!
# A028878: a(n) = (n+3)^2 - 6.

The programs for A028878, the canonical program `A028878.P2945989185203519759` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028878 has offset 0).

The definition of A028878 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+3)²-6` (program `A028878.P2945989185203519759`, by `A028878.P2945989185203519759.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028878.P2945989185203519759

`(n+3)²-6`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028878

/-- `(n+3)²-6` -/
def P2945989185203519759.Spec : Prop :=
  ∀ n, P2945989185203519759.a n = A028878 n

theorem P2945989185203519759.correct : P2945989185203519759.Spec := by
  intro n
  simp only [A028878]

end A028878

/-! ## A028878.P8341880069941377749

`ogf((3+x-2x^2)/(1-3x+3x^2-x^3))`
-/

namespace A028878.P8341880069941377749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1, -2] [1, -3, 3, -1] n

end

end A028878.P8341880069941377749

namespace A028878

/-- `ogf((3+x-2x^2)/(1-3x+3x^2-x^3))` -/
def P8341880069941377749.Spec : Prop :=
  ∀ n, P8341880069941377749.a n = A028878 n

/-- Found by the tactic `generating_function`. -/
theorem P8341880069941377749.correct : P8341880069941377749.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028878, Nat.add_sub_cancel, A028878.P8341880069941377749.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A028878

/-! ## A028878.P753893457296850561

`a(n-1)+2*n+5` with `a(0)=3`
-/

namespace A028878.P753893457296850561
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + 2 * n + 5

end

end A028878.P753893457296850561

namespace A028878

/-- `a(n-1)+2*n+5` -/
def P753893457296850561.Spec : Prop :=
  ∀ n, (P753893457296850561.a n : ℤ) = A028878 n

/-- Found by the tactic `induction_first_order`. -/
theorem P753893457296850561.correct : P753893457296850561.Spec := by
  intro n
  induction n with
  | zero => simp [A028878, A028878.P753893457296850561.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028878, Nat.add_sub_cancel, A028878.P753893457296850561.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028878

/-! ## A028878.P504732219974513922

`record[(3-n)²-6]`
-/

namespace A028878.P504732219974513922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (n : ℤ)) ^ 2 - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028878.P504732219974513922

namespace A028878

/-- `record[(3-n)²-6]` -/
def P504732219974513922.Spec : Prop :=
  ∀ n, P504732219974513922.a n = A028878 n

end A028878

/-! ## A028878.P4355184617618599397

`∑[2+a(n-1)]` with `a(0)=3, a(1)=7`
-/

namespace A028878.P4355184617618599397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 7] fun n f1 =>
  2 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028878.P4355184617618599397

namespace A028878

/-- `∑[2+a(n-1)]` -/
def P4355184617618599397.Spec : Prop :=
  ∀ n, (P4355184617618599397.a n : ℤ) = A028878 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4355184617618599397.correct : P4355184617618599397.Spec := by
  sequence_tactic Tactics.keepers_merged [A028878] [A028878.P4355184617618599397.f1, A028878.P4355184617618599397.a, A028878.P2945989185203519759.a] []

end A028878

/-! ## A028878.P15812394466615408532

`or(2, (n+6)*n+1)`
-/

namespace A028878.P15812394466615408532
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 ((n + 6) * n + 1)

end

end A028878.P15812394466615408532

namespace A028878

/-- `or(2, (n+6)*n+1)` -/
def P15812394466615408532.Spec : Prop :=
  ∀ n, (P15812394466615408532.a n : ℤ) = A028878 n

end A028878

/-! ## A028878.P12181967538088207346

`xor(2, n*(n+6)+1)`
-/

namespace A028878.P12181967538088207346
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (n * (n + 6) + 1)

end

end A028878.P12181967538088207346

namespace A028878

/-- `xor(2, n*(n+6)+1)` -/
def P12181967538088207346.Spec : Prop :=
  ∀ n, (P12181967538088207346.a n : ℤ) = A028878 n

end A028878

/-! ## A028878.P12971221025871902161

`∑[ogf((3+x-2x^2)/(1-2x+x^2))]`
-/

namespace A028878.P12971221025871902161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1, -2] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028878.P12971221025871902161

namespace A028878

/-- `∑[ogf((3+x-2x^2)/(1-2x+x^2))]` -/
def P12971221025871902161.Spec : Prop :=
  ∀ n, P12971221025871902161.a n = A028878 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12971221025871902161.correct : P12971221025871902161.Spec := by
  sequence_tactic Tactics.keepers_merged [A028878] [A028878.P12971221025871902161.f1, A028878.P12971221025871902161.a, A028878.P2945989185203519759.a] []

end A028878

/-! ## A028878.P13005490356609609628

`∑[(n+1)*2%(n+2)+3]`
-/

namespace A028878.P13005490356609609628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (2 % (n + 2)) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028878.P13005490356609609628

namespace A028878

/-- `∑[(n+1)*2%(n+2)+3]` -/
def P13005490356609609628.Spec : Prop :=
  ∀ n, (P13005490356609609628.a n : ℤ) = A028878 n

end A028878

/-! ## A028878.P14038981995230381625

`abs(3-(lcm(n+2, n+3)+n))`
-/

namespace A028878.P14038981995230381625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - (Nat.lcm (n + 2) (n + 3) + n : ℤ)|

end

end A028878.P14038981995230381625

namespace A028878

/-- `abs(3-(lcm(n+2, n+3)+n))` -/
def P14038981995230381625.Spec : Prop :=
  ∀ n, P14038981995230381625.a n = A028878 n

end A028878

/-! ## A028878.P2791223835219272742

`floor(a(n-1)+5+n+n)` with `a(0)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A028878.P2791223835219272742
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + 5 + n + n

end

end A028878.P2791223835219272742

namespace A028878

/-- `floor(a(n-1)+5+n+n)` -/
def P2791223835219272742.Spec : Prop :=
  ∀ n, (P2791223835219272742.a n : ℤ) = A028878 n

/-- Found by the tactic `induction_first_order`. -/
theorem P2791223835219272742.correct : P2791223835219272742.Spec := by
  intro n
  induction n with
  | zero => simp [A028878, A028878.P2791223835219272742.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028878, Nat.add_sub_cancel, A028878.P2791223835219272742.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028878

/-! ## A028878.P6318473961309704246

`floor((n+1)/acot(n+3)+2*n)`
-/

namespace A028878.P6318473961309704246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / SequenceMachineLib.acot (n + 3 : ℝ) + (2 * n : ℝ)⌋

end

end A028878.P6318473961309704246

namespace A028878

/-- `floor((n+1)/acot(n+3)+2*n)` -/
def P6318473961309704246.Spec : Prop :=
  ∀ n, P6318473961309704246.a n = A028878 n

end A028878

/-! ## A028878.P6690198030393689199

`round((n+1)/acot(n+3)+2*n)`
-/

namespace A028878.P6690198030393689199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℝ) / SequenceMachineLib.acot (n + 3 : ℝ) + (2 * n : ℝ))

end

end A028878.P6690198030393689199

namespace A028878

/-- `round((n+1)/acot(n+3)+2*n)` -/
def P6690198030393689199.Spec : Prop :=
  ∀ n, P6690198030393689199.a n = A028878 n

end A028878

/-! ## A028878.P10239916299816337191

`Δ[∑[n*(n+2)]+lcm(n, n-1)]`
-/

namespace A028878.P10239916299816337191
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + Int.lcm (n : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A028878.P10239916299816337191

namespace A028878

/-- `Δ[∑[n*(n+2)]+lcm(n, n-1)]` -/
def P10239916299816337191.Spec : Prop :=
  ∀ n, P10239916299816337191.a n = A028878 n

end A028878

/-! ## A028878.P10042361557956340969

`∑[2*n-C(2, 2*n+1)+5]`
-/

namespace A028878.P10042361557956340969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (Nat.choose 2 (2 * n + 1) : ℤ) + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028878.P10042361557956340969

namespace A028878

/-- `∑[2*n-C(2, 2*n+1)+5]` -/
def P10042361557956340969.Spec : Prop :=
  ∀ n, P10042361557956340969.a n = A028878 n

end A028878

/-! ## A028878.P3662390285858929104

`abs(a(n-1)+n+2)+n+3` with `a(0)=3`
-/

namespace A028878.P3662390285858929104
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + (n + 2) + (n + 3)

end

end A028878.P3662390285858929104

namespace A028878

/-- `abs(a(n-1)+n+2)+n+3` -/
def P3662390285858929104.Spec : Prop :=
  ∀ n, (P3662390285858929104.a n : ℤ) = A028878 n

/-- Found by the tactic `induction_first_order`. -/
theorem P3662390285858929104.correct : P3662390285858929104.Spec := by
  intro n
  induction n with
  | zero => simp [A028878, A028878.P3662390285858929104.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028878, Nat.add_sub_cancel, A028878.P3662390285858929104.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028878

/-! ## A028878.P16963180901193793593

`ceil(a(n-1)+n+2)+n+3` with `a(0)=3`

`ceil` is left out, it is the identity on integers.
-/

namespace A028878.P16963180901193793593
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + (n + 2) + (n + 3)

end

end A028878.P16963180901193793593

namespace A028878

/-- `ceil(a(n-1)+n+2)+n+3` -/
def P16963180901193793593.Spec : Prop :=
  ∀ n, (P16963180901193793593.a n : ℤ) = A028878 n

/-- Found by the tactic `induction_first_order`. -/
theorem P16963180901193793593.correct : P16963180901193793593.Spec := by
  intro n
  induction n with
  | zero => simp [A028878, A028878.P16963180901193793593.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028878, Nat.add_sub_cancel, A028878.P16963180901193793593.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028878

/-! ## A028878.P4398210577238649814

`round(a(n-1)+n+2)+n+3` with `a(0)=3`

`round` is left out, it is the identity on integers.
-/

namespace A028878.P4398210577238649814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + (n + 2) + (n + 3)

end

end A028878.P4398210577238649814

namespace A028878

/-- `round(a(n-1)+n+2)+n+3` -/
def P4398210577238649814.Spec : Prop :=
  ∀ n, (P4398210577238649814.a n : ℤ) = A028878 n

/-- Found by the tactic `induction_first_order`. -/
theorem P4398210577238649814.correct : P4398210577238649814.Spec := by
  intro n
  induction n with
  | zero => simp [A028878, A028878.P4398210577238649814.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028878, Nat.add_sub_cancel, A028878.P4398210577238649814.a, A028878.P2945989185203519759.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028878

/-! ## A028878.P4917424531127189985

`lcm(2, a(n-1)+n+2)+n+3` with `a(0)=3`
-/

namespace A028878.P4917424531127189985
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.lcm 2 (a (n - 1) + (n + 2)) + (n + 3)

end

end A028878.P4917424531127189985

namespace A028878

/-- `lcm(2, a(n-1)+n+2)+n+3` -/
def P4917424531127189985.Spec : Prop :=
  ∀ n, (P4917424531127189985.a n : ℤ) = A028878 n

end A028878

/-! ## A028878.P7390282390639870258

`or(1, a(n-1)+n+2)+n+2` with `a(0)=3`
-/

namespace A028878.P7390282390639870258
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.lor 1 (a (n - 1) + (n + 2)) + (n + 2)

end

end A028878.P7390282390639870258

namespace A028878

/-- `or(1, a(n-1)+n+2)+n+2` -/
def P7390282390639870258.Spec : Prop :=
  ∀ n, (P7390282390639870258.a n : ℤ) = A028878 n

end A028878

/-!
# A028879: Numbers k such that k^2 - 6 is prime.

The programs for A028879, there is no canonical definition to state claims against.
-/

/-! ## A028879.P7299313273687006893

`sqrt(A028880(n+1)+6)`
-/

namespace A028879.P7299313273687006893
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A028880 (n + 1) + 6 : ℝ)

end

end A028879.P7299313273687006893

/-! ## A028879.P5754562530834888834

`ceil(root(A028880(1+n), A040000(n)))`
-/

namespace A028879.P5754562530834888834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A028880 (1 + n) : ℝ) ^ (1 / (A040000 n : ℝ))⌉

end

end A028879.P5754562530834888834

/-! ## A028879.P18140070377652677014

`sqrt(p?[n²-6]+6)`
-/

namespace A028879.P18140070377652677014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 6

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 6 : ℝ)

end

end A028879.P18140070377652677014

/-! ## A028879.P15942752378492652690

`root(p?[n²-6]+6, 4)²`
-/

namespace A028879.P15942752378492652690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 6

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 6 : ℝ) ^ (1 / (4 : ℝ))) ^ 2

end

end A028879.P15942752378492652690

/-! ## A028879.P15340523598565689538

`A197702(A028880(n+1))`
-/

namespace A028879.P15340523598565689538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197702 (A028880 (n + 1)).toNat

end

end A028879.P15340523598565689538

/-!
# A028880: Primes of the form n^2 - 6.

The programs for A028880, there is no canonical definition to state claims against.
-/

/-! ## A028880.P10534021061292870635

`A028879(n+1)²-6`
-/

namespace A028880.P10534021061292870635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028879 (n + 1) ^ 2 - 6

end

end A028880.P10534021061292870635

/-! ## A028880.P5495150665178881361

`A028878(A028879(1+n)-3)`
-/

namespace A028880.P5495150665178881361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028878 (A028879 (1 + n) - 3).toNat

end

end A028880.P5495150665178881361

/-! ## A028880.P8551379031576282813

`A000290(or(1, A028879(1+n)))-6`
-/

namespace A028880.P8551379031576282813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (Int.lor 1 (A028879 (1 + n))).toNat - 6

end

end A028880.P8551379031576282813

/-! ## A028880.P10380424377053083850

`∩[A141373(n+1), A028878(n)]`
-/

namespace A028880.P10380424377053083850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141373 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028878 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028880.P10380424377053083850

/-! ## A028880.P9370181364412891522

`∩[A141373(n+1), A036572(n+3)]`
-/

namespace A028880.P9370181364412891522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141373 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036572 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028880.P9370181364412891522

/-! ## A028880.P13606246870978596950

`p?[n²-6]`
-/

namespace A028880.P13606246870978596950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028880.P13606246870978596950

/-! ## A028880.P10793137440557089991

`∩[A007520(n+1), A028878(n)]`
-/

namespace A028880.P10793137440557089991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007520 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028878 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028880.P10793137440557089991

/-! ## A028880.P333306722503568121

`∩[A028878(n), A045339(n+1)]`
-/

namespace A028880.P333306722503568121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028878 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045339 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028880.P333306722503568121

/-! ## A028880.P1286667130350088759

`∩[A028878(n), A141170(n+1)]`
-/

namespace A028880.P1286667130350088759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028878 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141170 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028880.P1286667130350088759

/-! ## A028880.P8181206143120062066

`∩[A007520(n+1), A036572(n+3)]`
-/

namespace A028880.P8181206143120062066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007520 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036572 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028880.P8181206143120062066

/-!
# A028881: a(n) = n^2 - 7.

The programs for A028881, the canonical program `A028881.P11268468400886381584` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028881 has offset 3).

The definition of A028881 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+3)²-7` (program `A028881.P11268468400886381584`, by `A028881.P11268468400886381584.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028881.P11268468400886381584

`(n+3)²-7`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028881

/-- `(n+3)²-7` -/
def P11268468400886381584.Spec : Prop :=
  ∀ n, P11268468400886381584.a n = A028881 (n + 3)

theorem P11268468400886381584.correct : P11268468400886381584.Spec := by
  intro n
  simp only [A028881, Nat.add_sub_cancel]

end A028881

/-! ## A028881.P17459266494228041965

`ogf((2+3x-3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A028881.P17459266494228041965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, -3] [1, -3, 3, -1] n

end

end A028881.P17459266494228041965

namespace A028881

/-- `ogf((2+3x-3x^2)/(1-3x+3x^2-x^3))` -/
def P17459266494228041965.Spec : Prop :=
  ∀ n, P17459266494228041965.a n = A028881 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P17459266494228041965.correct : P17459266494228041965.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028881, Nat.add_sub_cancel, A028881.P17459266494228041965.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A028881

/-! ## A028881.P5185481031904617483

`a(n-1)+2*(n+3)-1` with `a(0)=2`
-/

namespace A028881.P5185481031904617483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + (2 * (n + 3) : ℤ) - 1

end

end A028881.P5185481031904617483

namespace A028881

/-- `a(n-1)+2*(n+3)-1` -/
def P5185481031904617483.Spec : Prop :=
  ∀ n, P5185481031904617483.a n = A028881 (n + 3)

/-- Found by the tactic `induction_first_order`. -/
theorem P5185481031904617483.correct : P5185481031904617483.Spec := by
  intro n
  induction n with
  | zero => simp [A028881, A028881.P5185481031904617483.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028881, Nat.add_sub_cancel, A028881.P5185481031904617483.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028881

/-! ## A028881.P13594187652885929056

`record[(3-n)²-7]`
-/

namespace A028881.P13594187652885929056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (n : ℤ)) ^ 2 - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028881.P13594187652885929056

namespace A028881

/-- `record[(3-n)²-7]` -/
def P13594187652885929056.Spec : Prop :=
  ∀ n, P13594187652885929056.a n = A028881 (n + 3)

end A028881

/-! ## A028881.P469232776734375833

`∑[2+a(n-1)]` with `a(0)=2, a(1)=7`
-/

namespace A028881.P469232776734375833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 7] fun n f1 =>
  2 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028881.P469232776734375833

namespace A028881

/-- `∑[2+a(n-1)]` -/
def P469232776734375833.Spec : Prop :=
  ∀ n, (P469232776734375833.a n : ℤ) = A028881 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P469232776734375833.correct : P469232776734375833.Spec := by
  sequence_tactic Tactics.keepers_merged [A028881] [A028881.P469232776734375833.f1, A028881.P469232776734375833.a, A028881.P11268468400886381584.a] []

end A028881

/-! ## A028881.P6966243412877883296

`∑[ogf((2+3x-3x^2)/(1-2x+x^2))]`
-/

namespace A028881.P6966243412877883296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, -3] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028881.P6966243412877883296

namespace A028881

/-- `∑[ogf((2+3x-3x^2)/(1-2x+x^2))]` -/
def P6966243412877883296.Spec : Prop :=
  ∀ n, P6966243412877883296.a n = A028881 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P6966243412877883296.correct : P6966243412877883296.Spec := by
  sequence_tactic Tactics.keepers_merged [A028881] [A028881.P6966243412877883296.f1, A028881.P6966243412877883296.a, A028881.P11268468400886381584.a] []

end A028881

/-! ## A028881.P17702328357497733991

`Δ[∑[n²]+C(2*n, 2)]`
-/

namespace A028881.P17702328357497733991
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + Nat.choose (2 * n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A028881.P17702328357497733991

namespace A028881

/-- `Δ[∑[n²]+C(2*n, 2)]` -/
def P17702328357497733991.Spec : Prop :=
  ∀ n, P17702328357497733991.a n = A028881 (n + 3)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17702328357497733991.correct : P17702328357497733991.Spec := by
  sequence_tactic Tactics.offset_window_closers [A028881] [A028881.P17702328357497733991.f2, A028881.P17702328357497733991.f1, A028881.P17702328357497733991.a, A028881.P11268468400886381584.a] []

end A028881

/-! ## A028881.P7792935543667282717

`abs(2*n+a(n-1)+5)` with `a(0)=2`
-/

namespace A028881.P7792935543667282717
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  2 * n + (a (n - 1) + 5)

end

end A028881.P7792935543667282717

namespace A028881

/-- `abs(2*n+a(n-1)+5)` -/
def P7792935543667282717.Spec : Prop :=
  ∀ n, (P7792935543667282717.a n : ℤ) = A028881 (n + 3)

/-- Found by the tactic `induction_first_order`. -/
theorem P7792935543667282717.correct : P7792935543667282717.Spec := by
  intro n
  induction n with
  | zero => simp [A028881, A028881.P7792935543667282717.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028881, Nat.add_sub_cancel, A028881.P7792935543667282717.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028881

/-! ## A028881.P1775945664612829085

`floor(2*n+a(n-1)+5)` with `a(0)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A028881.P1775945664612829085
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  2 * n + (a (n - 1) + 5)

end

end A028881.P1775945664612829085

namespace A028881

/-- `floor(2*n+a(n-1)+5)` -/
def P1775945664612829085.Spec : Prop :=
  ∀ n, (P1775945664612829085.a n : ℤ) = A028881 (n + 3)

/-- Found by the tactic `induction_first_order`. -/
theorem P1775945664612829085.correct : P1775945664612829085.Spec := by
  intro n
  induction n with
  | zero => simp [A028881, A028881.P1775945664612829085.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028881, Nat.add_sub_cancel, A028881.P1775945664612829085.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028881

/-! ## A028881.P5569635070399567452

`ceil(2*n+a(n-1)+5)` with `a(0)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A028881.P5569635070399567452
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  2 * n + (a (n - 1) + 5)

end

end A028881.P5569635070399567452

namespace A028881

/-- `ceil(2*n+a(n-1)+5)` -/
def P5569635070399567452.Spec : Prop :=
  ∀ n, (P5569635070399567452.a n : ℤ) = A028881 (n + 3)

/-- Found by the tactic `induction_first_order`. -/
theorem P5569635070399567452.correct : P5569635070399567452.Spec := by
  intro n
  induction n with
  | zero => simp [A028881, A028881.P5569635070399567452.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028881, Nat.add_sub_cancel, A028881.P5569635070399567452.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028881

/-! ## A028881.P9689505559227055870

`round(2*n+a(n-1)+5)` with `a(0)=2`

`round` is left out, it is the identity on integers.
-/

namespace A028881.P9689505559227055870
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  2 * n + (a (n - 1) + 5)

end

end A028881.P9689505559227055870

namespace A028881

/-- `round(2*n+a(n-1)+5)` -/
def P9689505559227055870.Spec : Prop :=
  ∀ n, (P9689505559227055870.a n : ℤ) = A028881 (n + 3)

/-- Found by the tactic `induction_first_order`. -/
theorem P9689505559227055870.correct : P9689505559227055870.Spec := by
  intro n
  induction n with
  | zero => simp [A028881, A028881.P9689505559227055870.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028881, Nat.add_sub_cancel, A028881.P9689505559227055870.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028881

/-! ## A028881.P13639636129952852685

`abs(4-(lcm(n+2, n+3)+n))`
-/

namespace A028881.P13639636129952852685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 - (Nat.lcm (n + 2) (n + 3) + n : ℤ)|

end

end A028881.P13639636129952852685

namespace A028881

/-- `abs(4-(lcm(n+2, n+3)+n))` -/
def P13639636129952852685.Spec : Prop :=
  ∀ n, P13639636129952852685.a n = A028881 (n + 3)

end A028881

/-! ## A028881.P5846299650879422708

`abs(or(2, -((n+2)²+2*n)))`
-/

namespace A028881.P5846299650879422708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 2 (-((n + 2) ^ 2 + 2 * n : ℤ))|

end

end A028881.P5846299650879422708

namespace A028881

/-- `abs(or(2, -((n+2)²+2*n)))` -/
def P5846299650879422708.Spec : Prop :=
  ∀ n, P5846299650879422708.a n = A028881 (n + 3)

end A028881

/-! ## A028881.P3880967543984677966

`-or(2, -((n+2)²+2*n))`
-/

namespace A028881.P3880967543984677966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 2 (-((n + 2) ^ 2 + 2 * n : ℤ))

end

end A028881.P3880967543984677966

namespace A028881

/-- `-or(2, -((n+2)²+2*n))` -/
def P3880967543984677966.Spec : Prop :=
  ∀ n, P3880967543984677966.a n = A028881 (n + 3)

end A028881

/-! ## A028881.P2825481279682022178

`abs(xor(2, -((n+2)²+2*n)))`
-/

namespace A028881.P2825481279682022178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 2 (-((n + 2) ^ 2 + 2 * n : ℤ))|

end

end A028881.P2825481279682022178

namespace A028881

/-- `abs(xor(2, -((n+2)²+2*n)))` -/
def P2825481279682022178.Spec : Prop :=
  ∀ n, P2825481279682022178.a n = A028881 (n + 3)

end A028881

/-! ## A028881.P14587509748824591198

`-xor(2, -((n+2)²+2*n))`
-/

namespace A028881.P14587509748824591198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor 2 (-((n + 2) ^ 2 + 2 * n : ℤ))

end

end A028881.P14587509748824591198

namespace A028881

/-- `-xor(2, -((n+2)²+2*n))` -/
def P14587509748824591198.Spec : Prop :=
  ∀ n, P14587509748824591198.a n = A028881 (n + 3)

end A028881

/-! ## A028881.P9049829805564616482

`floor(a(n-1)+5+n+n)` with `a(0)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A028881.P9049829805564616482
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + 5 + n + n

end

end A028881.P9049829805564616482

namespace A028881

/-- `floor(a(n-1)+5+n+n)` -/
def P9049829805564616482.Spec : Prop :=
  ∀ n, (P9049829805564616482.a n : ℤ) = A028881 (n + 3)

/-- Found by the tactic `induction_first_order`. -/
theorem P9049829805564616482.correct : P9049829805564616482.Spec := by
  intro n
  induction n with
  | zero => simp [A028881, A028881.P9049829805564616482.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028881, Nat.add_sub_cancel, A028881.P9049829805564616482.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028881

/-! ## A028881.P7767476748224978276

`abs(Δ[C(2*n, 2)]+(n+1)²)`
-/

namespace A028881.P7767476748224978276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n + 1) ^ 2 : ℤ)|

end

end A028881.P7767476748224978276

namespace A028881

/-- `abs(Δ[C(2*n, 2)]+(n+1)²)` -/
def P7767476748224978276.Spec : Prop :=
  ∀ n, P7767476748224978276.a n = A028881 (n + 3)

end A028881

/-! ## A028881.P6346512778768845661

`a(n-1)+2*(n+1)+3` with `a(0)=2`
-/

namespace A028881.P6346512778768845661
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + (2 * (n + 1) + 3)

end

end A028881.P6346512778768845661

namespace A028881

/-- `a(n-1)+2*(n+1)+3` -/
def P6346512778768845661.Spec : Prop :=
  ∀ n, (P6346512778768845661.a n : ℤ) = A028881 (n + 3)

/-- Found by the tactic `induction_first_order`. -/
theorem P6346512778768845661.correct : P6346512778768845661.Spec := by
  intro n
  induction n with
  | zero => simp [A028881, A028881.P6346512778768845661.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028881, Nat.add_sub_cancel, A028881.P6346512778768845661.a, A028881.P11268468400886381584.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028881

/-! ## A028881.P4061986798241493635

`floor(3*n-∑[a(n-1)-2])` with `a(0)=-2`

`floor` is left out, it is the identity on integers.
-/

namespace A028881.P4061986798241493635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028881.P4061986798241493635

namespace A028881

/-- `floor(3*n-∑[a(n-1)-2])` -/
def P4061986798241493635.Spec : Prop :=
  ∀ n, P4061986798241493635.a n = A028881 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P4061986798241493635.correct : P4061986798241493635.Spec := by
  sequence_tactic Tactics.keepers_merged [A028881] [A028881.P4061986798241493635.f1, A028881.P4061986798241493635.a, A028881.P11268468400886381584.a] []

end A028881

/-!
# A028882: Numbers k such that k^2 - 7 is prime.

The programs for A028882, there is no canonical definition to state claims against.
-/

/-! ## A028882.P4942907297359971619

`sqrt(A028883(1+n)+7)`
-/

namespace A028882.P4942907297359971619
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A028883 (1 + n) + 7 : ℝ)

end

end A028882.P4942907297359971619

/-! ## A028882.P2325243379922599566

`root(A028883(n+1)+7, 2)`
-/

namespace A028882.P2325243379922599566
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A028883 (n + 1) + 7 : ℝ) ^ (1 / (2 : ℝ))

end

end A028882.P2325243379922599566

/-! ## A028882.P12294212377312092235

`sqrt(p?[n²-7]+7)`
-/

namespace A028882.P12294212377312092235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 7

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 7 : ℝ)

end

end A028882.P12294212377312092235

/-! ## A028882.P15733895006972089735

`root(p?[n²-7]+7, 2)`
-/

namespace A028882.P15733895006972089735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 7

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 7 : ℝ) ^ (1 / (2 : ℝ))

end

end A028882.P15733895006972089735

/-! ## A028882.P4715890088760471179

`ceil(sqrt(p?[A326118(3*n)]))`
-/

namespace A028882.P4715890088760471179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326118 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ)⌉

end

end A028882.P4715890088760471179

/-!
# A028883: Primes of the form k^2 - 7.

The programs for A028883, there is no canonical definition to state claims against.
-/

/-! ## A028883.P10989290630966982937

`A028881(A028882(n+1))`
-/

namespace A028883.P10989290630966982937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028881 (A028882 (n + 1)).toNat

end

end A028883.P10989290630966982937

/-! ## A028883.P10047606213686717701

`A028882(1+n)²-7`
-/

namespace A028883.P10047606213686717701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028882 (1 + n) ^ 2 - 7

end

end A028883.P10047606213686717701

/-! ## A028883.P12195868614922465646

`p?[n²-7]`
-/

namespace A028883.P12195868614922465646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028883.P12195868614922465646

/-! ## A028883.P13292953570091733438

`abs(p?[A005563(n)-6]-1)+1`
-/

namespace A028883.P13292953570091733438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1| + 1

end

end A028883.P13292953570091733438

/-! ## A028883.P243814081156853422

`∩[A061238(n+1), A326118(n)]`
-/

namespace A028883.P243814081156853422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061238 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326118 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028883.P243814081156853422

/-! ## A028883.P4765870997135587868

`∩[A028881(n+3), A061238(n+1)]`
-/

namespace A028883.P4765870997135587868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028881 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061238 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028883.P4765870997135587868

/-! ## A028883.P1903290728922807573

`∩[A106927(n+1), A326118(n)]`
-/

namespace A028883.P1903290728922807573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106927 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326118 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028883.P1903290728922807573

/-! ## A028883.P17110907291018960366

`∩[A141172(n+1), A326118(n)]`
-/

namespace A028883.P17110907291018960366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326118 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028883.P17110907291018960366

/-! ## A028883.P1112234750220066622

`∩[A028881(n+3), A106927(n+1)]`
-/

namespace A028883.P1112234750220066622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028881 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106927 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028883.P1112234750220066622

/-! ## A028883.P3743711008230374381

`∩[A028881(n+3), A141172(n+1)]`
-/

namespace A028883.P3743711008230374381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028881 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141172 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028883.P3743711008230374381

/-!
# A028884: a(n) = (n + 3)^2 - 8.

The programs for A028884, the canonical program `A028884.P6863667227585996307` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028884 has offset 0).

The definition of A028884 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+3)²-8` (program `A028884.P6863667227585996307`, by `A028884.P6863667227585996307.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028884.P6863667227585996307

`(n+3)²-8`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028884

/-- `(n+3)²-8` -/
def P6863667227585996307.Spec : Prop :=
  ∀ n, P6863667227585996307.a n = A028884 n

theorem P6863667227585996307.correct : P6863667227585996307.Spec := by
  intro n
  simp only [A028884]

end A028884

/-! ## A028884.P6759080348974581549

`ogf((1+5x-4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A028884.P6759080348974581549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -4] [1, -3, 3, -1] n

end

end A028884.P6759080348974581549

namespace A028884

/-- `ogf((1+5x-4x^2)/(1-3x+3x^2-x^3))` -/
def P6759080348974581549.Spec : Prop :=
  ∀ n, P6759080348974581549.a n = A028884 n

/-- Found by the tactic `generating_function`. -/
theorem P6759080348974581549.correct : P6759080348974581549.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028884, Nat.add_sub_cancel, A028884.P6759080348974581549.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A028884

/-! ## A028884.P13395766979338085500

`a(n-1)+2*n+5` with `a(0)=1`
-/

namespace A028884.P13395766979338085500
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 * n + 5

end

end A028884.P13395766979338085500

namespace A028884

/-- `a(n-1)+2*n+5` -/
def P13395766979338085500.Spec : Prop :=
  ∀ n, (P13395766979338085500.a n : ℤ) = A028884 n

/-- Found by the tactic `induction_first_order`. -/
theorem P13395766979338085500.correct : P13395766979338085500.Spec := by
  intro n
  induction n with
  | zero => simp [A028884, A028884.P13395766979338085500.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028884, Nat.add_sub_cancel, A028884.P13395766979338085500.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028884

/-! ## A028884.P18218619473945463175

`record[(3-n)²-8]`
-/

namespace A028884.P18218619473945463175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - (n : ℤ)) ^ 2 - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028884.P18218619473945463175

namespace A028884

/-- `record[(3-n)²-8]` -/
def P18218619473945463175.Spec : Prop :=
  ∀ n, P18218619473945463175.a n = A028884 n

end A028884

/-! ## A028884.P14457038702399545829

`abs(xor(n*(n+6), -1))`
-/

namespace A028884.P14457038702399545829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n * (n + 6) : ℤ) (-1)|

end

end A028884.P14457038702399545829

namespace A028884

/-- `abs(xor(n*(n+6), -1))` -/
def P14457038702399545829.Spec : Prop :=
  ∀ n, P14457038702399545829.a n = A028884 n

end A028884

/-! ## A028884.P8818767111680011121

`∑[2+a(n-1)]` with `a(0)=1, a(1)=7`
-/

namespace A028884.P8818767111680011121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  2 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028884.P8818767111680011121

namespace A028884

/-- `∑[2+a(n-1)]` -/
def P8818767111680011121.Spec : Prop :=
  ∀ n, (P8818767111680011121.a n : ℤ) = A028884 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8818767111680011121.correct : P8818767111680011121.Spec := by
  sequence_tactic Tactics.keepers_merged [A028884] [A028884.P8818767111680011121.f1, A028884.P8818767111680011121.a, A028884.P6863667227585996307.a] []

end A028884

/-! ## A028884.P4211315980815593816

`xor(2, (n+6)*n+3)`
-/

namespace A028884.P4211315980815593816
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 ((n + 6) * n + 3)

end

end A028884.P4211315980815593816

namespace A028884

/-- `xor(2, (n+6)*n+3)` -/
def P4211315980815593816.Spec : Prop :=
  ∀ n, (P4211315980815593816.a n : ℤ) = A028884 n

end A028884

/-! ## A028884.P3211107772652492717

`∑[ogf((1+5x-4x^2)/(1-2x+x^2))]`
-/

namespace A028884.P3211107772652492717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -4] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028884.P3211107772652492717

namespace A028884

/-- `∑[ogf((1+5x-4x^2)/(1-2x+x^2))]` -/
def P3211107772652492717.Spec : Prop :=
  ∀ n, P3211107772652492717.a n = A028884 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3211107772652492717.correct : P3211107772652492717.Spec := by
  sequence_tactic Tactics.keepers_merged [A028884] [A028884.P3211107772652492717.f1, A028884.P3211107772652492717.a, A028884.P6863667227585996307.a] []

end A028884

/-! ## A028884.P16969343764312655645

`∑[(n+2)*2%(n+2)+1]`
-/

namespace A028884.P16969343764312655645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * (2 % (n + 2)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028884.P16969343764312655645

namespace A028884

/-- `∑[(n+2)*2%(n+2)+1]` -/
def P16969343764312655645.Spec : Prop :=
  ∀ n, (P16969343764312655645.a n : ℤ) = A028884 n

end A028884

/-! ## A028884.P4816460027680178895

`abs(5-(lcm(n+2, n+3)+n))`
-/

namespace A028884.P4816460027680178895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |5 - (Nat.lcm (n + 2) (n + 3) + n : ℤ)|

end

end A028884.P4816460027680178895

namespace A028884

/-- `abs(5-(lcm(n+2, n+3)+n))` -/
def P4816460027680178895.Spec : Prop :=
  ∀ n, P4816460027680178895.a n = A028884 n

end A028884

/-! ## A028884.P8336670423707095102

`∑[n+1+4%(n+4)+n]`
-/

namespace A028884.P8336670423707095102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + (4 % (n + 4) + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028884.P8336670423707095102

namespace A028884

/-- `∑[n+1+4%(n+4)+n]` -/
def P8336670423707095102.Spec : Prop :=
  ∀ n, (P8336670423707095102.a n : ℤ) = A028884 n

end A028884

/-! ## A028884.P14483929105652085722

`floor(a(n-1)+5+n+n)` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A028884.P14483929105652085722
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 5 + n + n

end

end A028884.P14483929105652085722

namespace A028884

/-- `floor(a(n-1)+5+n+n)` -/
def P14483929105652085722.Spec : Prop :=
  ∀ n, (P14483929105652085722.a n : ℤ) = A028884 n

/-- Found by the tactic `induction_first_order`. -/
theorem P14483929105652085722.correct : P14483929105652085722.Spec := by
  intro n
  induction n with
  | zero => simp [A028884, A028884.P14483929105652085722.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028884, Nat.add_sub_cancel, A028884.P14483929105652085722.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028884

/-! ## A028884.P829229558638466418

`or(2, a(n-1))+n+3+n` with `a(0)=1`
-/

namespace A028884.P829229558638466418
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 2 (a (n - 1)) + (n + 3) + n

end

end A028884.P829229558638466418

namespace A028884

/-- `or(2, a(n-1))+n+3+n` -/
def P829229558638466418.Spec : Prop :=
  ∀ n, (P829229558638466418.a n : ℤ) = A028884 n

end A028884

/-! ## A028884.P13841373986653026152

`xor(2, a(n-1))+n+3+n` with `a(0)=1`
-/

namespace A028884.P13841373986653026152
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 2 (a (n - 1)) + (n + 3) + n

end

end A028884.P13841373986653026152

namespace A028884

/-- `xor(2, a(n-1))+n+3+n` -/
def P13841373986653026152.Spec : Prop :=
  ∀ n, (P13841373986653026152.a n : ℤ) = A028884 n

end A028884

/-! ## A028884.P13429117696759747018

`and(2*n+(n+1)*(n+3), -3)`
-/

namespace A028884.P13429117696759747018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * n + (n + 1) * (n + 3) : ℤ) (-3)

end

end A028884.P13429117696759747018

namespace A028884

/-- `and(2*n+(n+1)*(n+3), -3)` -/
def P13429117696759747018.Spec : Prop :=
  ∀ n, P13429117696759747018.a n = A028884 n

end A028884

/-! ## A028884.P17661395420005975638

`abs(a(n-1)+n+2)+n+3` with `a(0)=1`
-/

namespace A028884.P17661395420005975638
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 2) + (n + 3)

end

end A028884.P17661395420005975638

namespace A028884

/-- `abs(a(n-1)+n+2)+n+3` -/
def P17661395420005975638.Spec : Prop :=
  ∀ n, (P17661395420005975638.a n : ℤ) = A028884 n

/-- Found by the tactic `induction_first_order`. -/
theorem P17661395420005975638.correct : P17661395420005975638.Spec := by
  intro n
  induction n with
  | zero => simp [A028884, A028884.P17661395420005975638.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028884, Nat.add_sub_cancel, A028884.P17661395420005975638.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028884

/-! ## A028884.P15758648782779613642

`ceil(a(n-1)+n+2)+n+3` with `a(0)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A028884.P15758648782779613642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 2) + (n + 3)

end

end A028884.P15758648782779613642

namespace A028884

/-- `ceil(a(n-1)+n+2)+n+3` -/
def P15758648782779613642.Spec : Prop :=
  ∀ n, (P15758648782779613642.a n : ℤ) = A028884 n

/-- Found by the tactic `induction_first_order`. -/
theorem P15758648782779613642.correct : P15758648782779613642.Spec := by
  intro n
  induction n with
  | zero => simp [A028884, A028884.P15758648782779613642.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028884, Nat.add_sub_cancel, A028884.P15758648782779613642.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028884

/-! ## A028884.P17379937678177722265

`round(a(n-1)+n+2)+n+3` with `a(0)=1`

`round` is left out, it is the identity on integers.
-/

namespace A028884.P17379937678177722265
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 2) + (n + 3)

end

end A028884.P17379937678177722265

namespace A028884

/-- `round(a(n-1)+n+2)+n+3` -/
def P17379937678177722265.Spec : Prop :=
  ∀ n, (P17379937678177722265.a n : ℤ) = A028884 n

/-- Found by the tactic `induction_first_order`. -/
theorem P17379937678177722265.correct : P17379937678177722265.Spec := by
  intro n
  induction n with
  | zero => simp [A028884, A028884.P17379937678177722265.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A028884, Nat.add_sub_cancel, A028884.P17379937678177722265.a, A028884.P6863667227585996307.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A028884

/-! ## A028884.P9707109474038628194

`lcm(2, a(n-1)+n+2)+n+3` with `a(0)=1`
-/

namespace A028884.P9707109474038628194
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (a (n - 1) + (n + 2)) + (n + 3)

end

end A028884.P9707109474038628194

namespace A028884

/-- `lcm(2, a(n-1)+n+2)+n+3` -/
def P9707109474038628194.Spec : Prop :=
  ∀ n, (P9707109474038628194.a n : ℤ) = A028884 n

end A028884

/-! ## A028884.P6022679571489875637

`Δ[∑[(n+1)*(n-1)]+C(2*n, 2)]`
-/

namespace A028884.P6022679571489875637
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (Nat.choose (2 * n) 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A028884.P6022679571489875637

namespace A028884

/-- `Δ[∑[(n+1)*(n-1)]+C(2*n, 2)]` -/
def P6022679571489875637.Spec : Prop :=
  ∀ n, P6022679571489875637.a n = A028884 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6022679571489875637.correct : P6022679571489875637.Spec := by
  sequence_tactic Tactics.keepers_merged [A028884] [A028884.P6022679571489875637.f2, A028884.P6022679571489875637.f1, A028884.P6022679571489875637.a, A028884.P6863667227585996307.a] []

end A028884

/-!
# A028885: Numbers k such that k^2 - 8 is prime.

The programs for A028885, there is no canonical definition to state claims against.
-/

/-! ## A028885.P16906147968580837202

`ceil(sqrt(A028886(1+n)))`
-/

namespace A028885.P16906147968580837202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A028886 (1 + n) : ℝ)⌉

end

end A028885.P16906147968580837202

/-! ## A028885.P14257839329156526855

`floor(sqrt(A028886(n+1)))+1`
-/

namespace A028885.P14257839329156526855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A028886 (n + 1)) + 1

end

end A028885.P14257839329156526855

/-! ## A028885.P5358942150514540605

`A141310(floor(sqrt(A028886(1+n))))`
-/

namespace A028885.P5358942150514540605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (Int.sqrt (A028886 (1 + n))).toNat

end

end A028885.P5358942150514540605

/-! ## A028885.P997935602377041254

`A004442(floor(sqrt(A028886(1+n))))`
-/

namespace A028885.P997935602377041254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (Int.sqrt (A028886 (1 + n))).toNat

end

end A028885.P997935602377041254

/-! ## A028885.P14674437234733693405

`A109613(floor(sqrt(A028886(n+1))))`
-/

namespace A028885.P14674437234733693405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (Int.sqrt (A028886 (n + 1))).toNat

end

end A028885.P14674437234733693405

/-! ## A028885.P5164430361322775938

`ceil(sqrt(p?[n²-8]))`
-/

namespace A028885.P5164430361322775938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ)⌉

end

end A028885.P5164430361322775938

/-! ## A028885.P9302786591787986948

`sqrt(p?[n²-8]+8)`
-/

namespace A028885.P9302786591787986948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 8

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 8 : ℝ)

end

end A028885.P9302786591787986948

/-! ## A028885.P9993046811686543864

`ceil(root(p?[n²-8], 2))`
-/

namespace A028885.P9993046811686543864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ) ^ (1 / (2 : ℝ))⌉

end

end A028885.P9993046811686543864

/-! ## A028885.P513110865039737824

`eq[1, A001222(abs(9-n²)+1)]`
-/

namespace A028885.P513110865039737824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (|9 - (n ^ 2 : ℤ)| + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028885.P513110865039737824

/-!
# A028886: Primes of the form k^2 - 8.

The programs for A028886, there is no canonical definition to state claims against.
-/

/-! ## A028886.P2187104652514165628

`A028885(1+n)²-8`
-/

namespace A028886.P2187104652514165628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028885 (1 + n) ^ 2 - 8

end

end A028886.P2187104652514165628

/-! ## A028886.P6014772307888772222

`A028884(A028885(1+n)-3)`
-/

namespace A028886.P6014772307888772222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028884 (A028885 (1 + n) - 3).toNat

end

end A028886.P6014772307888772222

/-! ## A028886.P9363645728959548093

`A028881(A028885(n+1))-1`
-/

namespace A028886.P9363645728959548093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028881 (A028885 (n + 1)).toNat - 1

end

end A028886.P9363645728959548093

/-! ## A028886.P5613462610947181829

`p?[n²-8]`
-/

namespace A028886.P5613462610947181829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A028886.P5613462610947181829

/-! ## A028886.P3518162300307487175

`or(1, p?[n^2-8])`
-/

namespace A028886.P3518162300307487175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A028886.P3518162300307487175

/-! ## A028886.P16442606068251649251

`and(-3, p?[n^2-8])`
-/

namespace A028886.P16442606068251649251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A028886.P16442606068251649251

/-! ## A028886.P14577467159200973059

`abs(2-p?[abs(n-(n*(n+7)+1))])+2`
-/

namespace A028886.P14577467159200973059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - (n * (n + 7) + 1 : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)| + 2

end

end A028886.P14577467159200973059

/-! ## A028886.P11255352170171474000

`record[p?[A019303(n)²+n]]`
-/

namespace A028886.P11255352170171474000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019303 n ^ 2 + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A028886.P11255352170171474000

/-! ## A028886.P16774607211450519250

`A000027(p?[a(n-1)+8*n])` with `a(0)=0, a(1)=1`
-/

namespace A028886.P16774607211450519250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + 8 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A028886.P16774607211450519250

/-! ## A028886.P16760868200186909493

`∩[A007519(n+1), A028884(n)]`
-/

namespace A028886.P16760868200186909493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028884 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P16760868200186909493

/-! ## A028886.P16138857385814295623

`∩[A045390(n+1), A028884(n)]`
-/

namespace A028886.P16138857385814295623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028884 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P16138857385814295623

/-! ## A028886.P17808607576267088421

`∩[A209544(n+1), A028884(n)]`
-/

namespace A028886.P17808607576267088421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209544 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028884 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P17808607576267088421

/-! ## A028886.P10580953307001173629

`∩[A007519(n+1), A166147(n+1)]`
-/

namespace A028886.P10580953307001173629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P10580953307001173629

/-! ## A028886.P2909456211933481222

`∩[A045390(n+1), A166147(n+1)]`
-/

namespace A028886.P2909456211933481222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P2909456211933481222

/-! ## A028886.P14467980420859982112

`∩[A166147(n+1), A209544(n+1)]`
-/

namespace A028886.P14467980420859982112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P14467980420859982112

/-! ## A028886.P14102604467034271725

`∩[A007519(n+1), A036573(n+3)]`
-/

namespace A028886.P14102604467034271725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036573 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P14102604467034271725

/-! ## A028886.P1162633866672738648

`∩[A036573(n+3), A045390(n+1)]`
-/

namespace A028886.P1162633866672738648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036573 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P1162633866672738648

/-! ## A028886.P3497633716392757798

`∩[A036573(n+3), A209544(n+1)]`
-/

namespace A028886.P3497633716392757798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036573 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P3497633716392757798

/-! ## A028886.P490670770387065591

`∩[A028884(n), A172280(n+1)]`
-/

namespace A028886.P490670770387065591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028884 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P490670770387065591

/-! ## A028886.P13476178261252138983

`∩[A166147(n+1), A172280(n+1)]`
-/

namespace A028886.P13476178261252138983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A028886.P13476178261252138983

/-!
# A028887: Theta series of 4-dimensional 5-modular lattice with det 25 and minimal norm 2.

The programs for A028887, the canonical program `A028887.P10338197440813535976` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028887 has offset 0).

The definition of A028887 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3276 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028887.P7124936987868207170

`A227131(5*n)`
-/

namespace A028887.P7124936987868207170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227131 (5 * n)

end

end A028887.P7124936987868207170

namespace A028887

/-- `A227131(5*n)` -/
def P7124936987868207170.Spec : Prop :=
  ∀ n, P7124936987868207170.a n = A028887 n

end A028887

/-! ## A028887.P10338197440813535976

`A008458(∑{d}[n, A091703(#)])`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028887

/-- `A008458(∑{d}[n, A091703(#)])` -/
def P10338197440813535976.Spec : Prop :=
  ∀ n, P10338197440813535976.a n = A028887 n

theorem P10338197440813535976.correct : P10338197440813535976.Spec := by
  intro n
  simp only [A028887]

end A028887

/-! ## A028887.P2763793429874978598

`A249010(4*n)`
-/

namespace A028887.P2763793429874978598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249010 (4 * n)

end

end A028887.P2763793429874978598

namespace A028887

/-- `A249010(4*n)` -/
def P2763793429874978598.Spec : Prop :=
  ∀ n, P2763793429874978598.a n = A028887 n

end A028887

/-!
# A028888: Smaller of two successive primes with a palindromic product.

The programs for A028888, there is no canonical definition to state claims against.
-/

/-! ## A028888.P14482082635931453391

`A028979(n+1)/A028978(n+1)`
-/

namespace A028888.P14482082635931453391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028979 (n + 1) : ℚ) / (A028978 (n + 1) : ℚ)

end

end A028888.P14482082635931453391

/-!
# A028889: Numbers whose iterated product of digits is a power of 2.

The programs for A028889, the canonical program `A028889.P11147284336912574653` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028889 has offset 1).

The definition of A028889 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1876 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028889.P9518316857067710085

`eq[8, lcm(8, A031347(n))]`
-/

namespace A028889.P9518316857067710085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 8 (A031347 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028889.P9518316857067710085

namespace A028889

/-- `eq[8, lcm(8, A031347(n))]` -/
def P9518316857067710085.Spec : Prop :=
  ∀ n, (P9518316857067710085.a n : ℤ) = A028889 (n + 1)

end A028889

/-! ## A028889.P11147284336912574653

`eq[0, a(A171765(n))%n]` with `a(0)=8`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028889

/-- `eq[0, a(A171765(n))%n]` -/
def P11147284336912574653.Spec : Prop :=
  ∀ n, (P11147284336912574653.a n : ℤ) = A028889 (n + 1)

theorem P11147284336912574653.correct : P11147284336912574653.Spec := by
  intro n
  simp only [A028889, Nat.add_sub_cancel]

end A028889

/-! ## A028889.P8849949058788322668

`eq[gcd(8, A051802(n)), A031347(n)]`
-/

namespace A028889.P8849949058788322668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 8 (A051802 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031347 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028889.P8849949058788322668

namespace A028889

/-- `eq[gcd(8, A051802(n)), A031347(n)]` -/
def P8849949058788322668.Spec : Prop :=
  ∀ n, (P8849949058788322668.a n : ℤ) = A028889 (n + 1)

end A028889

/-! ## A028889.P1851906662325066201

`A235700(n+1)-A340988(A268448(n+1))`
-/

namespace A028889.P1851906662325066201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235700 (n + 1) - A340988 ((A268448 (n + 1)).toNat + 91)

end

end A028889.P1851906662325066201

namespace A028889

/-- `A235700(n+1)-A340988(A268448(n+1))` -/
def P1851906662325066201.Spec : Prop :=
  ∀ n, P1851906662325066201.a n = A028889 (n + 1)

end A028889

/-! ## A028889.P16603651903838814005

`lt[1, A030167(A007954(n))]`
-/

namespace A028889.P16603651903838814005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030167 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A028889.P16603651903838814005

namespace A028889

/-- `lt[1, A030167(A007954(n))]` -/
def P16603651903838814005.Spec : Prop :=
  ∀ n, (P16603651903838814005.a n : ℤ) = A028889 (n + 1)

end A028889

/-!
# A028890: Product of digits of n is a nonzero Fibonacci number.

The programs for A028890, the canonical program `A028890.P17409885626667997560` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028890 has offset 1).

The definition of A028890 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 239 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028890.P17409885626667997560

`eq[1, A007895(A007954(n))]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A028890

/-- `eq[1, A007895(A007954(n))]` -/
def P17409885626667997560.Spec : Prop :=
  ∀ n, (P17409885626667997560.a n : ℤ) = A028890 (n + 1)

theorem P17409885626667997560.correct : P17409885626667997560.Spec := by
  intro n
  simp only [A028890, Nat.add_sub_cancel]

end A028890

/-! ## A028890.P603379897882394202

`eq[A010056(A007954(n)), A168046(n)]`
-/

namespace A028890.P603379897882394202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010056 (A007954 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028890.P603379897882394202

namespace A028890

/-- `eq[A010056(A007954(n)), A168046(n)]` -/
def P603379897882394202.Spec : Prop :=
  ∀ n, (P603379897882394202.a n : ℤ) = A028890 (n + 1)

end A028890

/-! ## A028890.P8956067249655604231

`eq[A003603(A051801(n)), A168046(n)]`
-/

namespace A028890.P8956067249655604231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003603 (A051801 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028890.P8956067249655604231

namespace A028890

/-- `eq[A003603(A051801(n)), A168046(n)]` -/
def P8956067249655604231.Spec : Prop :=
  ∀ n, (P8956067249655604231.a n : ℤ) = A028890 (n + 1)

end A028890

/-! ## A028890.P11929976842678647065

`eq[A055641(n), A292031(A007954(n))]`
-/

namespace A028890.P11929976842678647065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292031 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028890.P11929976842678647065

namespace A028890

/-- `eq[A055641(n), A292031(A007954(n))]` -/
def P11929976842678647065.Spec : Prop :=
  ∀ n, (P11929976842678647065.a n : ℤ) = A028890 (n + 1)

end A028890

/-! ## A028890.P264447610183480835

`eq[A217096(n), A292031(A007954(n))]`
-/

namespace A028890.P264447610183480835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217096 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292031 (A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028890.P264447610183480835

namespace A028890

/-- `eq[A217096(n), A292031(A007954(n))]` -/
def P264447610183480835.Spec : Prop :=
  ∀ n, (P264447610183480835.a n : ℤ) = A028890 (n + 1)

end A028890

/-! ## A028890.P8154854260968016884

`eq[A217096(n), A292031(A051801(n))]`
-/

namespace A028890.P8154854260968016884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217096 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292031 (A051801 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A028890.P8154854260968016884

namespace A028890

/-- `eq[A217096(n), A292031(A051801(n))]` -/
def P8154854260968016884.Spec : Prop :=
  ∀ n, (P8154854260968016884.a n : ℤ) = A028890 (n + 1)

end A028890

/-!
# A028891: Iterated product of digits of n is a positive Fibonacci number.

The programs for A028891, there is no canonical definition to state claims against.
-/

/-! ## A028891.P12513418895749282656

`eq[0, a(A171765(n))%A212216(n)]` with `a(0)=8`
-/

namespace A028891.P12513418895749282656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f2 =>
  Int.tmod (f2 (A171765 n).toNat) (A212216 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A028891.P12513418895749282656

/-!
# A028892: a(n) = Fibonacci(n) - 2^(floor(n/2)).

The programs for A028892, the canonical program `A028892.P5173531447932648388` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028892 has offset 0).

The definition of A028892 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028892.P2522415727692753892

`A000045(n)-2^floor(n/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A028892.P2522415727692753892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 n : ℚ) - (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A028892.P2522415727692753892

namespace A028892

/-- `A000045(n)-2^floor(n/2)` -/
def P2522415727692753892.Spec : Prop :=
  ∀ n, P2522415727692753892.a n = (A028892 n : ℚ)

end A028892

/-! ## A028892.P1293399536997026072

`ogf((-1+x+2x^2-x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A028892.P1293399536997026072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 1, 2, -1] [1, -1, -3, 2, 2] n

end

end A028892.P1293399536997026072

namespace A028892

/-- `ogf((-1+x+2x^2-x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P1293399536997026072.Spec : Prop :=
  ∀ n, P1293399536997026072.a n = A028892 n

/-- Found by the tactic `generating_function`. -/
theorem P1293399536997026072.correct : P1293399536997026072.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028892, Nat.add_sub_cancel, A028892.P1293399536997026072.a, A028892.P5173531447932648388.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A028892

/-! ## A028892.P5173531447932648388

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-1, a(1)=0, a(2)=-1, a(3)=0`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028892

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P5173531447932648388.Spec : Prop :=
  ∀ n, P5173531447932648388.a n = A028892 n

theorem P5173531447932648388.correct : P5173531447932648388.Spec := by
  intro n
  simp only [A028892]

end A028892

/-! ## A028892.P5134337064661874076

`abs(A236191(n))-2^floor(n/2)`
-/

namespace A028892.P5134337064661874076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|A236191 n| : ℚ) - (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A028892.P5134337064661874076

namespace A028892

/-- `abs(A236191(n))-2^floor(n/2)` -/
def P5134337064661874076.Spec : Prop :=
  ∀ n, P5134337064661874076.a n = (A028892 n : ℚ)

end A028892

/-! ## A028892.P12019732631045872630

`A212804(n+1)-∏[gcd(2, ∏{p}[n, #])]`
-/

namespace A028892.P12019732631045872630
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 1) - ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A028892.P12019732631045872630

namespace A028892

/-- `A212804(n+1)-∏[gcd(2, ∏{p}[n, #])]` -/
def P12019732631045872630.Spec : Prop :=
  ∀ n, P12019732631045872630.a n = A028892 n

end A028892

/-! ## A028892.P489579957120974630

`A001611(n)-1-∏[2-and(1, n)^n]`
-/

namespace A028892.P489579957120974630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.land 1 n ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n - 1 - ∏ j ∈ Finset.range (n + 1), f1 j

end

end A028892.P489579957120974630

namespace A028892

/-- `A001611(n)-1-∏[2-and(1, n)^n]` -/
def P489579957120974630.Spec : Prop :=
  ∀ n, P489579957120974630.a n = A028892 n

end A028892

/-! ## A028892.P259398684670161656

`A103609(2*n)-∏[2-and(1, n)^n]`
-/

namespace A028892.P259398684670161656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.land 1 n ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (2 * n) - ∏ j ∈ Finset.range (n + 1), f1 j

end

end A028892.P259398684670161656

namespace A028892

/-- `A103609(2*n)-∏[2-and(1, n)^n]` -/
def P259398684670161656.Spec : Prop :=
  ∀ n, P259398684670161656.a n = A028892 n

end A028892

/-! ## A028892.P8507388949159372210

`A001611(n)-(A016116(n)+1)`
-/

namespace A028892.P8507388949159372210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n - (A016116 n + 1)

end

end A028892.P8507388949159372210

namespace A028892

/-- `A001611(n)-(A016116(n)+1)` -/
def P8507388949159372210.Spec : Prop :=
  ∀ n, P8507388949159372210.a n = A028892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8507388949159372210.correct : P8507388949159372210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028892] [A028892.P8507388949159372210.a, A028892.P5173531447932648388.a] [A001611, A001611.P16593652898942925329.a, A016116, A016116.P661627231399665482.a, A000045, A000045.P11838749114346432762.a]

end A028892

/-! ## A028892.P13214498126195516558

`A212804(n+1)-A016116(n)`
-/

namespace A028892.P13214498126195516558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (n + 1) - A016116 n

end

end A028892.P13214498126195516558

namespace A028892

/-- `A212804(n+1)-A016116(n)` -/
def P13214498126195516558.Spec : Prop :=
  ∀ n, P13214498126195516558.a n = A028892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13214498126195516558.correct : P13214498126195516558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028892] [A028892.P13214498126195516558.a, A028892.P5173531447932648388.a] [A016116, A016116.P661627231399665482.a, A212804, A212804.P11720252403142705008.a]

end A028892

/-! ## A028892.P4252480631962073944

`A103609(2*n)-A016116(n)`
-/

namespace A028892.P4252480631962073944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (2 * n) - A016116 n

end

end A028892.P4252480631962073944

namespace A028892

/-- `A103609(2*n)-A016116(n)` -/
def P4252480631962073944.Spec : Prop :=
  ∀ n, P4252480631962073944.a n = A028892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4252480631962073944.correct : P4252480631962073944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028892] [A028892.P4252480631962073944.a, A028892.P5173531447932648388.a] [A016116, A016116.P661627231399665482.a, A103609, A103609.P15544429394990847361.a]

end A028892

/-! ## A028892.P12643075953594177154

`A052955(n)+A000045(n)-A052955(n+1)`
-/

namespace A028892.P12643075953594177154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 n + A000045 n - A052955 (n + 1)

end

end A028892.P12643075953594177154

namespace A028892

/-- `A052955(n)+A000045(n)-A052955(n+1)` -/
def P12643075953594177154.Spec : Prop :=
  ∀ n, P12643075953594177154.a n = A028892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12643075953594177154.correct : P12643075953594177154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028892] [A028892.P12643075953594177154.a, A028892.P5173531447932648388.a] [A000045, A000045.P11838749114346432762.a, A052955, A052955.P5313474801376957548.a]

end A028892

/-! ## A028892.P16437335691207397942

`A005672(n)-A212804(n)`
-/

namespace A028892.P16437335691207397942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n - A212804 n

end

end A028892.P16437335691207397942

namespace A028892

/-- `A005672(n)-A212804(n)` -/
def P16437335691207397942.Spec : Prop :=
  ∀ n, P16437335691207397942.a n = A028892 n

end A028892

/-! ## A028892.P4688587139182367537

`A053602(2*n)-A016116(n)`
-/

namespace A028892.P4688587139182367537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (2 * n) - A016116 n

end

end A028892.P4688587139182367537

namespace A028892

/-- `A053602(2*n)-A016116(n)` -/
def P4688587139182367537.Spec : Prop :=
  ∀ n, P4688587139182367537.a n = A028892 n

end A028892

/-! ## A028892.P4658999972583122725

`A295860(n)-A295727(n)`
-/

namespace A028892.P4658999972583122725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295860 n - A295727 n

end

end A028892.P4658999972583122725

namespace A028892

/-- `A295860(n)-A295727(n)` -/
def P4658999972583122725.Spec : Prop :=
  ∀ n, P4658999972583122725.a n = A028892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4658999972583122725.correct : P4658999972583122725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028892] [A028892.P4658999972583122725.a, A028892.P5173531447932648388.a] [A295727, A295727.P3336808629913119030.a, A295860, A295860.P3988941888924118526.a]

end A028892

/-! ## A028892.P2447833401348799067

`A079285(n)-A097896(n+1)`
-/

namespace A028892.P2447833401348799067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079285 n - A097896 (n + 1)

end

end A028892.P2447833401348799067

namespace A028892

/-- `A079285(n)-A097896(n+1)` -/
def P2447833401348799067.Spec : Prop :=
  ∀ n, P2447833401348799067.a n = A028892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2447833401348799067.correct : P2447833401348799067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028892] [A028892.P2447833401348799067.a, A028892.P5173531447932648388.a] [A079285, A079285.P4557947125222313800.a, A097896, A097896.P18212603294401441639.a]

end A028892

/-! ## A028892.P12568009203448181741

`2*A000045(n)-A295619(n)`
-/

namespace A028892.P12568009203448181741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 n - A295619 n

end

end A028892.P12568009203448181741

namespace A028892

/-- `2*A000045(n)-A295619(n)` -/
def P12568009203448181741.Spec : Prop :=
  ∀ n, P12568009203448181741.a n = A028892 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12568009203448181741.correct : P12568009203448181741.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028892] [A028892.P12568009203448181741.a, A028892.P5173531447932648388.a] [A000045, A000045.P11838749114346432762.a, A295619, A295619.P12942670421641341551.a]

end A028892

/-! ## A028892.P11999572017609633935

`A005672(n)+A000045(n)-A000045(n+1)`
-/

namespace A028892.P11999572017609633935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + A000045 n - A000045 (n + 1)

end

end A028892.P11999572017609633935

namespace A028892

/-- `A005672(n)+A000045(n)-A000045(n+1)` -/
def P11999572017609633935.Spec : Prop :=
  ∀ n, P11999572017609633935.a n = A028892 n

end A028892

/-! ## A028892.P5230865772759635547

`A295730(n)-A005672(n+1)`
-/

namespace A028892.P5230865772759635547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 n - A005672 (n + 1)

end

end A028892.P5230865772759635547

namespace A028892

/-- `A295730(n)-A005672(n+1)` -/
def P5230865772759635547.Spec : Prop :=
  ∀ n, P5230865772759635547.a n = A028892 n

end A028892

/-! ## A028892.P9137757523029372592

`A079289(n+1)-A163733(n+3)`
-/

namespace A028892.P9137757523029372592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079289 (n + 1) - A163733 (n + 3)

end

end A028892.P9137757523029372592

namespace A028892

/-- `A079289(n+1)-A163733(n+3)` -/
def P9137757523029372592.Spec : Prop :=
  ∀ n, P9137757523029372592.a n = A028892 n

end A028892

/-! ## A028892.P15191801927870097007

`A079289(n+1)-(A000045(n+1)+A000045(n+1))`
-/

namespace A028892.P15191801927870097007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079289 (n + 1) - (A000045 (n + 1) + A000045 (n + 1))

end

end A028892.P15191801927870097007

namespace A028892

/-- `A079289(n+1)-(A000045(n+1)+A000045(n+1))` -/
def P15191801927870097007.Spec : Prop :=
  ∀ n, P15191801927870097007.a n = A028892 n

end A028892

/-!
# A028894: a(n) = either 4a(n-1)+1 or 4a(n-1)+3 depending on corresponding term of A005614, +1 for 0, +3 for 1.

The programs for A028894, the canonical program `A028894.P10298057160581444621` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028894 has offset 1).

The definition of A028894 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A028894.P10298057160581444621

`A050141(n+1)+4*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A028894

/-- `A050141(n+1)+4*a(n-1)` -/
def P10298057160581444621.Spec : Prop :=
  ∀ n, P10298057160581444621.a n = A028894 (n + 1)

theorem P10298057160581444621.correct : P10298057160581444621.Spec := by
  intro n
  simp only [A028894, Nat.add_sub_cancel]

end A028894

/-! ## A028894.P16070671161907338528

`or(4*a(n-1)+1, A014675(n))` with `a(0)=1`
-/

namespace A028894.P16070671161907338528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (4 * a (n - 1) + 1) (A014675 n)

end

end A028894.P16070671161907338528

namespace A028894

/-- `or(4*a(n-1)+1, A014675(n))` -/
def P16070671161907338528.Spec : Prop :=
  ∀ n, P16070671161907338528.a n = A028894 (n + 1)

end A028894

/-! ## A028894.P15605157389877314183

`xor(∑[floor(4^n/2)], A066744(n+1))`
-/

namespace A028894.P15605157389877314183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 ^ n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (∑ j ∈ Finset.range (n + 1), f1 j) (A066744 (n + 1))

end

end A028894.P15605157389877314183

namespace A028894

/-- `xor(∑[floor(4^n/2)], A066744(n+1))` -/
def P15605157389877314183.Spec : Prop :=
  ∀ n, P15605157389877314183.a n = A028894 (n + 1)

end A028894

/-! ## A028894.P6797777731478165049

`or(4*a(n-1), Δ[A284625(n+1)])` with `a(0)=1`
-/

namespace A028894.P6797777731478165049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284625 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (4 * a (n - 1)) (f1 (n + 1) - f1 n)

end

end A028894.P6797777731478165049

namespace A028894

/-- `or(4*a(n-1), Δ[A284625(n+1)])` -/
def P6797777731478165049.Spec : Prop :=
  ∀ n, P6797777731478165049.a n = A028894 (n + 1)

end A028894

/-! ## A028894.P10447165724551684144

`A080675(n+1)-A066744(n+1)`
-/

namespace A028894.P10447165724551684144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080675 (n + 1) - A066744 (n + 1)

end

end A028894.P10447165724551684144

namespace A028894

/-- `A080675(n+1)-A066744(n+1)` -/
def P10447165724551684144.Spec : Prop :=
  ∀ n, P10447165724551684144.a n = A028894 (n + 1)

end A028894

/-! ## A028894.P11556286026058914163

`A321421(n)+1-A066744(n+1)`
-/

namespace A028894.P11556286026058914163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321421 n + (1 - A066744 (n + 1))

end

end A028894.P11556286026058914163

namespace A028894

/-- `A321421(n)+1-A066744(n+1)` -/
def P11556286026058914163.Spec : Prop :=
  ∀ n, P11556286026058914163.a n = A028894 (n + 1)

end A028894

/-! ## A028894.P4742722983080812924

`Δ[A276886(n+2)]+4*a(n-1)` with `a(0)=1`
-/

namespace A028894.P4742722983080812924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276886 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + 4 * a (n - 1)

end

end A028894.P4742722983080812924

namespace A028894

/-- `Δ[A276886(n+2)]+4*a(n-1)` -/
def P4742722983080812924.Spec : Prop :=
  ∀ n, P4742722983080812924.a n = A028894 (n + 1)

end A028894

/-!
# A028895: 5 times triangular numbers: a(n) = 5*n*(n+1)/2.

The programs for A028895, the canonical program `A028895.P13551597639118349483` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028895 has offset 0).

The definition of A028895 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*n*(n+1)/2` (program `A028895.P9457771658002208055`, by `A028895.P9457771658002208055.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028895.P16321093393754925846

`ogf(5x/(1-3x+3x^2-x^3))`
-/

namespace A028895.P16321093393754925846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5] [1, -3, 3, -1] n

end

end A028895.P16321093393754925846

namespace A028895

/-- `ogf(5x/(1-3x+3x^2-x^3))` -/
def P16321093393754925846.Spec : Prop :=
  ∀ n, P16321093393754925846.a n = A028895 n

/-- Found by the tactic `generating_function`. -/
theorem P16321093393754925846.correct : P16321093393754925846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028895, Nat.add_sub_cancel, A028895.P16321093393754925846.a, A028895.P13551597639118349483.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A028895

/-! ## A028895.P9457771658002208055

`5*n*(n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A028895.P9457771658002208055
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * n * (n + 1) : ℚ) / 2

end

end A028895.P9457771658002208055

namespace A028895

/-- `5*n*(n+1)/2` -/
def P9457771658002208055.Spec : Prop :=
  ∀ n, P9457771658002208055.a n = (A028895 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9457771658002208055.correct : P9457771658002208055.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A028895, Nat.add_sub_cancel, A028895.P9457771658002208055.a, A028895.P13551597639118349483.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A028895, Nat.add_sub_cancel, A028895.P9457771658002208055.a, A028895.P13551597639118349483.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A028895

/-! ## A028895.P13551597639118349483

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=5, a(2)=15`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028895

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P13551597639118349483.Spec : Prop :=
  ∀ n, P13551597639118349483.a n = A028895 n

theorem P13551597639118349483.correct : P13551597639118349483.Spec := by
  intro n
  simp only [A028895]

end A028895

/-! ## A028895.P991687625723063011

`A005891(n)-1`
-/

namespace A028895.P991687625723063011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 n - 1

end

end A028895.P991687625723063011

namespace A028895

/-- `A005891(n)-1` -/
def P991687625723063011.Spec : Prop :=
  ∀ n, P991687625723063011.a n = A028895 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P991687625723063011.correct : P991687625723063011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028895] [A028895.P991687625723063011.a, A028895.P13551597639118349483.a] [A005891, A005891.P7384459603047225477.a]

end A028895

/-! ## A028895.P5477080092532891028

`5*A000217(n)`
-/

namespace A028895.P5477080092532891028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000217 n

end

end A028895.P5477080092532891028

namespace A028895

/-- `5*A000217(n)` -/
def P5477080092532891028.Spec : Prop :=
  ∀ n, P5477080092532891028.a n = A028895 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5477080092532891028.correct : P5477080092532891028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028895] [A028895.P5477080092532891028.a, A028895.P13551597639118349483.a] [A000217, A000217.P10269402890581615239.a]

end A028895

/-! ## A028895.P11279790313613202456

`A055998(3*n)-A055998(2*n)`
-/

namespace A028895.P11279790313613202456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055998 (3 * n) - A055998 (2 * n)

end

end A028895.P11279790313613202456

namespace A028895

/-- `A055998(3*n)-A055998(2*n)` -/
def P11279790313613202456.Spec : Prop :=
  ∀ n, P11279790313613202456.a n = A028895 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11279790313613202456.correct : P11279790313613202456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A028895] [A028895.P11279790313613202456.a, A028895.P13551597639118349483.a] [A055998, A055998.P11381458021141887221.a]

end A028895

/-! ## A028895.P5167755661154623776

`A130520(5*n+4)`
-/

namespace A028895.P5167755661154623776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130520 (5 * n + 4)

end

end A028895.P5167755661154623776

namespace A028895

/-- `A130520(5*n+4)` -/
def P5167755661154623776.Spec : Prop :=
  ∀ n, P5167755661154623776.a n = A028895 n

end A028895

/-! ## A028895.P14255052844294417334

`5*C(n+1, 2)`
-/

namespace A028895.P14255052844294417334
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * Nat.choose (n + 1) 2

end

end A028895.P14255052844294417334

namespace A028895

/-- `5*C(n+1, 2)` -/
def P14255052844294417334.Spec : Prop :=
  ∀ n, (P14255052844294417334.a n : ℤ) = A028895 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14255052844294417334.correct : P14255052844294417334.Spec := by
  sequence_tactic Tactics.keepers_merged [A028895] [A028895.P14255052844294417334.a, A028895.P13551597639118349483.a] []

end A028895

/-! ## A028895.P3244854910256678278

`∑[n/cos(atan(2))²]`
-/

namespace A028895.P3244854910256678278
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / Real.cos (Real.arctan (2 : ℝ)) ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028895.P3244854910256678278

namespace A028895

/-- `∑[n/cos(atan(2))²]` -/
def P3244854910256678278.Spec : Prop :=
  ∀ n, P3244854910256678278.a n = (A028895 n : ℝ)

end A028895

/-! ## A028895.P14270200659008096314

`∑[n/sin(acot(2))²]`
-/

namespace A028895.P14270200659008096314
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / Real.sin (SequenceMachineLib.acot (2 : ℝ)) ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028895.P14270200659008096314

namespace A028895

/-- `∑[n/sin(acot(2))²]` -/
def P14270200659008096314.Spec : Prop :=
  ∀ n, P14270200659008096314.a n = (A028895 n : ℝ)

end A028895

/-! ## A028895.P7291835204690527688

`lcm(5, ∑[n]+1)-5`
-/

namespace A028895.P7291835204690527688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 5 (∑ j ∈ Finset.range (n + 1), f1 j + 1) : ℤ) - 5

end

end A028895.P7291835204690527688

namespace A028895

/-- `lcm(5, ∑[n]+1)-5` -/
def P7291835204690527688.Spec : Prop :=
  ∀ n, P7291835204690527688.a n = A028895 n

end A028895

/-! ## A028895.P1554009089815481325

`∑[a(n-1)+5]` with `a(0)=0`
-/

namespace A028895.P1554009089815481325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028895.P1554009089815481325

namespace A028895

/-- `∑[a(n-1)+5]` -/
def P1554009089815481325.Spec : Prop :=
  ∀ n, (P1554009089815481325.a n : ℤ) = A028895 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1554009089815481325.correct : P1554009089815481325.Spec := by
  sequence_tactic Tactics.keepers_merged [A028895] [A028895.P1554009089815481325.f1, A028895.P1554009089815481325.a, A028895.P13551597639118349483.a] []

end A028895

/-! ## A028895.P17443016203777501324

`5*(n²-C(n, 2))`
-/

namespace A028895.P17443016203777501324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * ((n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ))

end

end A028895.P17443016203777501324

namespace A028895

/-- `5*(n²-C(n, 2))` -/
def P17443016203777501324.Spec : Prop :=
  ∀ n, P17443016203777501324.a n = A028895 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17443016203777501324.correct : P17443016203777501324.Spec := by
  sequence_tactic Tactics.keepers_merged [A028895] [A028895.P17443016203777501324.a, A028895.P13551597639118349483.a] []

end A028895

/-! ## A028895.P6095936474527468434

`3*cosh(log(3))*∑[n]`
-/

namespace A028895.P6095936474527468434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  3 * Real.cosh (Real.log (3 : ℝ)) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)

end

end A028895.P6095936474527468434

namespace A028895

/-- `3*cosh(log(3))*∑[n]` -/
def P6095936474527468434.Spec : Prop :=
  ∀ n, P6095936474527468434.a n = (A028895 n : ℝ)

end A028895

/-! ## A028895.P1410279310652545285

`∑[n]/(1-tanh(log(3)))`
-/

namespace A028895.P1410279310652545285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / (1 - Real.tanh (Real.log (3 : ℝ)))

end

end A028895.P1410279310652545285

namespace A028895

/-- `∑[n]/(1-tanh(log(3)))` -/
def P1410279310652545285.Spec : Prop :=
  ∀ n, P1410279310652545285.a n = (A028895 n : ℝ)

end A028895

/-! ## A028895.P9446327000589791208

`3/tanh(log(2))*∑[n]`
-/

namespace A028895.P9446327000589791208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  3 / Real.tanh (Real.log (2 : ℝ)) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)

end

end A028895.P9446327000589791208

namespace A028895

/-- `3/tanh(log(2))*∑[n]` -/
def P9446327000589791208.Spec : Prop :=
  ∀ n, P9446327000589791208.a n = (A028895 n : ℝ)

end A028895

/-! ## A028895.P675998987405300824

`∑[ogf(5x/(1-2x+x^2))]`
-/

namespace A028895.P675998987405300824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028895.P675998987405300824

namespace A028895

/-- `∑[ogf(5x/(1-2x+x^2))]` -/
def P675998987405300824.Spec : Prop :=
  ∀ n, P675998987405300824.a n = A028895 n

/-- Found by the tactic `keepers_merged`. -/
theorem P675998987405300824.correct : P675998987405300824.Spec := by
  sequence_tactic Tactics.keepers_merged [A028895] [A028895.P675998987405300824.f1, A028895.P675998987405300824.a, A028895.P13551597639118349483.a] []

end A028895

/-! ## A028895.P393704932014260658

`5*n+a(n-1)` with `a(0)=0`
-/

namespace A028895.P393704932014260658
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  5 * n + a (n - 1)

end

end A028895.P393704932014260658

namespace A028895

/-- `5*n+a(n-1)` -/
def P393704932014260658.Spec : Prop :=
  ∀ n, (P393704932014260658.a n : ℤ) = A028895 n

/-- Found by the tactic `keepers_merged`. -/
theorem P393704932014260658.correct : P393704932014260658.Spec := by
  sequence_tactic Tactics.keepers_merged [A028895] [A028895.P393704932014260658.a, A028895.P13551597639118349483.a] []

end A028895

/-! ## A028895.P6665054185751016801

`abs(∑[a(n-1)-5])` with `a(0)=0`
-/

namespace A028895.P6665054185751016801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A028895.P6665054185751016801

namespace A028895

/-- `abs(∑[a(n-1)-5])` -/
def P6665054185751016801.Spec : Prop :=
  ∀ n, P6665054185751016801.a n = A028895 n

end A028895

/-! ## A028895.P13967079988738365838

`-∑[a(n-1)-5]` with `a(0)=0`
-/

namespace A028895.P13967079988738365838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A028895.P13967079988738365838

namespace A028895

/-- `-∑[a(n-1)-5]` -/
def P13967079988738365838.Spec : Prop :=
  ∀ n, P13967079988738365838.a n = A028895 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13967079988738365838.correct : P13967079988738365838.Spec := by
  sequence_tactic Tactics.keepers_merged [A028895] [A028895.P13967079988738365838.f1, A028895.P13967079988738365838.a, A028895.P13551597639118349483.a] []

end A028895

/-!
# A028896: 6 times triangular numbers: a(n) = 3*n*(n+1).

The programs for A028896, the canonical program `A028896.P3776891904721443318` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028896 has offset 0).

The definition of A028896 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*n*(n+1)` (program `A028896.P3776891904721443318`, by `A028896.P3776891904721443318.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A028896.P3776891904721443318

`3*n*(n+1)`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028896

/-- `3*n*(n+1)` -/
def P3776891904721443318.Spec : Prop :=
  ∀ n, (P3776891904721443318.a n : ℤ) = A028896 n

theorem P3776891904721443318.correct : P3776891904721443318.Spec := by
  intro n
  simp only [A028896]

end A028896

/-! ## A028896.P2452661834564864193

`ogf(6x/(1-3x+3x^2-x^3))`
-/

namespace A028896.P2452661834564864193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -3, 3, -1] n

end

end A028896.P2452661834564864193

namespace A028896

/-- `ogf(6x/(1-3x+3x^2-x^3))` -/
def P2452661834564864193.Spec : Prop :=
  ∀ n, P2452661834564864193.a n = A028896 n

/-- Found by the tactic `generating_function`. -/
theorem P2452661834564864193.correct : P2452661834564864193.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A028896, Nat.add_sub_cancel, A028896.P2452661834564864193.a, A028896.P3776891904721443318.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A028896

/-! ## A028896.P11305040366140986396

`A003215(n)-1`
-/

namespace A028896.P11305040366140986396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 n - 1

end

end A028896.P11305040366140986396

namespace A028896

/-- `A003215(n)-1` -/
def P11305040366140986396.Spec : Prop :=
  ∀ n, P11305040366140986396.a n = A028896 n

/-- Found by the tactic `unfold_references`. -/
theorem P11305040366140986396.correct : P11305040366140986396.Spec := by
  intro n
  simp only [A028896, Nat.add_sub_cancel, A028896.P11305040366140986396.a, A028896.P3776891904721443318.a, A003215, A003215.P5851317289441473820.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028896

/-! ## A028896.P15084588591304242675

`A049598(n)/2`
-/

namespace A028896.P15084588591304242675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049598 n : ℚ) / 2

end

end A028896.P15084588591304242675

namespace A028896

/-- `A049598(n)/2` -/
def P15084588591304242675.Spec : Prop :=
  ∀ n, P15084588591304242675.a n = (A028896 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15084588591304242675.correct : P15084588591304242675.Spec := by
  intro n
  simp only [A028896, Nat.add_sub_cancel, A028896.P15084588591304242675.a, A028896.P3776891904721443318.a, A049598, A049598.P15670095646145140517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028896

/-! ## A028896.P2516889442152459352

`A049450(n)+4*n`
-/

namespace A028896.P2516889442152459352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049450 n + (4 * n : ℤ)

end

end A028896.P2516889442152459352

namespace A028896

/-- `A049450(n)+4*n` -/
def P2516889442152459352.Spec : Prop :=
  ∀ n, P2516889442152459352.a n = A028896 n

/-- Found by the tactic `unfold_references`. -/
theorem P2516889442152459352.correct : P2516889442152459352.Spec := by
  intro n
  simp only [A028896, Nat.add_sub_cancel, A028896.P2516889442152459352.a, A028896.P3776891904721443318.a, A049450, A049450.P1815257678583562472.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028896

/-! ## A028896.P14561838296854139928

`A033996(n)-A002378(n)`
-/

namespace A028896.P14561838296854139928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033996 n - A002378 n

end

end A028896.P14561838296854139928

namespace A028896

/-- `A033996(n)-A002378(n)` -/
def P14561838296854139928.Spec : Prop :=
  ∀ n, P14561838296854139928.a n = A028896 n

/-- Found by the tactic `unfold_references`. -/
theorem P14561838296854139928.correct : P14561838296854139928.Spec := by
  intro n
  simp only [A028896, Nat.add_sub_cancel, A028896.P14561838296854139928.a, A028896.P3776891904721443318.a, A002378, A002378.P6342434596694243671.a, A033996, A033996.P3972738276246908348.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028896

/-! ## A028896.P15413918511649950962

`A124080(n)-A046092(n)`
-/

namespace A028896.P15413918511649950962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124080 n - A046092 n

end

end A028896.P15413918511649950962

namespace A028896

/-- `A124080(n)-A046092(n)` -/
def P15413918511649950962.Spec : Prop :=
  ∀ n, P15413918511649950962.a n = A028896 n

/-- Found by the tactic `unfold_references`. -/
theorem P15413918511649950962.correct : P15413918511649950962.Spec := by
  intro n
  simp only [A028896, Nat.add_sub_cancel, A028896.P15413918511649950962.a, A028896.P3776891904721443318.a, A046092, A046092.P16411658895297056450.a, A124080, A124080.P13908832204994963490.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A028896

/-! ## A028896.P14214023247448353552

`A174709(6*n+5)`
-/

namespace A028896.P14214023247448353552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174709 (6 * n + 5)

end

end A028896.P14214023247448353552

namespace A028896

/-- `A174709(6*n+5)` -/
def P14214023247448353552.Spec : Prop :=
  ∀ n, P14214023247448353552.a n = A028896 n

end A028896

/-! ## A028896.P15083883203051796949

`xor(1, Δ[n^3])`
-/

namespace A028896.P15083883203051796949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A028896.P15083883203051796949

namespace A028896

/-- `xor(1, Δ[n^3])` -/
def P15083883203051796949.Spec : Prop :=
  ∀ n, P15083883203051796949.a n = A028896 n

end A028896

/-! ## A028896.P6367752822906946435

`∑[n]/tan(acot(6))`
-/

namespace A028896.P6367752822906946435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / Real.tan (SequenceMachineLib.acot (6 : ℝ))

end

end A028896.P6367752822906946435

namespace A028896

/-- `∑[n]/tan(acot(6))` -/
def P6367752822906946435.Spec : Prop :=
  ∀ n, P6367752822906946435.a n = (A028896 n : ℝ)

end A028896

/-! ## A028896.P4862558691243625549

`∑[n]/cot(atan(6))`
-/

namespace A028896.P4862558691243625549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / Real.cot (Real.arctan (6 : ℝ))

end

end A028896.P4862558691243625549

namespace A028896

/-- `∑[n]/cot(atan(6))` -/
def P4862558691243625549.Spec : Prop :=
  ∀ n, P4862558691243625549.a n = (A028896 n : ℝ)

end A028896

/-! ## A028896.P7798639286214006697

`and(Δ[n^3], -2)`
-/

namespace A028896.P7798639286214006697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) (-2)

end

end A028896.P7798639286214006697

namespace A028896

/-- `and(Δ[n^3], -2)` -/
def P7798639286214006697.Spec : Prop :=
  ∀ n, P7798639286214006697.a n = A028896 n

end A028896

/-! ## A028896.P10246851723443832094

`6*C(n+1, 2)`
-/

namespace A028896.P10246851723443832094
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.choose (n + 1) 2

end

end A028896.P10246851723443832094

namespace A028896

/-- `6*C(n+1, 2)` -/
def P10246851723443832094.Spec : Prop :=
  ∀ n, (P10246851723443832094.a n : ℤ) = A028896 n

/-- Found by the tactic `unfold_references`. -/
theorem P10246851723443832094.correct : P10246851723443832094.Spec := by
  intro n
  simp only [A028896, Nat.add_sub_cancel, A028896.P10246851723443832094.a, A028896.P3776891904721443318.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A028896

/-! ## A028896.P16653169367925232139

`Δ[lcm(n, n²-1)]`
-/

namespace A028896.P16653169367925232139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) ((n ^ 2 : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A028896.P16653169367925232139

namespace A028896

/-- `Δ[lcm(n, n²-1)]` -/
def P16653169367925232139.Spec : Prop :=
  ∀ n, P16653169367925232139.a n = A028896 n

end A028896

/-! ## A028896.P18105765091685179047

`lcm(2, 1-Δ[n^3])`
-/

namespace A028896.P18105765091685179047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A028896.P18105765091685179047

namespace A028896

/-- `lcm(2, 1-Δ[n^3])` -/
def P18105765091685179047.Spec : Prop :=
  ∀ n, (P18105765091685179047.a n : ℤ) = A028896 n

end A028896

/-! ## A028896.P8037119623785492802

`∑[a(n-1)+6]` with `a(0)=0`
-/

namespace A028896.P8037119623785492802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028896.P8037119623785492802

namespace A028896

/-- `∑[a(n-1)+6]` -/
def P8037119623785492802.Spec : Prop :=
  ∀ n, (P8037119623785492802.a n : ℤ) = A028896 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8037119623785492802.correct : P8037119623785492802.Spec := by
  sequence_tactic Tactics.keepers_merged [A028896] [A028896.P8037119623785492802.f1, A028896.P8037119623785492802.a, A028896.P3776891904721443318.a] []

end A028896

/-! ## A028896.P7602343947323409578

`or(1, Δ[n^3])-1`
-/

namespace A028896.P7602343947323409578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) - 1

end

end A028896.P7602343947323409578

namespace A028896

/-- `or(1, Δ[n^3])-1` -/
def P7602343947323409578.Spec : Prop :=
  ∀ n, P7602343947323409578.a n = A028896 n

end A028896

/-! ## A028896.P771731375991112404

`Δ[Δ[C(n, 2)²]]-1`
-/

namespace A028896.P771731375991112404
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A028896.P771731375991112404

namespace A028896

/-- `Δ[Δ[C(n, 2)²]]-1` -/
def P771731375991112404.Spec : Prop :=
  ∀ n, P771731375991112404.a n = A028896 n

/-- Found by the tactic `unfold_references`. -/
theorem P771731375991112404.correct : P771731375991112404.Spec := by
  intro n
  simp only [A028896, Nat.add_sub_cancel, A028896.P771731375991112404.f2, A028896.P771731375991112404.f1, A028896.P771731375991112404.a, A028896.P3776891904721443318.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A028896

/-! ## A028896.P6673070871537078825

`∑[ogf(6x/(1-2x+x^2))]`
-/

namespace A028896.P6673070871537078825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A028896.P6673070871537078825

namespace A028896

/-- `∑[ogf(6x/(1-2x+x^2))]` -/
def P6673070871537078825.Spec : Prop :=
  ∀ n, P6673070871537078825.a n = A028896 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6673070871537078825.correct : P6673070871537078825.Spec := by
  sequence_tactic Tactics.keepers_merged [A028896] [A028896.P6673070871537078825.f1, A028896.P6673070871537078825.a, A028896.P3776891904721443318.a] []

end A028896

/-! ## A028896.P16350927260073934038

`abs(∑[a(n-1)-6])` with `a(0)=0`
-/

namespace A028896.P16350927260073934038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A028896.P16350927260073934038

namespace A028896

/-- `abs(∑[a(n-1)-6])` -/
def P16350927260073934038.Spec : Prop :=
  ∀ n, P16350927260073934038.a n = A028896 n

end A028896

/-!
# A028897: If n = Sum c_i 10^i then a(n) = Sum c_i 2^i.

The programs for A028897, the canonical program `A028897.P7904796263948260869` is in `Seq.B000.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A028897 has offset 0).

The definition of A028897 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A028897.P7904796263948260869

`2*a(floor(n/10))+n%10` with `a(0)=0`

The canonical program, it is in `Seq.B000.C006`.
-/

namespace A028897

/-- `2*a(floor(n/10))+n%10` -/
def P7904796263948260869.Spec : Prop :=
  ∀ n, (P7904796263948260869.a n : ℤ) = A028897 n

theorem P7904796263948260869.correct : P7904796263948260869.Spec := by
  intro n
  simp only [A028897]

end A028897

/-! ## A028897.P12288055906248152063

`A055644(A102491(1+n))%98`
-/

namespace A028897.P12288055906248152063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055644 (A102491 (1 + n)).toNat) 98

end

end A028897.P12288055906248152063

namespace A028897

/-- `A055644(A102491(1+n))%98` -/
def P12288055906248152063.Spec : Prop :=
  ∀ n, P12288055906248152063.a n = A028897 n

end A028897

/-! ## A028897.P404519832511281209

`and(or(30, n), A244158(n))`
-/

namespace A028897.P404519832511281209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (Nat.lor 30 n : ℤ) (A244158 n)

end

end A028897.P404519832511281209

namespace A028897

/-- `and(or(30, n), A244158(n))` -/
def P404519832511281209.Spec : Prop :=
  ∀ n, P404519832511281209.a n = A028897 n

end A028897

/-! ## A028897.P406635336992134933

`and(A081594(n), A244158(n))`
-/

namespace A028897.P406635336992134933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A081594 n) (A244158 n)

end

end A028897.P406635336992134933

namespace A028897

/-- `and(A081594(n), A244158(n))` -/
def P406635336992134933.Spec : Prop :=
  ∀ n, P406635336992134933.a n = A028897 n

end A028897

/-! ## A028897.P594174066972377772

`and(-A040001(n), A244158(n))`
-/

namespace A028897.P594174066972377772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A040001 n) (A244158 n)

end

end A028897.P594174066972377772

namespace A028897

/-- `and(-A040001(n), A244158(n))` -/
def P594174066972377772.Spec : Prop :=
  ∀ n, P594174066972377772.a n = A028897 n

end A028897

/-! ## A028897.P15581047705859141348

`A033930(A051022(n))%(n+1)`
-/

namespace A028897.P15581047705859141348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033930 (A051022 n).toNat) (n + 1 : ℤ)

end

end A028897.P15581047705859141348

namespace A028897

/-- `A033930(A051022(n))%(n+1)` -/
def P15581047705859141348.Spec : Prop :=
  ∀ n, P15581047705859141348.a n = A028897 n

end A028897

/-! ## A028897.P10183007126158122355

`A244158(n)-A059995(floor(sqrt(n)))`
-/

namespace A028897.P10183007126158122355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244158 n - A059995 (Nat.sqrt n)

end

end A028897.P10183007126158122355

namespace A028897

/-- `A244158(n)-A059995(floor(sqrt(n)))` -/
def P10183007126158122355.Spec : Prop :=
  ∀ n, P10183007126158122355.a n = A028897 n

end A028897

/-! ## A028897.P8572587934141672150

`xor(A059995(floor(n/10)), A244158(n))`
-/

namespace A028897.P8572587934141672150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A059995 ⌊(n : ℚ) / 10⌋.toNat) (A244158 n)

end

end A028897.P8572587934141672150

namespace A028897

/-- `xor(A059995(floor(n/10)), A244158(n))` -/
def P8572587934141672150.Spec : Prop :=
  ∀ n, P8572587934141672150.a n = A028897 n

end A028897

/-! ## A028897.P1022798113574255790

`A244158(n)-A054899(A054899(n))`
-/

namespace A028897.P1022798113574255790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244158 n - A054899 (A054899 n).toNat

end

end A028897.P1022798113574255790

namespace A028897

/-- `A244158(n)-A054899(A054899(n))` -/
def P1022798113574255790.Spec : Prop :=
  ∀ n, P1022798113574255790.a n = A028897 n

end A028897

/-! ## A028897.P10156595392984551984

`A007953(A056142(n))`
-/

namespace A028897.P10156595392984551984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A056142 n).toNat

end

end A028897.P10156595392984551984

namespace A028897

/-- `A007953(A056142(n))` -/
def P10156595392984551984.Spec : Prop :=
  ∀ n, P10156595392984551984.a n = A028897 n

end A028897

/-!
# A028899: Map n = Sum c_i 10^i to a(n) = Sum c_i 4^i.

The programs for A028899, there is no canonical definition to state claims against.
-/

/-! ## A028899.P15892858519364181346

`A028897(A051022(n))`
-/

namespace A028899.P15892858519364181346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028897 (A051022 n).toNat

end

end A028899.P15892858519364181346

/-! ## A028899.P3292115677471484784

`A122639(n)%A004281(n)`
-/

namespace A028899.P3292115677471484784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122639 n) (A004281 n)

end

end A028899.P3292115677471484784

/-! ## A028899.P291161568781360861

`A244158(A118761(n+1))`
-/

namespace A028899.P291161568781360861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244158 (A118761 (n + 1)).toNat

end

end A028899.P291161568781360861

