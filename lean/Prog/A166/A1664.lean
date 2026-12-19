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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C052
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
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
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
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A166401: Positive integers n where (the largest divisor of n that is <= sqrt(n)) divides (the smallest divisor of n that is >= sqrt(n)).

The programs for A166401, there is no canonical definition to state claims against.
-/

/-! ## A166401.P4461972596441895470

`∪[A000961(n+1), A166402(n+1)]`
-/

namespace A166401.P4461972596441895470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P4461972596441895470

/-! ## A166401.P16702164094353733287

`∪[A000961(1+n), A166403(n+1)]`
-/

namespace A166401.P16702164094353733287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166403 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P16702164094353733287

/-! ## A166401.P5957141777606912357

`∪[A008578(n+1), A166402(n+1)]`
-/

namespace A166401.P5957141777606912357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P5957141777606912357

/-! ## A166401.P1509980741339147214

`∪[A033946(n+1), A166402(n+1)]`
-/

namespace A166401.P1509980741339147214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P1509980741339147214

/-! ## A166401.P12498043709055576842

`∪[A046022(n+1), A166402(n+1)]`
-/

namespace A166401.P12498043709055576842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P12498043709055576842

/-! ## A166401.P15281247883084316423

`∪[A067126(n+1), A166402(n+1)]`
-/

namespace A166401.P15281247883084316423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P15281247883084316423

/-! ## A166401.P5816274747955183437

`∪[A074583(n+1), A166402(n+1)]`
-/

namespace A166401.P5816274747955183437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074583 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P5816274747955183437

/-! ## A166401.P14672644215067521606

`∪[A084400(n+1), A166402(n+1)]`
-/

namespace A166401.P14672644215067521606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084400 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P14672644215067521606

/-! ## A166401.P5337545790310326127

`∪[A115975(n+1), A166402(n+1)]`
-/

namespace A166401.P5337545790310326127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P5337545790310326127

/-! ## A166401.P4221174308587826991

`∪[A164336(n+1), A166402(n+1)]`
-/

namespace A166401.P4221174308587826991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P4221174308587826991

/-! ## A166401.P5705192285045753564

`∪[A166402(n+1), A166684(n+1)]`
-/

namespace A166401.P5705192285045753564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166684 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P5705192285045753564

/-! ## A166401.P6002979370352918661

`∪[A174090(n+1), A166402(n+1)]`
-/

namespace A166401.P6002979370352918661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P6002979370352918661

/-! ## A166401.P17460762192801906780

`∪[A166402(n+1), A235868(n+1)]`
-/

namespace A166401.P17460762192801906780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235868 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P17460762192801906780

/-! ## A166401.P12288012907688211755

`∪[A166402(n+1), A284696(n+1)]`
-/

namespace A166401.P12288012907688211755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284696 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166401.P12288012907688211755

/-! ## A166401.P6094057013194583461

`lt[A101257(n+1), 1]+1`
-/

namespace A166401.P6094057013194583461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101257 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A166401.P6094057013194583461

/-! ## A166401.P2491689772895671311

`record[gcd(n+1, A139717(n+1))]`
-/

namespace A166401.P2491689772895671311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A139717 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A166401.P2491689772895671311

/-! ## A166401.P17352511989217256378

`record[A000188(n+1)*A033677(n+1)]`
-/

namespace A166401.P17352511989217256378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (n + 1) * A033677 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A166401.P17352511989217256378

/-! ## A166401.P6549037182493854625

`eq[A033676(n+1)², A008833(n+1)]+1`
-/

namespace A166401.P6549037182493854625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A166401.P6549037182493854625

/-! ## A166401.P13740737813543948783

`record[A033677(n+1)+n+1-A019554(n+1)]`
-/

namespace A166401.P13740737813543948783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1) + ((n + 1 : ℤ) - A019554 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A166401.P13740737813543948783

/-!
# A166402: Composite terms of sequence A166401.

The programs for A166402, there is no canonical definition to state claims against.
-/

/-! ## A166402.P243374418560693159

`∪[A166403(n+1), A246547(n+1)]`
-/

namespace A166402.P243374418560693159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166403 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P243374418560693159

/-! ## A166402.P12350560920183415212

`∩[A013929(n+1), A166401(n+1)]`
-/

namespace A166402.P12350560920183415212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P12350560920183415212

/-! ## A166402.P18265142116628073330

`∩[A057109(n+1), A166401(n+1)]`
-/

namespace A166402.P18265142116628073330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P18265142116628073330

/-! ## A166402.P9560171251878571332

`∩[A069189(n+1), A166401(n+1)]`
-/

namespace A166402.P9560171251878571332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069189 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P9560171251878571332

/-! ## A166402.P11621690074482020471

`∩[A070003(n+1), A166401(n+1)]`
-/

namespace A166402.P11621690074482020471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070003 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P11621690074482020471

/-! ## A166402.P9852816901301479085

`∩[A122145(n+1), A166401(n+1)]`
-/

namespace A166402.P9852816901301479085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P9852816901301479085

/-! ## A166402.P7216434448596390466

`∩[A166401(n+1), A328014(n+1)]`
-/

namespace A166402.P7216434448596390466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P7216434448596390466

/-! ## A166402.P14862801626739879426

`∩[A166401(n+1), A376715(n+1)]`
-/

namespace A166402.P14862801626739879426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376715 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P14862801626739879426

/-! ## A166402.P17665895901159594171

`∩[A166401(n+1), A388654(n+1)]`
-/

namespace A166402.P17665895901159594171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388654 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P17665895901159594171

/-! ## A166402.P14030404163969776453

`∩[A140269(n+1), A166401(n+1)]`
-/

namespace A166402.P14030404163969776453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140269 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P14030404163969776453

/-! ## A166402.P885761482219597301

`filter[A166401(n+1), A066247(#)]`
-/

namespace A166402.P885761482219597301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A166402.P885761482219597301

/-! ## A166402.P308682002300944736

`filter[A166401(n+1), A319988(#)]`
-/

namespace A166402.P308682002300944736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A319988 (f1 j).toNat = 1) n)

end

end A166402.P308682002300944736

/-! ## A166402.P7223057813930132411

`filter[A166401(n+1), A345951(#)]`
-/

namespace A166402.P7223057813930132411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345951 (f1 j).toNat = 1) n)

end

end A166402.P7223057813930132411

/-! ## A166402.P11725247751932544302

`filter[A166401(n+1), A345952(#)]`
-/

namespace A166402.P11725247751932544302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A345952 (f1 j).toNat = 1) n)

end

end A166402.P11725247751932544302

/-! ## A166402.P17958432792942485806

`filter[A166401(n+2), A005171(#)]`
-/

namespace A166402.P17958432792942485806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A166402.P17958432792942485806

/-! ## A166402.P10459405468453621049

`filter[A166401(n+2), A087049(#)]`
-/

namespace A166402.P10459405468453621049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A166402.P10459405468453621049

/-! ## A166402.P1138394001026081212

`∩[A166401(n+1), A269131(n+1)]`
-/

namespace A166402.P1138394001026081212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269131 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P1138394001026081212

/-! ## A166402.P16383661806162868407

`∩[A166401(n+1), A389462(n+1)]`
-/

namespace A166402.P16383661806162868407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P16383661806162868407

/-! ## A166402.P8786885836886632903

`∩[A002808(n+1), A166401(n+1)]`
-/

namespace A166402.P8786885836886632903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P8786885836886632903

/-! ## A166402.P9079378515392962382

`∩[A060679(n+1), A166401(n+1)]`
-/

namespace A166402.P9079378515392962382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060679 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166402.P9079378515392962382

/-!
# A166403: Terms of sequence A166401 that are not powers of primes.

The programs for A166403, there is no canonical definition to state claims against.
-/

/-! ## A166403.P2212315275444721850

`∩[A166402(n+1), A398375(n+1)]`
-/

namespace A166403.P2212315275444721850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P2212315275444721850

/-! ## A166403.P5472960855562344554

`filter[A166402(1+n), A355447(#)]`
-/

namespace A166403.P5472960855562344554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A166403.P5472960855562344554

/-! ## A166403.P945016398074533924

`filter[A166401(n+1), A355447(#)]`
-/

namespace A166403.P945016398074533924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A166403.P945016398074533924

/-! ## A166403.P17508749099610786107

`∩[A166401(n+1), A398375(n+1)]`
-/

namespace A166403.P17508749099610786107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P17508749099610786107

/-! ## A166403.P1420664573717589236

`∩[A166401(n+1), A375397(n+1)]`
-/

namespace A166403.P1420664573717589236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375397 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P1420664573717589236

/-! ## A166403.P4078787071378944748

`∩[A166402(n+1), A375397(n+1)]`
-/

namespace A166403.P4078787071378944748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375397 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P4078787071378944748

/-! ## A166403.P18053045708540875607

`∩[A166401(n+1), A360768(n+1)]`
-/

namespace A166403.P18053045708540875607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360768 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P18053045708540875607

/-! ## A166403.P17409909498897009107

`∩[A166402(n+1), A360768(n+1)]`
-/

namespace A166403.P17409909498897009107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360768 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P17409909498897009107

/-! ## A166403.P11182287763691895802

`∩[A166401(n+1), A284342(n+1)]`
-/

namespace A166403.P11182287763691895802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P11182287763691895802

/-! ## A166403.P13116417820662547288

`∩[A166402(n+1), A284342(n+1)]`
-/

namespace A166403.P13116417820662547288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P13116417820662547288

/-! ## A166403.P8318688343818829186

`∩[A166401(n+1), A393201(n+1)]`
-/

namespace A166403.P8318688343818829186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393201 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P8318688343818829186

/-! ## A166403.P7827806286425675618

`∩[A166402(n+1), A393201(n+1)]`
-/

namespace A166403.P7827806286425675618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393201 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P7827806286425675618

/-! ## A166403.P7145684638023548006

`∩[A126706(n+1), A166401(n+1)]`
-/

namespace A166403.P7145684638023548006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P7145684638023548006

/-! ## A166403.P9331392761693241757

`∩[A126706(n+1), A166402(n+1)]`
-/

namespace A166403.P9331392761693241757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P9331392761693241757

/-! ## A166403.P16397302415457666961

`∩[A166401(n+1), A376384(n+1)]`
-/

namespace A166403.P16397302415457666961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376384 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P16397302415457666961

/-! ## A166403.P8582919513273442547

`∩[A166402(n+1), A376384(n+1)]`
-/

namespace A166403.P8582919513273442547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376384 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P8582919513273442547

/-! ## A166403.P5557983934561403520

`∩[A166401(n+1), A389812(n+1)]`
-/

namespace A166403.P5557983934561403520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P5557983934561403520

/-! ## A166403.P9931327457491517177

`∩[A166402(n+1), A389812(n+1)]`
-/

namespace A166403.P9931327457491517177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389812 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P9931327457491517177

/-! ## A166403.P16764010025443907751

`∩[A064040(n+1), A166401(n+1)]`
-/

namespace A166403.P16764010025443907751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P16764010025443907751

/-! ## A166403.P4145747679428500956

`∩[A064040(n+1), A166402(n+1)]`
-/

namespace A166403.P4145747679428500956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A166403.P4145747679428500956

/-!
# A166404: Self-inverse permutation of natural numbers obtained by exchanging the run lengths of adjacent runs of ones and zeros in the binary expansion of n, starting from the most significant run of 1's. (See the example lines).

The programs for A166404, there is no canonical definition to state claims against.
-/

/-! ## A166404.P15826400438125909326

`A336963(A322464(n)%A054573(n+1))`
-/

namespace A166404.P15826400438125909326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336963 (Int.tmod (A322464 n) (A054573 (n + 1))).toNat

end

end A166404.P15826400438125909326

/-!
# A166405: Sum of those positive i <= 2n+1, for which J(i,2n+1)=-1. Here J(i,k) is the Jacobi symbol.

The programs for A166405, there is no canonical definition to state claims against.
-/

/-! ## A166405.P12924864586535400569

`A166406(n)+A166100(n)`
-/

namespace A166405.P12924864586535400569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166406 n + A166100 n

end

end A166405.P12924864586535400569

/-! ## A166405.P3766075281327404601

`A166100(n)+A166407(n)/3*Δ[n²]`
-/

namespace A166405.P3766075281327404601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166100 n : ℚ) + (A166407 n : ℚ) / 3 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A166405.P3766075281327404601

/-! ## A166405.P3436853564644064030

`A023896(Δ[n²])-A166100(n)`
-/

namespace A166405.P3436853564644064030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023896 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A166100 n

end

end A166405.P3436853564644064030

/-!
# A166406: a(n) = A166405(n)-A166100(n).

The programs for A166406, there is no canonical definition to state claims against.
-/

/-! ## A166406.P3076950646480976467

`A166405(n)-A166100(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A166406.P3076950646480976467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166405 n - A166100 n

end

end A166406.P3076950646480976467

/-! ## A166406.P2538473475465626606

`A166407(n)/3*Δ[n²]`
-/

namespace A166406.P2538473475465626606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166407 n : ℚ) / 3 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A166406.P2538473475465626606

/-! ## A166406.P7792808048098095475

`A005408(n)/3*A166407(n)`
-/

namespace A166406.P7792808048098095475
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005408 n : ℚ) / 3 * (A166407 n : ℚ)

end

end A166406.P7792808048098095475

/-! ## A166406.P16095221037200571810

`-A228131(A014681(A103517(n)))`
-/

namespace A166406.P16095221037200571810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A228131 (A014681 (A103517 n).toNat).toNat

end

end A166406.P16095221037200571810

/-! ## A166406.P5921511769641740826

`A023896(2*n+1)-A166100(n)-A166100(n)`
-/

namespace A166406.P5921511769641740826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023896 (2 * n + 1) - A166100 n - A166100 n

end

end A166406.P5921511769641740826

/-! ## A166406.P13536456279802566315

`A166405(n)-(A023896(2*n+1)-A166405(n))`
-/

namespace A166406.P13536456279802566315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166405 n - (A023896 (2 * n + 1) - A166405 n)

end

end A166406.P13536456279802566315

/-! ## A166406.P7996354107711526675

`-A228131(A233583(A317108(n+1)))`
-/

namespace A166406.P7996354107711526675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A228131 (A233583 (A317108 (n + 1)).toNat).toNat

end

end A166406.P7996354107711526675

/-! ## A166406.P9438136665881170004

`-A228131(A233583(A317440(n+1)))`
-/

namespace A166406.P9438136665881170004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A228131 (A233583 (A317440 (n + 1)).toNat).toNat

end

end A166406.P9438136665881170004

/-! ## A166406.P9276984315270258427

`-A228131(record[A165974(n+11)])`
-/

namespace A166406.P9276984315270258427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165974 (n + 11)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A228131 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A166406.P9276984315270258427

/-!
# A166407: a(n) = floor(3*(A166406(n)/A005408(n))).

The programs for A166407, there is no canonical definition to state claims against.
-/

/-! ## A166407.P4615300786816923372

`3*A166406(n)/A005408(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A166407.P4615300786816923372
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((A166406 n : ℚ) / (A005408 n : ℚ))

end

end A166407.P4615300786816923372

/-! ## A166407.P12416747694664699527

`floor(3*A166406(n)/A005408(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A166407.P12416747694664699527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((A166406 n : ℚ) / (A005408 n : ℚ))⌋

end

end A166407.P12416747694664699527

/-! ## A166407.P14896886481885108642

`3*A166406(n)/Δ[n²]`
-/

namespace A166407.P14896886481885108642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((A166406 n : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ))

end

end A166407.P14896886481885108642

/-! ## A166407.P10692316153566551398

`6/A016825(n)*A166406(n)`
-/

namespace A166407.P10692316153566551398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  6 / (A016825 n : ℚ) * (A166406 n : ℚ)

end

end A166407.P10692316153566551398

/-! ## A166407.P2112673449572638798

`3/A317439(n+1)*A166406(n)`
-/

namespace A166407.P2112673449572638798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 / (A317439 (n + 1) : ℚ) * (A166406 n : ℚ)

end

end A166407.P2112673449572638798

/-! ## A166407.P8209273197820623675

`(A166405(n)-A166100(n))*3/Δ[n²]`
-/

namespace A166407.P8209273197820623675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166405 n - A166100 n : ℚ) * (3 / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ))

end

end A166407.P8209273197820623675

/-!
# A166408: a(n) = floor(A166407(n)/3).

The programs for A166408, there is no canonical definition to state claims against.
-/

/-! ## A166408.P10474619592998741303

`floor(A166407(n)/3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A166408.P10474619592998741303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A166407 n : ℚ) / 3⌋

end

end A166408.P10474619592998741303

/-! ## A166408.P13946497348076964284

`floor(A166406(n)/Δ[n²])`
-/

namespace A166408.P13946497348076964284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A166406 n : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)⌋

end

end A166408.P13946497348076964284

/-! ## A166408.P14666770624449959

`floor((A166405(n)-A166100(n))/Δ[n²])`
-/

namespace A166408.P14666770624449959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A166405 n - A166100 n : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)⌋

end

end A166408.P14666770624449959

/-! ## A166408.P1710399000082880576

`round(A138252(n+1)/A138252(3*(n+1))*A166407(n))`
-/

namespace A166408.P1710399000082880576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A138252 (n + 1) : ℚ) / (A138252 (3 * (n + 1)) : ℚ) * (A166407 n : ℚ))

end

end A166408.P1710399000082880576

/-!
# A166409: Odd numbers corresponding to the positions of zeros in A166406.

The programs for A166409, there is no canonical definition to state claims against.
-/

/-! ## A166409.P12556130608659647931

`1+2*eq[0, A166406(n)]`
-/

namespace A166409.P12556130608659647931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166406 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166409.P12556130608659647931

/-! ## A166409.P3669664105547182758

`2*eq[0, A166407(n)]+1`
-/

namespace A166409.P3669664105547182758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166407 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A166409.P3669664105547182758

/-! ## A166409.P15026242121845908197

`eq[0, A166406(gcd(1-n, floor(n/2)))]`
-/

namespace A166409.P15026242121845908197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166406 (Int.gcd (1 - (n : ℤ)) ⌊(n : ℚ) / 2⌋)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166409.P15026242121845908197

/-! ## A166409.P13347821691436217767

`eq[0, A166407(((n-1)/2)^and(1, n))]`
-/

namespace A166409.P13347821691436217767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166407 (SequenceMachineLib.roundAway ((((n : ℤ) - 1 : ℚ) / 2) ^ Nat.land 1 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166409.P13347821691436217767

/-! ## A166409.P1246701266145479615

`A005408(eq[0, A166406(n)])`
-/

namespace A166409.P1246701266145479615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166406 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A166409.P1246701266145479615

/-! ## A166409.P16533810249657485762

`eq[0, A166406(A057979(n))]`
-/

namespace A166409.P16533810249657485762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166406 (A057979 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166409.P16533810249657485762

/-! ## A166409.P4843756736633141978

`A144396(eq[0, A166406(n)])`
-/

namespace A166409.P4843756736633141978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166406 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A166409.P4843756736633141978

/-! ## A166409.P14357888603947783950

`eq[A027656(n), A372876(n)]`
-/

namespace A166409.P14357888603947783950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372876 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A166409.P14357888603947783950

/-! ## A166409.P5026698194021413064

`eq[A046769(n), A372876(n)]`
-/

namespace A166409.P5026698194021413064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046769 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372876 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A166409.P5026698194021413064

/-! ## A166409.P3808438437625888026

`eq[A056594(n), A372876(n)]`
-/

namespace A166409.P3808438437625888026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372876 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A166409.P3808438437625888026

/-!
# A166410: Number of reduced words of length n in Coxeter group on 16 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166410, the canonical program `A166410.P5770064543035838468` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166410 has offset 0).

The definition of A166410 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166410.P5770064543035838468

`ogf((1+x-x^11-x^12)/(1-15x+119x^11-105x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166410

/-- `ogf((1+x-x^11-x^12)/(1-15x+119x^11-105x^12))` -/
def P5770064543035838468.Spec : Prop :=
  ∀ n, P5770064543035838468.a n = A166410 n

theorem P5770064543035838468.correct : P5770064543035838468.Spec := by
  intro n
  simp only [A166410]

end A166410

/-!
# A166411: Number of reduced words of length n in Coxeter group on 17 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166411, the canonical program `A166411.P6785294295241293971` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166411 has offset 0).

The definition of A166411 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166411.P6785294295241293971

`ogf((1+x-x^11-x^12)/(1-16x+135x^11-120x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166411

/-- `ogf((1+x-x^11-x^12)/(1-16x+135x^11-120x^12))` -/
def P6785294295241293971.Spec : Prop :=
  ∀ n, P6785294295241293971.a n = A166411 n

theorem P6785294295241293971.correct : P6785294295241293971.Spec := by
  intro n
  simp only [A166411]

end A166411

/-!
# A166412: Number of reduced words of length n in Coxeter group on 18 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166412, the canonical program `A166412.P5824595931781990720` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166412 has offset 0).

The definition of A166412 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166412.P5824595931781990720

`ogf((1+x-x^11-x^12)/(1-17x+152x^11-136x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166412

/-- `ogf((1+x-x^11-x^12)/(1-17x+152x^11-136x^12))` -/
def P5824595931781990720.Spec : Prop :=
  ∀ n, P5824595931781990720.a n = A166412 n

theorem P5824595931781990720.correct : P5824595931781990720.Spec := by
  intro n
  simp only [A166412]

end A166412

/-!
# A166413: Number of reduced words of length n in Coxeter group on 19 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166413, the canonical program `A166413.P5739688402251970090` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166413 has offset 0).

The definition of A166413 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166413.P5739688402251970090

`ogf((1+x-x^11-x^12)/(1-18x+170x^11-153x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166413

/-- `ogf((1+x-x^11-x^12)/(1-18x+170x^11-153x^12))` -/
def P5739688402251970090.Spec : Prop :=
  ∀ n, P5739688402251970090.a n = A166413 n

theorem P5739688402251970090.correct : P5739688402251970090.Spec := by
  intro n
  simp only [A166413]

end A166413

/-!
# A166414: Number of reduced words of length n in Coxeter group on 20 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166414, the canonical program `A166414.P15939303453814545708` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166414 has offset 0).

The definition of A166414 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166414.P15939303453814545708

`ogf((1+x-x^11-x^12)/(1-19x+189x^11-171x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166414

/-- `ogf((1+x-x^11-x^12)/(1-19x+189x^11-171x^12))` -/
def P15939303453814545708.Spec : Prop :=
  ∀ n, P15939303453814545708.a n = A166414 n

theorem P15939303453814545708.correct : P15939303453814545708.Spec := by
  intro n
  simp only [A166414]

end A166414

/-!
# A166415: Number of reduced words of length n in Coxeter group on 21 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166415, the canonical program `A166415.P699274663693105643` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166415 has offset 0).

The definition of A166415 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166415.P699274663693105643

`ogf((1+x-x^11-x^12)/(1-20x+209x^11-190x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166415

/-- `ogf((1+x-x^11-x^12)/(1-20x+209x^11-190x^12))` -/
def P699274663693105643.Spec : Prop :=
  ∀ n, P699274663693105643.a n = A166415 n

theorem P699274663693105643.correct : P699274663693105643.Spec := by
  intro n
  simp only [A166415]

end A166415

/-!
# A166416: Number of reduced words of length n in Coxeter group on 22 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166416, the canonical program `A166416.P15610210566501586381` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166416 has offset 0).

The definition of A166416 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166416.P15610210566501586381

`ogf((1+x-x^11-x^12)/(1-21x+230x^11-210x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166416

/-- `ogf((1+x-x^11-x^12)/(1-21x+230x^11-210x^12))` -/
def P15610210566501586381.Spec : Prop :=
  ∀ n, P15610210566501586381.a n = A166416 n

theorem P15610210566501586381.correct : P15610210566501586381.Spec := by
  intro n
  simp only [A166416]

end A166416

/-!
# A166417: Number of reduced words of length n in Coxeter group on 23 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166417, the canonical program `A166417.P11804146740488282579` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166417 has offset 0).

The definition of A166417 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166417.P11804146740488282579

`ogf((1+x-x^11-x^12)/(1-22x+252x^11-231x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166417

/-- `ogf((1+x-x^11-x^12)/(1-22x+252x^11-231x^12))` -/
def P11804146740488282579.Spec : Prop :=
  ∀ n, P11804146740488282579.a n = A166417 n

theorem P11804146740488282579.correct : P11804146740488282579.Spec := by
  intro n
  simp only [A166417]

end A166417

/-!
# A166418: Number of reduced words of length n in Coxeter group on 24 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166418, the canonical program `A166418.P11336712160387297731` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166418 has offset 0).

The definition of A166418 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166418.P11336712160387297731

`ogf((1+x-x^11-x^12)/(1-23x+275x^11-253x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166418

/-- `ogf((1+x-x^11-x^12)/(1-23x+275x^11-253x^12))` -/
def P11336712160387297731.Spec : Prop :=
  ∀ n, P11336712160387297731.a n = A166418 n

theorem P11336712160387297731.correct : P11336712160387297731.Spec := by
  intro n
  simp only [A166418]

end A166418

/-!
# A166419: Number of reduced words of length n in Coxeter group on 25 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166419, the canonical program `A166419.P1115357516919124517` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166419 has offset 0).

The definition of A166419 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166419.P1115357516919124517

`ogf((1+x-x^11-x^12)/(1-24x+299x^11-276x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166419

/-- `ogf((1+x-x^11-x^12)/(1-24x+299x^11-276x^12))` -/
def P1115357516919124517.Spec : Prop :=
  ∀ n, P1115357516919124517.a n = A166419 n

theorem P1115357516919124517.correct : P1115357516919124517.Spec := by
  intro n
  simp only [A166419]

end A166419

/-!
# A166420: Number of reduced words of length n in Coxeter group on 26 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166420, the canonical program `A166420.P5837404813521753596` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166420 has offset 0).

The definition of A166420 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166420.P5837404813521753596

`ogf((1+x-x^11-x^12)/(1-25x+324x^11-300x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166420

/-- `ogf((1+x-x^11-x^12)/(1-25x+324x^11-300x^12))` -/
def P5837404813521753596.Spec : Prop :=
  ∀ n, P5837404813521753596.a n = A166420 n

theorem P5837404813521753596.correct : P5837404813521753596.Spec := by
  intro n
  simp only [A166420]

end A166420

/-!
# A166421: Number of reduced words of length n in Coxeter group on 27 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166421, the canonical program `A166421.P16179621468580008869` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166421 has offset 0).

The definition of A166421 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166421.P16179621468580008869

`ogf((1+x-x^11-x^12)/(1-26x+350x^11-325x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166421

/-- `ogf((1+x-x^11-x^12)/(1-26x+350x^11-325x^12))` -/
def P16179621468580008869.Spec : Prop :=
  ∀ n, P16179621468580008869.a n = A166421 n

theorem P16179621468580008869.correct : P16179621468580008869.Spec := by
  intro n
  simp only [A166421]

end A166421

/-!
# A166422: Number of reduced words of length n in Coxeter group on 28 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166422, the canonical program `A166422.P3041295276630358782` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166422 has offset 0).

The definition of A166422 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166422.P3041295276630358782

`ogf((1+x-x^11-x^12)/(1-27x+377x^11-351x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166422

/-- `ogf((1+x-x^11-x^12)/(1-27x+377x^11-351x^12))` -/
def P3041295276630358782.Spec : Prop :=
  ∀ n, P3041295276630358782.a n = A166422 n

theorem P3041295276630358782.correct : P3041295276630358782.Spec := by
  intro n
  simp only [A166422]

end A166422

/-!
# A166423: Number of reduced words of length n in Coxeter group on 29 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166423, the canonical program `A166423.P17220291487465162002` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166423 has offset 0).

The definition of A166423 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166423.P17220291487465162002

`ogf((1+x-x^11-x^12)/(1-28x+405x^11-378x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166423

/-- `ogf((1+x-x^11-x^12)/(1-28x+405x^11-378x^12))` -/
def P17220291487465162002.Spec : Prop :=
  ∀ n, P17220291487465162002.a n = A166423 n

theorem P17220291487465162002.correct : P17220291487465162002.Spec := by
  intro n
  simp only [A166423]

end A166423

/-!
# A166424: Number of reduced words of length n in Coxeter group on 30 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166424, the canonical program `A166424.P12087632142551740832` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166424 has offset 0).

The definition of A166424 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166424.P12087632142551740832

`ogf((1+x-x^11-x^12)/(1-29x+434x^11-406x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166424

/-- `ogf((1+x-x^11-x^12)/(1-29x+434x^11-406x^12))` -/
def P12087632142551740832.Spec : Prop :=
  ∀ n, P12087632142551740832.a n = A166424 n

theorem P12087632142551740832.correct : P12087632142551740832.Spec := by
  intro n
  simp only [A166424]

end A166424

/-!
# A166425: Number of reduced words of length n in Coxeter group on 31 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166425, the canonical program `A166425.P11696083662798686486` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166425 has offset 0).

The definition of A166425 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166425.P11696083662798686486

`ogf((1+x-x^11-x^12)/(1-30x+464x^11-435x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166425

/-- `ogf((1+x-x^11-x^12)/(1-30x+464x^11-435x^12))` -/
def P11696083662798686486.Spec : Prop :=
  ∀ n, P11696083662798686486.a n = A166425 n

theorem P11696083662798686486.correct : P11696083662798686486.Spec := by
  intro n
  simp only [A166425]

end A166425

/-!
# A166428: Number of reduced words of length n in Coxeter group on 34 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166428, the canonical program `A166428.P12658317607044847160` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166428 has offset 0).

The definition of A166428 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166428.P12658317607044847160

`ogf((1+x-x^11-x^12)/(1-33x+560x^11-528x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166428

/-- `ogf((1+x-x^11-x^12)/(1-33x+560x^11-528x^12))` -/
def P12658317607044847160.Spec : Prop :=
  ∀ n, P12658317607044847160.a n = A166428 n

theorem P12658317607044847160.correct : P12658317607044847160.Spec := by
  intro n
  simp only [A166428]

end A166428

/-!
# A166429: Number of reduced words of length n in Coxeter group on 35 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166429, the canonical program `A166429.P10109784049546025811` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166429 has offset 0).

The definition of A166429 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166429.P10109784049546025811

`ogf((1+x-x^11-x^12)/(1-34x+594x^11-561x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166429

/-- `ogf((1+x-x^11-x^12)/(1-34x+594x^11-561x^12))` -/
def P10109784049546025811.Spec : Prop :=
  ∀ n, P10109784049546025811.a n = A166429 n

theorem P10109784049546025811.correct : P10109784049546025811.Spec := by
  intro n
  simp only [A166429]

end A166429

/-!
# A166431: Number of reduced words of length n in Coxeter group on 37 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166431, the canonical program `A166431.P12953636971412798537` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166431 has offset 0).

The definition of A166431 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166431.P12953636971412798537

`ogf((1+x-x^11-x^12)/(1-36x+665x^11-630x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166431

/-- `ogf((1+x-x^11-x^12)/(1-36x+665x^11-630x^12))` -/
def P12953636971412798537.Spec : Prop :=
  ∀ n, P12953636971412798537.a n = A166431 n

theorem P12953636971412798537.correct : P12953636971412798537.Spec := by
  intro n
  simp only [A166431]

end A166431

/-!
# A166432: Number of reduced words of length n in Coxeter group on 38 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166432, the canonical program `A166432.P482614636844076935` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166432 has offset 0).

The definition of A166432 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166432.P482614636844076935

`ogf((1+x-x^11-x^12)/(1-37x+702x^11-666x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166432

/-- `ogf((1+x-x^11-x^12)/(1-37x+702x^11-666x^12))` -/
def P482614636844076935.Spec : Prop :=
  ∀ n, P482614636844076935.a n = A166432 n

theorem P482614636844076935.correct : P482614636844076935.Spec := by
  intro n
  simp only [A166432]

end A166432

/-!
# A166433: Number of reduced words of length n in Coxeter group on 39 generators S_i with relations (S_i)^2 = (S_i S_j)^11 = I.

The programs for A166433, the canonical program `A166433.P11587565753049088329` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166433 has offset 0).

The definition of A166433 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166433.P11587565753049088329

`ogf((1+x-x^11-x^12)/(1-38x+740x^11-703x^12))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166433

/-- `ogf((1+x-x^11-x^12)/(1-38x+740x^11-703x^12))` -/
def P11587565753049088329.Spec : Prop :=
  ∀ n, P11587565753049088329.a n = A166433 n

theorem P11587565753049088329.correct : P11587565753049088329.Spec := by
  intro n
  simp only [A166433]

end A166433

/-!
# A166444: a(0) = 0, a(1) = 1 and for n > 1, a(n) = sum of all previous terms.

The programs for A166444, the canonical program `A166444.P241271537979937135` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166444 has offset 0).

The definition of A166444 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166444.P241271537979937135

`ogf((x-x^2)/(1-2x))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166444

/-- `ogf((x-x^2)/(1-2x))` -/
def P241271537979937135.Spec : Prop :=
  ∀ n, P241271537979937135.a n = A166444 n

theorem P241271537979937135.correct : P241271537979937135.Spec := by
  intro n
  simp only [A166444]

end A166444

/-! ## A166444.P4594645585699924578

`round(2^(n-2))`
-/

namespace A166444.P4594645585699924578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ))

end

end A166444.P4594645585699924578

namespace A166444

/-- `round(2^(n-2))` -/
def P4594645585699924578.Spec : Prop :=
  ∀ n, P4594645585699924578.a n = A166444 n

end A166444

/-! ## A166444.P10200958386094800521

`ceil(atan(n))^abs(2-n)`
-/

namespace A166444.P10200958386094800521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈Real.arctan (n : ℝ)⌉ : ℚ) ^ (|2 - (n : ℤ)| : ℤ)

end

end A166444.P10200958386094800521

namespace A166444

/-- `ceil(atan(n))^abs(2-n)` -/
def P10200958386094800521.Spec : Prop :=
  ∀ n, P10200958386094800521.a n = (A166444 n : ℚ)

end A166444

/-! ## A166444.P2965284107733632338

`2*a(n-1)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A166444.P2965284107733632338
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  2 * a (n - 1)

end

end A166444.P2965284107733632338

namespace A166444

/-- `2*a(n-1)` -/
def P2965284107733632338.Spec : Prop :=
  ∀ n, (P2965284107733632338.a n : ℤ) = A166444 n

/-- Found by the tactic `generating_function`. -/
theorem P2965284107733632338.correct : P2965284107733632338.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A166444, Nat.add_sub_cancel, A166444.P2965284107733632338.a, A166444.P241271537979937135.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A166444

/-! ## A166444.P12415829206487330254

`floor(cos(1)+2^(n-2))`
-/

namespace A166444.P12415829206487330254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (1 : ℝ) + ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ)⌋

end

end A166444.P12415829206487330254

namespace A166444

/-- `floor(cos(1)+2^(n-2))` -/
def P12415829206487330254.Spec : Prop :=
  ∀ n, P12415829206487330254.a n = A166444 n

end A166444

/-! ## A166444.P730484361007978538

`ceil(cos(2)+2^(n-2))`
-/

namespace A166444.P730484361007978538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cos (2 : ℝ) + ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ)⌉

end

end A166444.P730484361007978538

namespace A166444

/-- `ceil(cos(2)+2^(n-2))` -/
def P730484361007978538.Spec : Prop :=
  ∀ n, P730484361007978538.a n = A166444 n

end A166444

/-! ## A166444.P13116589534801467870

`floor(2^(n-2)-cos(4))`
-/

namespace A166444.P13116589534801467870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ) - Real.cos (4 : ℝ)⌋

end

end A166444.P13116589534801467870

namespace A166444

/-- `floor(2^(n-2)-cos(4))` -/
def P13116589534801467870.Spec : Prop :=
  ∀ n, P13116589534801467870.a n = A166444 n

end A166444

/-! ## A166444.P12031140230749632983

`ceil(2^(n-2)-cos(5))`
-/

namespace A166444.P12031140230749632983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ) - Real.cos (5 : ℝ)⌉

end

end A166444.P12031140230749632983

namespace A166444

/-- `ceil(2^(n-2)-cos(5))` -/
def P12031140230749632983.Spec : Prop :=
  ∀ n, P12031140230749632983.a n = A166444 n

end A166444

/-! ## A166444.P480621993951200811

`ceil(sin(6)+2^(n-2))`
-/

namespace A166444.P480621993951200811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin (6 : ℝ) + ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ)⌉

end

end A166444.P480621993951200811

namespace A166444

/-- `ceil(sin(6)+2^(n-2))` -/
def P480621993951200811.Spec : Prop :=
  ∀ n, P480621993951200811.a n = A166444 n

end A166444

/-! ## A166444.P6981077701849472561

`floor(sin(7)+2^(n-2))`
-/

namespace A166444.P6981077701849472561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sin (7 : ℝ) + ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ)⌋

end

end A166444.P6981077701849472561

namespace A166444

/-- `floor(sin(7)+2^(n-2))` -/
def P6981077701849472561.Spec : Prop :=
  ∀ n, P6981077701849472561.a n = A166444 n

end A166444

/-! ## A166444.P10118950150950866639

`ceil(tan(6)+2^(n-2))`
-/

namespace A166444.P10118950150950866639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tan (6 : ℝ) + ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ)⌉

end

end A166444.P10118950150950866639

namespace A166444

/-- `ceil(tan(6)+2^(n-2))` -/
def P10118950150950866639.Spec : Prop :=
  ∀ n, P10118950150950866639.a n = A166444 n

end A166444

/-! ## A166444.P10239808896317032332

`floor(cot(1)+2^(n-2))`
-/

namespace A166444.P10239808896317032332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cot (1 : ℝ) + ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ)⌋

end

end A166444.P10239808896317032332

namespace A166444

/-- `floor(cot(1)+2^(n-2))` -/
def P10239808896317032332.Spec : Prop :=
  ∀ n, P10239808896317032332.a n = A166444 n

end A166444

/-! ## A166444.P8776854191936669516

`ceil(2^(n-2)-sin(9))`
-/

namespace A166444.P8776854191936669516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ) - Real.sin (9 : ℝ)⌉

end

end A166444.P8776854191936669516

namespace A166444

/-- `ceil(2^(n-2)-sin(9))` -/
def P8776854191936669516.Spec : Prop :=
  ∀ n, P8776854191936669516.a n = A166444 n

end A166444

/-! ## A166444.P14623263434680803958

`floor(2^(n-2)-sin(10))`
-/

namespace A166444.P14623263434680803958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ) - Real.sin (10 : ℝ)⌋

end

end A166444.P14623263434680803958

namespace A166444

/-- `floor(2^(n-2)-sin(10))` -/
def P14623263434680803958.Spec : Prop :=
  ∀ n, P14623263434680803958.a n = A166444 n

end A166444

/-! ## A166444.P4304599492721922489

`ceil(cot(2)+2^(n-2))`
-/

namespace A166444.P4304599492721922489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (2 : ℝ) + ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ)⌉

end

end A166444.P4304599492721922489

namespace A166444

/-- `ceil(cot(2)+2^(n-2))` -/
def P4304599492721922489.Spec : Prop :=
  ∀ n, P4304599492721922489.a n = A166444 n

end A166444

/-! ## A166444.P12641918914531269522

`floor(tan(10)+2^(n-2))`
-/

namespace A166444.P12641918914531269522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (10 : ℝ) + ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ)⌋

end

end A166444.P12641918914531269522

namespace A166444

/-- `floor(tan(10)+2^(n-2))` -/
def P12641918914531269522.Spec : Prop :=
  ∀ n, P12641918914531269522.a n = A166444 n

end A166444

/-! ## A166444.P8101973940651649744

`ceil(2^(n-2)-acot(2))`
-/

namespace A166444.P8101973940651649744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ) - SequenceMachineLib.acot (2 : ℝ)⌉

end

end A166444.P8101973940651649744

namespace A166444

/-- `ceil(2^(n-2)-acot(2))` -/
def P8101973940651649744.Spec : Prop :=
  ∀ n, P8101973940651649744.a n = A166444 n

end A166444

/-! ## A166444.P16369589763804773031

`floor(acot(ϕ)+2^(n-2))`
-/

namespace A166444.P16369589763804773031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot Real.goldenRatio + ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) : ℝ)⌋

end

end A166444.P16369589763804773031

namespace A166444

/-- `floor(acot(ϕ)+2^(n-2))` -/
def P16369589763804773031.Spec : Prop :=
  ∀ n, P16369589763804773031.a n = A166444 n

end A166444

/-! ## A166444.P4992406382545847805

`floor(2^(C(n, n²)+n-2))`
-/

namespace A166444.P4992406382545847805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((Nat.choose n (n ^ 2) : ℤ) + ((n : ℤ) - 2) : ℤ)⌋

end

end A166444.P4992406382545847805

namespace A166444

/-- `floor(2^(C(n, n²)+n-2))` -/
def P4992406382545847805.Spec : Prop :=
  ∀ n, P4992406382545847805.a n = A166444 n

end A166444

/-! ## A166444.P1468140140146775639

`lcm(2^(n-2), a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A166444.P1468140140146775639
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Int.lcm (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 2 : ℤ))) (a (n - 1) : ℤ)

end

end A166444.P1468140140146775639

namespace A166444

/-- `lcm(2^(n-2), a(n-1))` -/
def P1468140140146775639.Spec : Prop :=
  ∀ n, (P1468140140146775639.a n : ℤ) = A166444 n

end A166444

/-!
# A166445: Hankel transform of A025276.

The programs for A166445, the canonical program `A166445.P11608865616627439092` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166445 has offset 0).

The definition of A166445 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166445.P11608865616627439092

`ogf((1-x+x^2+x^4)/(1-x+2x^2-2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166445

/-- `ogf((1-x+x^2+x^4)/(1-x+2x^2-2x^3+x^4-x^5))` -/
def P11608865616627439092.Spec : Prop :=
  ∀ n, P11608865616627439092.a n = A166445 n

theorem P11608865616627439092.correct : P11608865616627439092.Spec := by
  intro n
  simp only [A166445]

end A166445

/-! ## A166445.P7808278902967215834

`∑[-xor(1, a(n-2))]+1` with `a(0)=0, a(1)=-1`
-/

namespace A166445.P7808278902967215834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -1] fun n f1 =>
  -Int.xor 1 (f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A166445.P7808278902967215834

namespace A166445

/-- `∑[-xor(1, a(n-2))]+1` -/
def P7808278902967215834.Spec : Prop :=
  ∀ n, P7808278902967215834.a n = A166445 n

end A166445

/-! ## A166445.P4328438316614912351

`∑[(-1)^∑[n]-a(n-2)]` with `a(0)=1, a(1)=-1, a(2)=-1`
-/

namespace A166445.P4328438316614912351
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, -1] fun n f1 =>
  (-1) ^ (∑ j ∈ Finset.range (n + 1), f2 j) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166445.P4328438316614912351

namespace A166445

/-- `∑[(-1)^∑[n]-a(n-2)]` -/
def P4328438316614912351.Spec : Prop :=
  ∀ n, P4328438316614912351.a n = A166445 n

end A166445

/-! ## A166445.P17166464745776662847

`2-(a(n-2)+gcd(4, n)%4)` with `a(0)=1, a(1)=0`
-/

namespace A166445.P17166464745776662847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  2 - (a (n - 2) + ((Nat.gcd 4 n % 4 : ℕ) : ℤ))

end

end A166445.P17166464745776662847

namespace A166445

/-- `2-(a(n-2)+gcd(4, n)%4)` -/
def P17166464745776662847.Spec : Prop :=
  ∀ n, P17166464745776662847.a n = A166445 n

end A166445

/-! ## A166445.P12746703537682651495

`floor((2+∑[n*(and(2, n-1)-1)])/2)`
-/

namespace A166445.P12746703537682651495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (Int.land 2 ((n : ℤ) - 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 + ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2⌋

end

end A166445.P12746703537682651495

namespace A166445

/-- `floor((2+∑[n*(and(2, n-1)-1)])/2)` -/
def P12746703537682651495.Spec : Prop :=
  ∀ n, P12746703537682651495.a n = A166445 n

end A166445

/-! ## A166445.P10101117800599865750

`-xor(xor(n, -n)/2, -a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A166445.P10101117800599865750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  -Int.xor (SequenceMachineLib.roundAway ((Int.xor (n : ℤ) (-(n : ℤ)) : ℚ) / 2)) (-a (n - 2))

end

end A166445.P10101117800599865750

namespace A166445

/-- `-xor(xor(n, -n)/2, -a(n-2))` -/
def P10101117800599865750.Spec : Prop :=
  ∀ n, P10101117800599865750.a n = A166445 n

end A166445

/-! ## A166445.P5517454429647343396

`and(3, 2*a(n-2)-n)-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A166445.P5517454429647343396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  Int.land 3 (2 * a (n - 2) - (n : ℤ)) - a (n - 2)

end

end A166445.P5517454429647343396

namespace A166445

/-- `and(3, 2*a(n-2)-n)-a(n-2)` -/
def P5517454429647343396.Spec : Prop :=
  ∀ n, P5517454429647343396.a n = A166445 n

end A166445

/-! ## A166445.P17159788573397757042

`gcd(2*a(n-1), n%2)-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A166445.P17159788573397757042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  (Int.gcd (2 * a (n - 1)) ((n % 2 : ℕ) : ℤ) : ℤ) - a (n - 2)

end

end A166445.P17159788573397757042

namespace A166445

/-- `gcd(2*a(n-1), n%2)-a(n-2)` -/
def P17159788573397757042.Spec : Prop :=
  ∀ n, P17159788573397757042.a n = A166445 n

end A166445

/-! ## A166445.P4837755035332535134

`∑[a(a(n-2)²)-a(n-2)]-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A166445.P4837755035332535134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (f1 (n - 2) ^ 2).toNat - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 2)

end

end A166445.P4837755035332535134

namespace A166445

/-- `∑[a(a(n-2)²)-a(n-2)]-a(n-2)` -/
def P4837755035332535134.Spec : Prop :=
  ∀ n, P4837755035332535134.a n = A166445 n

end A166445

/-! ## A166445.P4804274024895151524

`∑[A274922(ceil(n/2))]`
-/

namespace A166445.P4804274024895151524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274922 ⌈(n : ℚ) / 2⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166445.P4804274024895151524

namespace A166445

/-- `∑[A274922(ceil(n/2))]` -/
def P4804274024895151524.Spec : Prop :=
  ∀ n, P4804274024895151524.a n = A166445 n

end A166445

/-! ## A166445.P201345744432277577

`ceil(A009001(n+1)/2)`
-/

namespace A166445.P201345744432277577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A009001 (n + 1) : ℚ) / 2⌉

end

end A166445.P201345744432277577

namespace A166445

/-- `ceil(A009001(n+1)/2)` -/
def P201345744432277577.Spec : Prop :=
  ∀ n, P201345744432277577.a n = A166445 n

end A166445

/-! ## A166445.P2656502258217748966

`round((1-A009531(n))/2)`
-/

namespace A166445.P2656502258217748966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((1 - A009531 n : ℚ) / 2)

end

end A166445.P2656502258217748966

namespace A166445

/-- `round((1-A009531(n))/2)` -/
def P2656502258217748966.Spec : Prop :=
  ∀ n, P2656502258217748966.a n = A166445 n

end A166445

/-! ## A166445.P16225049668423458765

`A098178(n)-a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A166445.P16225049668423458765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A098178 n - a (n - 2)

end

end A166445.P16225049668423458765

namespace A166445

/-- `A098178(n)-a(n-2)` -/
def P16225049668423458765.Spec : Prop :=
  ∀ n, P16225049668423458765.a n = A166445 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16225049668423458765.correct : P16225049668423458765.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166445] [A166445.P16225049668423458765.a, A166445.P11608865616627439092.a] [A098178, A098178.P11312816957333077761.a]

end A166445

/-! ## A166445.P10453931676695936253

`2-(A130195(n)+a(n-1))` with `a(0)=1`
-/

namespace A166445.P10453931676695936253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 - (A130195 n + a (n - 1))

end

end A166445.P10453931676695936253

namespace A166445

/-- `2-(A130195(n)+a(n-1))` -/
def P10453931676695936253.Spec : Prop :=
  ∀ n, P10453931676695936253.a n = A166445 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10453931676695936253.correct : P10453931676695936253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166445] [A166445.P10453931676695936253.a, A166445.P11608865616627439092.a] [A130195, A130195.P7263040017319937097.a]

end A166445

/-! ## A166445.P17625006416070014529

`A130472(A003815(n))+1`
-/

namespace A166445.P17625006416070014529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130472 (A003815 n).toNat + 1

end

end A166445.P17625006416070014529

namespace A166445

/-- `A130472(A003815(n))+1` -/
def P17625006416070014529.Spec : Prop :=
  ∀ n, P17625006416070014529.a n = A166445 n

end A166445

/-! ## A166445.P7344436190161923940

`A001057(xor(1, A003815(n)))`
-/

namespace A166445.P7344436190161923940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (Int.xor 1 (A003815 n)).toNat

end

end A166445.P7344436190161923940

namespace A166445

/-- `A001057(xor(1, A003815(n)))` -/
def P7344436190161923940.Spec : Prop :=
  ∀ n, P7344436190161923940.a n = A166445 n

end A166445

/-! ## A166445.P6636728469850954289

`∑[A038608(∑[A000035(n)])]+1`
-/

namespace A166445.P6636728469850954289
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A166445.P6636728469850954289

namespace A166445

/-- `∑[A038608(∑[A000035(n)])]+1` -/
def P6636728469850954289.Spec : Prop :=
  ∀ n, P6636728469850954289.a n = A166445 n

end A166445

/-! ## A166445.P466420558293896013

`A374139(n+1)`
-/

namespace A166445.P466420558293896013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374139 (n + 1)

end

end A166445.P466420558293896013

namespace A166445

/-- `A374139(n+1)` -/
def P466420558293896013.Spec : Prop :=
  ∀ n, P466420558293896013.a n = A166445 n

/-- Found by the tactic `common_recurrence`. -/
theorem P466420558293896013.correct : P466420558293896013.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A166445, Nat.add_sub_cancel, A166445.P466420558293896013.a, A166445.P11608865616627439092.a, A374139, A374139.P545362409678022340.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 1, 0, 1] [1, -1, 2, -2, 1, -1] [1] [1, -1, 2, -2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A166445

/-! ## A166445.P15209751267057839805

`∑[A127365(n+1)]+1`
-/

namespace A166445.P15209751267057839805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127365 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A166445.P15209751267057839805

namespace A166445

/-- `∑[A127365(n+1)]+1` -/
def P15209751267057839805.Spec : Prop :=
  ∀ n, P15209751267057839805.a n = A166445 n

end A166445

/-!
# A166446: Period 12: repeat [1,1,1,1,0,0,-1,-1,-1,-1,0,0].

The programs for A166446, the canonical program `A166446.P16360541201941274025` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166446 has offset 0).

The definition of A166446 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A166446.anchor (n : ℕ) : A166446 n = [1, 1, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0].getD (n % 12) 0` in `Proof.A166.A166446`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A166446.P17792469636849973457

`ogf((1+x)/(1-x^2+x^4))`
-/

namespace A166446.P17792469636849973457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, 0, -1, 0, 1] n

end

end A166446.P17792469636849973457

namespace A166446

/-- `ogf((1+x)/(1-x^2+x^4))` -/
def P17792469636849973457.Spec : Prop :=
  ∀ n, P17792469636849973457.a n = A166446 n

/-- Found by the tactic `generating_function`. -/
theorem P17792469636849973457.correct : P17792469636849973457.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A166446, Nat.add_sub_cancel, A166446.P17792469636849973457.a, A166446.P16360541201941274025.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A166446

/-! ## A166446.P16360541201941274025

`a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166446

/-- `a(n-2)-a(n-4)` -/
def P16360541201941274025.Spec : Prop :=
  ∀ n, P16360541201941274025.a n = A166446 n

theorem P16360541201941274025.correct : P16360541201941274025.Spec := by
  intro n
  simp only [A166446]

end A166446

/-!
# A166447: a(n) = n*round(sqrt(n)).

The programs for A166447, the canonical program `A166447.P13371605189343968352` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166447 has offset 0).

The definition of A166447 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*round(sqrt(n))` (program `A166447.P13371605189343968352`, by `A166447.P13371605189343968352.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A166447.P13371605189343968352

`n*round(sqrt(n))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166447

/-- `n*round(sqrt(n))` -/
def P13371605189343968352.Spec : Prop :=
  ∀ n, P13371605189343968352.a n = A166447 n

theorem P13371605189343968352.correct : P13371605189343968352.Spec := by
  intro n
  simp only [A166447]

end A166447

/-! ## A166447.P1028229375192231781

`n*fp[a(n-1)+2*n]` with `a(0)=1`
-/

namespace A166447.P1028229375192231781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A166447.P1028229375192231781

namespace A166447

/-- `n*fp[a(n-1)+2*n]` -/
def P1028229375192231781.Spec : Prop :=
  ∀ n, (P1028229375192231781.a n : ℤ) = A166447 n

end A166447

/-! ## A166447.P4474430121212294427

`lcm(n, (comp[∑[2*n+1]]-n)*n)`
-/

namespace A166447.P4474430121212294427
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) * (n : ℤ))

end

end A166447.P4474430121212294427

namespace A166447

/-- `lcm(n, (comp[∑[2*n+1]]-n)*n)` -/
def P4474430121212294427.Spec : Prop :=
  ∀ n, (P4474430121212294427.a n : ℤ) = A166447 n

end A166447

/-! ## A166447.P15233532221461663496

`n*A368941(n)-n`
-/

namespace A166447.P15233532221461663496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A368941 n - (n : ℤ)

end

end A166447.P15233532221461663496

namespace A166447

/-- `n*A368941(n)-n` -/
def P15233532221461663496.Spec : Prop :=
  ∀ n, P15233532221461663496.a n = A166447 n

end A166447

/-! ## A166447.P5181619348802861675

`sqrt(n²*A053187(n))`
-/

namespace A166447.P5181619348802861675
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((n ^ 2 : ℤ) * A053187 n : ℝ)

end

end A166447.P5181619348802861675

namespace A166447

/-- `sqrt(n²*A053187(n))` -/
def P5181619348802861675.Spec : Prop :=
  ∀ n, P5181619348802861675.a n = (A166447 n : ℝ)

end A166447

/-! ## A166447.P15709606387242187281

`n*(A000194(n)-1)+n`
-/

namespace A166447.P15709606387242187281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000194 n - 1) + (n : ℤ)

end

end A166447.P15709606387242187281

namespace A166447

/-- `n*(A000194(n)-1)+n` -/
def P15709606387242187281.Spec : Prop :=
  ∀ n, P15709606387242187281.a n = A166447 n

end A166447

/-! ## A166447.P15395490411296908921

`A000194(n)*A005843(n)/2`
-/

namespace A166447.P15395490411296908921
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000194 n * A005843 n : ℚ) / 2

end

end A166447.P15395490411296908921

namespace A166447

/-- `A000194(n)*A005843(n)/2` -/
def P15395490411296908921.Spec : Prop :=
  ∀ n, P15395490411296908921.a n = (A166447 n : ℚ)

end A166447

/-! ## A166447.P11927975115914573632

`n²+A001489(n)*A056847(n)`
-/

namespace A166447.P11927975115914573632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + A001489 n * A056847 n

end

end A166447.P11927975115914573632

namespace A166447

/-- `n²+A001489(n)*A056847(n)` -/
def P11927975115914573632.Spec : Prop :=
  ∀ n, P11927975115914573632.a n = A166447 n

end A166447

/-! ## A166447.P777681610719095269

`record[n*A173517(n)]-n²`
-/

namespace A166447.P777681610719095269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A173517 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n ^ 2 : ℤ)

end

end A166447.P777681610719095269

namespace A166447

/-- `record[n*A173517(n)]-n²` -/
def P777681610719095269.Spec : Prop :=
  ∀ n, P777681610719095269.a n = A166447 n

end A166447

/-! ## A166447.P9271056403927978609

`n*A003059(A003059(n+1)+n)-n`
-/

namespace A166447.P9271056403927978609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A003059 (A003059 (n + 1) + (n : ℤ)).toNat - (n : ℤ)

end

end A166447.P9271056403927978609

namespace A166447

/-- `n*A003059(A003059(n+1)+n)-n` -/
def P9271056403927978609.Spec : Prop :=
  ∀ n, P9271056403927978609.a n = A166447 n

end A166447

/-! ## A166447.P2719183650236099007

`record[(n+1-A173517(n+1))*A173517(n+1)]`
-/

namespace A166447.P2719183650236099007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A173517 (n + 1)) * A173517 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A166447.P2719183650236099007

namespace A166447

/-- `record[(n+1-A173517(n+1))*A173517(n+1)]` -/
def P2719183650236099007.Spec : Prop :=
  ∀ n, P2719183650236099007.a n = A166447 n

end A166447

/-! ## A166447.P4326134563593641943

`A004526(2*n*A000194(n))`
-/

namespace A166447.P4326134563593641943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 ((2 * n : ℤ) * A000194 n).toNat

end

end A166447.P4326134563593641943

namespace A166447

/-- `A004526(2*n*A000194(n))` -/
def P4326134563593641943.Spec : Prop :=
  ∀ n, P4326134563593641943.a n = A166447 n

end A166447

/-! ## A166447.P4307673049512975089

`n²+A001489(n*A056847(n))`
-/

namespace A166447.P4307673049512975089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + A001489 ((n : ℤ) * A056847 n).toNat

end

end A166447.P4307673049512975089

namespace A166447

/-- `n²+A001489(n*A056847(n))` -/
def P4307673049512975089.Spec : Prop :=
  ∀ n, P4307673049512975089.a n = A166447 n

end A166447

/-! ## A166447.P15566389731486527080

`n*A259361(A259361(n²))+n`
-/

namespace A166447.P15566389731486527080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A259361 (A259361 (n ^ 2)).toNat + (n : ℤ)

end

end A166447.P15566389731486527080

namespace A166447

/-- `n*A259361(A259361(n²))+n` -/
def P15566389731486527080.Spec : Prop :=
  ∀ n, P15566389731486527080.a n = A166447 n

end A166447

/-!
# A166448: Sum of first n primes minus next prime.

The programs for A166448, the canonical program `A166448.P1614382567523823221` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166448 has offset 1).

The definition of A166448 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A166448.P1614382567523823221

`∑[A062234(1+n)]-2`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A166448

/-- `∑[A062234(1+n)]-2` -/
def P1614382567523823221.Spec : Prop :=
  ∀ n, P1614382567523823221.a n = A166448 (n + 1)

theorem P1614382567523823221.correct : P1614382567523823221.Spec := by
  intro n
  simp only [A166448, Nat.add_sub_cancel]

end A166448

/-! ## A166448.P13953659130232154857

`A062234(n+1)+a(n-1)` with `a(0)=-1`
-/

namespace A166448.P13953659130232154857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  A062234 (n + 1) + a (n - 1)

end

end A166448.P13953659130232154857

namespace A166448

/-- `A062234(n+1)+a(n-1)` -/
def P13953659130232154857.Spec : Prop :=
  ∀ n, P13953659130232154857.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P12235059416960782647

`A007504(n)-A001223(1+n)`
-/

namespace A166448.P12235059416960782647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n - A001223 (1 + n)

end

end A166448.P12235059416960782647

namespace A166448

/-- `A007504(n)-A001223(1+n)` -/
def P12235059416960782647.Spec : Prop :=
  ∀ n, P12235059416960782647.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P11546355371381714720

`A007504(n)-log2(A218075(n+1))`
-/

namespace A166448.P11546355371381714720
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A007504 n : ℝ) - Real.logb 2 (A218075 (n + 1) : ℝ)

end

end A166448.P11546355371381714720

namespace A166448

/-- `A007504(n)-log2(A218075(n+1))` -/
def P11546355371381714720.Spec : Prop :=
  ∀ n, P11546355371381714720.a n = (A166448 (n + 1) : ℝ)

end A166448

/-! ## A166448.P17449704184067836616

`A007504(n)-(A046933(n+1)+1)`
-/

namespace A166448.P17449704184067836616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n - (A046933 (n + 1) + 1)

end

end A166448.P17449704184067836616

namespace A166448

/-- `A007504(n)-(A046933(n+1)+1)` -/
def P17449704184067836616.Spec : Prop :=
  ∀ n, P17449704184067836616.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P7054191253093936387

`A007504(n+1)-A065091(n+1)`
-/

namespace A166448.P7054191253093936387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (n + 1) - A065091 (n + 1)

end

end A166448.P7054191253093936387

namespace A166448

/-- `A007504(n+1)-A065091(n+1)` -/
def P7054191253093936387.Spec : Prop :=
  ∀ n, P7054191253093936387.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P2429722300526622312

`A060939(n+1)-A014690(n+1)`
-/

namespace A166448.P2429722300526622312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060939 (n + 1) - A014690 (n + 1)

end

end A166448.P2429722300526622312

namespace A166448

/-- `A060939(n+1)-A014690(n+1)` -/
def P2429722300526622312.Spec : Prop :=
  ∀ n, P2429722300526622312.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P7637925608600945182

`A110895(n+1)-A123128(n+1)`
-/

namespace A166448.P7637925608600945182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110895 (n + 1) - A123128 (n + 1)

end

end A166448.P7637925608600945182

namespace A166448

/-- `A110895(n+1)-A123128(n+1)` -/
def P7637925608600945182.Spec : Prop :=
  ∀ n, P7637925608600945182.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P3980400324586281452

`A362419(n+1)-A007504(n+2)`
-/

namespace A166448.P3980400324586281452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362419 (n + 1) - A007504 (n + 2)

end

end A166448.P3980400324586281452

namespace A166448

/-- `A362419(n+1)-A007504(n+2)` -/
def P3980400324586281452.Spec : Prop :=
  ∀ n, P3980400324586281452.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P15135403631229488395

`∑[A000040(n+1)]-A065091(n+1)`
-/

namespace A166448.P15135403631229488395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A065091 (n + 1)

end

end A166448.P15135403631229488395

namespace A166448

/-- `∑[A000040(n+1)]-A065091(n+1)` -/
def P15135403631229488395.Spec : Prop :=
  ∀ n, P15135403631229488395.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P15871775615533870989

`A007504(n)-Δ[A001748(n+1)/3]`
-/

namespace A166448.P15871775615533870989
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 (n + 1) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007504 n : ℚ) - (f1 (n + 1) - f1 n)

end

end A166448.P15871775615533870989

namespace A166448

/-- `A007504(n)-Δ[A001748(n+1)/3]` -/
def P15871775615533870989.Spec : Prop :=
  ∀ n, P15871775615533870989.a n = (A166448 (n + 1) : ℚ)

end A166448

/-! ## A166448.P10262190555158723791

`∑[A001748(n+1)%A001043(n+1)]-2`
-/

namespace A166448.P10262190555158723791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001748 (n + 1)) (A001043 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A166448.P10262190555158723791

namespace A166448

/-- `∑[A001748(n+1)%A001043(n+1)]-2` -/
def P10262190555158723791.Spec : Prop :=
  ∀ n, P10262190555158723791.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P4288364897766029108

`A007504(n+1)+A141042(n+1)-A033287(n)`
-/

namespace A166448.P4288364897766029108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (n + 1) + (A141042 (n + 1) - A033287 n)

end

end A166448.P4288364897766029108

namespace A166448

/-- `A007504(n+1)+A141042(n+1)-A033287(n)` -/
def P4288364897766029108.Spec : Prop :=
  ∀ n, P4288364897766029108.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P14084348474057312549

`A001248(n+1)+A007504(n+1)-A352851(n+1)`
-/

namespace A166448.P14084348474057312549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) + (A007504 (n + 1) - A352851 (n + 1))

end

end A166448.P14084348474057312549

namespace A166448

/-- `A001248(n+1)+A007504(n+1)-A352851(n+1)` -/
def P14084348474057312549.Spec : Prop :=
  ∀ n, P14084348474057312549.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P9921935774897568131

`A007504(n)-A075526(1+n)`
-/

namespace A166448.P9921935774897568131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n - A075526 (1 + n)

end

end A166448.P9921935774897568131

namespace A166448

/-- `A007504(n)-A075526(1+n)` -/
def P9921935774897568131.Spec : Prop :=
  ∀ n, P9921935774897568131.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P3520344088297876267

`A007504(n)-A054541(2+n)`
-/

namespace A166448.P3520344088297876267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n - A054541 (2 + n)

end

end A166448.P3520344088297876267

namespace A166448

/-- `A007504(n)-A054541(2+n)` -/
def P3520344088297876267.Spec : Prop :=
  ∀ n, P3520344088297876267.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P8903035269358036638

`A007504(n)-A125266(n+2)`
-/

namespace A166448.P8903035269358036638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n - A125266 (n + 2)

end

end A166448.P8903035269358036638

namespace A166448

/-- `A007504(n)-A125266(n+2)` -/
def P8903035269358036638.Spec : Prop :=
  ∀ n, P8903035269358036638.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P15444834485034964840

`A007504(n)-Δ[A000040(n+1)]`
-/

namespace A166448.P15444834485034964840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n - (f1 (n + 1) - f1 n)

end

end A166448.P15444834485034964840

namespace A166448

/-- `A007504(n)-Δ[A000040(n+1)]` -/
def P15444834485034964840.Spec : Prop :=
  ∀ n, P15444834485034964840.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P14471924974935350913

`A007504(n)-Δ[A006093(n+1)]`
-/

namespace A166448.P14471924974935350913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n - (f1 (n + 1) - f1 n)

end

end A166448.P14471924974935350913

namespace A166448

/-- `A007504(n)-Δ[A006093(n+1)]` -/
def P14471924974935350913.Spec : Prop :=
  ∀ n, P14471924974935350913.a n = A166448 (n + 1)

end A166448

/-! ## A166448.P10745631014254026477

`A007504(n)-Δ[A008864(n+1)]`
-/

namespace A166448.P10745631014254026477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n - (f1 (n + 1) - f1 n)

end

end A166448.P10745631014254026477

namespace A166448

/-- `A007504(n)-Δ[A008864(n+1)]` -/
def P10745631014254026477.Spec : Prop :=
  ∀ n, P10745631014254026477.a n = A166448 (n + 1)

end A166448

/-!
# A166449: Primes in A166448.

The programs for A166449, there is no canonical definition to state claims against.
-/

/-! ## A166449.P3178233729883564408

`p?[A166448(n+1)]`
-/

namespace A166449.P3178233729883564408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166448 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A166449.P3178233729883564408

/-! ## A166449.P13499242465059706512

`p?[∑[A062234(n+3)]]`
-/

namespace A166449.P13499242465059706512
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062234 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A166449.P13499242465059706512

/-! ## A166449.P5535709417051298549

`p?[abs(A166448(xor(1, 2*n)))]`
-/

namespace A166449.P5535709417051298549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A166448 (Nat.xor 1 (2 * n))|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A166449.P5535709417051298549

/-! ## A166449.P2943470983873640945

`p?[A007504(n)-A000040(n+1)]`
-/

namespace A166449.P2943470983873640945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n - A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A166449.P2943470983873640945

/-! ## A166449.P16499792604490095058

`p?[∑[A000040(n+1)]-A000040(n+2)]`
-/

namespace A166449.P16499792604490095058
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A000040 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A166449.P16499792604490095058

/-!
# A166450: a(n) = 3*a(n-2) for n > 2; a(1) = 1, a(2) = 6.

The programs for A166450, the canonical program `A166450.P16603571981240370708` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166450 has offset 1).

The definition of A166450 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-2)` (program `A166450.P16603571981240370708`, by `A166450.P16603571981240370708.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A166450.P8991645496277454804

`ogf((1+6x)/(1-3x^2))`
-/

namespace A166450.P8991645496277454804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6] [1, 0, -3] n

end

end A166450.P8991645496277454804

namespace A166450

/-- `ogf((1+6x)/(1-3x^2))` -/
def P8991645496277454804.Spec : Prop :=
  ∀ n, P8991645496277454804.a n = A166450 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8991645496277454804.correct : P8991645496277454804.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A166450, Nat.add_sub_cancel, A166450.P8991645496277454804.a, A166450.P16603571981240370708.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A166450

/-! ## A166450.P16603571981240370708

`3*a(n-2)` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166450

/-- `3*a(n-2)` -/
def P16603571981240370708.Spec : Prop :=
  ∀ n, (P16603571981240370708.a n : ℤ) = A166450 (n + 1)

theorem P16603571981240370708.correct : P16603571981240370708.Spec := by
  intro n
  simp only [A166450, Nat.add_sub_cancel]

end A166450

/-! ## A166450.P520532957451677605

`(3+(-1)^(n+1))*3^(1/4*(2*(n+1)-1+(-1)^(n+1)))/2`
-/

namespace A166450.P520532957451677605
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 + (-1) ^ (n + 1) : ℝ) * (3 : ℝ) ^ ((1 : ℚ) / 4 * ((2 * (n + 1) : ℤ) - 1 + (-1) ^ (n + 1) : ℚ) : ℝ) / 2

end

end A166450.P520532957451677605

namespace A166450

/-- `(3+(-1)^(n+1))*3^(1/4*(2*(n+1)-1+(-1)^(n+1)))/2` -/
def P520532957451677605.Spec : Prop :=
  ∀ n, P520532957451677605.a n = (A166450 (n + 1) : ℝ)

end A166450

/-! ## A166450.P4636350317086925288

`∏[3/a(n-1)]` with `a(0)=1, a(1)=6`
-/

namespace A166450.P4636350317086925288
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 6] fun n f1 =>
  3 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A166450.P4636350317086925288

namespace A166450

/-- `∏[3/a(n-1)]` -/
def P4636350317086925288.Spec : Prop :=
  ∀ n, P4636350317086925288.a n = (A166450 (n + 1) : ℚ)

end A166450

/-! ## A166450.P3286213093660318937

`Δ[record[3*T(n-1,k)+3]]` with `a(0)=2, a(1)=2, a(2)=3`
-/

namespace A166450.P3286213093660318937
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 3] fun n f2 =>
  3 * SequenceMachineLib.triUp f2 n + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A166450.P3286213093660318937

namespace A166450

/-- `Δ[record[3*T(n-1,k)+3]]` -/
def P3286213093660318937.Spec : Prop :=
  ∀ n, P3286213093660318937.a n = A166450 (n + 1)

end A166450

/-! ## A166450.P11178618904998358421

`a(n-2)/sqrt(1/9)` with `a(0)=1, a(1)=6`
-/

namespace A166450.P11178618904998358421
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 6] fun n a =>
  a (n - 2) / Real.sqrt ((1 : ℚ) / 9 : ℝ)

end

end A166450.P11178618904998358421

namespace A166450

/-- `a(n-2)/sqrt(1/9)` -/
def P11178618904998358421.Spec : Prop :=
  ∀ n, P11178618904998358421.a n = (A166450 (n + 1) : ℝ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P11178618904998358421.correct : P11178618904998358421.Spec := by
  sequence_tactic Tactics.offset_window_closers [A166450] [A166450.P11178618904998358421.a, A166450.P16603571981240370708.a] []

end A166450

/-! ## A166450.P9563279017371972623

`3^∑[n%2]*gcd(2, n+1)`
-/

namespace A166450.P9563279017371972623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (∑ j ∈ Finset.range (n + 1), f1 j) * Nat.gcd 2 (n + 1)

end

end A166450.P9563279017371972623

namespace A166450

/-- `3^∑[n%2]*gcd(2, n+1)` -/
def P9563279017371972623.Spec : Prop :=
  ∀ n, (P9563279017371972623.a n : ℤ) = A166450 (n + 1)

end A166450

/-! ## A166450.P13901916057815871538

`a(n-2)+a(n-2)+a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A166450.P13901916057815871538
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  a (n - 2) + (a (n - 2) + a (n - 2))

end

end A166450.P13901916057815871538

namespace A166450

/-- `a(n-2)+a(n-2)+a(n-2)` -/
def P13901916057815871538.Spec : Prop :=
  ∀ n, (P13901916057815871538.a n : ℤ) = A166450 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P13901916057815871538.correct : P13901916057815871538.Spec := by
  intro n
  simp only [A166450, Nat.add_sub_cancel, A166450.P13901916057815871538.a, A166450.P16603571981240370708.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A166450

/-! ## A166450.P7682684851859100858

`A038754(xor(1, n+1))`
-/

namespace A166450.P7682684851859100858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 (Nat.xor 1 (n + 1))

end

end A166450.P7682684851859100858

namespace A166450

/-- `A038754(xor(1, n+1))` -/
def P7682684851859100858.Spec : Prop :=
  ∀ n, P7682684851859100858.a n = A166450 (n + 1)

end A166450

/-! ## A166450.P14465644063988371900

`A182751(A065190(n+1))`
-/

namespace A166450.P14465644063988371900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182751 (A065190 (n + 1)).toNat

end

end A166450.P14465644063988371900

namespace A166450

/-- `A182751(A065190(n+1))` -/
def P14465644063988371900.Spec : Prop :=
  ∀ n, P14465644063988371900.a n = A166450 (n + 1)

end A166450

/-! ## A166450.P16434086967069655558

`A122164(A047204(n+2))`
-/

namespace A166450.P16434086967069655558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122164 (A047204 (n + 2)).toNat

end

end A166450.P16434086967069655558

namespace A166450

/-- `A122164(A047204(n+2))` -/
def P16434086967069655558.Spec : Prop :=
  ∀ n, P16434086967069655558.a n = A166450 (n + 1)

end A166450

/-! ## A166450.P13643309156146312996

`A182522(A103889(n+2))`
-/

namespace A166450.P13643309156146312996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182522 (A103889 (n + 2)).toNat

end

end A166450.P13643309156146312996

namespace A166450

/-- `A182522(A103889(n+2))` -/
def P13643309156146312996.Spec : Prop :=
  ∀ n, P13643309156146312996.a n = A166450 (n + 1)

end A166450

/-! ## A166450.P16875536772016236512

`A010684(n)*A038754(n)`
-/

namespace A166450.P16875536772016236512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A038754 n

end

end A166450.P16875536772016236512

namespace A166450

/-- `A010684(n)*A038754(n)` -/
def P16875536772016236512.Spec : Prop :=
  ∀ n, P16875536772016236512.a n = A166450 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16875536772016236512.correct : P16875536772016236512.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166450] [A166450.P16875536772016236512.a, A166450.P16603571981240370708.a] [A010684, A010684.P11440423886746696901.a, A038754, A038754.P7116722868587840909.a]

end A166450

/-! ## A166450.P2490885156445419188

`A000034(n)*A056449(n)`
-/

namespace A166450.P2490885156445419188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A056449 n

end

end A166450.P2490885156445419188

namespace A166450

/-- `A000034(n)*A056449(n)` -/
def P2490885156445419188.Spec : Prop :=
  ∀ n, P2490885156445419188.a n = A166450 (n + 1)

end A166450

/-! ## A166450.P11462245646192842632

`A010687(n)*A108411(n)`
-/

namespace A166450.P11462245646192842632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010687 n * A108411 n

end

end A166450.P11462245646192842632

namespace A166450

/-- `A010687(n)*A108411(n)` -/
def P11462245646192842632.Spec : Prop :=
  ∀ n, P11462245646192842632.a n = A166450 (n + 1)

end A166450

/-! ## A166450.P12869156132204120595

`lcm(A038754(n), A056449(n))`
-/

namespace A166450.P12869156132204120595
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A038754 n) (A056449 n)

end

end A166450.P12869156132204120595

namespace A166450

/-- `lcm(A038754(n), A056449(n))` -/
def P12869156132204120595.Spec : Prop :=
  ∀ n, (P12869156132204120595.a n : ℤ) = A166450 (n + 1)

end A166450

/-! ## A166450.P12095256562614339378

`lcm(A010687(n), A128019(n))`
-/

namespace A166450.P12095256562614339378
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010687 n) (A128019 n)

end

end A166450.P12095256562614339378

namespace A166450

/-- `lcm(A010687(n), A128019(n))` -/
def P12095256562614339378.Spec : Prop :=
  ∀ n, (P12095256562614339378.a n : ℤ) = A166450 (n + 1)

end A166450

/-! ## A166450.P12579207207751328508

`A056449(n+2)-A038754(n+1)`
-/

namespace A166450.P12579207207751328508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056449 (n + 2) - A038754 (n + 1)

end

end A166450.P12579207207751328508

namespace A166450

/-- `A056449(n+2)-A038754(n+1)` -/
def P12579207207751328508.Spec : Prop :=
  ∀ n, P12579207207751328508.a n = A166450 (n + 1)

end A166450

/-! ## A166450.P6989123824634881370

`A254006(n+1)+A254006(n+1)+A254006(n)`
-/

namespace A166450.P6989123824634881370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254006 (n + 1) + A254006 (n + 1) + A254006 n

end

end A166450.P6989123824634881370

namespace A166450

/-- `A254006(n+1)+A254006(n+1)+A254006(n)` -/
def P6989123824634881370.Spec : Prop :=
  ∀ n, P6989123824634881370.a n = A166450 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6989123824634881370.correct : P6989123824634881370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166450] [A166450.P6989123824634881370.a, A166450.P16603571981240370708.a] [A254006, A254006.P8582869198979241148.a]

end A166450

/-! ## A166450.P9378504433730152317

`A117855(n+2)+A038754(n)-A117855(n+1)`
-/

namespace A166450.P9378504433730152317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117855 (n + 2) + A038754 n - A117855 (n + 1)

end

end A166450.P9378504433730152317

namespace A166450

/-- `A117855(n+2)+A038754(n)-A117855(n+1)` -/
def P9378504433730152317.Spec : Prop :=
  ∀ n, P9378504433730152317.a n = A166450 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9378504433730152317.correct : P9378504433730152317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166450] [A166450.P9378504433730152317.a, A166450.P16603571981240370708.a] [A038754, A038754.P7116722868587840909.a, A117855, A117855.P1819085015410306680.a]

end A166450

/-!
# A166451: Many interesting things occur with this set of five numbers and its relationship to the sets: {34,35,45,46,56} and {34,35,45,46,56,57,35,45,46,56,57}.

The programs for A166451, there is no canonical definition to state claims against.
-/

/-! ## A166451.P12051832587486880575

`Δ[n!]+A251727(n+1)+1`
-/

namespace A166451.P12051832587486880575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (A251727 (n + 1) + 1)

end

end A166451.P12051832587486880575

/-!
# A166452: Binomial transform of A166242.

The programs for A166452, there is no canonical definition to state claims against.
-/

/-! ## A166452.P7382234540549996224

`A020639(ceil(3*5^(n-1)))*A249512(n)`
-/

namespace A166452.P7382234540549996224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 ⌈3 * (5 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat * A249512 n

end

end A166452.P7382234540549996224

/-! ## A166452.P15751832295962576596

`A115716(A122229(n))*A249512(n)`
-/

namespace A166452.P15751832295962576596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115716 (A122229 n).toNat * A249512 n

end

end A166452.P15751832295962576596

/-!
# A166453: Triangle read by rows, square of Sierpinski's gasket, (A047999)^2.

The programs for A166453, the canonical program `A166453.P9942445130292987402` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166453 has offset 0).

The definition of A166453 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A166453.P9942445130292987402

`A001316(A025581(n))*A047999(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A166453

/-- `A001316(A025581(n))*A047999(n)` -/
def P9942445130292987402.Spec : Prop :=
  ∀ n, P9942445130292987402.a n = A166453 n

theorem P9942445130292987402.correct : P9942445130292987402.Spec := by
  intro n
  simp only [A166453]

end A166453

/-! ## A166453.P947843192742929966

`A001316(A051933(n))*A047999(n)`
-/

namespace A166453.P947843192742929966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A051933 n).toNat * A047999 n

end

end A166453.P947843192742929966

namespace A166453

/-- `A001316(A051933(n))*A047999(n)` -/
def P947843192742929966.Spec : Prop :=
  ∀ n, P947843192742929966.a n = A166453 n

end A166453

/-! ## A166453.P15406650810841214453

`(1-A219463(n))*A001316(A025581(n))`
-/

namespace A166453.P15406650810841214453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A219463 n) * A001316 (A025581 n).toNat

end

end A166453.P15406650810841214453

namespace A166453

/-- `(1-A219463(n))*A001316(A025581(n))` -/
def P15406650810841214453.Spec : Prop :=
  ∀ n, P15406650810841214453.a n = A166453 n

/-- Found by the tactic `unfold_references`. -/
theorem P15406650810841214453.correct : P15406650810841214453.Spec := by
  intro n
  simp only [A166453, Nat.add_sub_cancel, A166453.P15406650810841214453.a, A166453.P9942445130292987402.a, A001316, A001316.P6434973587264609955.f1, A001316.P6434973587264609955.a, A025581, A025581.P16112744757063613497.a, A047999, A047999.P9599044945855648779.a, A219463, A219463.P16758991508588374760.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A166453

/-! ## A166453.P2943678665465291998

`A008459(n)%2*A001316(A025581(n))`
-/

namespace A166453.P2943678665465291998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008459 n) 2 * A001316 (A025581 n).toNat

end

end A166453.P2943678665465291998

namespace A166453

/-- `A008459(n)%2*A001316(A025581(n))` -/
def P2943678665465291998.Spec : Prop :=
  ∀ n, P2943678665465291998.a n = A166453 n

end A166453

/-! ## A166453.P8642655586644932558

`A007318(n)%2*A001316(A051933(n))`
-/

namespace A166453.P8642655586644932558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007318 n) 2 * A001316 (A051933 n).toNat

end

end A166453.P8642655586644932558

namespace A166453

/-- `A007318(n)%2*A001316(A051933(n))` -/
def P8642655586644932558.Spec : Prop :=
  ∀ n, P8642655586644932558.a n = A166453 n

end A166453

/-! ## A166453.P1516618478208778917

`A134059(n)%2*A060632(A099375(n))`
-/

namespace A166453.P1516618478208778917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A134059 n) 2 * A060632 (A099375 n).toNat

end

end A166453.P1516618478208778917

namespace A166453

/-- `A134059(n)%2*A060632(A099375(n))` -/
def P1516618478208778917.Spec : Prop :=
  ∀ n, P1516618478208778917.a n = A166453 n

end A166453

/-! ## A166453.P12618488828194916681

`and(1, A007318(n))*A001316(A025581(n))`
-/

namespace A166453.P12618488828194916681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A007318 n) * A001316 (A025581 n).toNat

end

end A166453.P12618488828194916681

namespace A166453

/-- `and(1, A007318(n))*A001316(A025581(n))` -/
def P12618488828194916681.Spec : Prop :=
  ∀ n, P12618488828194916681.a n = A166453 n

end A166453

/-! ## A166453.P1087578826245117513

`A000045(1-(-1)^A007318(n))*A001316(A051933(n))`
-/

namespace A166453.P1087578826245117513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway (1 - (-1 : ℚ) ^ (A007318 n : ℤ))).toNat * A001316 (A051933 n).toNat

end

end A166453.P1087578826245117513

namespace A166453

/-- `A000045(1-(-1)^A007318(n))*A001316(A051933(n))` -/
def P1087578826245117513.Spec : Prop :=
  ∀ n, P1087578826245117513.a n = A166453 n

end A166453

/-! ## A166453.P12470391840727779491

`A001222(2-(-1)^A007318(n))*A001316(A025581(n))`
-/

namespace A166453.P12470391840727779491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway (2 - (-1 : ℚ) ^ (A007318 n : ℤ))).toNat * A001316 (A025581 n).toNat

end

end A166453.P12470391840727779491

namespace A166453

/-- `A001222(2-(-1)^A007318(n))*A001316(A025581(n))` -/
def P12470391840727779491.Spec : Prop :=
  ∀ n, P12470391840727779491.a n = A166453 n

end A166453

/-!
# A166454: Triangle read by rows: T(n, k) = (1/2)*(A007318(n,k) - A047999(n,k)).

The programs for A166454, the canonical program `A166454.P7038531745255804387` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166454 has offset 2).

The definition of A166454 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A166454.P17616101794205481467

`floor(C(row(n)+2, col(n)+1)/2)`
-/

namespace A166454.P17616101794205481467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (SequenceMachineLib.triRow n + 2) (SequenceMachineLib.triCol n + 1) : ℚ) / 2⌋

end

end A166454.P17616101794205481467

namespace A166454

/-- `floor(C(row(n)+2, col(n)+1)/2)` -/
def P17616101794205481467.Spec : Prop :=
  ∀ n, P17616101794205481467.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P4002823553797413163

`ceil(A014430(n)/2)`
-/

namespace A166454.P4002823553797413163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A014430 n : ℚ) / 2⌉

end

end A166454.P4002823553797413163

namespace A166454

/-- `ceil(A014430(n)/2)` -/
def P4002823553797413163.Spec : Prop :=
  ∀ n, P4002823553797413163.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P10284050634177397859

`floor(A028327(n)/4)`
-/

namespace A166454.P10284050634177397859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A028327 n : ℚ) / 4⌋

end

end A166454.P10284050634177397859

namespace A166454

/-- `floor(A028327(n)/4)` -/
def P10284050634177397859.Spec : Prop :=
  ∀ n, P10284050634177397859.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P40176371093654007

`round(sqrt(A065420(n))/2)`
-/

namespace A166454.P40176371093654007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A065420 n : ℝ) / 2)

end

end A166454.P40176371093654007

namespace A166454

/-- `round(sqrt(A065420(n))/2)` -/
def P40176371093654007.Spec : Prop :=
  ∀ n, P40176371093654007.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P836184400330352404

`floor(A014410(2+n)/2)`
-/

namespace A166454.P836184400330352404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A014410 (2 + n) : ℚ) / 2⌋

end

end A166454.P836184400330352404

namespace A166454

/-- `floor(A014410(2+n)/2)` -/
def P836184400330352404.Spec : Prop :=
  ∀ n, P836184400330352404.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P4238105673340833122

`floor(sqrt(A014719(n+2))/2)`
-/

namespace A166454.P4238105673340833122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (A014719 (n + 2) : ℝ) / 2⌋

end

end A166454.P4238105673340833122

namespace A166454

/-- `floor(sqrt(A014719(n+2))/2)` -/
def P4238105673340833122.Spec : Prop :=
  ∀ n, P4238105673340833122.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P5015922474566134220

`floor((A051597(n)+A007318(n))/2)`
-/

namespace A166454.P5015922474566134220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051597 n + A007318 n : ℚ) / 2⌋

end

end A166454.P5015922474566134220

namespace A166454

/-- `floor((A051597(n)+A007318(n))/2)` -/
def P5015922474566134220.Spec : Prop :=
  ∀ n, P5015922474566134220.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P10682414499519834928

`floor(A007318(n)+A051601(n)/2)`
-/

namespace A166454.P10682414499519834928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007318 n : ℚ) + (A051601 n : ℚ) / 2⌋

end

end A166454.P10682414499519834928

namespace A166454

/-- `floor(A007318(n)+A051601(n)/2)` -/
def P10682414499519834928.Spec : Prop :=
  ∀ n, P10682414499519834928.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P7038531745255804387

`floor((A135278(n)+A074909(n))/2)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A166454

/-- `floor((A135278(n)+A074909(n))/2)` -/
def P7038531745255804387.Spec : Prop :=
  ∀ n, P7038531745255804387.a n = A166454 (n + 2)

theorem P7038531745255804387.correct : P7038531745255804387.Spec := by
  intro n
  simp only [A166454, Nat.add_sub_cancel]

end A166454

/-! ## A166454.P17437853623894508510

`floor((A028263(n)-A007318(n))/2)`
-/

namespace A166454.P17437853623894508510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A028263 n - A007318 n : ℚ) / 2⌋

end

end A166454.P17437853623894508510

namespace A166454

/-- `floor((A028263(n)-A007318(n))/2)` -/
def P17437853623894508510.Spec : Prop :=
  ∀ n, P17437853623894508510.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P6047544194951528637

`A028263(n)-round(A028276(n)/2)`
-/

namespace A166454.P6047544194951528637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028263 n - SequenceMachineLib.roundAway ((A028276 n : ℚ) / 2)

end

end A166454.P6047544194951528637

namespace A166454

/-- `A028263(n)-round(A028276(n)/2)` -/
def P6047544194951528637.Spec : Prop :=
  ∀ n, P6047544194951528637.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P2865491631074897648

`floor(A074909(lt[A127648(n), 1]+1)/2)`
-/

namespace A166454.P2865491631074897648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127648 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A074909 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) : ℚ) / 2⌋

end

end A166454.P2865491631074897648

namespace A166454

/-- `floor(A074909(lt[A127648(n), 1]+1)/2)` -/
def P2865491631074897648.Spec : Prop :=
  ∀ n, P2865491631074897648.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P3970740555018214983

`floor((A074909(n+1)+A074909(n))/2)`
-/

namespace A166454.P3970740555018214983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A074909 (n + 1) + A074909 n : ℚ) / 2⌋

end

end A166454.P3970740555018214983

namespace A166454

/-- `floor((A074909(n+1)+A074909(n))/2)` -/
def P3970740555018214983.Spec : Prop :=
  ∀ n, P3970740555018214983.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P5272077840237296562

`floor(A007318(lt[1, A007318(n)])/2)`
-/

namespace A166454.P5272077840237296562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007318 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) : ℚ) / 2⌋

end

end A166454.P5272077840237296562

namespace A166454

/-- `floor(A007318(lt[1, A007318(n)])/2)` -/
def P5272077840237296562.Spec : Prop :=
  ∀ n, P5272077840237296562.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P13125186865882721226

`A035317(n)+A004526(A035317(n+1))`
-/

namespace A166454.P13125186865882721226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035317 n + A004526 (A035317 (n + 1)).toNat

end

end A166454.P13125186865882721226

namespace A166454

/-- `A035317(n)+A004526(A035317(n+1))` -/
def P13125186865882721226.Spec : Prop :=
  ∀ n, P13125186865882721226.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P3607888762945613967

`A065033(A014430(n))`
-/

namespace A166454.P3607888762945613967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A014430 n).toNat

end

end A166454.P3607888762945613967

namespace A166454

/-- `A065033(A014430(n))` -/
def P3607888762945613967.Spec : Prop :=
  ∀ n, P3607888762945613967.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P14885279838104627667

`A004526(A014430(n)+1)`
-/

namespace A166454.P14885279838104627667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A014430 n + 1).toNat

end

end A166454.P14885279838104627667

namespace A166454

/-- `A004526(A014430(n)+1)` -/
def P14885279838104627667.Spec : Prop :=
  ∀ n, P14885279838104627667.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P10553292454904485715

`A008619(A014430(n)-1)`
-/

namespace A166454.P10553292454904485715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A014430 n - 1).toNat

end

end A166454.P10553292454904485715

namespace A166454

/-- `A008619(A014430(n)-1)` -/
def P10553292454904485715.Spec : Prop :=
  ∀ n, P10553292454904485715.a n = A166454 (n + 2)

end A166454

/-! ## A166454.P686114915014789916

`A008619(A014410(n+2))-1`
-/

namespace A166454.P686114915014789916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A014410 (n + 2)).toNat - 1

end

end A166454.P686114915014789916

namespace A166454

/-- `A008619(A014410(n+2))-1` -/
def P686114915014789916.Spec : Prop :=
  ∀ n, P686114915014789916.a n = A166454 (n + 2)

end A166454

/-!
# A166455: Triangle read by rows, twice Pascal's triangle minus Sierpinski's gasket: 2*A007318 - A047999.

The programs for A166455, the canonical program `A166455.P6643648984415993271` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166455 has offset 0).

The definition of A166455 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A166455.P17403126215688486938

`and(-3, 2+T(n-1,k-1)+T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A166455.P17403126215688486938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.land (-3) (2 + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n))

end

end A166455.P17403126215688486938

namespace A166455

/-- `and(-3, 2+T(n-1,k-1)+T(n-1,k))` -/
def P17403126215688486938.Spec : Prop :=
  ∀ n, P17403126215688486938.a n = A166455 n

end A166455

/-! ## A166455.P13839059386723890090

`3-or(2, 1-(T(n-1,k)+T(n-1,k-1)))` with `a(0)=1`
-/

namespace A166455.P13839059386723890090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 - Int.lor 2 (1 - (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n))

end

end A166455.P13839059386723890090

namespace A166455

/-- `3-or(2, 1-(T(n-1,k)+T(n-1,k-1)))` -/
def P13839059386723890090.Spec : Prop :=
  ∀ n, P13839059386723890090.a n = A166455 n

end A166455

/-! ## A166455.P9581681351248368744

`2*C(row(n), col(n))-(T(n-1,k-1)+T(n-1,k))%2` with `a(0)=1`
-/

namespace A166455.P9581681351248368744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - Int.tmod (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) 2

end

end A166455.P9581681351248368744

namespace A166455

/-- `2*C(row(n), col(n))-(T(n-1,k-1)+T(n-1,k))%2` -/
def P9581681351248368744.Spec : Prop :=
  ∀ n, P9581681351248368744.a n = A166455 n

end A166455

/-! ## A166455.P3406547224219159399

`2*C(row(n), col(n))-A047999(n)`
-/

namespace A166455.P3406547224219159399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - A047999 n

end

end A166455.P3406547224219159399

namespace A166455

/-- `2*C(row(n), col(n))-A047999(n)` -/
def P3406547224219159399.Spec : Prop :=
  ∀ n, P3406547224219159399.a n = A166455 n

/-- Found by the tactic `unfold_references`. -/
theorem P3406547224219159399.correct : P3406547224219159399.Spec := by
  intro n
  simp only [A166455, Nat.add_sub_cancel, A166455.P3406547224219159399.a, A166455.P6643648984415993271.a, A047999, A047999.P9599044945855648779.a, A109128, A109128.P7867596798531783597.a, A219463, A219463.P16758991508588374760.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A166455

/-! ## A166455.P14515689781148910177

`A028326(n)-C(row(n), col(n))%2`
-/

namespace A166455.P14515689781148910177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - ((Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) % 2 : ℕ) : ℤ)

end

end A166455.P14515689781148910177

namespace A166455

/-- `A028326(n)-C(row(n), col(n))%2` -/
def P14515689781148910177.Spec : Prop :=
  ∀ n, P14515689781148910177.a n = A166455 n

end A166455

/-! ## A166455.P6643648984415993271

`A219463(n)+A109128(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A166455

/-- `A219463(n)+A109128(n)` -/
def P6643648984415993271.Spec : Prop :=
  ∀ n, P6643648984415993271.a n = A166455 n

theorem P6643648984415993271.correct : P6643648984415993271.Spec := by
  intro n
  simp only [A166455]

end A166455

/-! ## A166455.P13430147887887464887

`A028326(n)-A047999(n)`
-/

namespace A166455.P13430147887887464887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - A047999 n

end

end A166455.P13430147887887464887

namespace A166455

/-- `A028326(n)-A047999(n)` -/
def P13430147887887464887.Spec : Prop :=
  ∀ n, P13430147887887464887.a n = A166455 n

/-- Found by the tactic `unfold_references`. -/
theorem P13430147887887464887.correct : P13430147887887464887.Spec := by
  intro n
  simp only [A166455, Nat.add_sub_cancel, A166455.P13430147887887464887.a, A166455.P6643648984415993271.a, A028326, A028326.P7676793339942299677.a, A047999, A047999.P9599044945855648779.a, A109128, A109128.P7867596798531783597.a, A219463, A219463.P16758991508588374760.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A166455

/-! ## A166455.P6871856640918617640

`A028326(n)-abs(A143200(n))`
-/

namespace A166455.P6871856640918617640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - |A143200 n|

end

end A166455.P6871856640918617640

namespace A166455

/-- `A028326(n)-abs(A143200(n))` -/
def P6871856640918617640.Spec : Prop :=
  ∀ n, P6871856640918617640.a n = A166455 n

end A166455

/-! ## A166455.P9460008831635551355

`2*A007318(n)-A047999(n)`
-/

namespace A166455.P9460008831635551355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007318 n - A047999 n

end

end A166455.P9460008831635551355

namespace A166455

/-- `2*A007318(n)-A047999(n)` -/
def P9460008831635551355.Spec : Prop :=
  ∀ n, P9460008831635551355.a n = A166455 n

/-- Found by the tactic `unfold_references`. -/
theorem P9460008831635551355.correct : P9460008831635551355.Spec := by
  intro n
  simp only [A166455, Nat.add_sub_cancel, A166455.P9460008831635551355.a, A166455.P6643648984415993271.a, A007318, A007318.P11755526479805562006.a, A047999, A047999.P9599044945855648779.a, A109128, A109128.P7867596798531783597.a, A219463, A219463.P16758991508588374760.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A166455

/-! ## A166455.P1727614234732182333

`A014473(n)+or(1, A007318(n))`
-/

namespace A166455.P1727614234732182333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + Int.lor 1 (A007318 n)

end

end A166455.P1727614234732182333

namespace A166455

/-- `A014473(n)+or(1, A007318(n))` -/
def P1727614234732182333.Spec : Prop :=
  ∀ n, P1727614234732182333.a n = A166455 n

end A166455

/-! ## A166455.P7795474262292300398

`A028326(n)-and(1, A027465(n))`
-/

namespace A166455.P7795474262292300398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - Int.land 1 (A027465 n)

end

end A166455.P7795474262292300398

namespace A166455

/-- `A028326(n)-and(1, A027465(n))` -/
def P7795474262292300398.Spec : Prop :=
  ∀ n, P7795474262292300398.a n = A166455 n

end A166455

/-! ## A166455.P3044811875463086860

`A028326(n)-and(1, A034931(n))`
-/

namespace A166455.P3044811875463086860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - Int.land 1 (A034931 n)

end

end A166455.P3044811875463086860

namespace A166455

/-- `A028326(n)-and(1, A034931(n))` -/
def P3044811875463086860.Spec : Prop :=
  ∀ n, P3044811875463086860.a n = A166455 n

end A166455

/-! ## A166455.P17202546660870556799

`A174035(n)+A174035(n)-A008292(n+1)`
-/

namespace A166455.P17202546660870556799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174035 n + (A174035 n - A008292 (n + 1))

end

end A166455.P17202546660870556799

namespace A166455

/-- `A174035(n)+A174035(n)-A008292(n+1)` -/
def P17202546660870556799.Spec : Prop :=
  ∀ n, P17202546660870556799.a n = A166455 n

end A166455

/-! ## A166455.P14516515732299933701

`A042948(A007318(n))`
-/

namespace A166455.P14516515732299933701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 (A007318 n).toNat

end

end A166455.P14516515732299933701

namespace A166455

/-- `A042948(A007318(n))` -/
def P14516515732299933701.Spec : Prop :=
  ∀ n, P14516515732299933701.a n = A166455 n

end A166455

/-! ## A166455.P14118018316235511230

`A080412(A028326(n))`
-/

namespace A166455.P14118018316235511230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080412 (A028326 n).toNat

end

end A166455.P14118018316235511230

namespace A166455

/-- `A080412(A028326(n))` -/
def P14118018316235511230.Spec : Prop :=
  ∀ n, P14118018316235511230.a n = A166455 n

end A166455

/-! ## A166455.P2187233480306886600

`A003816(A109128(n))`
-/

namespace A166455.P2187233480306886600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003816 (A109128 n).toNat

end

end A166455.P2187233480306886600

namespace A166455

/-- `A003816(A109128(n))` -/
def P2187233480306886600.Spec : Prop :=
  ∀ n, P2187233480306886600.a n = A166455 n

end A166455

/-! ## A166455.P4581044563925731583

`A392590(A124927(n))`
-/

namespace A166455.P4581044563925731583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392590 (A124927 n).toNat

end

end A166455.P4581044563925731583

namespace A166455

/-- `A392590(A124927(n))` -/
def P4581044563925731583.Spec : Prop :=
  ∀ n, P4581044563925731583.a n = A166455 n

end A166455

/-! ## A166455.P15726270377871525864

`A099479(A131060(n))`
-/

namespace A166455.P15726270377871525864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099479 (A131060 n).toNat

end

end A166455.P15726270377871525864

namespace A166455

/-- `A099479(A131060(n))` -/
def P15726270377871525864.Spec : Prop :=
  ∀ n, P15726270377871525864.a n = A166455 n

end A166455

/-! ## A166455.P10279739032914549430

`A034586(A131112(n))`
-/

namespace A166455.P10279739032914549430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034586 (A131112 n).toNat

end

end A166455.P10279739032914549430

namespace A166455

/-- `A034586(A131112(n))` -/
def P10279739032914549430.Spec : Prop :=
  ∀ n, P10279739032914549430.a n = A166455 n

end A166455

/-!
# A166456: Row sums of triangle A166455.

The programs for A166456, the canonical program `A166456.P6034457580141109105` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166456 has offset 0).

The definition of A166456 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166456.P6034457580141109105

`2^(n+1)-A001316(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A166456

/-- `2^(n+1)-A001316(n)` -/
def P6034457580141109105.Spec : Prop :=
  ∀ n, P6034457580141109105.a n = A166456 n

theorem P6034457580141109105.correct : P6034457580141109105.Spec := by
  intro n
  simp only [A166456]

end A166456

/-! ## A166456.P18150774292979138106

`∑[2^n]-A038573(n)`
-/

namespace A166456.P18150774292979138106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A038573 n

end

end A166456.P18150774292979138106

namespace A166456

/-- `∑[2^n]-A038573(n)` -/
def P18150774292979138106.Spec : Prop :=
  ∀ n, P18150774292979138106.a n = A166456 n

end A166456

/-! ## A166456.P16649130616171863326

`2*(2^n-2^(A000120(n)-1))`
-/

namespace A166456.P16649130616171863326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((2 ^ n : ℚ) - (2 : ℚ) ^ (A000120 n - 1 : ℤ))

end

end A166456.P16649130616171863326

namespace A166456

/-- `2*(2^n-2^(A000120(n)-1))` -/
def P16649130616171863326.Spec : Prop :=
  ∀ n, P16649130616171863326.a n = (A166456 n : ℚ)

end A166456

/-! ## A166456.P15150341230940915890

`A183155(n)+A071042(n)`
-/

namespace A166456.P15150341230940915890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183155 n + A071042 n

end

end A166456.P15150341230940915890

namespace A166456

/-- `A183155(n)+A071042(n)` -/
def P15150341230940915890.Spec : Prop :=
  ∀ n, P15150341230940915890.a n = A166456 n

end A166456

/-! ## A166456.P7687679058562682497

`xor(A038573(n), A126646(n))`
-/

namespace A166456.P7687679058562682497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A038573 n) (A126646 n)

end

end A166456.P7687679058562682497

namespace A166456

/-- `xor(A038573(n), A126646(n))` -/
def P7687679058562682497.Spec : Prop :=
  ∀ n, P7687679058562682497.a n = A166456 n

end A166456

/-! ## A166456.P17505912423713916281

`A000225(n+1)+1-A001316(n)`
-/

namespace A166456.P17505912423713916281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + (1 - A001316 n)

end

end A166456.P17505912423713916281

namespace A166456

/-- `A000225(n+1)+1-A001316(n)` -/
def P17505912423713916281.Spec : Prop :=
  ∀ n, P17505912423713916281.a n = A166456 n

/-- Found by the tactic `unfold_references`. -/
theorem P17505912423713916281.correct : P17505912423713916281.Spec := by
  intro n
  simp only [A166456, Nat.add_sub_cancel, A166456.P17505912423713916281.a, A166456.P6034457580141109105.a, A000225, A000225.P6535533121115206393.a, A001316, A001316.P6434973587264609955.f1, A001316.P6434973587264609955.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A166456

/-! ## A166456.P2234498633861079420

`A083318(n+1)-(A001316(n)+1)`
-/

namespace A166456.P2234498633861079420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083318 (n + 1) - (A001316 n + 1)

end

end A166456.P2234498633861079420

namespace A166456

/-- `A083318(n+1)-(A001316(n)+1)` -/
def P2234498633861079420.Spec : Prop :=
  ∀ n, P2234498633861079420.a n = A166456 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2234498633861079420.correct : P2234498633861079420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166456] [A166456.P2234498633861079420.a, A166456.P6034457580141109105.a] [A001316, A001316.P6434973587264609955.f1, A001316.P6434973587264609955.a, A083318, A083318.P12261063635234226654.a]

end A166456

/-! ## A166456.P9161459155795830752

`A000079(n+1)-A048896(2*n)`
-/

namespace A166456.P9161459155795830752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - A048896 (2 * n)

end

end A166456.P9161459155795830752

namespace A166456

/-- `A000079(n+1)-A048896(2*n)` -/
def P9161459155795830752.Spec : Prop :=
  ∀ n, P9161459155795830752.a n = A166456 n

end A166456

/-! ## A166456.P3443444142875928812

`A000079(n+1)-A060632(2*n)`
-/

namespace A166456.P3443444142875928812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - A060632 (2 * n)

end

end A166456.P3443444142875928812

namespace A166456

/-- `A000079(n+1)-A060632(2*n)` -/
def P3443444142875928812.Spec : Prop :=
  ∀ n, P3443444142875928812.a n = A166456 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3443444142875928812.correct : P3443444142875928812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166456] [A166456.P3443444142875928812.a, A166456.P6034457580141109105.a] [A000079, A000079.P10855139691139572931.a, A001316, A001316.P6434973587264609955.f1, A001316.P6434973587264609955.a, A060632, A060632.P4006644986864804916.a]

end A166456

/-! ## A166456.P13060330305072933617

`A000079(n+1)-A071044(2*n)`
-/

namespace A166456.P13060330305072933617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - A071044 (2 * n)

end

end A166456.P13060330305072933617

namespace A166456

/-- `A000079(n+1)-A071044(2*n)` -/
def P13060330305072933617.Spec : Prop :=
  ∀ n, P13060330305072933617.a n = A166456 n

end A166456

/-! ## A166456.P9396158956435660409

`A000079(n+1)-A151930(2*n)`
-/

namespace A166456.P9396158956435660409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) - A151930 (2 * n)

end

end A166456.P9396158956435660409

namespace A166456

/-- `A000079(n+1)-A151930(2*n)` -/
def P9396158956435660409.Spec : Prop :=
  ∀ n, P9396158956435660409.a n = A166456 n

end A166456

/-! ## A166456.P10852765582891781597

`A011782(n+2)-A048896(2*n)`
-/

namespace A166456.P10852765582891781597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 2) - A048896 (2 * n)

end

end A166456.P10852765582891781597

namespace A166456

/-- `A011782(n+2)-A048896(2*n)` -/
def P10852765582891781597.Spec : Prop :=
  ∀ n, P10852765582891781597.a n = A166456 n

end A166456

/-! ## A166456.P1537353096150785477

`A011782(n+2)-A060632(2*n)`
-/

namespace A166456.P1537353096150785477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 2) - A060632 (2 * n)

end

end A166456.P1537353096150785477

namespace A166456

/-- `A011782(n+2)-A060632(2*n)` -/
def P1537353096150785477.Spec : Prop :=
  ∀ n, P1537353096150785477.a n = A166456 n

end A166456

/-! ## A166456.P571644466633988482

`A011782(n+2)-A071044(2*n)`
-/

namespace A166456.P571644466633988482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (n + 2) - A071044 (2 * n)

end

end A166456.P571644466633988482

namespace A166456

/-- `A011782(n+2)-A071044(2*n)` -/
def P571644466633988482.Spec : Prop :=
  ∀ n, P571644466633988482.a n = A166456 n

end A166456

/-! ## A166456.P7174529610653554677

`2^(n+1)-A000079(A000120(n))`
-/

namespace A166456.P7174529610653554677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A000079 (A000120 n).toNat

end

end A166456.P7174529610653554677

namespace A166456

/-- `2^(n+1)-A000079(A000120(n))` -/
def P7174529610653554677.Spec : Prop :=
  ∀ n, P7174529610653554677.a n = A166456 n

end A166456

/-! ## A166456.P8584197897065348174

`A000225(n+1)+1-A048896(2*n)`
-/

namespace A166456.P8584197897065348174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + (1 - A048896 (2 * n))

end

end A166456.P8584197897065348174

namespace A166456

/-- `A000225(n+1)+1-A048896(2*n)` -/
def P8584197897065348174.Spec : Prop :=
  ∀ n, P8584197897065348174.a n = A166456 n

end A166456

/-! ## A166456.P11629101162775574254

`A000225(n+1)+1-A060632(2*n)`
-/

namespace A166456.P11629101162775574254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + (1 - A060632 (2 * n))

end

end A166456.P11629101162775574254

namespace A166456

/-- `A000225(n+1)+1-A060632(2*n)` -/
def P11629101162775574254.Spec : Prop :=
  ∀ n, P11629101162775574254.a n = A166456 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11629101162775574254.correct : P11629101162775574254.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166456] [A166456.P11629101162775574254.a, A166456.P6034457580141109105.a] [A000225, A000225.P6535533121115206393.a, A001316, A001316.P6434973587264609955.f1, A001316.P6434973587264609955.a, A060632, A060632.P4006644986864804916.a]

end A166456

/-! ## A166456.P6416479382541405437

`A000225(n+1)+1-A071044(2*n)`
-/

namespace A166456.P6416479382541405437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + (1 - A071044 (2 * n))

end

end A166456.P6416479382541405437

namespace A166456

/-- `A000225(n+1)+1-A071044(2*n)` -/
def P6416479382541405437.Spec : Prop :=
  ∀ n, P6416479382541405437.a n = A166456 n

end A166456

/-! ## A166456.P9088531251390702089

`A000079(n+1)-A131136(n+1)/2`
-/

namespace A166456.P9088531251390702089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (n + 1) : ℚ) - (A131136 (n + 1) : ℚ) / 2

end

end A166456.P9088531251390702089

namespace A166456

/-- `A000079(n+1)-A131136(n+1)/2` -/
def P9088531251390702089.Spec : Prop :=
  ∀ n, P9088531251390702089.a n = (A166456 n : ℚ)

end A166456

/-! ## A166456.P1679784568579325347

`A016116(2*(n+1))-A060632(2*n)`
-/

namespace A166456.P1679784568579325347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (2 * (n + 1)) - A060632 (2 * n)

end

end A166456.P1679784568579325347

namespace A166456

/-- `A016116(2*(n+1))-A060632(2*n)` -/
def P1679784568579325347.Spec : Prop :=
  ∀ n, P1679784568579325347.a n = A166456 n

end A166456

/-!
# A166457: Numbers k such that k*100 + 1 is prime.

The programs for A166457, the canonical program `A166457.P16462908944595334200` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166457 has offset 1).

The definition of A166457 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A166457.P8725350828942593033

`A102546(1+n)/10`
-/

namespace A166457.P8725350828942593033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102546 (1 + n) : ℚ) / 10

end

end A166457.P8725350828942593033

namespace A166457

/-- `A102546(1+n)/10` -/
def P8725350828942593033.Spec : Prop :=
  ∀ n, P8725350828942593033.a n = (A166457 (n + 1) : ℚ)

end A166457

/-! ## A166457.P16462908944595334200

`round(A062800(n+1)/100)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A166457

/-- `round(A062800(n+1)/100)` -/
def P16462908944595334200.Spec : Prop :=
  ∀ n, P16462908944595334200.a n = A166457 (n + 1)

theorem P16462908944595334200.correct : P16462908944595334200.Spec := by
  intro n
  simp only [A166457, Nat.add_sub_cancel]

end A166457

/-! ## A166457.P1617136155565680316

`floor(p?[10*10*n+1]/10)/10`
-/

namespace A166457.P1617136155565680316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * (10 * n) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 10⌋ : ℚ) / 10

end

end A166457.P1617136155565680316

namespace A166457

/-- `floor(p?[10*10*n+1]/10)/10` -/
def P1617136155565680316.Spec : Prop :=
  ∀ n, P1617136155565680316.a n = (A166457 (n + 1) : ℚ)

end A166457

/-! ## A166457.P14040473742756052609

`eq[1, A091088(10*n)]`
-/

namespace A166457.P14040473742756052609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 (10 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166457.P14040473742756052609

namespace A166457

/-- `eq[1, A091088(10*n)]` -/
def P14040473742756052609.Spec : Prop :=
  ∀ n, (P14040473742756052609.a n : ℤ) = A166457 (n + 1)

end A166457

/-! ## A166457.P4459875493779878574

`eq[1, A001222(10*10*n+1)]`
-/

namespace A166457.P4459875493779878574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (10 * (10 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166457.P4459875493779878574

namespace A166457

/-- `eq[1, A001222(10*10*n+1)]` -/
def P4459875493779878574.Spec : Prop :=
  ∀ n, (P4459875493779878574.a n : ℤ) = A166457 (n + 1)

end A166457

/-! ## A166457.P1596881763270612255

`eq[1, A010051(10*10*n+1)]`
-/

namespace A166457.P1596881763270612255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (10 * (10 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166457.P1596881763270612255

namespace A166457

/-- `eq[1, A010051(10*10*n+1)]` -/
def P1596881763270612255.Spec : Prop :=
  ∀ n, (P1596881763270612255.a n : ℤ) = A166457 (n + 1)

end A166457

/-! ## A166457.P12810785582088969605

`eq[2, A000005(10*10*n+1)]`
-/

namespace A166457.P12810785582088969605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (10 * (10 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166457.P12810785582088969605

namespace A166457

/-- `eq[2, A000005(10*10*n+1)]` -/
def P12810785582088969605.Spec : Prop :=
  ∀ n, (P12810785582088969605.a n : ℤ) = A166457 (n + 1)

end A166457

/-! ## A166457.P16887035991354114772

`A059995(A102546(n+1))`
-/

namespace A166457.P16887035991354114772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A102546 (n + 1)).toNat

end

end A166457.P16887035991354114772

namespace A166457

/-- `A059995(A102546(n+1))` -/
def P16887035991354114772.Spec : Prop :=
  ∀ n, P16887035991354114772.a n = A166457 (n + 1)

end A166457

/-! ## A166457.P14584064604546707137

`lt[A091088(A008592(n)), 2]`
-/

namespace A166457.P14584064604546707137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 (A008592 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A166457.P14584064604546707137

namespace A166457

/-- `lt[A091088(A008592(n)), 2]` -/
def P14584064604546707137.Spec : Prop :=
  ∀ n, (P14584064604546707137.a n : ℤ) = A166457 (n + 1)

end A166457

/-! ## A166457.P17617402241968150523

`eq[2, A000005(A158128(n+1))]+1`
-/

namespace A166457.P17617402241968150523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A158128 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A166457.P17617402241968150523

namespace A166457

/-- `eq[2, A000005(A158128(n+1))]+1` -/
def P17617402241968150523.Spec : Prop :=
  ∀ n, (P17617402241968150523.a n : ℤ) = A166457 (n + 1)

end A166457

/-!
# A166458: Numbers k such that 10*k - (-1)^k is prime.

The programs for A166458, the canonical program `A166458.P2881661799692469277` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166458 has offset 1).

The definition of A166458 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A166458.P2881661799692469277

`round(A122869(1+n)/10)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A166458

/-- `round(A122869(1+n)/10)` -/
def P2881661799692469277.Spec : Prop :=
  ∀ n, P2881661799692469277.a n = A166458 (n + 1)

theorem P2881661799692469277.correct : P2881661799692469277.Spec := by
  intro n
  simp only [A166458, Nat.add_sub_cancel]

end A166458

/-! ## A166458.P17392553421863206132

`A110654(floor(A122869(1+n)/5))`
-/

namespace A166458.P17392553421863206132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 ⌊(A122869 (1 + n) : ℚ) / 5⌋.toNat

end

end A166458.P17392553421863206132

namespace A166458

/-- `A110654(floor(A122869(1+n)/5))` -/
def P17392553421863206132.Spec : Prop :=
  ∀ n, P17392553421863206132.a n = A166458 (n + 1)

end A166458

/-! ## A166458.P2042547003772632521

`A004524(ceil(A122869(1+n)/5))`
-/

namespace A166458.P2042547003772632521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 ⌈(A122869 (1 + n) : ℚ) / 5⌉.toNat

end

end A166458.P2042547003772632521

namespace A166458

/-- `A004524(ceil(A122869(1+n)/5))` -/
def P2042547003772632521.Spec : Prop :=
  ∀ n, P2042547003772632521.a n = A166458 (n + 1)

end A166458

/-! ## A166458.P3856349353034156015

`A004526(ceil(A122869(n+1)/5))`
-/

namespace A166458.P3856349353034156015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 ⌈(A122869 (n + 1) : ℚ) / 5⌉.toNat

end

end A166458.P3856349353034156015

namespace A166458

/-- `A004526(ceil(A122869(n+1)/5))` -/
def P3856349353034156015.Spec : Prop :=
  ∀ n, P3856349353034156015.a n = A166458 (n + 1)

end A166458

/-! ## A166458.P5402097512886722052

`eq[1, A276417(A146951(n))]`
-/

namespace A166458.P5402097512886722052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276417 (A146951 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166458.P5402097512886722052

namespace A166458

/-- `eq[1, A276417(A146951(n))]` -/
def P5402097512886722052.Spec : Prop :=
  ∀ n, (P5402097512886722052.a n : ℤ) = A166458 (n + 1)

end A166458

/-! ## A166458.P3593612866367252411

`eq[4, A000005(A296910(A008706(n)))]`
-/

namespace A166458.P3593612866367252411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A296910 (A008706 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166458.P3593612866367252411

namespace A166458

/-- `eq[4, A000005(A296910(A008706(n)))]` -/
def P3593612866367252411.Spec : Prop :=
  ∀ n, (P3593612866367252411.a n : ℤ) = A166458 (n + 1)

end A166458

/-! ## A166458.P1915953674569727442

`A008616(A122869(n+1))`
-/

namespace A166458.P1915953674569727442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A122869 (n + 1)).toNat

end

end A166458.P1915953674569727442

namespace A166458

/-- `A008616(A122869(n+1))` -/
def P1915953674569727442.Spec : Prop :=
  ∀ n, P1915953674569727442.a n = A166458 (n + 1)

end A166458

/-! ## A166458.P17741317722467890238

`eq[A000035(n), A007920(A053438(5*n))]`
-/

namespace A166458.P17741317722467890238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A053438 (5 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A166458.P17741317722467890238

namespace A166458

/-- `eq[A000035(n), A007920(A053438(5*n))]` -/
def P17741317722467890238.Spec : Prop :=
  ∀ n, (P17741317722467890238.a n : ℤ) = A166458 (n + 1)

end A166458

/-! ## A166458.P409357128813584996

`A033182(3*A122869(n+1))`
-/

namespace A166458.P409357128813584996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033182 (3 * A122869 (n + 1)).toNat

end

end A166458.P409357128813584996

namespace A166458

/-- `A033182(3*A122869(n+1))` -/
def P409357128813584996.Spec : Prop :=
  ∀ n, P409357128813584996.a n = A166458 (n + 1)

end A166458

/-!
# A166459: Numbers whose sum of digits is 19.

The programs for A166459, there is no canonical definition to state claims against.
-/

/-! ## A166459.P12399569288192731252

`∪[A106759(n+1), A229906(n+1)]`
-/

namespace A166459.P12399569288192731252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106759 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229906 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166459.P12399569288192731252

/-! ## A166459.P5243260102812596590

`eq[19, A007953(n)]`
-/

namespace A166459.P5243260102812596590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  19

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166459.P5243260102812596590

/-! ## A166459.P16045558171449368211

`eq[19, sqrt(A118881(n))]`
-/

namespace A166459.P16045558171449368211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  19

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A118881 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) = f2 j) n

end

end A166459.P16045558171449368211

/-! ## A166459.P318020522373811022

`eq[19, log2(A329562(n))]`
-/

namespace A166459.P318020522373811022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  19

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A329562 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) = f2 j) n

end

end A166459.P318020522373811022

/-! ## A166459.P9271921387980666050

`eq[5, A000120(A122481(n))]`
-/

namespace A166459.P9271921387980666050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A122481 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166459.P9271921387980666050

/-! ## A166459.P14664704016810044277

`eq[5, A288310(A169805(n))]`
-/

namespace A166459.P14664704016810044277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288310 (A169805 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166459.P14664704016810044277

/-! ## A166459.P11184018238585248338

`eq[19, A004092(A008706(n))]`
-/

namespace A166459.P11184018238585248338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  19

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 (A008706 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A166459.P11184018238585248338

/-!
# A166460: Numbers k such that k + (-1)^k is not prime.

The programs for A166460, the canonical program `A166460.P3722313716413946598` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166460 has offset 1).

The definition of A166460 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A166460.P18392057584713950400

`comp[A039915(1+n)]`
-/

namespace A166460.P18392057584713950400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039915 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P18392057584713950400

namespace A166460

/-- `comp[A039915(1+n)]` -/
def P18392057584713950400.Spec : Prop :=
  ∀ n, (P18392057584713950400.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P7974994689429147802

`comp[A068499(2+n)]`
-/

namespace A166460.P7974994689429147802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068499 (2 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P7974994689429147802

namespace A166460

/-- `comp[A068499(2+n)]` -/
def P7974994689429147802.Spec : Prop :=
  ∀ n, (P7974994689429147802.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P16340169836803906795

`comp[xor(1, A134204(n))]`
-/

namespace A166460.P16340169836803906795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A134204 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P16340169836803906795

namespace A166460

/-- `comp[xor(1, A134204(n))]` -/
def P16340169836803906795.Spec : Prop :=
  ∀ n, (P16340169836803906795.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P1797817548836265131

`comp[xor(1, A151800(n))]`
-/

namespace A166460.P1797817548836265131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A151800 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P1797817548836265131

namespace A166460

/-- `comp[xor(1, A151800(n))]` -/
def P1797817548836265131.Spec : Prop :=
  ∀ n, (P1797817548836265131.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P18339692826737021570

`comp[xor(1, Δ[A007504(n)])]`
-/

namespace A166460.P18339692826737021570
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (f2 (n + 1) - f2 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P18339692826737021570

namespace A166460

/-- `comp[xor(1, Δ[A007504(n)])]` -/
def P18339692826737021570.Spec : Prop :=
  ∀ n, (P18339692826737021570.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P7377723708640997549

`comp[A175787(n+2)-1]`
-/

namespace A166460.P7377723708640997549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (n + 2) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P7377723708640997549

namespace A166460

/-- `comp[A175787(n+2)-1]` -/
def P7377723708640997549.Spec : Prop :=
  ∀ n, (P7377723708640997549.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P15295511412734068743

`comp[xor(1, A000040(n+1))]`
-/

namespace A166460.P15295511412734068743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A000040 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P15295511412734068743

namespace A166460

/-- `comp[xor(1, A000040(n+1))]` -/
def P15295511412734068743.Spec : Prop :=
  ∀ n, (P15295511412734068743.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P11551591959715403353

`comp[xor(1, A068863(n+1))]`
-/

namespace A166460.P11551591959715403353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A068863 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P11551591959715403353

namespace A166460

/-- `comp[xor(1, A068863(n+1))]` -/
def P11551591959715403353.Spec : Prop :=
  ∀ n, (P11551591959715403353.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P3779950442391203584

`comp[xor(1, A006530(n+2))]`
-/

namespace A166460.P3779950442391203584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A006530 (n + 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P3779950442391203584

namespace A166460

/-- `comp[xor(1, A006530(n+2))]` -/
def P3779950442391203584.Spec : Prop :=
  ∀ n, (P3779950442391203584.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P12317397742401857285

`comp[xor(1, A008578(n+2))]`
-/

namespace A166460.P12317397742401857285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A008578 (n + 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P12317397742401857285

namespace A166460

/-- `comp[xor(1, A008578(n+2))]` -/
def P12317397742401857285.Spec : Prop :=
  ∀ n, (P12317397742401857285.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P9417334082611708362

`comp[xor(1, A020639(n+2))]`
-/

namespace A166460.P9417334082611708362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A020639 (n + 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P9417334082611708362

namespace A166460

/-- `comp[xor(1, A020639(n+2))]` -/
def P9417334082611708362.Spec : Prop :=
  ∀ n, (P9417334082611708362.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P17912544510711121820

`comp[xor(1, A182986(n+2))]`
-/

namespace A166460.P17912544510711121820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A182986 (n + 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P17912544510711121820

namespace A166460

/-- `comp[xor(1, A182986(n+2))]` -/
def P17912544510711121820.Spec : Prop :=
  ∀ n, (P17912544510711121820.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P8658470993018782781

`comp[eq[1, A241534(n+1)]]`
-/

namespace A166460.P8658470993018782781
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241534 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A166460.P8658470993018782781

namespace A166460

/-- `comp[eq[1, A241534(n+1)]]` -/
def P8658470993018782781.Spec : Prop :=
  ∀ n, (P8658470993018782781.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P3479057329760457201

`comp[xor(1, A040976(n+1)+2)]`
-/

namespace A166460.P3479057329760457201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A040976 (n + 1) + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P3479057329760457201

namespace A166460

/-- `comp[xor(1, A040976(n+1)+2)]` -/
def P3479057329760457201.Spec : Prop :=
  ∀ n, (P3479057329760457201.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P3468709830891971064

`comp[xor(1, A207790(2*(n+1)))]`
-/

namespace A166460.P3468709830891971064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A207790 (2 * (n + 1)))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A166460.P3468709830891971064

namespace A166460

/-- `comp[xor(1, A207790(2*(n+1)))]` -/
def P3468709830891971064.Spec : Prop :=
  ∀ n, (P3468709830891971064.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P3722313716413946598

`lt[n, xor(n, A006530(n+1))²]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A166460

/-- `lt[n, xor(n, A006530(n+1))²]` -/
def P3722313716413946598.Spec : Prop :=
  ∀ n, (P3722313716413946598.a n : ℤ) = A166460 (n + 1)

theorem P3722313716413946598.correct : P3722313716413946598.Spec := by
  intro n
  simp only [A166460, Nat.add_sub_cancel]

end A166460

/-! ## A166460.P5637120368287573663

`∪[A000156(n), A118742(n)]`
-/

namespace A166460.P5637120368287573663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000156 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118742 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166460.P5637120368287573663

namespace A166460

/-- `∪[A000156(n), A118742(n)]` -/
def P5637120368287573663.Spec : Prop :=
  ∀ n, (P5637120368287573663.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P13369291723318551148

`∪[A000328(n), A118742(n)]`
-/

namespace A166460.P13369291723318551148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000328 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118742 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166460.P13369291723318551148

namespace A166460

/-- `∪[A000328(n), A118742(n)]` -/
def P13369291723318551148.Spec : Prop :=
  ∀ n, (P13369291723318551148.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P416433884495579355

`∪[A000337(n), A118742(n)]`
-/

namespace A166460.P416433884495579355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000337 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118742 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166460.P416433884495579355

namespace A166460

/-- `∪[A000337(n), A118742(n)]` -/
def P416433884495579355.Spec : Prop :=
  ∀ n, (P416433884495579355.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P9831702168727513207

`∪[A000413(n), A118742(n)]`
-/

namespace A166460.P9831702168727513207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000413 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118742 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166460.P9831702168727513207

namespace A166460

/-- `∪[A000413(n), A118742(n)]` -/
def P9831702168727513207.Spec : Prop :=
  ∀ n, (P9831702168727513207.a n : ℤ) = A166460 (n + 1)

end A166460

/-! ## A166460.P15589969218251455928

`lt[n-1, ∑{p}[n+1, n-#]²]`
-/

namespace A166460.P15589969218251455928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f3 n), ((n : ℤ) - (p : ℤ))) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A166460.P15589969218251455928

namespace A166460

/-- `lt[n-1, ∑{p}[n+1, n-#]²]` -/
def P15589969218251455928.Spec : Prop :=
  ∀ n, (P15589969218251455928.a n : ℤ) = A166460 (n + 1)

end A166460

/-!
# A166461: a(n) is the smallest integer > a(n-1) such that a(n) shares no digit with a(n-1) and c=a(n-1)+a(n), and also a(n-1) shares no digit with c.

The programs for A166461, there is no canonical definition to state claims against.
-/

/-! ## A166461.P2429826933295558352

`A180019(A322283(n))+A044821(n+1)`
-/

namespace A166461.P2429826933295558352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180019 (A322283 n).toNat + A044821 (n + 1)

end

end A166461.P2429826933295558352

/-! ## A166461.P16828734118884252646

`A275772(n+1)+A180019(A322283(n))`
-/

namespace A166461.P16828734118884252646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275772 (n + 1) + A180019 (A322283 n).toNat

end

end A166461.P16828734118884252646

/-! ## A166461.P17816737736613295482

`A180019(A322283(n))+A002113(n+2)`
-/

namespace A166461.P17816737736613295482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180019 (A322283 n).toNat + A002113 (n + 2)

end

end A166461.P17816737736613295482

/-! ## A166461.P5835402844552669574

`eq[A056620(n), A256756(A002837(n+1))]`
-/

namespace A166461.P5835402844552669574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056620 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256756 (A002837 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A166461.P5835402844552669574

/-! ## A166461.P10523928067813994264

`A353181(n+1)-A000989(A324417(n+1))`
-/

namespace A166461.P10523928067813994264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353181 (n + 1) - A000989 (A324417 (n + 1)).toNat

end

end A166461.P10523928067813994264

/-!
# A166464: a(n) = (3 + 2*n + 6*n^2 + 4*n^3)/3.

The programs for A166464, the canonical program `A166464.P5573303640485334479` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166464 has offset 0).

The definition of A166464 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3+2*n+6*n²+4*n^3)/3` (program `A166464.P6171357209603445686`, by `A166464.P6171357209603445686.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A166464.P3160960779803400808

`ogf((1+x+7x^2-x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A166464.P3160960779803400808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 7, -1] [1, -4, 6, -4, 1] n

end

end A166464.P3160960779803400808

namespace A166464

/-- `ogf((1+x+7x^2-x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3160960779803400808.Spec : Prop :=
  ∀ n, P3160960779803400808.a n = A166464 n

end A166464

/-! ## A166464.P6171357209603445686

`(3+2*n+6*n²+4*n^3)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A166464.P6171357209603445686
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 + 2 * n + 6 * n ^ 2 + 4 * n ^ 3 : ℚ) / 3

end

end A166464.P6171357209603445686

namespace A166464

/-- `(3+2*n+6*n²+4*n^3)/3` -/
def P6171357209603445686.Spec : Prop :=
  ∀ n, P6171357209603445686.a n = (A166464 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6171357209603445686.correct : P6171357209603445686.Spec := by
  intro n
  simp only [A166464, Nat.add_sub_cancel, A166464.P6171357209603445686.a, A166464.P5573303640485334479.a, A002492, A002492.P13381774757906209524.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A166464

/-! ## A166464.P5573303640485334479

`A002492(n)+1`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A166464

/-- `A002492(n)+1` -/
def P5573303640485334479.Spec : Prop :=
  ∀ n, P5573303640485334479.a n = A166464 n

theorem P5573303640485334479.correct : P5573303640485334479.Spec := by
  intro n
  simp only [A166464]

end A166464

/-! ## A166464.P11085997762564773414

`or(1, ∑[(2*n)²])`
-/

namespace A166464.P11085997762564773414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A166464.P11085997762564773414

namespace A166464

/-- `or(1, ∑[(2*n)²])` -/
def P11085997762564773414.Spec : Prop :=
  ∀ n, (P11085997762564773414.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P13586019979436997924

`xor(1, ∑[(2*n)²])`
-/

namespace A166464.P13586019979436997924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A166464.P13586019979436997924

namespace A166464

/-- `xor(1, ∑[(2*n)²])` -/
def P13586019979436997924.Spec : Prop :=
  ∀ n, (P13586019979436997924.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P4251984228674390396

`∑[floor(2/acot(n))²]`
-/

namespace A166464.P4251984228674390396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (n : ℝ)⌋ ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P4251984228674390396

namespace A166464

/-- `∑[floor(2/acot(n))²]` -/
def P4251984228674390396.Spec : Prop :=
  ∀ n, P4251984228674390396.a n = A166464 n

end A166464

/-! ## A166464.P14941906383143905611

`∑[fp[sinh(log(n+1))]²]`
-/

namespace A166464.P14941906383143905611
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sinh (Real.log (n + 1 : ℝ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0 ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P14941906383143905611

namespace A166464

/-- `∑[fp[sinh(log(n+1))]²]` -/
def P14941906383143905611.Spec : Prop :=
  ∀ n, (P14941906383143905611.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P11180717546805320777

`1+C(2*(n+1), 3)`
-/

namespace A166464.P11180717546805320777
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.choose (2 * (n + 1)) 3

end

end A166464.P11180717546805320777

namespace A166464

/-- `1+C(2*(n+1), 3)` -/
def P11180717546805320777.Spec : Prop :=
  ∀ n, (P11180717546805320777.a n : ℤ) = A166464 n

/-- Found by the tactic `unfold_references`. -/
theorem P11180717546805320777.correct : P11180717546805320777.Spec := by
  intro n
  simp only [A166464, Nat.add_sub_cancel, A166464.P11180717546805320777.a, A166464.P5573303640485334479.a, A002492, A002492.P13381774757906209524.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A166464

/-! ## A166464.P12723339741187876778

`∑[comp[record[xor(1, n+1)]]²]`
-/

namespace A166464.P12723339741187876778
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P12723339741187876778

namespace A166464

/-- `∑[comp[record[xor(1, n+1)]]²]` -/
def P12723339741187876778.Spec : Prop :=
  ∀ n, (P12723339741187876778.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P1660188395631834933

`∑[fp[cot(2/(n+1))]²]`
-/

namespace A166464.P1660188395631834933
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cot (2 / (n + 1 : ℚ) : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0 ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P1660188395631834933

namespace A166464

/-- `∑[fp[cot(2/(n+1))]²]` -/
def P1660188395631834933.Spec : Prop :=
  ∀ n, (P1660188395631834933.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P13989564800097575485

`a(n-1)+(2*n)²` with `a(0)=1`
-/

namespace A166464.P13989564800097575485
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (2 * n) ^ 2

end

end A166464.P13989564800097575485

namespace A166464

/-- `a(n-1)+(2*n)²` -/
def P13989564800097575485.Spec : Prop :=
  ∀ n, (P13989564800097575485.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P14335877710930902727

`∑[(2*n)^(2%(n+2))]`
-/

namespace A166464.P14335877710930902727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ (2 % (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P14335877710930902727

namespace A166464

/-- `∑[(2*n)^(2%(n+2))]` -/
def P14335877710930902727.Spec : Prop :=
  ∀ n, (P14335877710930902727.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P17362206939064543941

`∑[(comp[lcm(2, n+1)]+1)²]`
-/

namespace A166464.P17362206939064543941
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P17362206939064543941

namespace A166464

/-- `∑[(comp[lcm(2, n+1)]+1)²]` -/
def P17362206939064543941.Spec : Prop :=
  ∀ n, (P17362206939064543941.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P2380118462383342922

`∑[record[(1-xor(1, n+1))²]]`
-/

namespace A166464.P2380118462383342922
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (Nat.xor 1 (n + 1) : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P2380118462383342922

namespace A166464

/-- `∑[record[(1-xor(1, n+1))²]]` -/
def P2380118462383342922.Spec : Prop :=
  ∀ n, P2380118462383342922.a n = A166464 n

end A166464

/-! ## A166464.P1237466744868829238

`∑[xor(1, record[xor(1, n+1)])²]`
-/

namespace A166464.P1237466744868829238
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P1237466744868829238

namespace A166464

/-- `∑[xor(1, record[xor(1, n+1)])²]` -/
def P1237466744868829238.Spec : Prop :=
  ∀ n, (P1237466744868829238.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P13006745801584430795

`∑[gcd(2*n, C(2, n²))²]`
-/

namespace A166464.P13006745801584430795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * n) (Nat.choose 2 (n ^ 2)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P13006745801584430795

namespace A166464

/-- `∑[gcd(2*n, C(2, n²))²]` -/
def P13006745801584430795.Spec : Prop :=
  ∀ n, (P13006745801584430795.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P17399859790275884396

`∑[record[((n+1)^(n%2))²]]`
-/

namespace A166464.P17399859790275884396
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ (n % 2)) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P17399859790275884396

namespace A166464

/-- `∑[record[((n+1)^(n%2))²]]` -/
def P17399859790275884396.Spec : Prop :=
  ∀ n, (P17399859790275884396.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P5284516861274751703

`∑[record[((n+1)^and(1, n))²]]`
-/

namespace A166464.P5284516861274751703
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ Nat.land 1 n) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P5284516861274751703

namespace A166464

/-- `∑[record[((n+1)^and(1, n))²]]` -/
def P5284516861274751703.Spec : Prop :=
  ∀ n, (P5284516861274751703.a n : ℤ) = A166464 n

end A166464

/-! ## A166464.P8715381359634311896

`∑[(2*n)^ceil(atan(2*n))]`
-/

namespace A166464.P8715381359634311896
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) ^ (⌈Real.arctan (2 * n : ℝ)⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P8715381359634311896

namespace A166464

/-- `∑[(2*n)^ceil(atan(2*n))]` -/
def P8715381359634311896.Spec : Prop :=
  ∀ n, P8715381359634311896.a n = (A166464 n : ℚ)

end A166464

/-! ## A166464.P2440419667981661704

`∑[record[a(n-1)+2]²]` with `a(0)=1, a(1)=0`
-/

namespace A166464.P2440419667981661704
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166464.P2440419667981661704

namespace A166464

/-- `∑[record[a(n-1)+2]²]` -/
def P2440419667981661704.Spec : Prop :=
  ∀ n, (P2440419667981661704.a n : ℤ) = A166464 n

end A166464

/-!
# A166465: a(n) = 3*a(n-2) for n > 2; a(1) = 1, a(2) = 5.

The programs for A166465, the canonical program `A166465.P475752122730873760` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166465 has offset 1).

The definition of A166465 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-2)` (program `A166465.P475752122730873760`, by `A166465.P475752122730873760.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A166465.P11339120561030952240

`ogf((1+5x)/(1-3x^2))`
-/

namespace A166465.P11339120561030952240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5] [1, 0, -3] n

end

end A166465.P11339120561030952240

namespace A166465

/-- `ogf((1+5x)/(1-3x^2))` -/
def P11339120561030952240.Spec : Prop :=
  ∀ n, P11339120561030952240.a n = A166465 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11339120561030952240.correct : P11339120561030952240.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A166465, Nat.add_sub_cancel, A166465.P11339120561030952240.a, A166465.P475752122730873760.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A166465

/-! ## A166465.P475752122730873760

`3*a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166465

/-- `3*a(n-2)` -/
def P475752122730873760.Spec : Prop :=
  ∀ n, (P475752122730873760.a n : ℤ) = A166465 (n + 1)

theorem P475752122730873760.correct : P475752122730873760.Spec := by
  intro n
  simp only [A166465, Nat.add_sub_cancel]

end A166465

/-! ## A166465.P1897596851993452648

`(4+(-1)^(n+1))*3^((2*(n+1)-5+(-1)^(n+1))/4)`
-/

namespace A166465.P1897596851993452648
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (4 + (-1) ^ (n + 1) : ℝ) * (3 : ℝ) ^ (((2 * (n + 1) : ℤ) - 5 + (-1) ^ (n + 1) : ℚ) / 4 : ℝ)

end

end A166465.P1897596851993452648

namespace A166465

/-- `(4+(-1)^(n+1))*3^((2*(n+1)-5+(-1)^(n+1))/4)` -/
def P1897596851993452648.Spec : Prop :=
  ∀ n, P1897596851993452648.a n = (A166465 (n + 1) : ℝ)

end A166465

/-! ## A166465.P7099743045622005585

`3^((n+1)/2)*(5*(n+2)%2+sqrt(3)*(n+1)%2)/3`
-/

namespace A166465.P7099743045622005585
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 : ℝ) ^ ((n + 1 : ℚ) / 2 : ℝ) * (((5 * ((n + 2) % 2) : ℕ) : ℝ) + Real.sqrt (3 : ℝ) * (((n + 1) % 2 : ℕ) : ℝ)) / 3

end

end A166465.P7099743045622005585

namespace A166465

/-- `3^((n+1)/2)*(5*(n+2)%2+sqrt(3)*(n+1)%2)/3` -/
def P7099743045622005585.Spec : Prop :=
  ∀ n, P7099743045622005585.a n = (A166465 (n + 1) : ℝ)

end A166465

/-! ## A166465.P10853487980868360689

`∏[3/a(n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A166465.P10853487980868360689
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  3 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A166465.P10853487980868360689

namespace A166465

/-- `∏[3/a(n-1)]` -/
def P10853487980868360689.Spec : Prop :=
  ∀ n, P10853487980868360689.a n = (A166465 (n + 1) : ℚ)

end A166465

/-! ## A166465.P13653339846956775784

`a(n-2)/(1-2/3)` with `a(0)=1, a(1)=5`
-/

namespace A166465.P13653339846956775784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 2) / (1 - (2 : ℚ) / 3)

end

end A166465.P13653339846956775784

namespace A166465

/-- `a(n-2)/(1-2/3)` -/
def P13653339846956775784.Spec : Prop :=
  ∀ n, P13653339846956775784.a n = (A166465 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13653339846956775784.correct : P13653339846956775784.Spec := by
  sequence_tactic Tactics.offset_window_closers [A166465] [A166465.P13653339846956775784.a, A166465.P475752122730873760.a] []

end A166465

/-! ## A166465.P15933732874172587518

`a(n-2)+lcm(2, a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A166465.P15933732874172587518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 2) + Nat.lcm 2 (a (n - 2))

end

end A166465.P15933732874172587518

namespace A166465

/-- `a(n-2)+lcm(2, a(n-2))` -/
def P15933732874172587518.Spec : Prop :=
  ∀ n, (P15933732874172587518.a n : ℤ) = A166465 (n + 1)

end A166465

/-! ## A166465.P1816455146405598024

`a(n-2)+a(n-2)+a(n-2)` with `a(0)=1, a(1)=5`
-/

namespace A166465.P1816455146405598024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  a (n - 2) + (a (n - 2) + a (n - 2))

end

end A166465.P1816455146405598024

namespace A166465

/-- `a(n-2)+a(n-2)+a(n-2)` -/
def P1816455146405598024.Spec : Prop :=
  ∀ n, (P1816455146405598024.a n : ℤ) = A166465 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P1816455146405598024.correct : P1816455146405598024.Spec := by
  intro n
  simp only [A166465, Nat.add_sub_cancel, A166465.P1816455146405598024.a, A166465.P475752122730873760.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A166465

/-! ## A166465.P6770240898175943657

`A083658(xor(1, n+1))`
-/

namespace A166465.P6770240898175943657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083658 (Nat.xor 1 (n + 1))

end

end A166465.P6770240898175943657

namespace A166465

/-- `A083658(xor(1, n+1))` -/
def P6770240898175943657.Spec : Prop :=
  ∀ n, P6770240898175943657.a n = A166465 (n + 1)

end A166465

/-! ## A166465.P4601675497459339724

`A091916(A166517(n+1))`
-/

namespace A166465.P4601675497459339724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091916 (A166517 (n + 1)).toNat

end

end A166465.P4601675497459339724

namespace A166465

/-- `A091916(A166517(n+1))` -/
def P4601675497459339724.Spec : Prop :=
  ∀ n, P4601675497459339724.a n = A166465 (n + 1)

end A166465

/-! ## A166465.P10942729206023554268

`lcm(A010686(n), A108411(n))`
-/

namespace A166465.P10942729206023554268
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010686 n) (A108411 n)

end

end A166465.P10942729206023554268

namespace A166465

/-- `lcm(A010686(n), A108411(n))` -/
def P10942729206023554268.Spec : Prop :=
  ∀ n, (P10942729206023554268.a n : ℤ) = A166465 (n + 1)

end A166465

/-! ## A166465.P17450460791495361237

`A056449(n)+Δ[A108411(n)]`
-/

namespace A166465.P17450460791495361237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056449 n + (f1 (n + 1) - f1 n)

end

end A166465.P17450460791495361237

namespace A166465

/-- `A056449(n)+Δ[A108411(n)]` -/
def P17450460791495361237.Spec : Prop :=
  ∀ n, P17450460791495361237.a n = A166465 (n + 1)

end A166465

/-! ## A166465.P16975559073997161838

`A254006(n+1)+A038754(n)`
-/

namespace A166465.P16975559073997161838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254006 (n + 1) + A038754 n

end

end A166465.P16975559073997161838

namespace A166465

/-- `A254006(n+1)+A038754(n)` -/
def P16975559073997161838.Spec : Prop :=
  ∀ n, P16975559073997161838.a n = A166465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16975559073997161838.correct : P16975559073997161838.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166465] [A166465.P16975559073997161838.a, A166465.P475752122730873760.a] [A038754, A038754.P7116722868587840909.a, A254006, A254006.P8582869198979241148.a]

end A166465

/-! ## A166465.P11382328479018006524

`A108411(n+1)+Δ[A108411(n)]`
-/

namespace A166465.P11382328479018006524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 (n + 1) + (f1 (n + 1) - f1 n)

end

end A166465.P11382328479018006524

namespace A166465

/-- `A108411(n+1)+Δ[A108411(n)]` -/
def P11382328479018006524.Spec : Prop :=
  ∀ n, P11382328479018006524.a n = A166465 (n + 1)

end A166465

/-! ## A166465.P3530110616405797155

`A052993(n+1)+A038754(n)-A052993(n)`
-/

namespace A166465.P3530110616405797155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052993 (n + 1) + (A038754 n - A052993 n)

end

end A166465.P3530110616405797155

namespace A166465

/-- `A052993(n+1)+A038754(n)-A052993(n)` -/
def P3530110616405797155.Spec : Prop :=
  ∀ n, P3530110616405797155.a n = A166465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3530110616405797155.correct : P3530110616405797155.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166465] [A166465.P3530110616405797155.a, A166465.P475752122730873760.a] [A038754, A038754.P7116722868587840909.a, A052993, A052993.P1360707438407566205.a]

end A166465

/-! ## A166465.P14404283650664515222

`Δ[A211221(n+2)]`
-/

namespace A166465.P14404283650664515222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211221 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A166465.P14404283650664515222

namespace A166465

/-- `Δ[A211221(n+2)]` -/
def P14404283650664515222.Spec : Prop :=
  ∀ n, P14404283650664515222.a n = A166465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14404283650664515222.correct : P14404283650664515222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166465] [A166465.P14404283650664515222.f1, A166465.P14404283650664515222.a, A166465.P475752122730873760.a] [A211221, A211221.P8375674458844360101.a]

end A166465

/-! ## A166465.P11798549983969828110

`A162813(n+2)/3`
-/

namespace A166465.P11798549983969828110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162813 (n + 2) : ℚ) / 3

end

end A166465.P11798549983969828110

namespace A166465

/-- `A162813(n+2)/3` -/
def P11798549983969828110.Spec : Prop :=
  ∀ n, P11798549983969828110.a n = (A166465 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11798549983969828110.correct : P11798549983969828110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166465] [A166465.P11798549983969828110.a, A166465.P475752122730873760.a] [A162813, A162813.P9994214254583249832.a]

end A166465

/-! ## A166465.P4623761165496878727

`A117855(n+2)-A108411(n)`
-/

namespace A166465.P4623761165496878727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117855 (n + 2) - A108411 n

end

end A166465.P4623761165496878727

namespace A166465

/-- `A117855(n+2)-A108411(n)` -/
def P4623761165496878727.Spec : Prop :=
  ∀ n, P4623761165496878727.a n = A166465 (n + 1)

end A166465

/-! ## A166465.P2440824471612182034

`A211221(n+3)-A211221(n+2)`
-/

namespace A166465.P2440824471612182034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211221 (n + 3) - A211221 (n + 2)

end

end A166465.P2440824471612182034

namespace A166465

/-- `A211221(n+3)-A211221(n+2)` -/
def P2440824471612182034.Spec : Prop :=
  ∀ n, P2440824471612182034.a n = A166465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2440824471612182034.correct : P2440824471612182034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166465] [A166465.P2440824471612182034.a, A166465.P475752122730873760.a] [A211221, A211221.P8375674458844360101.a]

end A166465

/-! ## A166465.P7484336447706538345

`A117855(n+2)-A111575(2*n)`
-/

namespace A166465.P7484336447706538345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117855 (n + 2) - A111575 (2 * n)

end

end A166465.P7484336447706538345

namespace A166465

/-- `A117855(n+2)-A111575(2*n)` -/
def P7484336447706538345.Spec : Prop :=
  ∀ n, P7484336447706538345.a n = A166465 (n + 1)

end A166465

/-!
# A166466: Trisection a(n) = A000265(3n).

The programs for A166466, the canonical program `A166466.P1863523510709829161` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166466 has offset 1).

The definition of A166466 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000265(3*(n+1))` (program `A166466.P1863523510709829161`, by `A166466.P1863523510709829161.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A166466.P8158288273900544703

`3*(n+1)/2^val(n+1, 2)`
-/

namespace A166466.P8158288273900544703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * (n + 1) : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

end

end A166466.P8158288273900544703

namespace A166466

/-- `3*(n+1)/2^val(n+1, 2)` -/
def P8158288273900544703.Spec : Prop :=
  ∀ n, P8158288273900544703.a n = (A166466 (n + 1) : ℚ)

end A166466

/-! ## A166466.P1863523510709829161

`A000265(3*(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A166466

/-- `A000265(3*(n+1))` -/
def P1863523510709829161.Spec : Prop :=
  ∀ n, P1863523510709829161.a n = A166466 (n + 1)

theorem P1863523510709829161.correct : P1863523510709829161.Spec := by
  intro n
  simp only [A166466, Nat.add_sub_cancel]

end A166466

/-! ## A166466.P14903658111068140012

`3/2^val(n+1, 2)*(n+1)`
-/

namespace A166466.P14903658111068140012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) * (n + 1 : ℚ)

end

end A166466.P14903658111068140012

namespace A166466

/-- `3/2^val(n+1, 2)*(n+1)` -/
def P14903658111068140012.Spec : Prop :=
  ∀ n, P14903658111068140012.a n = (A166466 (n + 1) : ℚ)

end A166466

/-! ## A166466.P5569104867168367070

`3/(1-and(n, n+1)/(n+1))`
-/

namespace A166466.P5569104867168367070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 / (1 - (Nat.land n (n + 1) : ℚ) / (n + 1 : ℚ))

end

end A166466.P5569104867168367070

namespace A166466

/-- `3/(1-and(n, n+1)/(n+1))` -/
def P5569104867168367070.Spec : Prop :=
  ∀ n, P5569104867168367070.a n = (A166466 (n + 1) : ℚ)

end A166466

/-! ## A166466.P14473772520790659593

`6*(n+1)/(xor(n, n+1)+1)`
-/

namespace A166466.P14473772520790659593
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  6 * ((n + 1 : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ))

end

end A166466.P14473772520790659593

namespace A166466

/-- `6*(n+1)/(xor(n, n+1)+1)` -/
def P14473772520790659593.Spec : Prop :=
  ∀ n, P14473772520790659593.a n = (A166466 (n + 1) : ℚ)

end A166466

/-! ## A166466.P17065274326281504720

`3*(n+1)/(or(n, n+1)-n)`
-/

namespace A166466.P17065274326281504720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1 : ℚ) / ((Nat.lor n (n + 1) : ℤ) - (n : ℤ) : ℚ))

end

end A166466.P17065274326281504720

namespace A166466

/-- `3*(n+1)/(or(n, n+1)-n)` -/
def P17065274326281504720.Spec : Prop :=
  ∀ n, P17065274326281504720.a n = (A166466 (n + 1) : ℚ)

end A166466

/-! ## A166466.P9243309516993738223

`3*(n+1)*2^-val(n+1, 2)`
-/

namespace A166466.P9243309516993738223
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1 : ℚ) * (2 : ℚ) ^ (-(SequenceMachineLib.valuation (n + 1) 2 : ℤ) : ℤ))

end

end A166466.P9243309516993738223

namespace A166466

/-- `3*(n+1)*2^-val(n+1, 2)` -/
def P9243309516993738223.Spec : Prop :=
  ∀ n, P9243309516993738223.a n = (A166466 (n + 1) : ℚ)

end A166466

/-! ## A166466.P13428355363326352028

`3*(n+1)/and(n+1, -(n+1))`
-/

namespace A166466.P13428355363326352028
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))

end

end A166466.P13428355363326352028

namespace A166466

/-- `3*(n+1)/and(n+1, -(n+1))` -/
def P13428355363326352028.Spec : Prop :=
  ∀ n, P13428355363326352028.a n = (A166466 (n + 1) : ℚ)

end A166466

/-! ## A166466.P13102480653676972610

`(2*n+n+3)/gcd(n+1, and(n, n+1))`
-/

namespace A166466.P13102480653676972610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + (n + 3) : ℚ) / (Nat.gcd (n + 1) (Nat.land n (n + 1)) : ℚ)

end

end A166466.P13102480653676972610

namespace A166466

/-- `(2*n+n+3)/gcd(n+1, and(n, n+1))` -/
def P13102480653676972610.Spec : Prop :=
  ∀ n, P13102480653676972610.a n = (A166466 (n + 1) : ℚ)

end A166466

/-! ## A166466.P8957588362560629152

`3*(A153733(n)+1)`
-/

namespace A166466.P8957588362560629152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A153733 n + 1)

end

end A166466.P8957588362560629152

namespace A166466

/-- `3*(A153733(n)+1)` -/
def P8957588362560629152.Spec : Prop :=
  ∀ n, P8957588362560629152.a n = A166466 (n + 1)

end A166466

/-! ## A166466.P14207729000657359204

`A171435(6*(n+1))`
-/

namespace A166466.P14207729000657359204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (6 * (n + 1))

end

end A166466.P14207729000657359204

namespace A166466

/-- `A171435(6*(n+1))` -/
def P14207729000657359204.Spec : Prop :=
  ∀ n, P14207729000657359204.a n = A166466 (n + 1)

end A166466

/-! ## A166466.P17299214470730284394

`A302044(6*(n+1))`
-/

namespace A166466.P17299214470730284394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302044 (6 * (n + 1))

end

end A166466.P17299214470730284394

namespace A166466

/-- `A302044(6*(n+1))` -/
def P17299214470730284394.Spec : Prop :=
  ∀ n, P17299214470730284394.a n = A166466 (n + 1)

end A166466

/-! ## A166466.P940334420685647114

`2*A336146(2*(n+1))-1`
-/

namespace A166466.P940334420685647114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A336146 (2 * (n + 1)) - 1

end

end A166466.P940334420685647114

namespace A166466

/-- `2*A336146(2*(n+1))-1` -/
def P940334420685647114.Spec : Prop :=
  ∀ n, P940334420685647114.a n = A166466 (n + 1)

end A166466

/-! ## A166466.P12484161748075858191

`A328154(n+1)+2*(n+1)`
-/

namespace A166466.P12484161748075858191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328154 (n + 1) + (2 * (n + 1) : ℤ)

end

end A166466.P12484161748075858191

namespace A166466

/-- `A328154(n+1)+2*(n+1)` -/
def P12484161748075858191.Spec : Prop :=
  ∀ n, P12484161748075858191.a n = A166466 (n + 1)

end A166466

/-! ## A166466.P17462258481904652561

`3*(n+1-A331739(n+1))`
-/

namespace A166466.P17462258481904652561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1 : ℤ) - A331739 (n + 1))

end

end A166466.P17462258481904652561

namespace A166466

/-- `3*(n+1-A331739(n+1))` -/
def P17462258481904652561.Spec : Prop :=
  ∀ n, P17462258481904652561.a n = A166466 (n + 1)

end A166466

/-! ## A166466.P12644603783093813895

`3*(n+1)/A006519(n+1)`
-/

namespace A166466.P12644603783093813895
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * ((n + 1 : ℚ) / (A006519 (n + 1) : ℚ))

end

end A166466.P12644603783093813895

namespace A166466

/-- `3*(n+1)/A006519(n+1)` -/
def P12644603783093813895.Spec : Prop :=
  ∀ n, P12644603783093813895.a n = (A166466 (n + 1) : ℚ)

end A166466

/-! ## A166466.P1129796373771314425

`A016945(A025480(n))`
-/

namespace A166466.P1129796373771314425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016945 (A025480 n).toNat

end

end A166466.P1129796373771314425

namespace A166466

/-- `A016945(A025480(n))` -/
def P1129796373771314425.Spec : Prop :=
  ∀ n, P1129796373771314425.a n = A166466 (n + 1)

end A166466

/-! ## A166466.P5063622608501776925

`A136320(A153733(n))`
-/

namespace A166466.P5063622608501776925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136320 (A153733 n).toNat

end

end A166466.P5063622608501776925

namespace A166466

/-- `A136320(A153733(n))` -/
def P5063622608501776925.Spec : Prop :=
  ∀ n, P5063622608501776925.a n = A166466 (n + 1)

end A166466

/-! ## A166466.P16534145155463091016

`A008486(A000265(n+1))`
-/

namespace A166466.P16534145155463091016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A000265 (n + 1)).toNat

end

end A166466.P16534145155463091016

namespace A166466

/-- `A008486(A000265(n+1))` -/
def P16534145155463091016.Spec : Prop :=
  ∀ n, P16534145155463091016.a n = A166466 (n + 1)

end A166466

/-! ## A166466.P9666166485265447839

`A068219(A065883(n+1))`
-/

namespace A166466.P9666166485265447839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068219 (A065883 (n + 1)).toNat

end

end A166466.P9666166485265447839

namespace A166466

/-- `A068219(A065883(n+1))` -/
def P9666166485265447839.Spec : Prop :=
  ∀ n, P9666166485265447839.a n = A166466 (n + 1)

end A166466

/-!
# A166467: Number of reduced words of length n in Coxeter group on 3 generators S_i with relations (S_i)^2 = (S_i S_j)^12 = I.

The programs for A166467, the canonical program `A166467.P15248405877685736852` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166467 has offset 0).

The definition of A166467 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166467.P15248405877685736852

`ogf((1+x-x^12-x^13)/(1-2x+2x^12-x^13))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166467

/-- `ogf((1+x-x^12-x^13)/(1-2x+2x^12-x^13))` -/
def P15248405877685736852.Spec : Prop :=
  ∀ n, P15248405877685736852.a n = A166467 n

theorem P15248405877685736852.correct : P15248405877685736852.Spec := by
  intro n
  simp only [A166467]

end A166467

/-! ## A166467.P9496775460561290552

`A008486(∑[A194633(n+1)]-1)`
-/

namespace A166467.P9496775460561290552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194633 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat

end

end A166467.P9496775460561290552

namespace A166467

/-- `A008486(∑[A194633(n+1)]-1)` -/
def P9496775460561290552.Spec : Prop :=
  ∀ n, P9496775460561290552.a n = A166467 n

end A166467

/-! ## A166467.P11300140447197690492

`A166857(A065673(n+1))-A042950(n)`
-/

namespace A166467.P11300140447197690492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166857 (A065673 (n + 1)).toNat - A042950 n

end

end A166467.P11300140447197690492

namespace A166467

/-- `A166857(A065673(n+1))-A042950(n)` -/
def P11300140447197690492.Spec : Prop :=
  ∀ n, P11300140447197690492.a n = A166467 n

end A166467

/-! ## A166467.P1486375286594082862

`A064429(Δ[A166857(n)])`
-/

namespace A166467.P1486375286594082862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166857 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (f1 (n + 1) - f1 n).toNat

end

end A166467.P1486375286594082862

namespace A166467

/-- `A064429(Δ[A166857(n)])` -/
def P1486375286594082862.Spec : Prop :=
  ∀ n, P1486375286594082862.a n = A166467 n

end A166467

/-!
# A166468: Number of reduced words of length n in Coxeter group on 4 generators S_i with relations (S_i)^2 = (S_i S_j)^12 = I.

The programs for A166468, the canonical program `A166468.P13245666814247779874` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166468 has offset 0).

The definition of A166468 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166468.P13245666814247779874

`ogf((1+x-x^12-x^13)/(1-3x+5x^12-3x^13))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166468

/-- `ogf((1+x-x^12-x^13)/(1-3x+5x^12-3x^13))` -/
def P13245666814247779874.Spec : Prop :=
  ∀ n, P13245666814247779874.a n = A166468 n

theorem P13245666814247779874.correct : P13245666814247779874.Spec := by
  intro n
  simp only [A166468]

end A166468

/-! ## A166468.P4690738580070774968

`floor(4*3^(n-1))-A185236(A275077(n)²)`
-/

namespace A166468.P4690738580070774968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊4 * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - A185236 (A275077 n ^ 2).toNat

end

end A166468.P4690738580070774968

namespace A166468

/-- `floor(4*3^(n-1))-A185236(A275077(n)²)` -/
def P4690738580070774968.Spec : Prop :=
  ∀ n, P4690738580070774968.a n = A166468 n

end A166468

/-! ## A166468.P87679609927763762

`floor(4*3^(n-1))-A185236(A275077(n+2))`
-/

namespace A166468.P87679609927763762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊4 * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - A185236 (A275077 (n + 2)).toNat

end

end A166468.P87679609927763762

namespace A166468

/-- `floor(4*3^(n-1))-A185236(A275077(n+2))` -/
def P87679609927763762.Spec : Prop :=
  ∀ n, P87679609927763762.a n = A166468 n

end A166468

/-! ## A166468.P4155155523345054667

`xor(floor(4*3^(n-1)), A285007(A250351(n+1)))`
-/

namespace A166468.P4155155523345054667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ⌊4 * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ (A285007 (A250351 (n + 1)).toNat)

end

end A166468.P4155155523345054667

namespace A166468

/-- `xor(floor(4*3^(n-1)), A285007(A250351(n+1)))` -/
def P4155155523345054667.Spec : Prop :=
  ∀ n, P4155155523345054667.a n = A166468 n

end A166468

/-! ## A166468.P5919318947107581932

`A167649(n)-A034432(A143951(n))`
-/

namespace A166468.P5919318947107581932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167649 n - A034432 (A143951 n).toNat

end

end A166468.P5919318947107581932

namespace A166468

/-- `A167649(n)-A034432(A143951(n))` -/
def P5919318947107581932.Spec : Prop :=
  ∀ n, P5919318947107581932.a n = A166468 n

end A166468

/-!
# A166469: Number of divisors of n which are not multiples of consecutive primes.

The programs for A166469, the canonical program `A166469.P17767647462056907293` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166469 has offset 1).

The definition of A166469 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A296210, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A166469.P17767647462056907293

`∑{d}[n+1, 1-A296210(#)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A166469

/-- `∑{d}[n+1, 1-A296210(#)]` -/
def P17767647462056907293.Spec : Prop :=
  ∀ n, P17767647462056907293.a n = A166469 (n + 1)

theorem P17767647462056907293.correct : P17767647462056907293.Spec := by
  intro n
  simp only [A166469, Nat.add_sub_cancel]

end A166469

/-! ## A166469.P6567468377312289965

`∑{d}[1+n, A356173(#)]`
-/

namespace A166469.P6567468377312289965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A356173 d

end

end A166469.P6567468377312289965

namespace A166469

/-- `∑{d}[1+n, A356173(#)]` -/
def P6567468377312289965.Spec : Prop :=
  ∀ n, P6567468377312289965.a n = A166469 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6567468377312289965.correct : P6567468377312289965.Spec := by
  intro n
  simp only [A166469, Nat.add_sub_cancel, A166469.P6567468377312289965.f1, A166469.P6567468377312289965.a, A166469.P17767647462056907293.f1, A166469.P17767647462056907293.a, A296210, A296210.P70897006870222975.f2, A296210.P70897006870222975.f1, A296210.P70897006870222975.a, A356173, A356173.P8720124054726278930.a, A104210, A104210.P16745863598324152807.f1, A104210.P16745863598324152807.f2, A104210.P16745863598324152807.a, A330749, A330749.P2089364656519205452.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A166469

/-! ## A166469.P16547436487310048889

`∑{d}[1+n, A049283(A322361(#))]`
-/

namespace A166469.P16547436487310048889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A049283 (A322361 d).toNat

end

end A166469.P16547436487310048889

namespace A166469

/-- `∑{d}[1+n, A049283(A322361(#))]` -/
def P16547436487310048889.Spec : Prop :=
  ∀ n, P16547436487310048889.a n = A166469 (n + 1)

end A166469

/-! ## A166469.P15246602282226261744

`∑{d}[A003961(n+1), A069517(A330749(#))]`
-/

namespace A166469.P15246602282226261744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A069517 (A330749 d).toNat

end

end A166469.P15246602282226261744

namespace A166469

/-- `∑{d}[A003961(n+1), A069517(A330749(#))]` -/
def P15246602282226261744.Spec : Prop :=
  ∀ n, P15246602282226261744.a n = A166469 (n + 1)

end A166469

/-! ## A166469.P273659801000821949

`A001222(∏{d}[n+1, 2-A296210(#)])`
-/

namespace A166469.P273659801000821949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ d ∈ Nat.divisors (f1 n), (2 - A296210 d)).toNat

end

end A166469.P273659801000821949

namespace A166469

/-- `A001222(∏{d}[n+1, 2-A296210(#)])` -/
def P273659801000821949.Spec : Prop :=
  ∀ n, P273659801000821949.a n = A166469 (n + 1)

end A166469

/-! ## A166469.P7417372488837828417

`A070012(∏{d}[n+1, 2-A296210(#)])`
-/

namespace A166469.P7417372488837828417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070012 (∏ d ∈ Nat.divisors (f1 n), (2 - A296210 d)).toNat

end

end A166469.P7417372488837828417

namespace A166469

/-- `A070012(∏{d}[n+1, 2-A296210(#)])` -/
def P7417372488837828417.Spec : Prop :=
  ∀ n, P7417372488837828417.a n = A166469 (n + 1)

end A166469

/-! ## A166469.P18433993051576600390

`A070014(∏{d}[n+1, 2-A296210(#)])`
-/

namespace A166469.P18433993051576600390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070014 (∏ d ∈ Nat.divisors (f1 n), (2 - A296210 d)).toNat

end

end A166469.P18433993051576600390

namespace A166469

/-- `A070014(∏{d}[n+1, 2-A296210(#)])` -/
def P18433993051576600390.Spec : Prop :=
  ∀ n, P18433993051576600390.a n = A166469 (n + 1)

end A166469

/-!
# A166470: a(n) = 2^F(n+1)*3^F(n), where F(n) is the n-th Fibonacci number, A000045(n).

The programs for A166470, the canonical program `A166470.P10526485562819132564` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166470 has offset 0).

The definition of A166470 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A166470.anchor (n : ℕ) : (A166470 n : ℚ) = (2 : ℚ) ^ (A000045 (n + 1) : ℤ) * (3 : ℚ) ^ (A000045 n : ℤ)` in `Proof.A166.A166470`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A166470.P15947844069761440349

`a(n-1)*a(n-2)` with `a(0)=2, a(1)=6`
-/

namespace A166470.P15947844069761440349
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 6] fun n a =>
  a (n - 1) * a (n - 2)

end

end A166470.P15947844069761440349

namespace A166470

/-- `a(n-1)*a(n-2)` -/
def P15947844069761440349.Spec : Prop :=
  ∀ n, (P15947844069761440349.a n : ℤ) = A166470 n

end A166470

/-! ## A166470.P4269046029809235775

`2*A174666(n+1)`
-/

namespace A166470.P4269046029809235775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A174666 (n + 1)

end

end A166470.P4269046029809235775

namespace A166470

/-- `2*A174666(n+1)` -/
def P4269046029809235775.Spec : Prop :=
  ∀ n, P4269046029809235775.a n = A166470 n

end A166470

/-! ## A166470.P5537189105501590518

`A000301(n+1)*A010098(n)`
-/

namespace A166470.P5537189105501590518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000301 (n + 1) * A010098 n

end

end A166470.P5537189105501590518

namespace A166470

/-- `A000301(n+1)*A010098(n)` -/
def P5537189105501590518.Spec : Prop :=
  ∀ n, P5537189105501590518.a n = A166470 n

end A166470

/-! ## A166470.P10526485562819132564

`2^A000045(n+1)*3^A000045(n)`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A166470

/-- `2^A000045(n+1)*3^A000045(n)` -/
def P10526485562819132564.Spec : Prop :=
  ∀ n, P10526485562819132564.a n = (A166470 n : ℚ)

end A166470

/-! ## A166470.P6045412863100631412

`A115033(2*n+1)`
-/

namespace A166470.P6045412863100631412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115033 (2 * n + 1)

end

end A166470.P6045412863100631412

namespace A166470

/-- `A115033(2*n+1)` -/
def P6045412863100631412.Spec : Prop :=
  ∀ n, P6045412863100631412.a n = A166470 n

end A166470

/-!
# A166471: a(n) = 2^L(n+1)*3^L(n), where L(n) is the n-th Lucas number (A000032(n)).

The programs for A166471, the canonical program `A166471.P15716541230611796` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166471 has offset 0).

The definition of A166471 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166471.P15716541230611796

`a(n-1)*a(n-2)` with `a(0)=18, a(1)=24`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166471

/-- `a(n-1)*a(n-2)` -/
def P15716541230611796.Spec : Prop :=
  ∀ n, (P15716541230611796.a n : ℤ) = A166471 n

theorem P15716541230611796.correct : P15716541230611796.Spec := by
  intro n
  simp only [A166471]

end A166471

/-! ## A166471.P10580366346762866621

`2^A000032(n+1)*3^A000032(n)`
-/

namespace A166471.P10580366346762866621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000032 (n + 1) : ℤ) * (3 : ℚ) ^ (A000032 n : ℤ)

end

end A166471.P10580366346762866621

namespace A166471

/-- `2^A000032(n+1)*3^A000032(n)` -/
def P10580366346762866621.Spec : Prop :=
  ∀ n, P10580366346762866621.a n = (A166471 n : ℚ)

end A166471

/-! ## A166471.P6825687915497614696

`A166470(n+1)²/A166470(n)`
-/

namespace A166471.P6825687915497614696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166470 (n + 1) ^ 2 : ℚ) / (A166470 n : ℚ)

end

end A166471.P6825687915497614696

namespace A166471

/-- `A166470(n+1)²/A166470(n)` -/
def P6825687915497614696.Spec : Prop :=
  ∀ n, P6825687915497614696.a n = (A166471 n : ℚ)

end A166471

/-! ## A166471.P17729191939332023208

`ratio[A166473(n+1)]`
-/

namespace A166471.P17729191939332023208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166473 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A166471.P17729191939332023208

namespace A166471

/-- `ratio[A166473(n+1)]` -/
def P17729191939332023208.Spec : Prop :=
  ∀ n, P17729191939332023208.a n = (A166471 n : ℚ)

end A166471

/-!
# A166472: a(n) = 2^F(n+2)*3^F(n+1)/12, where F(n) is the n-th Fibonacci number (A000045(n)).

The programs for A166472, the canonical program `A166472.P15501550878082799753` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166472 has offset 1).

The definition of A166472 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166472.P15501550878082799753

`12*a(n-1)*a(n-2)` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166472

/-- `12*a(n-1)*a(n-2)` -/
def P15501550878082799753.Spec : Prop :=
  ∀ n, (P15501550878082799753.a n : ℤ) = A166472 (n + 1)

theorem P15501550878082799753.correct : P15501550878082799753.Spec := by
  intro n
  simp only [A166472, Nat.add_sub_cancel]

end A166472

/-! ## A166472.P682918339155522097

`2^A000045(n+3)*3^A000045(n+2)/12`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A166472.P682918339155522097
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000045 (n + 3) : ℤ) * (3 : ℚ) ^ (A000045 (n + 2) : ℤ) / 12

end

end A166472.P682918339155522097

namespace A166472

/-- `2^A000045(n+3)*3^A000045(n+2)/12` -/
def P682918339155522097.Spec : Prop :=
  ∀ n, P682918339155522097.a n = (A166472 (n + 1) : ℚ)

end A166472

/-! ## A166472.P15999005911099470108

`∏[A166470(n)]/2`
-/

namespace A166472.P15999005911099470108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166470 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A166472.P15999005911099470108

namespace A166472

/-- `∏[A166470(n)]/2` -/
def P15999005911099470108.Spec : Prop :=
  ∀ n, P15999005911099470108.a n = (A166472 (n + 1) : ℚ)

end A166472

/-! ## A166472.P18282427485364851799

`A174666(n+3)/6`
-/

namespace A166472.P18282427485364851799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A174666 (n + 3) : ℚ) / 6

end

end A166472.P18282427485364851799

namespace A166472

/-- `A174666(n+3)/6` -/
def P18282427485364851799.Spec : Prop :=
  ∀ n, P18282427485364851799.a n = (A166472 (n + 1) : ℚ)

end A166472

/-! ## A166472.P14753629905589311856

`A166470(n+2)/12`
-/

namespace A166472.P14753629905589311856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166470 (n + 2) : ℚ) / 12

end

end A166472.P14753629905589311856

namespace A166472

/-- `A166470(n+2)/12` -/
def P14753629905589311856.Spec : Prop :=
  ∀ n, P14753629905589311856.a n = (A166472 (n + 1) : ℚ)

end A166472

/-!
# A166473: a(n) = 2^L(n+1) * 3^L(n)/12, where L(n) is the n-th Lucas number (A000032(n)).

The programs for A166473, the canonical program `A166473.P2831343625938984203` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166473 has offset 1).

The definition of A166473 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166473.P2831343625938984203

`12*a(n-1)*a(n-2)` with `a(0)=2, a(1)=36`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166473

/-- `12*a(n-1)*a(n-2)` -/
def P2831343625938984203.Spec : Prop :=
  ∀ n, (P2831343625938984203.a n : ℤ) = A166473 (n + 1)

theorem P2831343625938984203.correct : P2831343625938984203.Spec := by
  intro n
  simp only [A166473, Nat.add_sub_cancel]

end A166473

/-! ## A166473.P12195872209474252783

`A166471(n+1)/12`
-/

namespace A166473.P12195872209474252783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166471 (n + 1) : ℚ) / 12

end

end A166473.P12195872209474252783

namespace A166473

/-- `A166471(n+1)/12` -/
def P12195872209474252783.Spec : Prop :=
  ∀ n, P12195872209474252783.a n = (A166473 (n + 1) : ℚ)

end A166473

/-! ## A166473.P8924730742541329394

`A166470(n)*A166472(n+1)`
-/

namespace A166473.P8924730742541329394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166470 n * A166472 (n + 1)

end

end A166473.P8924730742541329394

namespace A166473

/-- `A166470(n)*A166472(n+1)` -/
def P8924730742541329394.Spec : Prop :=
  ∀ n, P8924730742541329394.a n = A166473 (n + 1)

end A166473

/-!
# A166474: a(1)=1; a(2)=2; for n>2, a(n) = a(n-1) + A000217(n-1)*a(n-2).

The programs for A166474, the canonical program `A166474.P14955010991632488503` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166474 has offset 1).

The definition of A166474 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+A000217(n)*a(n-2)` (program `A166474.P14955010991632488503`, by `A166474.P14955010991632488503.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A166474.P9048483565042660999

`a(n-1)+C(n+1, 2)*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A166474.P9048483565042660999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + Nat.choose (n + 1) 2 * a (n - 2)

end

end A166474.P9048483565042660999

namespace A166474

/-- `a(n-1)+C(n+1, 2)*a(n-2)` -/
def P9048483565042660999.Spec : Prop :=
  ∀ n, (P9048483565042660999.a n : ℤ) = A166474 (n + 1)

end A166474

/-! ## A166474.P14955010991632488503

`a(n-1)+A000217(n)*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A166474

/-- `a(n-1)+A000217(n)*a(n-2)` -/
def P14955010991632488503.Spec : Prop :=
  ∀ n, P14955010991632488503.a n = A166474 (n + 1)

theorem P14955010991632488503.correct : P14955010991632488503.Spec := by
  intro n
  simp only [A166474, Nat.add_sub_cancel]

end A166474

/-! ## A166474.P17630831732731207574

`∏[∑[n]/a(n-1)+1]` with `a(0)=1`
-/

namespace A166474.P17630831732731207574
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / f1 (n - 1) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A166474.P17630831732731207574

namespace A166474

/-- `∏[∑[n]/a(n-1)+1]` -/
def P17630831732731207574.Spec : Prop :=
  ∀ n, P17630831732731207574.a n = (A166474 (n + 1) : ℚ)

end A166474

/-! ## A166474.P7739058338323461700

`a(n-1)+a(n-2)*∑[n]` with `a(0)=1, a(1)=2`
-/

namespace A166474.P7739058338323461700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + a (n - 2) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A166474.P7739058338323461700

namespace A166474

/-- `a(n-1)+a(n-2)*∑[n]` -/
def P7739058338323461700.Spec : Prop :=
  ∀ n, (P7739058338323461700.a n : ℤ) = A166474 (n + 1)

end A166474

/-! ## A166474.P4676384176494718568

`a(n-1)+a(n-2)/∑[n]^(-1)` with `a(0)=1, a(1)=2`
-/

namespace A166474.P4676384176494718568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + a (n - 2) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) ^ (-1 : ℤ)

end

end A166474.P4676384176494718568

namespace A166474

/-- `a(n-1)+a(n-2)/∑[n]^(-1)` -/
def P4676384176494718568.Spec : Prop :=
  ∀ n, P4676384176494718568.a n = (A166474 (n + 1) : ℚ)

end A166474

/-! ## A166474.P12723118648472803004

`a(n-1)+(n²+n)/2*a(n-2)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A166474.P12723118648472803004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 1) + (n ^ 2 + n : ℚ) / 2 * a (n - 2)

end

end A166474.P12723118648472803004

namespace A166474

/-- `a(n-1)+(n²+n)/2*a(n-2)` -/
def P12723118648472803004.Spec : Prop :=
  ∀ n, P12723118648472803004.a n = (A166474 (n + 1) : ℚ)

end A166474

/-! ## A166474.P1469050306180200891

`∏[1-∑[n*A057428(n)]/a(n-1)]` with `a(0)=1`
-/

namespace A166474.P1469050306180200891
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A057428 n

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A166474.P1469050306180200891

namespace A166474

/-- `∏[1-∑[n*A057428(n)]/a(n-1)]` -/
def P1469050306180200891.Spec : Prop :=
  ∀ n, P1469050306180200891.a n = (A166474 (n + 1) : ℚ)

end A166474

/-!
# A166475: 4th level primorials: product of first n superduperprimorials.

The programs for A166475, there is no canonical definition to state claims against.
-/

/-! ## A166475.P11965134096271218920

`sqrt(∏[A066120(n)²])`
-/

namespace A166475.P11965134096271218920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066120 n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ)

end

end A166475.P11965134096271218920

/-! ## A166475.P1078848327856481718

`∏[∏[A329600(A002110(n))]]`
-/

namespace A166475.P1078848327856481718
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329600 (A002110 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A166475.P1078848327856481718

/-!
# A166478: Minimum positive integer solution t of equation n=x*(x+1)/(t*(t+1)) where n is a nonsquare integer (see A000037).

The programs for A166478, there is no canonical definition to state claims against.
-/

/-! ## A166478.P9986726349350801538

`A120744(8*comp[n²])`
-/

namespace A166478.P9986726349350801538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120744 (8 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A166478.P9986726349350801538

/-!
# A166479: Lesser of twin primes, written in base 6.

The programs for A166479, the canonical program `A166479.P17734768605332100051` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166479 has offset 1).

The definition of A166479 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001359, A007092, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A166479.P17734768605332100051

`A007092(A001359(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A166479

/-- `A007092(A001359(n+1))` -/
def P17734768605332100051.Spec : Prop :=
  ∀ n, P17734768605332100051.a n = A166479 (n + 1)

theorem P17734768605332100051.correct : P17734768605332100051.Spec := by
  intro n
  simp only [A166479, Nat.add_sub_cancel]

end A166479

/-! ## A166479.P797861967437172727

`A004680(A029707(1+n))`
-/

namespace A166479.P797861967437172727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004680 (A029707 (1 + n)).toNat

end

end A166479.P797861967437172727

namespace A166479

/-- `A004680(A029707(1+n))` -/
def P797861967437172727.Spec : Prop :=
  ∀ n, P797861967437172727.a n = A166479 (n + 1)

end A166479

/-!
# A166480: Greater of twin primes, written in base 6.

The programs for A166480, the canonical program `A166480.P5615833006084300028` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166480 has offset 1).

The definition of A166480 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A006512, A007092, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A166480.P5615833006084300028

`A007092(A006512(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A166480

/-- `A007092(A006512(n+1))` -/
def P5615833006084300028.Spec : Prop :=
  ∀ n, P5615833006084300028.a n = A166480 (n + 1)

theorem P5615833006084300028.correct : P5615833006084300028.Spec := by
  intro n
  simp only [A166480, Nat.add_sub_cancel]

end A166480

/-! ## A166480.P11156151272920921871

`A004680(A107770(1+n))`
-/

namespace A166480.P11156151272920921871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004680 (A107770 (1 + n)).toNat

end

end A166480.P11156151272920921871

namespace A166480

/-- `A004680(A107770(1+n))` -/
def P11156151272920921871.Spec : Prop :=
  ∀ n, P11156151272920921871.a n = A166480 (n + 1)

end A166480

/-!
# A166481: a(n) = 3*a(n-2) for n > 2; a(1) = 1; a(2) = 7.

The programs for A166481, the canonical program `A166481.P18335506939025747773` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166481 has offset 1).

The definition of A166481 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-2)` (program `A166481.P18335506939025747773`, by `A166481.P18335506939025747773.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A166481.P6390714445473307271

`ogf((1+7x)/(1-3x^2))`
-/

namespace A166481.P6390714445473307271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7] [1, 0, -3] n

end

end A166481.P6390714445473307271

namespace A166481

/-- `ogf((1+7x)/(1-3x^2))` -/
def P6390714445473307271.Spec : Prop :=
  ∀ n, P6390714445473307271.a n = A166481 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6390714445473307271.correct : P6390714445473307271.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A166481, Nat.add_sub_cancel, A166481.P6390714445473307271.a, A166481.P18335506939025747773.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A166481

/-! ## A166481.P18335506939025747773

`3*a(n-2)` with `a(0)=1, a(1)=7`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166481

/-- `3*a(n-2)` -/
def P18335506939025747773.Spec : Prop :=
  ∀ n, (P18335506939025747773.a n : ℤ) = A166481 (n + 1)

theorem P18335506939025747773.correct : P18335506939025747773.Spec := by
  intro n
  simp only [A166481, Nat.add_sub_cancel]

end A166481

/-! ## A166481.P15095097197950181311

`(5+2*(-1)^(n+1))*3^((2*(n+1)-5+(-1)^(n+1))/4)`
-/

namespace A166481.P15095097197950181311
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (5 + 2 * (-1) ^ (n + 1) : ℝ) * (3 : ℝ) ^ (((2 * (n + 1) : ℤ) - 5 + (-1) ^ (n + 1) : ℚ) / 4 : ℝ)

end

end A166481.P15095097197950181311

namespace A166481

/-- `(5+2*(-1)^(n+1))*3^((2*(n+1)-5+(-1)^(n+1))/4)` -/
def P15095097197950181311.Spec : Prop :=
  ∀ n, P15095097197950181311.a n = (A166481 (n + 1) : ℝ)

end A166481

/-! ## A166481.P9101830801735277175

`3^((n+1)/2)*(sqrt(3)*(n+1)%2+7*(n+2)%2)/3`
-/

namespace A166481.P9101830801735277175
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 : ℝ) ^ ((n + 1 : ℚ) / 2 : ℝ) * (Real.sqrt (3 : ℝ) * (((n + 1) % 2 : ℕ) : ℝ) + ((7 * ((n + 2) % 2) : ℕ) : ℝ)) / 3

end

end A166481.P9101830801735277175

namespace A166481

/-- `3^((n+1)/2)*(sqrt(3)*(n+1)%2+7*(n+2)%2)/3` -/
def P9101830801735277175.Spec : Prop :=
  ∀ n, P9101830801735277175.a n = (A166481 (n + 1) : ℝ)

end A166481

/-! ## A166481.P1682514234444097396

`∏[3/a(n-1)]` with `a(0)=1, a(1)=7`
-/

namespace A166481.P1682514234444097396
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  3 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A166481.P1682514234444097396

namespace A166481

/-- `∏[3/a(n-1)]` -/
def P1682514234444097396.Spec : Prop :=
  ∀ n, P1682514234444097396.a n = (A166481 (n + 1) : ℚ)

end A166481

/-! ## A166481.P15230415986925498254

`a(n-2)/(1-2/3)` with `a(0)=1, a(1)=7`
-/

namespace A166481.P15230415986925498254
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 7] fun n a =>
  a (n - 2) / (1 - (2 : ℚ) / 3)

end

end A166481.P15230415986925498254

namespace A166481

/-- `a(n-2)/(1-2/3)` -/
def P15230415986925498254.Spec : Prop :=
  ∀ n, P15230415986925498254.a n = (A166481 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15230415986925498254.correct : P15230415986925498254.Spec := by
  sequence_tactic Tactics.offset_window_closers [A166481] [A166481.P15230415986925498254.a, A166481.P18335506939025747773.a] []

end A166481

/-! ## A166481.P3891249752762656237

`a(n-2)+a(n-2)+a(n-2)` with `a(0)=1, a(1)=7`
-/

namespace A166481.P3891249752762656237
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 7] fun n a =>
  a (n - 2) + (a (n - 2) + a (n - 2))

end

end A166481.P3891249752762656237

namespace A166481

/-- `a(n-2)+a(n-2)+a(n-2)` -/
def P3891249752762656237.Spec : Prop :=
  ∀ n, (P3891249752762656237.a n : ℤ) = A166481 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P3891249752762656237.correct : P3891249752762656237.Spec := by
  intro n
  simp only [A166481, Nat.add_sub_cancel, A166481.P3891249752762656237.a, A166481.P18335506939025747773.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A166481

/-! ## A166481.P1213762803905392918

`A228879(n)/gcd(2, n)²`
-/

namespace A166481.P1213762803905392918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A228879 n : ℚ) / (Nat.gcd 2 n ^ 2 : ℚ)

end

end A166481.P1213762803905392918

namespace A166481

/-- `A228879(n)/gcd(2, n)²` -/
def P1213762803905392918.Spec : Prop :=
  ∀ n, P1213762803905392918.a n = (A166481 (n + 1) : ℚ)

end A166481

/-! ## A166481.P17548540691506674670

`lcm(2, A072985(n+1))/2`
-/

namespace A166481.P17548540691506674670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A072985 (n + 1)) : ℚ) / 2

end

end A166481.P17548540691506674670

namespace A166481

/-- `lcm(2, A072985(n+1))/2` -/
def P17548540691506674670.Spec : Prop :=
  ∀ n, P17548540691506674670.a n = (A166481 (n + 1) : ℚ)

end A166481

/-! ## A166481.P15296627047962585481

`Δ[A108411(n+2)]+3^floor(n/2)`
-/

namespace A166481.P15296627047962585481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) + (3 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A166481.P15296627047962585481

namespace A166481

/-- `Δ[A108411(n+2)]+3^floor(n/2)` -/
def P15296627047962585481.Spec : Prop :=
  ∀ n, P15296627047962585481.a n = (A166481 (n + 1) : ℚ)

end A166481

/-! ## A166481.P356669485833712733

`gcd(A228879(n), A254006(n))`
-/

namespace A166481.P356669485833712733
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A228879 n) (A254006 n)

end

end A166481.P356669485833712733

namespace A166481

/-- `gcd(A228879(n), A254006(n))` -/
def P356669485833712733.Spec : Prop :=
  ∀ n, (P356669485833712733.a n : ℤ) = A166481 (n + 1)

end A166481

/-! ## A166481.P13327412760656070264

`lcm(A010688(n), A108411(n))`
-/

namespace A166481.P13327412760656070264
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010688 n) (A108411 n)

end

end A166481.P13327412760656070264

namespace A166481

/-- `lcm(A010688(n), A108411(n))` -/
def P13327412760656070264.Spec : Prop :=
  ∀ n, (P13327412760656070264.a n : ℤ) = A166481 (n + 1)

end A166481

/-! ## A166481.P18060137788194303522

`A228879(n)-A254006(n+2)`
-/

namespace A166481.P18060137788194303522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228879 n - A254006 (n + 2)

end

end A166481.P18060137788194303522

namespace A166481

/-- `A228879(n)-A254006(n+2)` -/
def P18060137788194303522.Spec : Prop :=
  ∀ n, P18060137788194303522.a n = A166481 (n + 1)

end A166481

/-! ## A166481.P17534148951143953349

`A108411(n)+Δ[A056449(n+1)]`
-/

namespace A166481.P17534148951143953349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056449 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n + (f1 (n + 1) - f1 n)

end

end A166481.P17534148951143953349

namespace A166481

/-- `A108411(n)+Δ[A056449(n+1)]` -/
def P17534148951143953349.Spec : Prop :=
  ∀ n, P17534148951143953349.a n = A166481 (n + 1)

end A166481

/-! ## A166481.P5649230547130720589

`A060647(n)+Δ[A254006(n)]+1`
-/

namespace A166481.P5649230547130720589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254006 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060647 n + (f1 (n + 1) - f1 n + 1)

end

end A166481.P5649230547130720589

namespace A166481

/-- `A060647(n)+Δ[A254006(n)]+1` -/
def P5649230547130720589.Spec : Prop :=
  ∀ n, P5649230547130720589.a n = A166481 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5649230547130720589.correct : P5649230547130720589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166481] [A166481.P5649230547130720589.f1, A166481.P5649230547130720589.a, A166481.P18335506939025747773.a] [A060647, A060647.P3350534032327216351.a, A254006, A254006.P8582869198979241148.a]

end A166481

/-! ## A166481.P5445736769697355939

`Δ[A108411(n+2)+A038754(n)]`
-/

namespace A166481.P5445736769697355939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 (n + 2) + A038754 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A166481.P5445736769697355939

namespace A166481

/-- `Δ[A108411(n+2)+A038754(n)]` -/
def P5445736769697355939.Spec : Prop :=
  ∀ n, P5445736769697355939.a n = A166481 (n + 1)

end A166481

/-! ## A166481.P10192216799550434536

`A108411(n)+Δ[A108411(n+2)]`
-/

namespace A166481.P10192216799550434536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 n + (f1 (n + 1) - f1 n)

end

end A166481.P10192216799550434536

namespace A166481

/-- `A108411(n)+Δ[A108411(n+2)]` -/
def P10192216799550434536.Spec : Prop :=
  ∀ n, P10192216799550434536.a n = A166481 (n + 1)

end A166481

/-! ## A166481.P6885399460178375390

`2*A166552(n+1)-A108411(n)`
-/

namespace A166481.P6885399460178375390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A166552 (n + 1) - A108411 n

end

end A166481.P6885399460178375390

namespace A166481

/-- `2*A166552(n+1)-A108411(n)` -/
def P6885399460178375390.Spec : Prop :=
  ∀ n, P6885399460178375390.a n = A166481 (n + 1)

end A166481

/-! ## A166481.P17610165204025645457

`A162813(n+2)-2*A074324(n+1)`
-/

namespace A166481.P17610165204025645457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162813 (n + 2) - 2 * A074324 (n + 1)

end

end A166481.P17610165204025645457

namespace A166481

/-- `A162813(n+2)-2*A074324(n+1)` -/
def P17610165204025645457.Spec : Prop :=
  ∀ n, P17610165204025645457.a n = A166481 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17610165204025645457.correct : P17610165204025645457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A166481] [A166481.P17610165204025645457.a, A166481.P18335506939025747773.a] [A074324, A074324.P13461627503322986304.a, A162813, A162813.P9994214254583249832.a]

end A166481

/-! ## A166481.P3857121197766495696

`lcm(3^floor(n/2), A220129(A267352(3*n)))`
-/

namespace A166481.P3857121197766495696
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((3 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))) (A220129 (A267352 (3 * n)).toNat)

end

end A166481.P3857121197766495696

namespace A166481

/-- `lcm(3^floor(n/2), A220129(A267352(3*n)))` -/
def P3857121197766495696.Spec : Prop :=
  ∀ n, (P3857121197766495696.a n : ℤ) = A166481 (n + 1)

end A166481

/-!
# A166482: a(n) = Sum_{k=0..n} binomial(n+k,2*k)*Fibonacci(2*k+1).

The programs for A166482, the canonical program `A166482.P14842385443748305493` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166482 has offset 0).

The definition of A166482 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+#, 2*#)*A000045(2*#+1)]` (program `A166482.P14842385443748305493`, by `A166482.P14842385443748305493.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A166482.P5777818137013822063

`ogf((1-4x+4x^2-x^3)/(1-7x+13x^2-7x^3+x^4))`
-/

namespace A166482.P5777818137013822063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 4, -1] [1, -7, 13, -7, 1] n

end

end A166482.P5777818137013822063

namespace A166482

/-- `ogf((1-4x+4x^2-x^3)/(1-7x+13x^2-7x^3+x^4))` -/
def P5777818137013822063.Spec : Prop :=
  ∀ n, P5777818137013822063.a n = A166482 n

end A166482

/-! ## A166482.P11513648503076732975

`A131322(2*n)`
-/

namespace A166482.P11513648503076732975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131322 (2 * n)

end

end A166482.P11513648503076732975

namespace A166482

/-- `A131322(2*n)` -/
def P11513648503076732975.Spec : Prop :=
  ∀ n, P11513648503076732975.a n = A166482 n

end A166482

/-! ## A166482.P14842385443748305493

`∑{#}[n, C(n+#, 2*#)*A000045(2*#+1)]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A166482

/-- `∑{#}[n, C(n+#, 2*#)*A000045(2*#+1)]` -/
def P14842385443748305493.Spec : Prop :=
  ∀ n, P14842385443748305493.a n = A166482 n

theorem P14842385443748305493.correct : P14842385443748305493.Spec := by
  intro n
  simp only [A166482]

end A166482

/-! ## A166482.P9169032740317473257

`∑[A289846(comp[2*(n+1)])]`
-/

namespace A166482.P9169032740317473257
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289846 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A166482.P9169032740317473257

namespace A166482

/-- `∑[A289846(comp[2*(n+1)])]` -/
def P9169032740317473257.Spec : Prop :=
  ∀ n, P9169032740317473257.a n = A166482 n

end A166482

/-! ## A166482.P5566381039372434660

`record[A131322(n)/(-1)^n]`
-/

namespace A166482.P5566381039372434660
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131322 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A166482.P5566381039372434660

namespace A166482

/-- `record[A131322(n)/(-1)^n]` -/
def P5566381039372434660.Spec : Prop :=
  ∀ n, P5566381039372434660.a n = (A166482 n : ℚ)

end A166482

/-! ## A166482.P12175229001954544381

`∑{#}[n, C(n, #)*A091702(#)]`
-/

namespace A166482.P12175229001954544381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A091702 k

end

end A166482.P12175229001954544381

namespace A166482

/-- `∑{#}[n, C(n, #)*A091702(#)]` -/
def P12175229001954544381.Spec : Prop :=
  ∀ n, P12175229001954544381.a n = A166482 n

end A166482

/-! ## A166482.P2772349399912247671

`A192232(2*n+1)+A112576(2*n)`
-/

namespace A166482.P2772349399912247671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192232 (2 * n + 1) + A112576 (2 * n)

end

end A166482.P2772349399912247671

namespace A166482

/-- `A192232(2*n+1)+A112576(2*n)` -/
def P2772349399912247671.Spec : Prop :=
  ∀ n, P2772349399912247671.a n = A166482 n

end A166482

/-! ## A166482.P17922483664131503676

`Δ[A112576(A130824(n)/2)]`
-/

namespace A166482.P17922483664131503676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112576 (SequenceMachineLib.roundAway ((A130824 n : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A166482.P17922483664131503676

namespace A166482

/-- `Δ[A112576(A130824(n)/2)]` -/
def P17922483664131503676.Spec : Prop :=
  ∀ n, P17922483664131503676.a n = A166482 n

end A166482

/-! ## A166482.P14598265657232214515

`A289846(2*n)-A112576(2*n)`
-/

namespace A166482.P14598265657232214515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289846 (2 * n) - A112576 (2 * n)

end

end A166482.P14598265657232214515

namespace A166482

/-- `A289846(2*n)-A112576(2*n)` -/
def P14598265657232214515.Spec : Prop :=
  ∀ n, P14598265657232214515.a n = A166482 n

end A166482

/-! ## A166482.P1925315932983317891

`(A289846(2*n)+A192232(2*n+1))/2`
-/

namespace A166482.P1925315932983317891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A289846 (2 * n) + A192232 (2 * n + 1) : ℚ) / 2

end

end A166482.P1925315932983317891

namespace A166482

/-- `(A289846(2*n)+A192232(2*n+1))/2` -/
def P1925315932983317891.Spec : Prop :=
  ∀ n, P1925315932983317891.a n = (A166482 n : ℚ)

end A166482

/-! ## A166482.P599300883501611732

`2*A112576(2*n+1)-A192422(2*n+1)`
-/

namespace A166482.P599300883501611732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A112576 (2 * n + 1) - A192422 (2 * n + 1)

end

end A166482.P599300883501611732

namespace A166482

/-- `2*A112576(2*n+1)-A192422(2*n+1)` -/
def P599300883501611732.Spec : Prop :=
  ∀ n, P599300883501611732.a n = A166482 n

end A166482

/-! ## A166482.P7575205724053358007

`Δ[A112576(A026741(A130824(n)))]`
-/

namespace A166482.P7575205724053358007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112576 (A026741 (A130824 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A166482.P7575205724053358007

namespace A166482

/-- `Δ[A112576(A026741(A130824(n)))]` -/
def P7575205724053358007.Spec : Prop :=
  ∀ n, P7575205724053358007.a n = A166482 n

end A166482

/-! ## A166482.P2822031664078911510

`Δ[A112576(A049615(∑[n])+n)]`
-/

namespace A166482.P2822031664078911510
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112576 (A049615 (∑ j ∈ Finset.range (n + 1), f2 j) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A166482.P2822031664078911510

namespace A166482

/-- `Δ[A112576(A049615(∑[n])+n)]` -/
def P2822031664078911510.Spec : Prop :=
  ∀ n, P2822031664078911510.a n = A166482 n

end A166482

/-!
# A166483: Number of integers in [1..A112141(n)] that are multiples of the first n semiprimes, where A112141(n) is the product of the first n semiprimes.

The programs for A166483, there is no canonical definition to state claims against.
-/

/-! ## A166483.P17602803087788425052

`A236933(A112798(n+2)-A122100(3*n))`
-/

namespace A166483.P17602803087788425052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236933 (A112798 (n + 2) - A122100 (3 * n)).toNat

end

end A166483.P17602803087788425052

/-!
# A166484: Prime sums of three Fermat numbers: primes of form 2^2^x + 2^2^y + 5.

The programs for A166484, there is no canonical definition to state claims against.
-/

/-! ## A166484.P18050316392287813671

`p?[A155877(n+1)]`
-/

namespace A166484.P18050316392287813671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155877 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A166484.P18050316392287813671

/-! ## A166484.P2920915933204441729

`p?[record[A155877(A020986(n))]]`
-/

namespace A166484.P2920915933204441729
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155877 (A020986 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A166484.P2920915933204441729

/-! ## A166484.P2628776515143563151

`record[A001414(A155877(n+2))]`
-/

namespace A166484.P2628776515143563151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A155877 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A166484.P2628776515143563151

/-! ## A166484.P4179965881202532275

`record[A020639(A155877(comp[n²]))]`
-/

namespace A166484.P4179965881202532275
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A155877 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A166484.P4179965881202532275

/-!
# A166486: Periodic sequence [0,1,1,1] of length 4; Characteristic function of numbers that are not multiples of 4.

The programs for A166486, the canonical program `A166486.P13501783531280266850` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166486 has offset 0).

The definition of A166486 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166486.P13501783531280266850

`ceil(n/4)-floor(n/4)`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166486

/-- `ceil(n/4)-floor(n/4)` -/
def P13501783531280266850.Spec : Prop :=
  ∀ n, P13501783531280266850.a n = A166486 n

theorem P13501783531280266850.correct : P13501783531280266850.Spec := by
  intro n
  simp only [A166486]

end A166486

/-!
# A166492: Table of numerators of A120070(n,m)/A002260(n,m), 1 <= m < n.

The programs for A166492, there is no canonical definition to state claims against.
-/

/-! ## A166492.P3242039553767580390

`A120070(n+2)/gcd(A140978(n+1), A189151(n+1))`
-/

namespace A166492.P3242039553767580390
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120070 (n + 2) : ℚ) / (Int.gcd (A140978 (n + 1)) (A189151 (n + 1)) : ℚ)

end

end A166492.P3242039553767580390

/-! ## A166492.P2879651207473293359

`lcm(A002260(n+1), A120070(n+2))/A002260(n+1)`
-/

namespace A166492.P2879651207473293359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A002260 (n + 1)) (A120070 (n + 2)) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A166492.P2879651207473293359

/-! ## A166492.P3611205713318848426

`A120070(n+2)/gcd(A002260(n+1), A055096(n+2))`
-/

namespace A166492.P3611205713318848426
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120070 (n + 2) : ℚ) / (Int.gcd (A002260 (n + 1)) (A055096 (n + 2)) : ℚ)

end

end A166492.P3611205713318848426

/-! ## A166492.P17239252247636746367

`A120070(n+2)/A066099(A177808(n))`
-/

namespace A166492.P17239252247636746367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120070 (n + 2) : ℚ) / (A066099 (A177808 n).toNat : ℚ)

end

end A166492.P17239252247636746367

/-! ## A166492.P3203590304486114563

`A120070(n+2)/A198329(A168289(n))`
-/

namespace A166492.P3203590304486114563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120070 (n + 2) : ℚ) / (A198329 (A168289 n).toNat : ℚ)

end

end A166492.P3203590304486114563

/-!
# A166493: A Per Bak sand pile collapse sequence using Hofstadter Q:A005185, of the A153112 form.

The programs for A166493, there is no canonical definition to state claims against.
-/

/-! ## A166493.P5918371769089688468

`A005185(A028310(n))%A090036(3*n+1)`
-/

namespace A166493.P5918371769089688468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005185 (A028310 n).toNat) (A090036 (3 * n + 1))

end

end A166493.P5918371769089688468

/-! ## A166493.P3119370859397113260

`∏{e}[5*2^n, A005185(#)]`
-/

namespace A166493.P3119370859397113260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * 2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A005185 (Nat.factorization (f1 n) p)

end

end A166493.P3119370859397113260

/-! ## A166493.P16793001919035041282

`A005185(A244172(n+9)+n)`
-/

namespace A166493.P16793001919035041282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005185 (A244172 (n + 9) + (n : ℤ)).toNat

end

end A166493.P16793001919035041282

/-!
# A166494: Irregular triangle T(n,k) = greatest common divisor of n-th row terms of A143753.

The programs for A166494, there is no canonical definition to state claims against.
-/

/-! ## A166494.P16615355101971221885

`A022998(ceil(2*sqrt(comp[n²])))`
-/

namespace A166494.P16615355101971221885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 ⌈2 * Real.sqrt (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℝ)⌉.toNat

end

end A166494.P16615355101971221885

/-! ## A166494.P12508292522612215140

`A257088(ceil(2*sqrt(comp[n²])))`
-/

namespace A166494.P12508292522612215140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257088 ⌈2 * Real.sqrt (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℝ)⌉.toNat

end

end A166494.P12508292522612215140

/-! ## A166494.P10429812875984792285

`A059029(ceil(2*sqrt(n+1)))+1`
-/

namespace A166494.P10429812875984792285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059029 ⌈2 * Real.sqrt (n + 1 : ℝ)⌉.toNat + 1

end

end A166494.P10429812875984792285

/-! ## A166494.P11921659999523217841

`A296070(floor(sqrt(4*n+1))+2)`
-/

namespace A166494.P11921659999523217841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296070 (Nat.sqrt (4 * n + 1) + 2)

end

end A166494.P11921659999523217841

/-! ## A166494.P4482073836737477812

`A283971(2*ceil(2*sqrt(comp[n²])))`
-/

namespace A166494.P4482073836737477812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283971 (2 * ⌈2 * Real.sqrt (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℝ)⌉).toNat

end

end A166494.P4482073836737477812

/-! ## A166494.P7811845344593203245

`A225975(4*ceil(2*sqrt(comp[n²])))`
-/

namespace A166494.P7811845344593203245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225975 (4 * ⌈2 * Real.sqrt (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℝ)⌉).toNat

end

end A166494.P7811845344593203245

/-! ## A166494.P12869784775700056436

`A145979(A027709(n+1))`
-/

namespace A166494.P12869784775700056436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145979 (A027709 (n + 1)).toNat

end

end A166494.P12869784775700056436

/-! ## A166494.P3800851906377487870

`A066070(A000267(n))+2`
-/

namespace A166494.P3800851906377487870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066070 (A000267 n).toNat + 2

end

end A166494.P3800851906377487870

/-! ## A166494.P18118653364822511767

`A117691(2*A000267(n))`
-/

namespace A166494.P18118653364822511767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117691 (2 * A000267 n).toNat

end

end A166494.P18118653364822511767

/-! ## A166494.P1512620136899121783

`A040001(A307136(n+1))*A307136(n+1)`
-/

namespace A166494.P1512620136899121783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A307136 (n + 1)).toNat * A307136 (n + 1)

end

end A166494.P1512620136899121783

/-!
# A166495: Number of reduced words of length n in Coxeter group on 5 generators S_i with relations (S_i)^2 = (S_i S_j)^12 = I.

The programs for A166495, the canonical program `A166495.P17304137265060671937` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166495 has offset 0).

The definition of A166495 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A166495.P17304137265060671937

`ogf((1+x-x^12-x^13)/(1-4x+9x^12-6x^13))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A166495

/-- `ogf((1+x-x^12-x^13)/(1-4x+9x^12-6x^13))` -/
def P17304137265060671937.Spec : Prop :=
  ∀ n, P17304137265060671937.a n = A166495 n

theorem P17304137265060671937.correct : P17304137265060671937.Spec := by
  intro n
  simp only [A166495]

end A166495

/-! ## A166495.P11537916435007016003

`floor(5*4^(n-1))-A185255(A020739(n))`
-/

namespace A166495.P11537916435007016003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 * (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - A185255 (A020739 n).toNat

end

end A166495.P11537916435007016003

namespace A166495

/-- `floor(5*4^(n-1))-A185255(A020739(n))` -/
def P11537916435007016003.Spec : Prop :=
  ∀ n, P11537916435007016003.a n = A166495 n

end A166495

/-! ## A166495.P5415888128567973900

`floor(5*4^(n-1))-A185255(A047215(n))`
-/

namespace A166495.P5415888128567973900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 * (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - A185255 (A047215 n).toNat

end

end A166495.P5415888128567973900

namespace A166495

/-- `floor(5*4^(n-1))-A185255(A047215(n))` -/
def P5415888128567973900.Spec : Prop :=
  ∀ n, P5415888128567973900.a n = A166495 n

end A166495

/-! ## A166495.P16119457163075902934

`floor(5*4^(n-1))-A010894(A325724(n+1))`
-/

namespace A166495.P16119457163075902934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 * (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - A010894 ((A325724 (n + 1)).toNat + 21)

end

end A166495.P16119457163075902934

namespace A166495

/-- `floor(5*4^(n-1))-A010894(A325724(n+1))` -/
def P16119457163075902934.Spec : Prop :=
  ∀ n, P16119457163075902934.a n = A166495 n

end A166495

/-! ## A166495.P7753708997866196715

`floor(5*4^(n-1))-A285007(A250351(n+1))`
-/

namespace A166495.P7753708997866196715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 * (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ - A285007 (A250351 (n + 1)).toNat

end

end A166495.P7753708997866196715

namespace A166495

/-- `floor(5*4^(n-1))-A285007(A250351(n+1))` -/
def P7753708997866196715.Spec : Prop :=
  ∀ n, P7753708997866196715.a n = A166495 n

end A166495

/-!
# A166496: Prime plus the next composite.

The programs for A166496, the canonical program `A166496.P5723234111422910770` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166496 has offset 1).

The definition of A166496 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A166496.P17852283453929570728

`2*(p?[round(8*n/7)]+1)+floor(acot(n))-1`
-/

namespace A166496.P17852283453929570728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1) + (⌊SequenceMachineLib.acot (n : ℝ)⌋ - 1)

end

end A166496.P17852283453929570728

namespace A166496

/-- `2*(p?[round(8*n/7)]+1)+floor(acot(n))-1` -/
def P17852283453929570728.Spec : Prop :=
  ∀ n, P17852283453929570728.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P13839866069109621275

`ceil(A100484(n+1)+acot(n))`
-/

namespace A166496.P13839866069109621275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A100484 (n + 1) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌉

end

end A166496.P13839866069109621275

namespace A166496

/-- `ceil(A100484(n+1)+acot(n))` -/
def P13839866069109621275.Spec : Prop :=
  ∀ n, P13839866069109621275.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P6647612619854484559

`A072055(n+1)+A000007(n)`
-/

namespace A166496.P6647612619854484559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (n + 1) + A000007 n

end

end A166496.P6647612619854484559

namespace A166496

/-- `A072055(n+1)+A000007(n)` -/
def P6647612619854484559.Spec : Prop :=
  ∀ n, P6647612619854484559.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P5723234111422910770

`A089241(n+1)+A057428(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A166496

/-- `A089241(n+1)+A057428(n)` -/
def P5723234111422910770.Spec : Prop :=
  ∀ n, P5723234111422910770.a n = A166496 (n + 1)

theorem P5723234111422910770.correct : P5723234111422910770.Spec := by
  intro n
  simp only [A166496, Nat.add_sub_cancel]

end A166496

/-! ## A166496.P3822790159831870139

`A100484(n+1)+A054977(n)`
-/

namespace A166496.P3822790159831870139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) + A054977 n

end

end A166496.P3822790159831870139

namespace A166496

/-- `A100484(n+1)+A054977(n)` -/
def P3822790159831870139.Spec : Prop :=
  ∀ n, P3822790159831870139.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P11890763439876794242

`A089241(n+1)-A057427(n)`
-/

namespace A166496.P11890763439876794242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089241 (n + 1) - A057427 n

end

end A166496.P11890763439876794242

namespace A166496

/-- `A089241(n+1)-A057427(n)` -/
def P11890763439876794242.Spec : Prop :=
  ∀ n, P11890763439876794242.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P1625734344431442580

`A129069(n+1)-A040000(n)`
-/

namespace A166496.P1625734344431442580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129069 (n + 1) - A040000 n

end

end A166496.P1625734344431442580

namespace A166496

/-- `A129069(n+1)-A040000(n)` -/
def P1625734344431442580.Spec : Prop :=
  ∀ n, P1625734344431442580.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P5939088924303118319

`A073582(n+1)-A134824(n)`
-/

namespace A166496.P5939088924303118319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073582 (n + 1) - A134824 n

end

end A166496.P5939088924303118319

namespace A166496

/-- `A073582(n+1)-A134824(n)` -/
def P5939088924303118319.Spec : Prop :=
  ∀ n, P5939088924303118319.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P11937107503217815173

`A175216(n+1)+A000040(n+1)`
-/

namespace A166496.P11937107503217815173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175216 (n + 1) + A000040 (n + 1)

end

end A166496.P11937107503217815173

namespace A166496

/-- `A175216(n+1)+A000040(n+1)` -/
def P11937107503217815173.Spec : Prop :=
  ∀ n, P11937107503217815173.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P16318414360821063825

`A156037(n+1)+A123123(n+1)`
-/

namespace A166496.P16318414360821063825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (n + 1) + A123123 (n + 1)

end

end A166496.P16318414360821063825

namespace A166496

/-- `A156037(n+1)+A123123(n+1)` -/
def P16318414360821063825.Spec : Prop :=
  ∀ n, P16318414360821063825.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P2810069837772286790

`A008864(n+1)+A008864(n+1)-A057427(n)`
-/

namespace A166496.P2810069837772286790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + (A008864 (n + 1) - A057427 n)

end

end A166496.P2810069837772286790

namespace A166496

/-- `A008864(n+1)+A008864(n+1)-A057427(n)` -/
def P2810069837772286790.Spec : Prop :=
  ∀ n, P2810069837772286790.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P11307214608609194565

`A130291(n+1)+A130291(n+1)+A000040(n+1)`
-/

namespace A166496.P11307214608609194565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130291 (n + 1) + (A130291 (n + 1) + A000040 (n + 1))

end

end A166496.P11307214608609194565

namespace A166496

/-- `A130291(n+1)+A130291(n+1)+A000040(n+1)` -/
def P11307214608609194565.Spec : Prop :=
  ∀ n, P11307214608609194565.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P17116831686009104670

`A182986(n+2)+A175216(n+1)`
-/

namespace A166496.P17116831686009104670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 2) + A175216 (n + 1)

end

end A166496.P17116831686009104670

namespace A166496

/-- `A182986(n+2)+A175216(n+1)` -/
def P17116831686009104670.Spec : Prop :=
  ∀ n, P17116831686009104670.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P13068254446795820371

`A054541(n+1)+A182986(n+2)+A028815(n)`
-/

namespace A166496.P13068254446795820371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1) + (A182986 (n + 2) + A028815 n)

end

end A166496.P13068254446795820371

namespace A166496

/-- `A054541(n+1)+A182986(n+2)+A028815(n)` -/
def P13068254446795820371.Spec : Prop :=
  ∀ n, P13068254446795820371.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P17484765302678866841

`A100484(n+1)+A100484(n+1)/A077017(n+2)`
-/

namespace A166496.P17484765302678866841
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100484 (n + 1) : ℚ) + (A100484 (n + 1) : ℚ) / (A077017 (n + 2) : ℚ)

end

end A166496.P17484765302678866841

namespace A166496

/-- `A100484(n+1)+A100484(n+1)/A077017(n+2)` -/
def P17484765302678866841.Spec : Prop :=
  ∀ n, P17484765302678866841.a n = (A166496 (n + 1) : ℚ)

end A166496

/-! ## A166496.P2251507673320163014

`A001747(n+2)+A001747(n+2)/A077017(n+2)`
-/

namespace A166496.P2251507673320163014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001747 (n + 2) : ℚ) + (A001747 (n + 2) : ℚ) / (A077017 (n + 2) : ℚ)

end

end A166496.P2251507673320163014

namespace A166496

/-- `A001747(n+2)+A001747(n+2)/A077017(n+2)` -/
def P2251507673320163014.Spec : Prop :=
  ∀ n, P2251507673320163014.a n = (A166496 (n + 1) : ℚ)

end A166496

/-! ## A166496.P17936818399728441016

`ceil(acot(n))+2*p?[xor(1, n)+1]`
-/

namespace A166496.P17936818399728441016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (n : ℝ)⌉ + (2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ)

end

end A166496.P17936818399728441016

namespace A166496

/-- `ceil(acot(n))+2*p?[xor(1, n)+1]` -/
def P17936818399728441016.Spec : Prop :=
  ∀ n, P17936818399728441016.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P1137224894555689079

`floor(acot(n))+1+2*p?[xor(1, n)+1]`
-/

namespace A166496.P1137224894555689079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋ + 1 + (2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ)

end

end A166496.P1137224894555689079

namespace A166496

/-- `floor(acot(n))+1+2*p?[xor(1, n)+1]` -/
def P1137224894555689079.Spec : Prop :=
  ∀ n, P1137224894555689079.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P16698080666345328664

`p?[xor(1, n)+1]+p?[abs(2*n-3)]+1`
-/

namespace A166496.P16698080666345328664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - 3|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) + (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1)

end

end A166496.P16698080666345328664

namespace A166496

/-- `p?[xor(1, n)+1]+p?[abs(2*n-3)]+1` -/
def P16698080666345328664.Spec : Prop :=
  ∀ n, P16698080666345328664.a n = A166496 (n + 1)

end A166496

/-! ## A166496.P15942561388949636089

`p?[n-(-1)^n]+p?[abs(2*n-3)]+1`
-/

namespace A166496.P15942561388949636089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - 3|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) + 1)

end

end A166496.P15942561388949636089

namespace A166496

/-- `p?[n-(-1)^n]+p?[abs(2*n-3)]+1` -/
def P15942561388949636089.Spec : Prop :=
  ∀ n, P15942561388949636089.a n = A166496 (n + 1)

end A166496

/-!
# A166497: A Per Bak sand pile collapse sequence using A147665 in the A153112 form.

The programs for A166497, there is no canonical definition to state claims against.
-/

/-! ## A166497.P14304617300554422557

`A001221(A034008(n)+A008579(n))`
-/

namespace A166497.P14304617300554422557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A034008 n + A008579 n).toNat

end

end A166497.P14304617300554422557

/-! ## A166497.P7808089521413300627

`A320003(n+1)+A319989(ceil(2^(n-1)))`
-/

namespace A166497.P7808089521413300627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320003 (n + 1) + A319989 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat

end

end A166497.P7808089521413300627

/-! ## A166497.P1334506510318220971

`A049419(A007306(n)^A343265(n))`
-/

namespace A166497.P1334506510318220971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049419 (SequenceMachineLib.roundAway ((A007306 n : ℚ) ^ (A343265 n : ℤ))).toNat

end

end A166497.P1334506510318220971

/-! ## A166497.P12859580881151453968

`A217984(∑[A130634(A167619(n+1))])`
-/

namespace A166497.P12859580881151453968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130634 (A167619 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217984 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A166497.P12859580881151453968

/-! ## A166497.P11900338853948245125

`A270824(A063823(n))`
-/

namespace A166497.P11900338853948245125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270824 (A063823 n).toNat

end

end A166497.P11900338853948245125

/-!
# A166498: Integers formed by concatenating squares.

The programs for A166498, there is no canonical definition to state claims against.
-/

/-! ## A166498.P15789587108358249194

`∪[A168042(n+1), ∪[A261713(n+1), n²]]`
-/

namespace A166498.P15789587108358249194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168042 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261713 (n + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = (x : ℤ)) ∨ ∃ j, f4 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A166498.P15789587108358249194

/-! ## A166498.P8459360190703832370

`∪[A046030(n+1)%A001605(3*n+4), n²]`
-/

namespace A166498.P8459360190703832370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046030 (n + 1)) (A001605 (3 * n + 4))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A166498.P8459360190703832370

/-! ## A166498.P3880033975634568159

`∪[(n+4)²%A280307(n+1), A046030(n+1)]`
-/

namespace A166498.P3880033975634568159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n + 4) ^ 2 : ℤ) (A280307 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046030 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A166498.P3880033975634568159

/-!
# A166499: Concatenation of the rightmost digit of the n-th prime and the leftmost digit of the (n+1)th prime.

The programs for A166499, the canonical program `A166499.P15213184489889587938` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A166499 has offset 1).

The definition of A166499 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A077648, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A166499.P15213184489889587938

`10*A007652(n+1)+A077648(n+2)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A166499

/-- `10*A007652(n+1)+A077648(n+2)` -/
def P15213184489889587938.Spec : Prop :=
  ∀ n, P15213184489889587938.a n = A166499 (n + 1)

theorem P15213184489889587938.correct : P15213184489889587938.Spec := by
  intro n
  simp only [A166499, Nat.add_sub_cancel]

end A166499

/-! ## A166499.P6424888932243010403

`A073729(A004087(n+1))+Δ[A077648(n+1)]`
-/

namespace A166499.P6424888932243010403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077648 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073729 (A004087 (n + 1)).toNat + (f1 (n + 1) - f1 n)

end

end A166499.P6424888932243010403

namespace A166499

/-- `A073729(A004087(n+1))+Δ[A077648(n+1)]` -/
def P6424888932243010403.Spec : Prop :=
  ∀ n, P6424888932243010403.a n = A166499 (n + 1)

end A166499

