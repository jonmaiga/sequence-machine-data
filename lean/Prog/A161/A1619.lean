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
import Seq.B000.C050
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
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A161900: Number of reduced words of length n in the Weyl group B_22.

The programs for A161900, there is no canonical definition to state claims against.
-/

/-! ## A161900.P5238458041631180276

`∑[∑[A161880(n)-A161875(A161868(n+1))]]`
-/

namespace A161900.P5238458041631180276
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161880 n - A161875 (A161868 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161900.P5238458041631180276

/-!
# A161901: Array read by rows in which row n lists the divisors of n, but if n is a square then the square root of n appears twice.

The programs for A161901, there is no canonical definition to state claims against.
-/

/-! ## A161901.P9061027324028485224

`A027750(∑[A292438(A282629(n))])`
-/

namespace A161901.P9061027324028485224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 (A282629 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A161901.P9061027324028485224

/-! ## A161901.P15805405876429338278

`A003976(A078898(n+1)+A078898(A000043(n+4)))`
-/

namespace A161901.P15805405876429338278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003976 (A078898 (n + 1) + A078898 (A000043 (n + 4)).toNat).toNat

end

end A161901.P15805405876429338278

/-! ## A161901.P12375312078991176361

`A132173(A324543(n+2))`
-/

namespace A161901.P12375312078991176361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132173 (A324543 (n + 2)).toNat

end

end A161901.P12375312078991176361

/-! ## A161901.P8304703521574031866

`A123400(A107429(n+1))`
-/

namespace A161901.P8304703521574031866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123400 (A107429 (n + 1)).toNat

end

end A161901.P8304703521574031866

/-! ## A161901.P17499116289517729260

`A323436(A271488(n))`
-/

namespace A161901.P17499116289517729260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323436 (A271488 n).toNat

end

end A161901.P17499116289517729260

/-!
# A161902: Non-palindromic squares whose digit reversal gives a square (possibly with fewer digits).

The programs for A161902, there is no canonical definition to state claims against.
-/

/-! ## A161902.P3463691257002095506

`∩[A070760(n+1), n²]`
-/

namespace A161902.P3463691257002095506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070760 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A161902.P3463691257002095506

/-! ## A161902.P14133019542333588282

`∩[A061457(n+1), A070760(n+1)]`
-/

namespace A161902.P14133019542333588282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161902.P14133019542333588282

/-! ## A161902.P10876268617560166681

`∩[A115690(n+1), A070760(n+1)]`
-/

namespace A161902.P10876268617560166681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115690 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161902.P10876268617560166681

/-! ## A161902.P7931276246435426914

`∩[A065807(n+1), A070760(n+1)]`
-/

namespace A161902.P7931276246435426914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065807 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161902.P7931276246435426914

/-! ## A161902.P7899690456479530356

`∩[A061457(n+1), A319388(n+1)]`
-/

namespace A161902.P7899690456479530356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061457 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319388 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161902.P7899690456479530356

/-! ## A161902.P9262759193859493961

`∩[A000290(n), A070760(n+1)]`
-/

namespace A161902.P9262759193859493961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161902.P9262759193859493961

/-! ## A161902.P16987721696122984040

`∩[A034793(n+1), A070760(n+1)]`
-/

namespace A161902.P16987721696122984040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161902.P16987721696122984040

/-! ## A161902.P1352214088410272023

`∩[A115689(n+1), A319388(n+1)]`
-/

namespace A161902.P1352214088410272023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115689 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319388 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161902.P1352214088410272023

/-! ## A161902.P2589212174516818425

`∩[A319388(n+1), A356417(n+1)]`
-/

namespace A161902.P2589212174516818425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319388 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356417 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161902.P2589212174516818425

/-! ## A161902.P10997107085131203949

`∩[A306273(n+1), A319388(n+1)]`
-/

namespace A161902.P10997107085131203949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319388 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161902.P10997107085131203949

/-!
# A161903: Convert n into a sequence of binary digits, apply one step of the rule 110 cellular automaton, and interpret the results as a binary integer.

The programs for A161903, the canonical program `A161903.P10664832465320363541` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161903 has offset 0).

The definition of A161903 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161903.P13010192131535900567

`A057889(A269174(A057889(n)))`
-/

namespace A161903.P13010192131535900567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057889 (A269174 (A057889 n).toNat).toNat

end

end A161903.P13010192131535900567

namespace A161903

/-- `A057889(A269174(A057889(n)))` -/
def P13010192131535900567.Spec : Prop :=
  ∀ n, P13010192131535900567.a n = A161903 n

end A161903

/-! ## A161903.P10664832465320363541

`or(and(n, floor(-(n/2))), xor(2*n, n))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161903

/-- `or(and(n, floor(-(n/2))), xor(2*n, n))` -/
def P10664832465320363541.Spec : Prop :=
  ∀ n, P10664832465320363541.a n = A161903 n

theorem P10664832465320363541.correct : P10664832465320363541.Spec := by
  intro n
  simp only [A161903]

end A161903

/-! ## A161903.P6935519952213637245

`or(n, 2*n)-A213370(and(n, floor(n/2)))`
-/

namespace A161903.P6935519952213637245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (2 * n) : ℤ) - A213370 (Int.land (n : ℤ) ⌊(n : ℚ) / 2⌋).toNat

end

end A161903.P6935519952213637245

namespace A161903

/-- `or(n, 2*n)-A213370(and(n, floor(n/2)))` -/
def P6935519952213637245.Spec : Prop :=
  ∀ n, P6935519952213637245.a n = A161903 n

end A161903

/-! ## A161903.P6266673310667347314

`or(xor(n, 2*n), A003188(and(2*n, -n)))`
-/

namespace A161903.P6266673310667347314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.xor n (2 * n) : ℤ) (A003188 (Int.land (2 * n : ℤ) (-(n : ℤ))).toNat)

end

end A161903.P6266673310667347314

namespace A161903

/-- `or(xor(n, 2*n), A003188(and(2*n, -n)))` -/
def P6266673310667347314.Spec : Prop :=
  ∀ n, P6266673310667347314.a n = A161903 n

end A161903

/-! ## A161903.P13342256370593513765

`or(A048724(n), A292272(n))`
-/

namespace A161903.P13342256370593513765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A048724 n) (A292272 n)

end

end A161903.P13342256370593513765

namespace A161903

/-- `or(A048724(n), A292272(n))` -/
def P13342256370593513765.Spec : Prop :=
  ∀ n, P13342256370593513765.a n = A161903 n

end A161903

/-! ## A161903.P5146604838395465112

`(A269174(n)+A163617(n))/2`
-/

namespace A161903.P5146604838395465112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269174 n + A163617 n : ℚ) / 2

end

end A161903.P5146604838395465112

namespace A161903

/-- `(A269174(n)+A163617(n))/2` -/
def P5146604838395465112.Spec : Prop :=
  ∀ n, P5146604838395465112.a n = (A161903 n : ℚ)

end A161903

/-! ## A161903.P2973316153594363526

`or(A003188(2*n), A292272(n))`
-/

namespace A161903.P2973316153594363526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003188 (2 * n)) (A292272 n)

end

end A161903.P2973316153594363526

namespace A161903

/-- `or(A003188(2*n), A292272(n))` -/
def P2973316153594363526.Spec : Prop :=
  ∀ n, P2973316153594363526.a n = A161903 n

end A161903

/-! ## A161903.P11064765983534372300

`or(n-A048735(n), A048724(n))`
-/

namespace A161903.P11064765983534372300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((n : ℤ) - A048735 n) (A048724 n)

end

end A161903.P11064765983534372300

namespace A161903

/-- `or(n-A048735(n), A048724(n))` -/
def P11064765983534372300.Spec : Prop :=
  ∀ n, P11064765983534372300.a n = A161903 n

end A161903

/-! ## A161903.P4287205689422383676

`or(and(n, A003188(n)), A003188(2*n))`
-/

namespace A161903.P4287205689422383676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.land (n : ℤ) (A003188 n)) (A003188 (2 * n))

end

end A161903.P4287205689422383676

namespace A161903

/-- `or(and(n, A003188(n)), A003188(2*n))` -/
def P4287205689422383676.Spec : Prop :=
  ∀ n, P4287205689422383676.a n = A161903 n

end A161903

/-! ## A161903.P2303410525734425172

`or(A048724(and(n, 2*n)/2), A048724(n))`
-/

namespace A161903.P2303410525734425172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A048724 (SequenceMachineLib.roundAway ((Nat.land n (2 * n) : ℚ) / 2)).toNat) (A048724 n)

end

end A161903.P2303410525734425172

namespace A161903

/-- `or(A048724(and(n, 2*n)/2), A048724(n))` -/
def P2303410525734425172.Spec : Prop :=
  ∀ n, P2303410525734425172.a n = A161903 n

end A161903

/-! ## A161903.P14684157789513683838

`A213064(A048735(n))+A048724(n)`
-/

namespace A161903.P14684157789513683838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213064 (A048735 n).toNat + A048724 n

end

end A161903.P14684157789513683838

namespace A161903

/-- `A213064(A048735(n))+A048724(n)` -/
def P14684157789513683838.Spec : Prop :=
  ∀ n, P14684157789513683838.a n = A161903 n

end A161903

/-! ## A161903.P6343766680271594303

`A292272(A213370(n))+A048724(n)`
-/

namespace A161903.P6343766680271594303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292272 (A213370 n).toNat + A048724 n

end

end A161903.P6343766680271594303

namespace A161903

/-- `A292272(A213370(n))+A048724(n)` -/
def P6343766680271594303.Spec : Prop :=
  ∀ n, P6343766680271594303.a n = A161903 n

end A161903

/-! ## A161903.P15304425959434191608

`A163617(n)-A213370(A048735(n))`
-/

namespace A161903.P15304425959434191608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163617 n - A213370 (A048735 n).toNat

end

end A161903.P15304425959434191608

namespace A161903

/-- `A163617(n)-A213370(A048735(n))` -/
def P15304425959434191608.Spec : Prop :=
  ∀ n, P15304425959434191608.a n = A161903 n

end A161903

/-! ## A161903.P9544972378726472770

`A213064(A048735(n))+A003188(2*n)`
-/

namespace A161903.P9544972378726472770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213064 (A048735 n).toNat + A003188 (2 * n)

end

end A161903.P9544972378726472770

namespace A161903

/-- `A213064(A048735(n))+A003188(2*n)` -/
def P9544972378726472770.Spec : Prop :=
  ∀ n, P9544972378726472770.a n = A161903 n

end A161903

/-! ## A161903.P13682746707609291114

`A163617(n)-A213370(A213370(n)/2)`
-/

namespace A161903.P13682746707609291114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163617 n - A213370 (SequenceMachineLib.roundAway ((A213370 n : ℚ) / 2)).toNat

end

end A161903.P13682746707609291114

namespace A161903

/-- `A163617(n)-A213370(A213370(n)/2)` -/
def P13682746707609291114.Spec : Prop :=
  ∀ n, P13682746707609291114.a n = A161903 n

end A161903

/-! ## A161903.P8106986577211727528

`or(A003188(A048728(n)/2), A048724(n))`
-/

namespace A161903.P8106986577211727528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003188 (SequenceMachineLib.roundAway ((A048728 n : ℚ) / 2)).toNat) (A048724 n)

end

end A161903.P8106986577211727528

namespace A161903

/-- `or(A003188(A048728(n)/2), A048724(n))` -/
def P8106986577211727528.Spec : Prop :=
  ∀ n, P8106986577211727528.a n = A161903 n

end A161903

/-! ## A161903.P7213754746777017174

`or(A048726(n), A048726(A048735(n)))/2`
-/

namespace A161903.P7213754746777017174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor (A048726 n) (A048726 (A048735 n).toNat) : ℚ) / 2

end

end A161903.P7213754746777017174

namespace A161903

/-- `or(A048726(n), A048726(A048735(n)))/2` -/
def P7213754746777017174.Spec : Prop :=
  ∀ n, P7213754746777017174.a n = (A161903 n : ℚ)

end A161903

/-! ## A161903.P16484825629333211150

`or(xor(n, 2*n), A006370(and(2*n, -n)))`
-/

namespace A161903.P16484825629333211150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.xor n (2 * n) : ℤ) (A006370 (Int.land (2 * n : ℤ) (-(n : ℤ))).toNat)

end

end A161903.P16484825629333211150

namespace A161903

/-- `or(xor(n, 2*n), A006370(and(2*n, -n)))` -/
def P16484825629333211150.Spec : Prop :=
  ∀ n, P16484825629333211150.a n = A161903 n

end A161903

/-! ## A161903.P15730403878850598294

`or(xor(n, 2*n), A165351(and(2*n, -n)))`
-/

namespace A161903.P15730403878850598294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.xor n (2 * n) : ℤ) (A165351 (Int.land (2 * n : ℤ) (-(n : ℤ))).toNat)

end

end A161903.P15730403878850598294

namespace A161903

/-- `or(xor(n, 2*n), A165351(and(2*n, -n)))` -/
def P15730403878850598294.Spec : Prop :=
  ∀ n, P15730403878850598294.a n = A161903 n

end A161903

/-! ## A161903.P18066538756727403047

`A292272(A048735(2*n))+A048724(n)`
-/

namespace A161903.P18066538756727403047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292272 (A048735 (2 * n)).toNat + A048724 n

end

end A161903.P18066538756727403047

namespace A161903

/-- `A292272(A048735(2*n))+A048724(n)` -/
def P18066538756727403047.Spec : Prop :=
  ∀ n, P18066538756727403047.a n = A161903 n

end A161903

/-!
# A161904: Array read by rows in which row n list the divisors of n, but if n is a square then the square root of n appears repeated. Also, the divisors appear as pairs (a,b), where a <= b, such that a*b = n.

The programs for A161904, there is no canonical definition to state claims against.
-/

/-! ## A161904.P4350600992099250111

`A162247(A295885(n+1)%A119097(n+2))`
-/

namespace A161904.P4350600992099250111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162247 (Int.tmod (A295885 (n + 1)) (A119097 (n + 2))).toNat

end

end A161904.P4350600992099250111

/-! ## A161904.P7758415186605366721

`A019555(A126759(n)^A225721(n+1))`
-/

namespace A161904.P7758415186605366721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019555 (SequenceMachineLib.roundAway ((A126759 n : ℚ) ^ (A225721 (n + 1) : ℤ))).toNat

end

end A161904.P7758415186605366721

/-! ## A161904.P6023852638873494252

`A162247(A295885(n+1)%A222756(n))`
-/

namespace A161904.P6023852638873494252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162247 (Int.tmod (A295885 (n + 1)) (A222756 n)).toNat

end

end A161904.P6023852638873494252

/-! ## A161904.P2555925107141213542

`gcd(A000027(A246277(n+1)!), A126759(n))`
-/

namespace A161904.P2555925107141213542
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (Nat.factorial (A246277 (n + 1)).toNat)) (A126759 n)

end

end A161904.P2555925107141213542

/-! ## A161904.P10964580496248073522

`gcd(A126759(n), A131984(A007956(n+1)))`
-/

namespace A161904.P10964580496248073522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A126759 n) (A131984 (A007956 (n + 1)).toNat)

end

end A161904.P10964580496248073522

/-!
# A161905: a(n) = 13*a(n-1) - 65*a(n-2) + 156*a(n-3) - 182*a(n-4) + 91*a(n-5) - 13*a(n-6), with a(1)..a(6) as shown.

The programs for A161905, the canonical program `A161905.P16702632936150183542` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161905 has offset 1).

The definition of A161905 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161905.P16702632936150183542

`ogf((2-22x+91x^2-169x^3+130x^4-26x^5)/(1-13x+65x^2-156x^3+182x^4-91x^5+13x^6))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161905

/-- `ogf((2-22x+91x^2-169x^3+130x^4-26x^5)/(1-13x+65x^2-156x^3+182x^4-91x^5+13x^6))` -/
def P16702632936150183542.Spec : Prop :=
  ∀ n, P16702632936150183542.a n = A161905 (n + 1)

theorem P16702632936150183542.correct : P16702632936150183542.Spec := by
  intro n
  simp only [A161905, Nat.add_sub_cancel]

end A161905

/-! ## A161905.P4236049130420597381

`A104268(n+1)+floor(sqrt(A322073(3*n+2)))`
-/

namespace A161905.P4236049130420597381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104268 (n + 1) + Int.sqrt (A322073 (3 * n + 2))

end

end A161905.P4236049130420597381

namespace A161905

/-- `A104268(n+1)+floor(sqrt(A322073(3*n+2)))` -/
def P4236049130420597381.Spec : Prop :=
  ∀ n, P4236049130420597381.a n = A161905 (n + 1)

end A161905

/-!
# A161906: Triangle read by rows in which row n lists the divisors of n that are <= sqrt(n).

The programs for A161906, there is no canonical definition to state claims against.
-/

/-! ## A161906.P12203061354542948814

`ceil(round((n+2)/A340791(n+1))/2)`
-/

namespace A161906.P12203061354542948814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.roundAway ((n + 2 : ℚ) / (A340791 (n + 1) : ℚ)) : ℚ) / 2⌉

end

end A161906.P12203061354542948814

/-! ## A161906.P8025473490551838671

`round(A266977(n)/A340791(n+1))`
-/

namespace A161906.P8025473490551838671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A266977 n : ℚ) / (A340791 (n + 1) : ℚ))

end

end A161906.P8025473490551838671

/-! ## A161906.P3097486676483547789

`ceil(A099802(n+1)/A340791(n+1))`
-/

namespace A161906.P3097486676483547789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A099802 (n + 1) : ℚ) / (A340791 (n + 1) : ℚ)⌉

end

end A161906.P3097486676483547789

/-! ## A161906.P13823650718924302626

`round(A092038(n+1)/A340791(n+1))`
-/

namespace A161906.P13823650718924302626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A092038 (n + 1) : ℚ) / (A340791 (n + 1) : ℚ))

end

end A161906.P13823650718924302626

/-! ## A161906.P5613955324041443043

`round(A156250(n+1)/A340791(n+1))`
-/

namespace A161906.P5613955324041443043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A156250 (n + 1) : ℚ) / (A340791 (n + 1) : ℚ))

end

end A161906.P5613955324041443043

/-! ## A161906.P8736003501365996036

`A065033(round((n+2)/A340791(n+1)))`
-/

namespace A161906.P8736003501365996036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (SequenceMachineLib.roundAway ((n + 2 : ℚ) / (A340791 (n + 1) : ℚ))).toNat

end

end A161906.P8736003501365996036

/-! ## A161906.P14355047401653735561

`∑[char[A211275(n+1)]]/A340791(n+1)`
-/

namespace A161906.P14355047401653735561
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211275 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A340791 (n + 1) : ℚ)

end

end A161906.P14355047401653735561

/-! ## A161906.P12726931622111514980

`floor(A061017(2*n+1)/A340791(n+1))`
-/

namespace A161906.P12726931622111514980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A061017 (2 * n + 1) : ℚ) / (A340791 (n + 1) : ℚ)⌋

end

end A161906.P12726931622111514980

/-! ## A161906.P2803657820972287522

`ceil(A000720(2*(n+1))/A340791(n+1))`
-/

namespace A161906.P2803657820972287522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000720 (2 * (n + 1)) : ℚ) / (A340791 (n + 1) : ℚ)⌉

end

end A161906.P2803657820972287522

/-! ## A161906.P18314212141109493442

`(∑[char[A094820(n+1)]]+1)/A340791(n+1)`
-/

namespace A161906.P18314212141109493442
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094820 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℚ) / (A340791 (n + 1) : ℚ)

end

end A161906.P18314212141109493442

/-!
# A161907: Primes of the form n^3+n+91.

The programs for A161907, there is no canonical definition to state claims against.
-/

/-! ## A161907.P427998091454405206

`A034262(A133160(n+1))+91`
-/

namespace A161907.P427998091454405206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034262 (A133160 (n + 1)).toNat + 91

end

end A161907.P427998091454405206

/-! ## A161907.P14485461605275261927

`p?[n^3+n+91]`
-/

namespace A161907.P14485461605275261927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3 + (n + 91)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A161907.P14485461605275261927

/-!
# A161908: Array read by rows in which row n lists the divisors of n that are >= sqrt(n).

The programs for A161908, there is no canonical definition to state claims against.
-/

/-! ## A161908.P6139028484991685754

`A004526(A368312(n+1)+A335572(n+1))`
-/

namespace A161908.P6139028484991685754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A368312 (n + 1) + A335572 (n + 1)).toNat

end

end A161908.P6139028484991685754

/-! ## A161908.P17624373273331986988

`A368312(n+1)+A319135(n+1)`
-/

namespace A161908.P17624373273331986988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368312 (n + 1) + A319135 (n + 1)

end

end A161908.P17624373273331986988

/-! ## A161908.P1490114838054231087

`A335572(1+n)-A319135(n+1)`
-/

namespace A161908.P1490114838054231087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335572 (1 + n) - A319135 (n + 1)

end

end A161908.P1490114838054231087

/-! ## A161908.P17222153211794410279

`∑[round(acot(A161906(n+1)))]/A319135(n+1)`
-/

namespace A161908.P17222153211794410279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (A161906 (n + 1) : ℝ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A319135 (n + 1) : ℚ)

end

end A161908.P17222153211794410279

/-! ## A161908.P16322707745864310523

`(∑[char[A094820(n+1)]]+1)/A319135(n+1)`
-/

namespace A161908.P16322707745864310523
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094820 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℚ) / (A319135 (n + 1) : ℚ)

end

end A161908.P16322707745864310523

/-! ## A161908.P6584029581705394577

`A061017(∑[A055027(n+1)])/A319135(n+1)`
-/

namespace A161908.P6584029581705394577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055027 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061017 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℚ) / (A319135 (n + 1) : ℚ)

end

end A161908.P6584029581705394577

/-! ## A161908.P6246265004936844845

`∑[A016394(A161906(n+1))]/A319135(n+1)`
-/

namespace A161908.P6246265004936844845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016394 (A161906 (n + 1)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A319135 (n + 1) : ℚ)

end

end A161908.P6246265004936844845

/-! ## A161908.P5102189114578379130

`∑[A077618(A161906(n+1)²)]/A319135(n+1)`
-/

namespace A161908.P5102189114578379130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077618 (A161906 (n + 1) ^ 2).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A319135 (n + 1) : ℚ)

end

end A161908.P5102189114578379130

/-! ## A161908.P13760022651793366632

`∑[∑{d}[A161906(n+1), A008683(#)]]/A319135(n+1)`
-/

namespace A161908.P13760022651793366632
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161906 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, A008683 d

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A319135 (n + 1) : ℚ)

end

end A161908.P13760022651793366632

/-!
# A161909: Inverse binomial transform of A181586.

The programs for A161909, the canonical program `A161909.P7819093705282195871` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161909 has offset 0).

The definition of A161909 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161909.P7819093705282195871

`ogf(x^2/(1+3x+2x^2-2x^3-4x^4))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161909

/-- `ogf(x^2/(1+3x+2x^2-2x^3-4x^4))` -/
def P7819093705282195871.Spec : Prop :=
  ∀ n, P7819093705282195871.a n = A161909 n

theorem P7819093705282195871.correct : P7819093705282195871.Spec := by
  intro n
  simp only [A161909]

end A161909

/-! ## A161909.P14488919994084831297

`∑[ogf(x^2/(1+4x+6x^2+4x^3))]`
-/

namespace A161909.P14488919994084831297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, 4, 6, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161909.P14488919994084831297

namespace A161909

/-- `∑[ogf(x^2/(1+4x+6x^2+4x^3))]` -/
def P14488919994084831297.Spec : Prop :=
  ∀ n, P14488919994084831297.a n = A161909 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14488919994084831297.correct : P14488919994084831297.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161909, Nat.add_sub_cancel, A161909.P14488919994084831297.f1, A161909.P14488919994084831297.a, A161909.P7819093705282195871.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 1] [1, 3, 2, -2, -4] [1] [1, 3, 2, -2, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 1] [1, 4, 6, 4] [1] [1, 4, 6, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A161909

/-! ## A161909.P10245088550154768326

`∑[(-1)^n*A000749(n+1)]`
-/

namespace A161909.P10245088550154768326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A000749 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161909.P10245088550154768326

namespace A161909

/-- `∑[(-1)^n*A000749(n+1)]` -/
def P10245088550154768326.Spec : Prop :=
  ∀ n, P10245088550154768326.a n = A161909 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10245088550154768326.correct : P10245088550154768326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161909] [A161909.P10245088550154768326.f1, A161909.P10245088550154768326.a, A161909.P7819093705282195871.a] [A000749, A000749.P12361437164808729978.a]

end A161909

/-! ## A161909.P11898119503062573658

`(A077925(n)-A077973(n))/2`
-/

namespace A161909.P11898119503062573658
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077925 n - A077973 n : ℚ) / 2

end

end A161909.P11898119503062573658

namespace A161909

/-- `(A077925(n)-A077973(n))/2` -/
def P11898119503062573658.Spec : Prop :=
  ∀ n, P11898119503062573658.a n = (A161909 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11898119503062573658.correct : P11898119503062573658.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161909, Nat.add_sub_cancel, A161909.P11898119503062573658.a, A161909.P7819093705282195871.a, A077925, A077925.P10800266129172453191.a, A077973, A077973.P6680589041856212912.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 1] [1, 3, 2, -2, -4] [1] [1, 3, 2, -2, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 1, 0, -2] [1, 2] [1, 3, 2, -2, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 1, -2] [1, 2, 2] [1, 3, 2, -2, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A161909

/-! ## A161909.P5792956063383422955

`∑[∑[A038505(n)]*A033999(n)]`
-/

namespace A161909.P5792956063383422955
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038505 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161909.P5792956063383422955

namespace A161909

/-- `∑[∑[A038505(n)]*A033999(n)]` -/
def P5792956063383422955.Spec : Prop :=
  ∀ n, P5792956063383422955.a n = A161909 n

end A161909

/-! ## A161909.P12991877331701503305

`∑[A000749(n+1)*A033999(n)]`
-/

namespace A161909.P12991877331701503305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000749 (n + 1) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161909.P12991877331701503305

namespace A161909

/-- `∑[A000749(n+1)*A033999(n)]` -/
def P12991877331701503305.Spec : Prop :=
  ∀ n, P12991877331701503305.a n = A161909 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12991877331701503305.correct : P12991877331701503305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161909] [A161909.P12991877331701503305.f1, A161909.P12991877331701503305.a, A161909.P7819093705282195871.a] [A000749, A000749.P12361437164808729978.a, A033999, A033999.P17703899380244199787.a]

end A161909

/-! ## A161909.P14144337224200233854

`∑{#}[n, (-1)^(n-#)*C(n, #)*A181586(#)]`
-/

namespace A161909.P14144337224200233854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A181586 k : ℚ)

end

end A161909.P14144337224200233854

namespace A161909

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A181586(#)]` -/
def P14144337224200233854.Spec : Prop :=
  ∀ n, P14144337224200233854.a n = (A161909 n : ℚ)

end A161909

/-! ## A161909.P17171449693207291742

`∑[A307047(A046691(A028310(n)))]`
-/

namespace A161909.P17171449693207291742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307047 (A046691 (A028310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161909.P17171449693207291742

namespace A161909

/-- `∑[A307047(A046691(A028310(n)))]` -/
def P17171449693207291742.Spec : Prop :=
  ∀ n, P17171449693207291742.a n = A161909 n

end A161909

/-!
# A161910: Y-toothpick sequence starting at the corner of an infinite hexagon from which protrudes a half toothpick with an angle = Pi/6.

The programs for A161910, there is no canonical definition to state claims against.
-/

/-! ## A161910.P2020445272134577772

`(A160120(n+1)-1)/3`
-/

namespace A161910.P2020445272134577772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A160120 (n + 1) - 1 : ℚ) / 3

end

end A161910.P2020445272134577772

/-! ## A161910.P16424180607719334584

`2*A161832(n)-n`
-/

namespace A161910.P16424180607719334584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A161832 n - (n : ℤ)

end

end A161910.P16424180607719334584

/-! ## A161910.P6300852455282532094

`floor(Δ[A162778(n)/3])`
-/

namespace A161910.P6300852455282532094
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162778 n : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A161910.P6300852455282532094

/-! ## A161910.P1059499171327158062

`∑[Δ[A161830(n)]-1]`
-/

namespace A161910.P1059499171327158062
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161830 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161910.P1059499171327158062

/-! ## A161910.P3418857657017236121

`floor(A160120(1+n)/3)`
-/

namespace A161910.P3418857657017236121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A160120 (1 + n) : ℚ) / 3⌋

end

end A161910.P3418857657017236121

/-!
# A161911: a(n) is the n-th difference between consecutive primes minus the number of divisors of n.

The programs for A161911, the canonical program `A161911.P18164703308584755265` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161911 has offset 1).

The definition of A161911 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161911.P18164703308584755265

`A001223(n+1)-A000005(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A161911

/-- `A001223(n+1)-A000005(n+1)` -/
def P18164703308584755265.Spec : Prop :=
  ∀ n, P18164703308584755265.a n = A161911 (n + 1)

theorem P18164703308584755265.correct : P18164703308584755265.Spec := by
  intro n
  simp only [A161911, Nat.add_sub_cancel]

end A161911

/-! ## A161911.P17965462999325846055

`A001223(n+1)-∏{e}[1+n, #+1]`
-/

namespace A161911.P17965462999325846055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) - ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ)

end

end A161911.P17965462999325846055

namespace A161911

/-- `A001223(n+1)-∏{e}[1+n, #+1]` -/
def P17965462999325846055.Spec : Prop :=
  ∀ n, P17965462999325846055.a n = A161911 (n + 1)

end A161911

/-! ## A161911.P10830688064251086174

`Δ[A001749(n+1)/4]-(∑{d}[n+1, C(2, #)!]-1)`
-/

namespace A161911.P10830688064251086174
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (n + 1) : ℚ) / 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (((∑ d ∈ Nat.divisors (f2 n), Nat.factorial (Nat.choose 2 d) : ℕ) : ℤ) - 1 : ℚ)

end

end A161911.P10830688064251086174

namespace A161911

/-- `Δ[A001749(n+1)/4]-(∑{d}[n+1, C(2, #)!]-1)` -/
def P10830688064251086174.Spec : Prop :=
  ∀ n, P10830688064251086174.a n = (A161911 (n + 1) : ℚ)

end A161911

/-! ## A161911.P16071023571567401341

`Δ[Δ[A007504(n)]-A006218(n)]`
-/

namespace A161911.P16071023571567401341
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161911.P16071023571567401341

namespace A161911

/-- `Δ[Δ[A007504(n)]-A006218(n)]` -/
def P16071023571567401341.Spec : Prop :=
  ∀ n, P16071023571567401341.a n = A161911 (n + 1)

end A161911

/-! ## A161911.P798736978562140867

`Δ[Δ[A007504(n)]-A054519(n)]`
-/

namespace A161911.P798736978562140867
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161911.P798736978562140867

namespace A161911

/-- `Δ[Δ[A007504(n)]-A054519(n)]` -/
def P798736978562140867.Spec : Prop :=
  ∀ n, P798736978562140867.a n = A161911 (n + 1)

end A161911

/-! ## A161911.P10758721922456629309

`A001223(n+1)-Δ[A006218(n)]`
-/

namespace A161911.P10758721922456629309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) - (f1 (n + 1) - f1 n)

end

end A161911.P10758721922456629309

namespace A161911

/-- `A001223(n+1)-Δ[A006218(n)]` -/
def P10758721922456629309.Spec : Prop :=
  ∀ n, P10758721922456629309.a n = A161911 (n + 1)

end A161911

/-! ## A161911.P4329865552929326212

`A001223(n+1)-Δ[A054519(n)]`
-/

namespace A161911.P4329865552929326212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) - (f1 (n + 1) - f1 n)

end

end A161911.P4329865552929326212

namespace A161911

/-- `A001223(n+1)-Δ[A054519(n)]` -/
def P4329865552929326212.Spec : Prop :=
  ∀ n, P4329865552929326212.a n = A161911 (n + 1)

end A161911

/-! ## A161911.P17603041714597905677

`A123128(n+1)-A062249(n+1)`
-/

namespace A161911.P17603041714597905677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123128 (n + 1) - A062249 (n + 1)

end

end A161911.P17603041714597905677

namespace A161911

/-- `A123128(n+1)-A062249(n+1)` -/
def P17603041714597905677.Spec : Prop :=
  ∀ n, P17603041714597905677.a n = A161911 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17603041714597905677.correct : P17603041714597905677.Spec := by
  intro n
  simp only [A161911, Nat.add_sub_cancel, A161911.P17603041714597905677.a, A161911.P18164703308584755265.a, A000005, A000005.P16091521709108585461.a, A001223, A001223.P5034056745985311719.a, A062249, A062249.P5473932307129171226.a, A123128, A123128.P14620295915267660605.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161911

/-! ## A161911.P14905243887608892440

`A062968(n+1)-A147965(n+1)`
-/

namespace A161911.P14905243887608892440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062968 (n + 1) - A147965 (n + 1)

end

end A161911.P14905243887608892440

namespace A161911

/-- `A062968(n+1)-A147965(n+1)` -/
def P14905243887608892440.Spec : Prop :=
  ∀ n, P14905243887608892440.a n = A161911 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14905243887608892440.correct : P14905243887608892440.Spec := by
  intro n
  simp only [A161911, Nat.add_sub_cancel, A161911.P14905243887608892440.a, A161911.P18164703308584755265.a, A000005, A000005.P16091521709108585461.a, A001223, A001223.P5034056745985311719.a, A062968, A062968.P12745258028289340812.a, A147965, A147965.P3324423489024112170.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A046933, A046933.P9479947770746769512.a, A049820, A049820.P9428372222244335888.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161911

/-! ## A161911.P11231758285233808999

`A152992(n+1)-A064677(n+1)`
-/

namespace A161911.P11231758285233808999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152992 (n + 1) - A064677 (n + 1)

end

end A161911.P11231758285233808999

namespace A161911

/-- `A152992(n+1)-A064677(n+1)` -/
def P11231758285233808999.Spec : Prop :=
  ∀ n, P11231758285233808999.a n = A161911 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11231758285233808999.correct : P11231758285233808999.Spec := by
  intro n
  simp only [A161911, Nat.add_sub_cancel, A161911.P11231758285233808999.a, A161911.P18164703308584755265.a, A000005, A000005.P16091521709108585461.a, A001223, A001223.P5034056745985311719.a, A064677, A064677.P11965832955358896959.a, A152992, A152992.P10206136984884417694.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A065608, A065608.P12445239359989980431.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161911

/-! ## A161911.P10259532719943743232

`A147966(n+1)-A158907(n+1)`
-/

namespace A161911.P10259532719943743232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147966 (n + 1) - A158907 (n + 1)

end

end A161911.P10259532719943743232

namespace A161911

/-- `A147966(n+1)-A158907(n+1)` -/
def P10259532719943743232.Spec : Prop :=
  ∀ n, P10259532719943743232.a n = A161911 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10259532719943743232.correct : P10259532719943743232.Spec := by
  intro n
  simp only [A161911, Nat.add_sub_cancel, A161911.P10259532719943743232.a, A161911.P18164703308584755265.a, A000005, A000005.P16091521709108585461.a, A001223, A001223.P5034056745985311719.a, A147966, A147966.P17845740115898667296.a, A158907, A158907.P7286143353781437512.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161911

/-! ## A161911.P18309941106673203537

`A046933(n+1)+1-A000005(n+1)`
-/

namespace A161911.P18309941106673203537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046933 (n + 1) + (1 - A000005 (n + 1))

end

end A161911.P18309941106673203537

namespace A161911

/-- `A046933(n+1)+1-A000005(n+1)` -/
def P18309941106673203537.Spec : Prop :=
  ∀ n, P18309941106673203537.a n = A161911 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18309941106673203537.correct : P18309941106673203537.Spec := by
  intro n
  simp only [A161911, Nat.add_sub_cancel, A161911.P18309941106673203537.a, A161911.P18164703308584755265.a, A000005, A000005.P16091521709108585461.a, A001223, A001223.P5034056745985311719.a, A046933, A046933.P9479947770746769512.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161911

/-! ## A161911.P14586148825148946600

`A001223(n+1)+1-A334954(n+1)`
-/

namespace A161911.P14586148825148946600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) + (1 - A334954 (n + 1))

end

end A161911.P14586148825148946600

namespace A161911

/-- `A001223(n+1)+1-A334954(n+1)` -/
def P14586148825148946600.Spec : Prop :=
  ∀ n, P14586148825148946600.a n = A161911 (n + 1)

end A161911

/-! ## A161911.P1463134886126403180

`A001223(n+1)-A062011(n+1)/2`
-/

namespace A161911.P1463134886126403180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001223 (n + 1) : ℚ) - (A062011 (n + 1) : ℚ) / 2

end

end A161911.P1463134886126403180

namespace A161911

/-- `A001223(n+1)-A062011(n+1)/2` -/
def P1463134886126403180.Spec : Prop :=
  ∀ n, P1463134886126403180.a n = (A161911 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1463134886126403180.correct : P1463134886126403180.Spec := by
  intro n
  simp only [A161911, Nat.add_sub_cancel, A161911.P1463134886126403180.a, A161911.P18164703308584755265.a, A000005, A000005.P16091521709108585461.a, A001223, A001223.P5034056745985311719.a, A062011, A062011.P17525320077853469406.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161911

/-! ## A161911.P12244895276143304254

`A001223(n+1)+A006218(n)-A006218(n+1)`
-/

namespace A161911.P12244895276143304254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) + (A006218 n - A006218 (n + 1))

end

end A161911.P12244895276143304254

namespace A161911

/-- `A001223(n+1)+A006218(n)-A006218(n+1)` -/
def P12244895276143304254.Spec : Prop :=
  ∀ n, P12244895276143304254.a n = A161911 (n + 1)

end A161911

/-! ## A161911.P1928818229316581290

`A065091(n+1)-(A000040(n+1)+A000005(n+1))`
-/

namespace A161911.P1928818229316581290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) - (A000040 (n + 1) + A000005 (n + 1))

end

end A161911.P1928818229316581290

namespace A161911

/-- `A065091(n+1)-(A000040(n+1)+A000005(n+1))` -/
def P1928818229316581290.Spec : Prop :=
  ∀ n, P1928818229316581290.a n = A161911 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1928818229316581290.correct : P1928818229316581290.Spec := by
  intro n
  simp only [A161911, Nat.add_sub_cancel, A161911.P1928818229316581290.a, A161911.P18164703308584755265.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A065091, A065091.P6971844946592549357.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161911

/-! ## A161911.P16513881401220674995

`Δ[A161912(n)]`
-/

namespace A161911.P16513881401220674995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161912 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161911.P16513881401220674995

namespace A161911

/-- `Δ[A161912(n)]` -/
def P16513881401220674995.Spec : Prop :=
  ∀ n, P16513881401220674995.a n = A161911 (n + 1)

end A161911

/-! ## A161911.P10477933721092137680

`Δ[A000040(n+1)-∑[∏{e}[n, 1+#]]]`
-/

namespace A161911.P10477933721092137680
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (1 + Nat.factorization (f3 n) p)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161911.P10477933721092137680

namespace A161911

/-- `Δ[A000040(n+1)-∑[∏{e}[n, 1+#]]]` -/
def P10477933721092137680.Spec : Prop :=
  ∀ n, P10477933721092137680.a n = A161911 (n + 1)

end A161911

/-! ## A161911.P14610525746776891631

`Δ[A008864(1+n)-∑[∏{e}[n, #+1]]]`
-/

namespace A161911.P14610525746776891631
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (1 + n) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161911.P14610525746776891631

namespace A161911

/-- `Δ[A008864(1+n)-∑[∏{e}[n, #+1]]]` -/
def P14610525746776891631.Spec : Prop :=
  ∀ n, P14610525746776891631.a n = A161911 (n + 1)

end A161911

/-! ## A161911.P7210501032972457703

`Δ[A006093(n+1)]-∏{e}[n+1, #+1]`
-/

namespace A161911.P7210501032972457703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ)

end

end A161911.P7210501032972457703

namespace A161911

/-- `Δ[A006093(n+1)]-∏{e}[n+1, #+1]` -/
def P7210501032972457703.Spec : Prop :=
  ∀ n, P7210501032972457703.a n = A161911 (n + 1)

end A161911

/-!
# A161912: a(n) = A040976(n+1) - A006218(n).

The programs for A161912, the canonical program `A161912.P2457371058280528067` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161912 has offset 0).

The definition of A161912 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A040976(n+1)-A006218(n)` (program `A161912.P2457371058280528067`, by `A161912.P2457371058280528067.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161912.P2457371058280528067

`A040976(n+1)-A006218(n)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A161912

/-- `A040976(n+1)-A006218(n)` -/
def P2457371058280528067.Spec : Prop :=
  ∀ n, P2457371058280528067.a n = A161912 n

theorem P2457371058280528067.correct : P2457371058280528067.Spec := by
  intro n
  simp only [A161912]

end A161912

/-! ## A161912.P15004507274609937676

`A161911(n)+a(n-1)` with `a(0)=0`
-/

namespace A161912.P15004507274609937676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A161911 n + a (n - 1)

end

end A161912.P15004507274609937676

namespace A161912

/-- `A161911(n)+a(n-1)` -/
def P15004507274609937676.Spec : Prop :=
  ∀ n, P15004507274609937676.a n = A161912 n

end A161912

/-! ## A161912.P16979944157189924865

`∑[A161911(row(3+C(n+1, 2)))]`
-/

namespace A161912.P16979944157189924865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161911 (SequenceMachineLib.triRow (3 + Nat.choose (n + 1) 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161912.P16979944157189924865

namespace A161912

/-- `∑[A161911(row(3+C(n+1, 2)))]` -/
def P16979944157189924865.Spec : Prop :=
  ∀ n, P16979944157189924865.a n = A161912 n

end A161912

/-! ## A161912.P4831225558113629206

`A000040(n+1)-(∑[∏{e}[n, 1+#]]+1)`
-/

namespace A161912.P4831225558113629206
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (1 + Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ)

end

end A161912.P4831225558113629206

namespace A161912

/-- `A000040(n+1)-(∑[∏{e}[n, 1+#]]+1)` -/
def P4831225558113629206.Spec : Prop :=
  ∀ n, P4831225558113629206.a n = A161912 n

end A161912

/-! ## A161912.P8927604409099963345

`∑[A161911(A028310(n))]`
-/

namespace A161912.P8927604409099963345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161911 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161912.P8927604409099963345

namespace A161912

/-- `∑[A161911(A028310(n))]` -/
def P8927604409099963345.Spec : Prop :=
  ∀ n, P8927604409099963345.a n = A161912 n

end A161912

/-! ## A161912.P7350793317861816591

`A162197(n)+A061358(n)`
-/

namespace A161912.P7350793317861816591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162197 n + A061358 n

end

end A161912.P7350793317861816591

namespace A161912

/-- `A162197(n)+A061358(n)` -/
def P7350793317861816591.Spec : Prop :=
  ∀ n, P7350793317861816591.a n = A161912 n

/-- Found by the tactic `unfold_references`. -/
theorem P7350793317861816591.correct : P7350793317861816591.Spec := by
  intro n
  simp only [A161912, Nat.add_sub_cancel, A161912.P7350793317861816591.a, A161912.P2457371058280528067.a, A006218, A006218.P9218434490128439557.a, A040976, A040976.P11599754272797435513.a, A061358, A061358.P17459104721166670744.f1, A061358.P17459104721166670744.a, A162197, A162197.P797128533422981654.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161912

/-! ## A161912.P13228108509915767001

`A006093(n+1)-A054519(n)`
-/

namespace A161912.P13228108509915767001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A054519 n

end

end A161912.P13228108509915767001

namespace A161912

/-- `A006093(n+1)-A054519(n)` -/
def P13228108509915767001.Spec : Prop :=
  ∀ n, P13228108509915767001.a n = A161912 n

/-- Found by the tactic `unfold_references`. -/
theorem P13228108509915767001.correct : P13228108509915767001.Spec := by
  intro n
  simp only [A161912, Nat.add_sub_cancel, A161912.P13228108509915767001.a, A161912.P2457371058280528067.a, A006093, A006093.P2906174024863549003.a, A006218, A006218.P9218434490128439557.a, A040976, A040976.P11599754272797435513.a, A054519, A054519.P3292618312068876157.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161912

/-! ## A161912.P10144783572703398800

`A039915(n+1)%A054519(n)`
-/

namespace A161912.P10144783572703398800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A039915 (n + 1)) (A054519 n)

end

end A161912.P10144783572703398800

namespace A161912

/-- `A039915(n+1)%A054519(n)` -/
def P10144783572703398800.Spec : Prop :=
  ∀ n, P10144783572703398800.a n = A161912 n

end A161912

/-! ## A161912.P17301223906513445717

`Δ[A007504(n)]-(A054519(n)+1)`
-/

namespace A161912.P17301223906513445717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A054519 n + 1)

end

end A161912.P17301223906513445717

namespace A161912

/-- `Δ[A007504(n)]-(A054519(n)+1)` -/
def P17301223906513445717.Spec : Prop :=
  ∀ n, P17301223906513445717.a n = A161912 n

end A161912

/-! ## A161912.P6623196576647071475

`A006093(n+1)-(A006218(n)+1)`
-/

namespace A161912.P6623196576647071475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - (A006218 n + 1)

end

end A161912.P6623196576647071475

namespace A161912

/-- `A006093(n+1)-(A006218(n)+1)` -/
def P6623196576647071475.Spec : Prop :=
  ∀ n, P6623196576647071475.a n = A161912 n

/-- Found by the tactic `unfold_references`. -/
theorem P6623196576647071475.correct : P6623196576647071475.Spec := by
  intro n
  simp only [A161912, Nat.add_sub_cancel, A161912.P6623196576647071475.a, A161912.P2457371058280528067.a, A006093, A006093.P2906174024863549003.a, A006218, A006218.P9218434490128439557.a, A040976, A040976.P11599754272797435513.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161912

/-! ## A161912.P4612487316205584494

`A000040(n+1)-(A054519(n)+1)`
-/

namespace A161912.P4612487316205584494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - (A054519 n + 1)

end

end A161912.P4612487316205584494

namespace A161912

/-- `A000040(n+1)-(A054519(n)+1)` -/
def P4612487316205584494.Spec : Prop :=
  ∀ n, P4612487316205584494.a n = A161912 n

/-- Found by the tactic `unfold_references`. -/
theorem P4612487316205584494.correct : P4612487316205584494.Spec := by
  intro n
  simp only [A161912, Nat.add_sub_cancel, A161912.P4612487316205584494.a, A161912.P2457371058280528067.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006218, A006218.P9218434490128439557.a, A040976, A040976.P11599754272797435513.a, A054519, A054519.P3292618312068876157.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161912

/-! ## A161912.P1668281096028537036

`A040976(n+1)+1-A054519(n)`
-/

namespace A161912.P1668281096028537036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) + (1 - A054519 n)

end

end A161912.P1668281096028537036

namespace A161912

/-- `A040976(n+1)+1-A054519(n)` -/
def P1668281096028537036.Spec : Prop :=
  ∀ n, P1668281096028537036.a n = A161912 n

/-- Found by the tactic `unfold_references`. -/
theorem P1668281096028537036.correct : P1668281096028537036.Spec := by
  intro n
  simp only [A161912, Nat.add_sub_cancel, A161912.P1668281096028537036.a, A161912.P2457371058280528067.a, A006218, A006218.P9218434490128439557.a, A040976, A040976.P11599754272797435513.a, A054519, A054519.P3292618312068876157.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161912

/-! ## A161912.P1293473629830676530

`A000040(n+1)-(A006218(n)+2)`
-/

namespace A161912.P1293473629830676530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - (A006218 n + 2)

end

end A161912.P1293473629830676530

namespace A161912

/-- `A000040(n+1)-(A006218(n)+2)` -/
def P1293473629830676530.Spec : Prop :=
  ∀ n, P1293473629830676530.a n = A161912 n

/-- Found by the tactic `unfold_references`. -/
theorem P1293473629830676530.correct : P1293473629830676530.Spec := by
  intro n
  simp only [A161912, Nat.add_sub_cancel, A161912.P1293473629830676530.a, A161912.P2457371058280528067.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006218, A006218.P9218434490128439557.a, A040976, A040976.P11599754272797435513.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161912

/-! ## A161912.P17940976324543499509

`∑[A161911(n+1)]-A161911(n+1)`
-/

namespace A161912.P17940976324543499509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161911 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A161911 (n + 1)

end

end A161912.P17940976324543499509

namespace A161912

/-- `∑[A161911(n+1)]-A161911(n+1)` -/
def P17940976324543499509.Spec : Prop :=
  ∀ n, P17940976324543499509.a n = A161912 n

end A161912

/-! ## A161912.P445950495431805820

`A000040(n+1)%∑[A000005(C(2, n)+n)]`
-/

namespace A161912.P445950495431805820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Nat.choose 2 n + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A161912.P445950495431805820

namespace A161912

/-- `A000040(n+1)%∑[A000005(C(2, n)+n)]` -/
def P445950495431805820.Spec : Prop :=
  ∀ n, P445950495431805820.a n = A161912 n

end A161912

/-! ## A161912.P11677791173808044403

`A000040(n+1)-∑[A000005(abs(1-n)+1)]`
-/

namespace A161912.P11677791173808044403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161912.P11677791173808044403

namespace A161912

/-- `A000040(n+1)-∑[A000005(abs(1-n)+1)]` -/
def P11677791173808044403.Spec : Prop :=
  ∀ n, P11677791173808044403.a n = A161912 n

end A161912

/-! ## A161912.P13431600646721950731

`A006218(n+1)+A052511(n+1)-A054519(n)`
-/

namespace A161912.P13431600646721950731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (n + 1) + (A052511 (n + 1) - A054519 n)

end

end A161912.P13431600646721950731

namespace A161912

/-- `A006218(n+1)+A052511(n+1)-A054519(n)` -/
def P13431600646721950731.Spec : Prop :=
  ∀ n, P13431600646721950731.a n = A161912 n

/-- Found by the tactic `unfold_references`. -/
theorem P13431600646721950731.correct : P13431600646721950731.Spec := by
  intro n
  simp only [A161912, Nat.add_sub_cancel, A161912.P13431600646721950731.a, A161912.P2457371058280528067.a, A006218, A006218.P9218434490128439557.a, A040976, A040976.P11599754272797435513.a, A052511, A052511.P3876828905905718149.a, A054519, A054519.P3292618312068876157.a, A000005, A000005.P16091521709108585461.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161912

/-! ## A161912.P8463122534241860189

`A000005(n+1)+A040976(n+1)-∑[A000005(n+1)]`
-/

namespace A161912.P8463122534241860189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A040976 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A161912.P8463122534241860189

namespace A161912

/-- `A000005(n+1)+A040976(n+1)-∑[A000005(n+1)]` -/
def P8463122534241860189.Spec : Prop :=
  ∀ n, P8463122534241860189.a n = A161912 n

end A161912

/-! ## A161912.P12835705742521507176

`record[A000010(n+1)]-∑[∏{e}[n, #+1]]`
-/

namespace A161912.P12835705742521507176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A161912.P12835705742521507176

namespace A161912

/-- `record[A000010(n+1)]-∑[∏{e}[n, #+1]]` -/
def P12835705742521507176.Spec : Prop :=
  ∀ n, P12835705742521507176.a n = A161912 n

end A161912

/-! ## A161912.P13843687810461383217

`record[A000010(n+2)]%∑[∏{e}[n, #+1]]`
-/

namespace A161912.P13843687810461383217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A161912.P13843687810461383217

namespace A161912

/-- `record[A000010(n+2)]%∑[∏{e}[n, #+1]]` -/
def P13843687810461383217.Spec : Prop :=
  ∀ n, P13843687810461383217.a n = A161912 n

end A161912

/-!
# A161913: Numbers k such that A001223(k) <> A000005(k).

The programs for A161913, the canonical program `A161913.P12888277025406395329` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161913 has offset 1).

The definition of A161913 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161913.P12888277025406395329

`comp[A068526(1+n)-1]+1`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A161913

/-- `comp[A068526(1+n)-1]+1` -/
def P12888277025406395329.Spec : Prop :=
  ∀ n, (P12888277025406395329.a n : ℤ) = A161913 (n + 1)

theorem P12888277025406395329.correct : P12888277025406395329.Spec := by
  intro n
  simp only [A161913, Nat.add_sub_cancel]

end A161913

/-! ## A161913.P15947767958621063555

`∪[A162188(n+1), A162189(n+1)]`
-/

namespace A161913.P15947767958621063555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162188 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162189 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161913.P15947767958621063555

namespace A161913

/-- `∪[A162188(n+1), A162189(n+1)]` -/
def P15947767958621063555.Spec : Prop :=
  ∀ n, (P15947767958621063555.a n : ℤ) = A161913 (n + 1)

end A161913

/-! ## A161913.P4025495042866758775

`∑[runs[A161912(n)]]`
-/

namespace A161913.P4025495042866758775
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161912 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161913.P4025495042866758775

namespace A161913

/-- `∑[runs[A161912(n)]]` -/
def P4025495042866758775.Spec : Prop :=
  ∀ n, (P4025495042866758775.a n : ℤ) = A161913 (n + 1)

end A161913

/-! ## A161913.P7150291632027685765

`runs[A161912(n+1)]+a(n-1)` with `a(0)=4`
-/

namespace A161913.P7150291632027685765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161912 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + a (n - 1)

end

end A161913.P7150291632027685765

namespace A161913

/-- `runs[A161912(n+1)]+a(n-1)` -/
def P7150291632027685765.Spec : Prop :=
  ∀ n, (P7150291632027685765.a n : ℤ) = A161913 (n + 1)

end A161913

/-! ## A161913.P9693418539827902374

`eq[char[A068526(n+1)], A000007(n)]`
-/

namespace A161913.P9693418539827902374
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068526 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A161913.P9693418539827902374

namespace A161913

/-- `eq[char[A068526(n+1)], A000007(n)]` -/
def P9693418539827902374.Spec : Prop :=
  ∀ n, (P9693418539827902374.a n : ℤ) = A161913 (n + 1)

end A161913

/-! ## A161913.P15590560115784777172

`eq[char[A068526(n+1)], A000038(n)]`
-/

namespace A161913.P15590560115784777172
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068526 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A161913.P15590560115784777172

namespace A161913

/-- `eq[char[A068526(n+1)], A000038(n)]` -/
def P15590560115784777172.Spec : Prop :=
  ∀ n, (P15590560115784777172.a n : ℤ) = A161913 (n + 1)

end A161913

/-! ## A161913.P7992734001973173545

`eq[A113679(n)+2, char[A068526(n+1)]]`
-/

namespace A161913.P7992734001973173545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113679 n + 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068526 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A161913.P7992734001973173545

namespace A161913

/-- `eq[A113679(n)+2, char[A068526(n+1)]]` -/
def P7992734001973173545.Spec : Prop :=
  ∀ n, (P7992734001973173545.a n : ℤ) = A161913 (n + 1)

end A161913

/-! ## A161913.P15686641538106059621

`eq[n, A028310(n)-char[A068526(n+1)]]`
-/

namespace A161913.P15686641538106059621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068526 (n + 1)

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161913.P15686641538106059621

namespace A161913

/-- `eq[n, A028310(n)-char[A068526(n+1)]]` -/
def P15686641538106059621.Spec : Prop :=
  ∀ n, (P15686641538106059621.a n : ℤ) = A161913 (n + 1)

end A161913

/-! ## A161913.P4539215643884673171

`eq[char[A068526(n+1)], A151933(n)]`
-/

namespace A161913.P4539215643884673171
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068526 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A161913.P4539215643884673171

namespace A161913

/-- `eq[char[A068526(n+1)], A151933(n)]` -/
def P4539215643884673171.Spec : Prop :=
  ∀ n, (P4539215643884673171.a n : ℤ) = A161913 (n + 1)

end A161913

/-!
# A161914: Gaps between the nontrivial zeros of Riemann zeta function, rounded to nearest integers, with a(1)=14.

The programs for A161914, there is no canonical definition to state claims against.
-/

/-! ## A161914.P9577071504515904012

`A162774(n+1)-Δ[A162781(C(2, n)+n)]`
-/

namespace A161914.P9577071504515904012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162781 (Nat.choose 2 n + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162774 (n + 1) - (f1 (n + 1) - f1 n)

end

end A161914.P9577071504515904012

/-! ## A161914.P8981057843757907759

`A162774(n+1)-Δ[A162781(abs(1-n)+1)]`
-/

namespace A161914.P8981057843757907759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162781 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162774 (n + 1) - (f1 (n + 1) - f1 n)

end

end A161914.P8981057843757907759

/-! ## A161914.P147664455285016239

`A162774(n+1)-Δ[A162781(A028310(n))]%3`
-/

namespace A161914.P147664455285016239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162781 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162774 (n + 1) - Int.tmod (f1 (n + 1) - f1 n) 3

end

end A161914.P147664455285016239

/-! ## A161914.P11406230563331499363

`A162774(n+1)+A162781(A028310(n))-A162781(n+1)`
-/

namespace A161914.P11406230563331499363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162774 (n + 1) + (A162781 (A028310 n).toNat - A162781 (n + 1))

end

end A161914.P11406230563331499363

/-! ## A161914.P12056750840120890047

`A162774(n+1)+A162781(A233583(n+1))-A162781(n+1)`
-/

namespace A161914.P12056750840120890047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162774 (n + 1) + (A162781 (A233583 (n + 1)).toNat - A162781 (n + 1))

end

end A161914.P12056750840120890047

/-! ## A161914.P12479057697400276342

`A162774(n+1)-A162782(n+1)`
-/

namespace A161914.P12479057697400276342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162774 (n + 1) - A162782 (n + 1)

end

end A161914.P12479057697400276342

/-! ## A161914.P316814590356707399

`Δ[A000040(n+1)%2*A162780(A000038(n)+n)]`
-/

namespace A161914.P316814590356707399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 * A162780 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161914.P316814590356707399

/-!
# A161915: Digital root of Ramanujan primes (A104272).

The programs for A161915, there is no canonical definition to state claims against.
-/

/-! ## A161915.P15977590954817670846

`dr(A104272(1+n))`
-/

namespace A161915.P15977590954817670846
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A104272 (1 + n))

end

end A161915.P15977590954817670846

/-! ## A161915.P4368159550536839646

`A104272(n+1)%9`
-/

namespace A161915.P4368159550536839646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104272 (n + 1)) 9

end

end A161915.P4368159550536839646

/-! ## A161915.P1545958614728287309

`dr(A182873(n)+a(n-1))` with `a(0)=2`
-/

namespace A161915.P1545958614728287309
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.digitalRoot (A182873 n + (a (n - 1) : ℤ))

end

end A161915.P1545958614728287309

/-! ## A161915.P3156712294853509795

`dr(A233739(n+1)+A000040(2*(n+1)))`
-/

namespace A161915.P3156712294853509795
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A233739 (n + 1) + A000040 (2 * (n + 1)))

end

end A161915.P3156712294853509795

/-! ## A161915.P15585636763449132416

`A038194(A179196(n+1))`
-/

namespace A161915.P15585636763449132416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038194 (A179196 (n + 1)).toNat

end

end A161915.P15585636763449132416

/-! ## A161915.P11310559740823892732

`dr(A034694(A084139(n)))`
-/

namespace A161915.P11310559740823892732
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A034694 (A084139 n).toNat)

end

end A161915.P11310559740823892732

/-! ## A161915.P8138329415194674257

`dr(A047268(A084139(n)+1))`
-/

namespace A161915.P8138329415194674257
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A047268 (A084139 n + 1).toNat)

end

end A161915.P8138329415194674257

/-! ## A161915.P8599066108167466597

`A010878(A104272(n+1))`
-/

namespace A161915.P8599066108167466597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010878 (A104272 (n + 1)).toNat

end

end A161915.P8599066108167466597

/-! ## A161915.P3059196657674194746

`dr(A064989(A168425(n+1)))`
-/

namespace A161915.P3059196657674194746
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A064989 (A168425 (n + 1)).toNat)

end

end A161915.P3059196657674194746

/-! ## A161915.P16901450792085085368

`A014963(A233739(n+1)+A000040(2*(n+1)))%9`
-/

namespace A161915.P16901450792085085368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014963 (A233739 (n + 1) + A000040 (2 * (n + 1))).toNat) 9

end

end A161915.P16901450792085085368

/-! ## A161915.P17814937572881066213

`dr(A380277(∑[n+1]))`
-/

namespace A161915.P17814937572881066213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A380277 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A161915.P17814937572881066213

/-!
# A161916: The smallest k > 0 such that A010060(n+k)=A010060(n).

The programs for A161916, the canonical program `A161916.P11803186910963593220` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161916 has offset 0).

The definition of A161916 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161916.P11803186910963593220

`dr(or(38, Δ[val(n+1, 2)]))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161916

/-- `dr(or(38, Δ[val(n+1, 2)]))` -/
def P11803186910963593220.Spec : Prop :=
  ∀ n, (P11803186910963593220.a n : ℤ) = A161916 n

theorem P11803186910963593220.correct : P11803186910963593220.Spec := by
  intro n
  simp only [A161916]

end A161916

/-! ## A161916.P10505133616698492731

`Δ[val(1+n, 2)%2]+2`
-/

namespace A161916.P10505133616698492731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + n) 2 % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + 2

end

end A161916.P10505133616698492731

namespace A161916

/-- `Δ[val(1+n, 2)%2]+2` -/
def P10505133616698492731.Spec : Prop :=
  ∀ n, P10505133616698492731.a n = A161916 n

end A161916

/-! ## A161916.P15475529820150483186

`2-Δ[gcd(2, val(n+1, 2))]`
-/

namespace A161916.P15475529820150483186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (SequenceMachineLib.valuation (n + 1) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A161916.P15475529820150483186

namespace A161916

/-- `2-Δ[gcd(2, val(n+1, 2))]` -/
def P15475529820150483186.Spec : Prop :=
  ∀ n, P15475529820150483186.a n = A161916 n

end A161916

/-! ## A161916.P16210860949664940065

`Δ[and(1, val(n+1, 2))]+2`
-/

namespace A161916.P16210860949664940065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.valuation (n + 1) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + 2

end

end A161916.P16210860949664940065

namespace A161916

/-- `Δ[and(1, val(n+1, 2))]+2` -/
def P16210860949664940065.Spec : Prop :=
  ∀ n, P16210860949664940065.a n = A161916 n

end A161916

/-! ## A161916.P2433426213673238808

`Δ[or(6, val(n+1, 2))]+2`
-/

namespace A161916.P2433426213673238808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 6 (SequenceMachineLib.valuation (n + 1) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + 2

end

end A161916.P2433426213673238808

namespace A161916

/-- `Δ[or(6, val(n+1, 2))]+2` -/
def P2433426213673238808.Spec : Prop :=
  ∀ n, P2433426213673238808.a n = A161916 n

end A161916

/-! ## A161916.P15770392898120728087

`2-Δ[xor(n, n+1)%3]`
-/

namespace A161916.P15770392898120728087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 1) % 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A161916.P15770392898120728087

namespace A161916

/-- `2-Δ[xor(n, n+1)%3]` -/
def P15770392898120728087.Spec : Prop :=
  ∀ n, P15770392898120728087.a n = A161916 n

end A161916

/-! ## A161916.P17786015923728976545

`Δ[and(n, -(n+2))%3]+2`
-/

namespace A161916.P17786015923728976545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land (n : ℤ) (-(n + 2 : ℤ))) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A161916.P17786015923728976545

namespace A161916

/-- `Δ[and(n, -(n+2))%3]+2` -/
def P17786015923728976545.Spec : Prop :=
  ∀ n, P17786015923728976545.a n = A161916 n

end A161916

/-! ## A161916.P12043804459299636884

`Δ[(n-and(n, n+1))%3]+2`
-/

namespace A161916.P12043804459299636884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - (Nat.land n (n + 1) : ℤ)) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A161916.P12043804459299636884

namespace A161916

/-- `Δ[(n-and(n, n+1))%3]+2` -/
def P12043804459299636884.Spec : Prop :=
  ∀ n, P12043804459299636884.a n = A161916 n

end A161916

/-! ## A161916.P11948900243326645312

`Δ[or(2*n, log2(and(n+1, -(n+1))))]`
-/

namespace A161916.P11948900243326645312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * n : ℤ) (SequenceMachineLib.roundAway (Real.logb 2 (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℝ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161916.P11948900243326645312

namespace A161916

/-- `Δ[or(2*n, log2(and(n+1, -(n+1))))]` -/
def P11948900243326645312.Spec : Prop :=
  ∀ n, P11948900243326645312.a n = A161916 n

end A161916

/-! ## A161916.P8439200387049907855

`runs[A374355(n)]`
-/

namespace A161916.P8439200387049907855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374355 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A161916.P8439200387049907855

namespace A161916

/-- `runs[A374355(n)]` -/
def P8439200387049907855.Spec : Prop :=
  ∀ n, (P8439200387049907855.a n : ℤ) = A161916 n

end A161916

/-! ## A161916.P13346440529027782900

`Δ[A160217(n+1)]`
-/

namespace A161916.P13346440529027782900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161916.P13346440529027782900

namespace A161916

/-- `Δ[A160217(n+1)]` -/
def P13346440529027782900.Spec : Prop :=
  ∀ n, P13346440529027782900.a n = A161916 n

end A161916

/-! ## A161916.P3317333921920091992

`Δ[A096268(n)]+2`
-/

namespace A161916.P3317333921920091992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A161916.P3317333921920091992

namespace A161916

/-- `Δ[A096268(n)]+2` -/
def P3317333921920091992.Spec : Prop :=
  ∀ n, P3317333921920091992.a n = A161916 n

end A161916

/-! ## A161916.P13125966162869225545

`runs[n-A101669(n)]`
-/

namespace A161916.P13125966162869225545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A101669 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A161916.P13125966162869225545

namespace A161916

/-- `runs[n-A101669(n)]` -/
def P13125966162869225545.Spec : Prop :=
  ∀ n, (P13125966162869225545.a n : ℤ) = A161916 n

end A161916

/-! ## A161916.P12615379481951414488

`3-A091297(n+1)`
-/

namespace A161916.P12615379481951414488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A091297 (n + 1)

end

end A161916.P12615379481951414488

namespace A161916

/-- `3-A091297(n+1)` -/
def P12615379481951414488.Spec : Prop :=
  ∀ n, P12615379481951414488.a n = A161916 n

end A161916

/-! ## A161916.P3409681107206992053

`A249032(n+1)-3`
-/

namespace A161916.P3409681107206992053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249032 (n + 1) - 3

end

end A161916.P3409681107206992053

namespace A161916

/-- `A249032(n+1)-3` -/
def P3409681107206992053.Spec : Prop :=
  ∀ n, P3409681107206992053.a n = A161916 n

end A161916

/-! ## A161916.P11727328252694300212

`abs(Δ[A029884(2*n)])`
-/

namespace A161916.P11727328252694300212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029884 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A161916.P11727328252694300212

namespace A161916

/-- `abs(Δ[A029884(2*n)])` -/
def P11727328252694300212.Spec : Prop :=
  ∀ n, P11727328252694300212.a n = A161916 n

end A161916

/-! ## A161916.P741682023142888081

`Δ[Δ[A123087(n)]]+2`
-/

namespace A161916.P741682023142888081
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123087 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A161916.P741682023142888081

namespace A161916

/-- `Δ[Δ[A123087(n)]]+2` -/
def P741682023142888081.Spec : Prop :=
  ∀ n, P741682023142888081.a n = A161916 n

end A161916

/-! ## A161916.P13824040285717989624

`Δ[Δ[A197911(n)]]+2`
-/

namespace A161916.P13824040285717989624
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197911 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A161916.P13824040285717989624

namespace A161916

/-- `Δ[Δ[A197911(n)]]+2` -/
def P13824040285717989624.Spec : Prop :=
  ∀ n, P13824040285717989624.a n = A161916 n

end A161916

/-!
# A161918: Numbers n such that the sum of the divisors minus the sum of the prime factors (counted with multiplicity) is equal to n+1.

The programs for A161918, the canonical program `A161918.P17534431257680054511` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161918 has offset 1).

The definition of A161918 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9990 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161918.P1930319806339499038

`eq[1, floor(A051709(n+1)/2)]+1`
-/

namespace A161918.P1930319806339499038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A051709 (n + 1) : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A161918.P1930319806339499038

namespace A161918

/-- `eq[1, floor(A051709(n+1)/2)]+1` -/
def P1930319806339499038.Spec : Prop :=
  ∀ n, (P1930319806339499038.a n : ℤ) = A161918 (n + 1)

end A161918

/-! ## A161918.P3337424237412237391

`eq[1, A086665(n+1)-(n+1)]+1`
-/

namespace A161918.P3337424237412237391
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086665 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A161918.P3337424237412237391

namespace A161918

/-- `eq[1, A086665(n+1)-(n+1)]+1` -/
def P3337424237412237391.Spec : Prop :=
  ∀ n, (P3337424237412237391.a n : ℤ) = A161918 (n + 1)

end A161918

/-! ## A161918.P5192052916750380430

`eq[A033273(n+1), A051709(n+1)]+1`
-/

namespace A161918.P5192052916750380430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051709 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A161918.P5192052916750380430

namespace A161918

/-- `eq[A033273(n+1), A051709(n+1)]+1` -/
def P5192052916750380430.Spec : Prop :=
  ∀ n, (P5192052916750380430.a n : ℤ) = A161918 (n + 1)

end A161918

/-! ## A161918.P12902331872837339669

`eq[A001222(n+2), A051709(n+2)]+2`
-/

namespace A161918.P12902331872837339669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051709 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A161918.P12902331872837339669

namespace A161918

/-- `eq[A001222(n+2), A051709(n+2)]+2` -/
def P12902331872837339669.Spec : Prop :=
  ∀ n, (P12902331872837339669.a n : ℤ) = A161918 (n + 1)

end A161918

/-! ## A161918.P17534431257680054511

`filter[A030513(n+1), A353627(#)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A161918

/-- `filter[A030513(n+1), A353627(#)]` -/
def P17534431257680054511.Spec : Prop :=
  ∀ n, P17534431257680054511.a n = A161918 (n + 1)

theorem P17534431257680054511.correct : P17534431257680054511.Spec := by
  intro n
  simp only [A161918, Nat.add_sub_cancel]

end A161918

/-! ## A161918.P16029954426203778824

`filter[A030513(n+1), A353628(#)]`
-/

namespace A161918.P16029954426203778824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353628 (f1 j).toNat = 1) n)

end

end A161918.P16029954426203778824

namespace A161918

/-- `filter[A030513(n+1), A353628(#)]` -/
def P16029954426203778824.Spec : Prop :=
  ∀ n, P16029954426203778824.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P1318103093943575048

`filter[A030513(n+1), A359824(#)]`
-/

namespace A161918.P1318103093943575048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359824 (f1 j).toNat = 1) n)

end

end A161918.P1318103093943575048

namespace A161918

/-- `filter[A030513(n+1), A359824(#)]` -/
def P1318103093943575048.Spec : Prop :=
  ∀ n, P1318103093943575048.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P14357885232303976120

`filter[A030513(n+1), A374128(#)]`
-/

namespace A161918.P14357885232303976120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A161918.P14357885232303976120

namespace A161918

/-- `filter[A030513(n+1), A374128(#)]` -/
def P14357885232303976120.Spec : Prop :=
  ∀ n, P14357885232303976120.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P15242361812275208039

`filter[A007422(n+1), A374128(#)]`
-/

namespace A161918.P15242361812275208039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007422 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A161918.P15242361812275208039

namespace A161918

/-- `filter[A007422(n+1), A374128(#)]` -/
def P15242361812275208039.Spec : Prop :=
  ∀ n, P15242361812275208039.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P15368534119861284090

`filter[A007422(n+2), A353627(#)]`
-/

namespace A161918.P15368534119861284090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007422 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353627 (f1 j).toNat = 1) n)

end

end A161918.P15368534119861284090

namespace A161918

/-- `filter[A007422(n+2), A353627(#)]` -/
def P15368534119861284090.Spec : Prop :=
  ∀ n, P15368534119861284090.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P15552451237740177633

`filter[A007422(n+2), A353628(#)]`
-/

namespace A161918.P15552451237740177633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007422 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353628 (f1 j).toNat = 1) n)

end

end A161918.P15552451237740177633

namespace A161918

/-- `filter[A007422(n+2), A353628(#)]` -/
def P15552451237740177633.Spec : Prop :=
  ∀ n, P15552451237740177633.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P1207591516378948744

`filter[A007422(n+2), A359824(#)]`
-/

namespace A161918.P1207591516378948744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007422 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359824 (f1 j).toNat = 1) n)

end

end A161918.P1207591516378948744

namespace A161918

/-- `filter[A007422(n+2), A359824(#)]` -/
def P1207591516378948744.Spec : Prop :=
  ∀ n, P1207591516378948744.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P11700776900984438541

`filter[A332269(n+1), A374128(#)]`
-/

namespace A161918.P11700776900984438541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A161918.P11700776900984438541

namespace A161918

/-- `filter[A332269(n+1), A374128(#)]` -/
def P11700776900984438541.Spec : Prop :=
  ∀ n, P11700776900984438541.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P10010782894387160247

`filter[A323644(n+2), A353627(#)]`
-/

namespace A161918.P10010782894387160247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323644 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353627 (f1 j).toNat = 1) n)

end

end A161918.P10010782894387160247

namespace A161918

/-- `filter[A323644(n+2), A353627(#)]` -/
def P10010782894387160247.Spec : Prop :=
  ∀ n, P10010782894387160247.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P8179022718668332175

`filter[A323644(n+2), A353628(#)]`
-/

namespace A161918.P8179022718668332175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323644 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353628 (f1 j).toNat = 1) n)

end

end A161918.P8179022718668332175

namespace A161918

/-- `filter[A323644(n+2), A353628(#)]` -/
def P8179022718668332175.Spec : Prop :=
  ∀ n, P8179022718668332175.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P10102097816325861008

`filter[A323644(n+2), A374128(#)]`
-/

namespace A161918.P10102097816325861008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323644 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A161918.P10102097816325861008

namespace A161918

/-- `filter[A323644(n+2), A374128(#)]` -/
def P10102097816325861008.Spec : Prop :=
  ∀ n, P10102097816325861008.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P2098837946779379779

`filter[A346041(n+2), A374128(#)]`
-/

namespace A161918.P2098837946779379779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346041 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A161918.P2098837946779379779

namespace A161918

/-- `filter[A346041(n+2), A374128(#)]` -/
def P2098837946779379779.Spec : Prop :=
  ∀ n, P2098837946779379779.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P9625162180508266924

`filter[A077135(n+1), A181183(#)]`
-/

namespace A161918.P9625162180508266924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077135 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A181183 (f1 j).toNat = 1) n)

end

end A161918.P9625162180508266924

namespace A161918

/-- `filter[A077135(n+1), A181183(#)]` -/
def P9625162180508266924.Spec : Prop :=
  ∀ n, P9625162180508266924.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P5974353087542934154

`filter[A077135(n+1), A262684(#)]`
-/

namespace A161918.P5974353087542934154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077135 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262684 (f1 j).toNat = 1) n)

end

end A161918.P5974353087542934154

namespace A161918

/-- `filter[A077135(n+1), A262684(#)]` -/
def P5974353087542934154.Spec : Prop :=
  ∀ n, P5974353087542934154.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P9565343636551668973

`filter[A077135(n+1), A295316(#)]`
-/

namespace A161918.P9565343636551668973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077135 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295316 (f1 j).toNat = 1) n)

end

end A161918.P9565343636551668973

namespace A161918

/-- `filter[A077135(n+1), A295316(#)]` -/
def P9565343636551668973.Spec : Prop :=
  ∀ n, P9565343636551668973.a n = A161918 (n + 1)

end A161918

/-! ## A161918.P14919345960763763409

`eq[4, ∏{p}[n, 2*n/#²]]`
-/

namespace A161918.P14919345960763763409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (2 * n : ℚ) / (p ^ 2 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A161918.P14919345960763763409

namespace A161918

/-- `eq[4, ∏{p}[n, 2*n/#²]]` -/
def P14919345960763763409.Spec : Prop :=
  ∀ n, (P14919345960763763409.a n : ℤ) = A161918 (n + 1)

end A161918

/-!
# A161919: Permutation of natural numbers: concatenation of subsequences A161924(A000070(k-1)..A026905(k)), k >= 1, each sorted into ascending order.

The programs for A161919, there is no canonical definition to state claims against.
-/

/-! ## A161919.P8255997641957571868

`fo[A166277(n+1)-1]+1`
-/

namespace A161919.P8255997641957571868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166277 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A161919.P8255997641957571868

/-! ## A161919.P938235644441297251

`A267111(∑[A340085(n+1)-A199767(2*n+1)²%3])`
-/

namespace A161919.P938235644441297251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340085 (n + 1) - Int.tmod (A199767 (2 * n + 1) ^ 2) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267111 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A161919.P938235644441297251

/-! ## A161919.P11031924499998924132

`A215366(n+1)-A008836(A229308(3*(n+1)))`
-/

namespace A161919.P11031924499998924132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215366 (n + 1) - A008836 (A229308 (3 * (n + 1))).toNat

end

end A161919.P11031924499998924132

/-!
# A161920: a(n) = A161511(A004760(n)).

The programs for A161920, there is no canonical definition to state claims against.
-/

/-! ## A161920.P3141821821181232690

`ceil(log2(n+1))+A055941(n)+1`
-/

namespace A161920.P3141821821181232690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (n + 1 : ℝ)⌉ + (A055941 n + 1)

end

end A161920.P3141821821181232690

/-! ## A161920.P2590802603950498560

`A161511(2^ceil(log2(n+1))+n)`
-/

namespace A161920.P2590802603950498560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161511 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ) + (n : ℚ))).toNat

end

end A161920.P2590802603950498560

/-! ## A161920.P11397422533051666474

`floor(log2(Δ[n²]*A329369(n)+2))`
-/

namespace A161920.P11397422533051666474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A329369 n + 2).toNat

end

end A161920.P11397422533051666474

/-! ## A161920.P11924637648319522272

`A196048(p?[A209636(n)])`
-/

namespace A161920.P11924637648319522272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209636 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196048 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A161920.P11924637648319522272

/-! ## A161920.P17128161419009030436

`A243503(2*A253565(n))`
-/

namespace A161920.P17128161419009030436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243503 (2 * A253565 n).toNat

end

end A161920.P17128161419009030436

/-! ## A161920.P6779586697876089473

`A070941(n)+A055941(n)`
-/

namespace A161920.P6779586697876089473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070941 n + A055941 n

end

end A161920.P6779586697876089473

/-! ## A161920.P12849905389201295323

`A055941(A206332(2*n+1))`
-/

namespace A161920.P12849905389201295323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055941 (A206332 (2 * n + 1)).toNat

end

end A161920.P12849905389201295323

/-! ## A161920.P6347367011971464272

`A161511(n)+A008687(n+1)`
-/

namespace A161920.P6347367011971464272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161511 n + A008687 (n + 1)

end

end A161920.P6347367011971464272

/-! ## A161920.P4850042932102271761

`A359043(n)+1-A359495(n)`
-/

namespace A161920.P4850042932102271761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359043 n + (1 - A359495 n)

end

end A161920.P4850042932102271761

/-! ## A161920.P5814435068408069598

`A161511(n)+A023416(2*n)`
-/

namespace A161920.P5814435068408069598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161511 n + A023416 (2 * n)

end

end A161920.P5814435068408069598

/-!
# A161921: The bisection A053445(2n+1).

The programs for A161921, there is no canonical definition to state claims against.
-/

/-! ## A161921.P1850449244070434818

`A053445(2*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A161921.P1850449244070434818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053445 (2 * n + 1)

end

end A161921.P1850449244070434818

/-! ## A161921.P8066576789730175170

`Δ[A194795(Δ[n²])]`
-/

namespace A161921.P8066576789730175170
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194795 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161921.P8066576789730175170

/-! ## A161921.P11950420546561690630

`Δ[Δ[A270143(2*n)]]`
-/

namespace A161921.P11950420546561690630
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270143 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161921.P11950420546561690630

/-! ## A161921.P6401302186047233044

`A182747(n+1)-A182746(n+1)`
-/

namespace A161921.P6401302186047233044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182747 (n + 1) - A182746 (n + 1)

end

end A161921.P6401302186047233044

/-! ## A161921.P3331990904636388687

`A182747(n+1)-A002865(2*(n+1))`
-/

namespace A161921.P3331990904636388687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182747 (n + 1) - A002865 (2 * (n + 1))

end

end A161921.P3331990904636388687

/-! ## A161921.P17393600609572492350

`A002865(2*n+3)-A182746(n+1)`
-/

namespace A161921.P17393600609572492350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n + 3) - A182746 (n + 1)

end

end A161921.P17393600609572492350

/-! ## A161921.P6925295529379054358

`A119907(2*n+1)-A119907(2*n)`
-/

namespace A161921.P6925295529379054358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119907 (2 * n + 1) - A119907 (2 * n)

end

end A161921.P6925295529379054358

/-! ## A161921.P3643109828740879821

`Δ[A087787(2*n+1)-A087787(2*n)]`
-/

namespace A161921.P3643109828740879821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087787 (2 * n + 1) - A087787 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161921.P3643109828740879821

/-! ## A161921.P11419356936772960994

`A000041(2*n+1)-A117989(2*(n+1))`
-/

namespace A161921.P11419356936772960994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * n + 1) - A117989 (2 * (n + 1))

end

end A161921.P11419356936772960994

/-! ## A161921.P16350008388233407375

`A002865(2*n+3)-A002865(2*(n+1))`
-/

namespace A161921.P16350008388233407375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n + 3) - A002865 (2 * (n + 1))

end

end A161921.P16350008388233407375

/-! ## A161921.P12307576887724704480

`A083751(2*n+3)-A083751(2*(n+1))`
-/

namespace A161921.P12307576887724704480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083751 (2 * n + 3) - A083751 (2 * (n + 1))

end

end A161921.P12307576887724704480

/-! ## A161921.P7340006063992665631

`A187219(2*n+3)-A187219(2*(n+1))`
-/

namespace A161921.P7340006063992665631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187219 (2 * n + 3) - A187219 (2 * (n + 1))

end

end A161921.P7340006063992665631

/-! ## A161921.P10881493378397387450

`A000041(2*n+1)%A117989(2*n+2)`
-/

namespace A161921.P10881493378397387450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 (2 * n + 1)) (A117989 (2 * n + 2))

end

end A161921.P10881493378397387450

/-! ## A161921.P13406065043768350423

`A000070(2*n+1)-(A117989(2*(n+1))+A000070(2*n))`
-/

namespace A161921.P13406065043768350423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 (2 * n + 1) - (A117989 (2 * (n + 1)) + A000070 (2 * n))

end

end A161921.P13406065043768350423

/-! ## A161921.P390749366882501330

`∑[A160643(n+1)]`
-/

namespace A161921.P390749366882501330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160643 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161921.P390749366882501330

/-! ## A161921.P7047483038982539737

`A160644(n+1)+A072380(2*n)`
-/

namespace A161921.P7047483038982539737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160644 (n + 1) + A072380 (2 * n)

end

end A161921.P7047483038982539737

/-! ## A161921.P8547338157249829462

`Δ[A240690(2*(n+1))-A240690(2*n+1)]`
-/

namespace A161921.P8547338157249829462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240690 (2 * (n + 1)) - A240690 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161921.P8547338157249829462

/-! ## A161921.P16863747032490727970

`Δ[A240691(2*n+1)]`
-/

namespace A161921.P16863747032490727970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240691 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161921.P16863747032490727970

/-! ## A161921.P8350998553073062729

`A000041(2*n+1)-(A238589(2*(n+1))+A096373(2*(n+1)))`
-/

namespace A161921.P8350998553073062729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * n + 1) - (A238589 (2 * (n + 1)) + A096373 (2 * (n + 1)))

end

end A161921.P8350998553073062729

/-!
# A161922: Table with the mapped A125106(p) in row n where p runs through the partitions counted by A160644(n).

The programs for A161922, there is no canonical definition to state claims against.
-/

/-! ## A161922.P17016737052246586381

`A140760(∑[A069777(n)!])`
-/

namespace A161922.P17016737052246586381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A069777 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140760 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A161922.P17016737052246586381

/-! ## A161922.P10549315573806413605

`eq[A006465(n), A329585(n+1)]`
-/

namespace A161922.P10549315573806413605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006465 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329585 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161922.P10549315573806413605

/-! ## A161922.P17877359510630202912

`∩[A028767(n+1), A346305(n+1)]`
-/

namespace A161922.P17877359510630202912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028767 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346305 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161922.P17877359510630202912

/-!
# A161923: Numbers n with property that each number corresponds to one of the partitions described in sequence A160643 and counted in A161921.

The programs for A161923, there is no canonical definition to state claims against.
-/

/-! ## A161923.P8385279000284480465

`eq[18, A327194(A161151(n+1))]`
-/

namespace A161923.P8385279000284480465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327194 (A161151 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161923.P8385279000284480465

/-! ## A161923.P1839232857266478968

`eq[A280560(n+2), A373198(A255445(n+2))]`
-/

namespace A161923.P1839232857266478968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373198 (A255445 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161923.P1839232857266478968

/-!
# A161924: Permutation of natural numbers: sequence A126441 without zeros.

The programs for A161924, there is no canonical definition to state claims against.
-/

/-! ## A161924.P16109386073561358102

`A126441(lt[0, A126441(n)])`
-/

namespace A161924.P16109386073561358102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126441 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126441 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A161924.P16109386073561358102

/-! ## A161924.P8197248823774280117

`A059894(A171429(1+n))`
-/

namespace A161924.P8197248823774280117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059894 (A171429 (1 + n)).toNat

end

end A161924.P8197248823774280117

/-! ## A161924.P2406490146386705421

`A126441(A166274(n+1))`
-/

namespace A161924.P2406490146386705421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126441 (A166274 (n + 1)).toNat

end

end A161924.P2406490146386705421

/-! ## A161924.P7827617549612230125

`fo[A166276(n+1)-1]+1`
-/

namespace A161924.P7827617549612230125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166276 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A161924.P7827617549612230125

/-! ## A161924.P13794396913220685747

`A171429(A166276(A171429(n+1)))`
-/

namespace A161924.P13794396913220685747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171429 (A166276 (A171429 (n + 1)).toNat).toNat

end

end A161924.P13794396913220685747

/-!
# A161925: Numbers n such that largest prime factor of n is also largest prime factor of n-th composite number.

The programs for A161925, there is no canonical definition to state claims against.
-/

/-! ## A161925.P6508579806033473475

`A305800(A161990(1+n))-2`
-/

namespace A161925.P6508579806033473475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (A161990 (1 + n)).toNat - 2

end

end A161925.P6508579806033473475

/-! ## A161925.P421624872767305255

`eq[A006530(n+1), A052369(n+1)]+1`
-/

namespace A161925.P421624872767305255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052369 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A161925.P421624872767305255

/-! ## A161925.P4331041585799155205

`A065475(eq[A006530(n+1), A052369(n+1)])`
-/

namespace A161925.P4331041585799155205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052369 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A161925.P4331041585799155205

/-! ## A161925.P479599384007877264

`eq[A034699(A007947(n+1)), A052369(n+1)]+1`
-/

namespace A161925.P479599384007877264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (A007947 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052369 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A161925.P479599384007877264

/-! ## A161925.P4803788627140506467

`A026238(A161990(n+1))`
-/

namespace A161925.P4803788627140506467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026238 (A161990 (n + 1)).toNat

end

end A161925.P4803788627140506467

/-!
# A161928: Prime numbers that are not the absolute difference between a cube and a square.

The programs for A161928, there is no canonical definition to state claims against.
-/

/-! ## A161928.P6313722732909337019

`p?[A110223(n+1)]`
-/

namespace A161928.P6313722732909337019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161928.P6313722732909337019

/-! ## A161928.P1469689236485160560

`p?[record[A110223(A126759(n))]]`
-/

namespace A161928.P1469689236485160560
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (A126759 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161928.P1469689236485160560

/-! ## A161928.P15576607663675421293

`p?[record[A110223(A133310(n))]]`
-/

namespace A161928.P15576607663675421293
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161928.P15576607663675421293

/-! ## A161928.P1183381428740958176

`p?[record[A110223(A246694(n))]]`
-/

namespace A161928.P1183381428740958176
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (A246694 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161928.P1183381428740958176

/-! ## A161928.P12092621707933131818

`record[A006530(A110223(n+4))]`
-/

namespace A161928.P12092621707933131818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A110223 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161928.P12092621707933131818

/-! ## A161928.P1460721059127044213

`filter[A110223(n+1), A010051(#)]`
-/

namespace A161928.P1460721059127044213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A161928.P1460721059127044213

/-! ## A161928.P3930468419035971187

`filter[A110223(n+1), A080339(#)]`
-/

namespace A161928.P3930468419035971187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A161928.P3930468419035971187

/-! ## A161928.P4989637362092301945

`filter[A110223(n+1), A080545(#)]`
-/

namespace A161928.P4989637362092301945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A161928.P4989637362092301945

/-! ## A161928.P3225649844248955245

`filter[A110223(n+1), A171387(#)]`
-/

namespace A161928.P3225649844248955245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A161928.P3225649844248955245

/-! ## A161928.P15779137097044225361

`filter[A110223(n+1), A174275(#)]`
-/

namespace A161928.P15779137097044225361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174275 (f1 j).toNat = 1) n)

end

end A161928.P15779137097044225361

/-!
# A161929: Prime numbers that are the absolute difference between a cube and a square.

The programs for A161929, there is no canonical definition to state claims against.
-/

/-! ## A161929.P17151590296603837491

`record[A051698(A151991(n+1)-(n-2))]`
-/

namespace A161929.P17151590296603837491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 (A151991 (n + 1) - ((n : ℤ) - 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161929.P17151590296603837491

/-! ## A161929.P1065535005388696872

`eq[A014038(n), A393137(n)]`
-/

namespace A161929.P1065535005388696872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393137 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161929.P1065535005388696872

/-! ## A161929.P9940774681421824134

`eq[A014067(n), A393137(n)]`
-/

namespace A161929.P9940774681421824134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014067 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393137 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161929.P9940774681421824134

/-! ## A161929.P12990027278831315150

`eq[A158972(n+1), A322356(n+1)]`
-/

namespace A161929.P12990027278831315150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322356 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161929.P12990027278831315150

/-!
# A161930: Number of reduced words of length n in the Weyl group B_23.

The programs for A161930, there is no canonical definition to state claims against.
-/

/-! ## A161930.P9598483545772242247

`∑[A005135(A326687(n))*A161900(n)]`
-/

namespace A161930.P9598483545772242247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005135 (A326687 n).toNat * A161900 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161930.P9598483545772242247

/-!
# A161931: Number of reduced words of length n in the Weyl group B_24.

The programs for A161931, there is no canonical definition to state claims against.
-/

/-! ## A161931.P14725054777735953912

`∑[A161930(n)+A011737(A185284(n))]`
-/

namespace A161931.P14725054777735953912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161930 n + A011737 (A185284 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161931.P14725054777735953912

/-!
# A161932: Number of reduced words of length n in the Weyl group B_25.

The programs for A161932, there is no canonical definition to state claims against.
-/

/-! ## A161932.P11848987125324859710

`A162367(n)+A011737(A005135(n))`
-/

namespace A161932.P11848987125324859710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162367 n + A011737 (A005135 n).toNat

end

end A161932.P11848987125324859710

/-!
# A161933: Number of reduced words of length n in the Weyl group B_26.

The programs for A161933, there is no canonical definition to state claims against.
-/

/-! ## A161933.P5636322987679135938

`∑[A161932(n)-A011737(A185284(n))]`
-/

namespace A161933.P5636322987679135938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161932 n - A011737 (A185284 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161933.P5636322987679135938

/-!
# A161935: 28-gonal numbers: a(n) = n*(13*n - 12).

The programs for A161935, the canonical program `A161935.P14335868775891492350` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161935 has offset 0).

The definition of A161935 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(13*n-12)` (program `A161935.P14335868775891492350`, by `A161935.P14335868775891492350.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161935.P14335868775891492350

`n*(13*n-12)`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161935

/-- `n*(13*n-12)` -/
def P14335868775891492350.Spec : Prop :=
  ∀ n, P14335868775891492350.a n = A161935 n

theorem P14335868775891492350.correct : P14335868775891492350.Spec := by
  intro n
  simp only [A161935]

end A161935

/-! ## A161935.P11021945295499464668

`ogf((x+25x^2)/(1-3x+3x^2-x^3))`
-/

namespace A161935.P11021945295499464668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 25] [1, -3, 3, -1] n

end

end A161935.P11021945295499464668

namespace A161935

/-- `ogf((x+25x^2)/(1-3x+3x^2-x^3))` -/
def P11021945295499464668.Spec : Prop :=
  ∀ n, P11021945295499464668.a n = A161935 n

/-- Found by the tactic `generating_function`. -/
theorem P11021945295499464668.correct : P11021945295499464668.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161935, Nat.add_sub_cancel, A161935.P11021945295499464668.a, A161935.P14335868775891492350.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161935

/-! ## A161935.P1736641141599378095

`26*C(n, 2)+n`
-/

namespace A161935.P1736641141599378095
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  26 * Nat.choose n 2 + n

end

end A161935.P1736641141599378095

namespace A161935

/-- `26*C(n, 2)+n` -/
def P1736641141599378095.Spec : Prop :=
  ∀ n, (P1736641141599378095.a n : ℤ) = A161935 n

/-- Found by the tactic `unfold_references`. -/
theorem P1736641141599378095.correct : P1736641141599378095.Spec := by
  intro n
  simp only [A161935, Nat.add_sub_cancel, A161935.P1736641141599378095.a, A161935.P14335868775891492350.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161935

/-! ## A161935.P3924239241542652887

`∑[26+a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A161935.P3924239241542652887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  26 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161935.P3924239241542652887

namespace A161935

/-- `∑[26+a(n-1)]` -/
def P3924239241542652887.Spec : Prop :=
  ∀ n, (P3924239241542652887.a n : ℤ) = A161935 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3924239241542652887.correct : P3924239241542652887.Spec := by
  sequence_tactic Tactics.keepers_merged [A161935] [A161935.P3924239241542652887.f1, A161935.P3924239241542652887.a, A161935.P14335868775891492350.a] []

end A161935

/-! ## A161935.P11140656371598196824

`∑[25*(2*n)%(n+1)+n]`
-/

namespace A161935.P11140656371598196824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  25 * (2 * n % (n + 1)) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161935.P11140656371598196824

namespace A161935

/-- `∑[25*(2*n)%(n+1)+n]` -/
def P11140656371598196824.Spec : Prop :=
  ∀ n, (P11140656371598196824.a n : ℤ) = A161935 n

end A161935

/-! ## A161935.P6002876329279311371

`A064200(n)+n²`
-/

namespace A161935.P6002876329279311371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064200 n + (n ^ 2 : ℤ)

end

end A161935.P6002876329279311371

namespace A161935

/-- `A064200(n)+n²` -/
def P6002876329279311371.Spec : Prop :=
  ∀ n, P6002876329279311371.a n = A161935 n

/-- Found by the tactic `unfold_references`. -/
theorem P6002876329279311371.correct : P6002876329279311371.Spec := by
  intro n
  simp only [A161935, Nat.add_sub_cancel, A161935.P6002876329279311371.a, A161935.P14335868775891492350.a, A064200, A064200.P18272209519029569283.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161935

/-! ## A161935.P799396033645480137

`2*A051867(n)-n`
-/

namespace A161935.P799396033645480137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A051867 n - (n : ℤ)

end

end A161935.P799396033645480137

namespace A161935

/-- `2*A051867(n)-n` -/
def P799396033645480137.Spec : Prop :=
  ∀ n, P799396033645480137.a n = A161935 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P799396033645480137.correct : P799396033645480137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161935] [A161935.P799396033645480137.a, A161935.P14335868775891492350.a] [A051867, A051867.P10177706605214258555.a]

end A161935

/-! ## A161935.P13861710605234057179

`A195021(n)-(n²+n)`
-/

namespace A161935.P13861710605234057179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195021 n - (n ^ 2 + n : ℤ)

end

end A161935.P13861710605234057179

namespace A161935

/-- `A195021(n)-(n²+n)` -/
def P13861710605234057179.Spec : Prop :=
  ∀ n, P13861710605234057179.a n = A161935 n

/-- Found by the tactic `unfold_references`. -/
theorem P13861710605234057179.correct : P13861710605234057179.Spec := by
  intro n
  simp only [A161935, Nat.add_sub_cancel, A161935.P13861710605234057179.a, A161935.P14335868775891492350.a, A195021, A195021.P8547858062426879313.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161935

/-! ## A161935.P6106237039096814891

`A254474(n)+n-n²`
-/

namespace A161935.P6106237039096814891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254474 n + ((n : ℤ) - (n ^ 2 : ℤ))

end

end A161935.P6106237039096814891

namespace A161935

/-- `A254474(n)+n-n²` -/
def P6106237039096814891.Spec : Prop :=
  ∀ n, P6106237039096814891.a n = A161935 n

/-- Found by the tactic `unfold_references`. -/
theorem P6106237039096814891.correct : P6106237039096814891.Spec := by
  intro n
  simp only [A161935, Nat.add_sub_cancel, A161935.P6106237039096814891.a, A161935.P14335868775891492350.a, A254474, A254474.P15703138997127178640.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161935

/-! ## A161935.P16137123890677912540

`n²+A255185(n)-n`
-/

namespace A161935.P16137123890677912540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A255185 n - (n : ℤ))

end

end A161935.P16137123890677912540

namespace A161935

/-- `n²+A255185(n)-n` -/
def P16137123890677912540.Spec : Prop :=
  ∀ n, P16137123890677912540.a n = A161935 n

/-- Found by the tactic `unfold_references`. -/
theorem P16137123890677912540.correct : P16137123890677912540.Spec := by
  intro n
  simp only [A161935, Nat.add_sub_cancel, A161935.P16137123890677912540.a, A161935.P14335868775891492350.a, A255185, A255185.P14062524724034212959.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161935

/-! ## A161935.P9690121159662707955

`A153783(n)-(∑[n]+n)`
-/

namespace A161935.P9690121159662707955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153783 n - ((∑ j ∈ Finset.range (n + 1), f1 j + n : ℕ) : ℤ)

end

end A161935.P9690121159662707955

namespace A161935

/-- `A153783(n)-(∑[n]+n)` -/
def P9690121159662707955.Spec : Prop :=
  ∀ n, P9690121159662707955.a n = A161935 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9690121159662707955.correct : P9690121159662707955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161935] [A161935.P9690121159662707955.f1, A161935.P9690121159662707955.a, A161935.P14335868775891492350.a] [A153783, A153783.P13852090379155657572.a]

end A161935

/-! ## A161935.P14463975011978487789

`∑[n]+A255186(n)-n`
-/

namespace A161935.P14463975011978487789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A255186 n - (n : ℤ))

end

end A161935.P14463975011978487789

namespace A161935

/-- `∑[n]+A255186(n)-n` -/
def P14463975011978487789.Spec : Prop :=
  ∀ n, P14463975011978487789.a n = A161935 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14463975011978487789.correct : P14463975011978487789.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161935] [A161935.P14463975011978487789.f1, A161935.P14463975011978487789.a, A161935.P14335868775891492350.a] [A255186, A255186.P5987820671209072483.a]

end A161935

/-! ## A161935.P12333477766275049084

`A255187(n)+n-∑[n]`
-/

namespace A161935.P12333477766275049084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255187 n + ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A161935.P12333477766275049084

namespace A161935

/-- `A255187(n)+n-∑[n]` -/
def P12333477766275049084.Spec : Prop :=
  ∀ n, P12333477766275049084.a n = A161935 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12333477766275049084.correct : P12333477766275049084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161935] [A161935.P12333477766275049084.f1, A161935.P12333477766275049084.a, A161935.P14335868775891492350.a] [A255187, A255187.P5987633574955875604.a]

end A161935

/-! ## A161935.P9560858268940274529

`A152997(n)+A014107(n)`
-/

namespace A161935.P9560858268940274529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152997 n + A014107 n

end

end A161935.P9560858268940274529

namespace A161935

/-- `A152997(n)+A014107(n)` -/
def P9560858268940274529.Spec : Prop :=
  ∀ n, P9560858268940274529.a n = A161935 n

/-- Found by the tactic `unfold_references`. -/
theorem P9560858268940274529.correct : P9560858268940274529.Spec := by
  intro n
  simp only [A161935, Nat.add_sub_cancel, A161935.P9560858268940274529.a, A161935.P14335868775891492350.a, A014107, A014107.P7046062318563033165.a, A152997, A152997.P11215865166906993200.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161935

/-! ## A161935.P3446876774796539105

`A263231(n)+A056121(n)`
-/

namespace A161935.P3446876774796539105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263231 n + A056121 n

end

end A161935.P3446876774796539105

namespace A161935

/-- `A263231(n)+A056121(n)` -/
def P3446876774796539105.Spec : Prop :=
  ∀ n, P3446876774796539105.a n = A161935 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3446876774796539105.correct : P3446876774796539105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161935] [A161935.P3446876774796539105.a, A161935.P14335868775891492350.a] [A056121, A056121.P17969616283392132768.a, A263231, A263231.P18029044682470281833.a]

end A161935

/-! ## A161935.P3615940680277741757

`A255186(n)+A161680(n)`
-/

namespace A161935.P3615940680277741757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255186 n + A161680 n

end

end A161935.P3615940680277741757

namespace A161935

/-- `A255186(n)+A161680(n)` -/
def P3615940680277741757.Spec : Prop :=
  ∀ n, P3615940680277741757.a n = A161935 n

/-- Found by the tactic `unfold_references`. -/
theorem P3615940680277741757.correct : P3615940680277741757.Spec := by
  intro n
  simp only [A161935, Nat.add_sub_cancel, A161935.P3615940680277741757.a, A161935.P14335868775891492350.a, A161680, A161680.P17206074215489759881.a, A255186, A255186.P5987820671209072483.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A161935

/-! ## A161935.P5860807669296515543

`A326725(n)+A226491(n)`
-/

namespace A161935.P5860807669296515543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326725 n + A226491 n

end

end A161935.P5860807669296515543

namespace A161935

/-- `A326725(n)+A226491(n)` -/
def P5860807669296515543.Spec : Prop :=
  ∀ n, P5860807669296515543.a n = A161935 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5860807669296515543.correct : P5860807669296515543.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161935] [A161935.P5860807669296515543.a, A161935.P14335868775891492350.a] [A226491, A226491.P2007351030128465345.a, A326725, A326725.P17940242180544248545.a]

end A161935

/-! ## A161935.P10760246804795780428

`A028994(n)-A067725(n)`
-/

namespace A161935.P10760246804795780428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028994 n - A067725 n

end

end A161935.P10760246804795780428

namespace A161935

/-- `A028994(n)-A067725(n)` -/
def P10760246804795780428.Spec : Prop :=
  ∀ n, P10760246804795780428.a n = A161935 n

/-- Found by the tactic `unfold_references`. -/
theorem P10760246804795780428.correct : P10760246804795780428.Spec := by
  intro n
  simp only [A161935, Nat.add_sub_cancel, A161935.P10760246804795780428.a, A161935.P14335868775891492350.a, A028994, A028994.P2614720213617424781.a, A067725, A067725.P18258344800788486266.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161935

/-! ## A161935.P5601878122210442208

`A153448(n)-A001105(n)`
-/

namespace A161935.P5601878122210442208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153448 n - A001105 n

end

end A161935.P5601878122210442208

namespace A161935

/-- `A153448(n)-A001105(n)` -/
def P5601878122210442208.Spec : Prop :=
  ∀ n, P5601878122210442208.a n = A161935 n

/-- Found by the tactic `unfold_references`. -/
theorem P5601878122210442208.correct : P5601878122210442208.Spec := by
  intro n
  simp only [A161935, Nat.add_sub_cancel, A161935.P5601878122210442208.a, A161935.P14335868775891492350.a, A001105, A001105.P6098599260439307493.a, A153448, A153448.P13695387970658973347.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161935

/-!
# A161936: The number of direct isometries that are derangements of the (n-1)-dimensional facets of an n-cube.

The programs for A161936, there is no canonical definition to state claims against.
-/

/-! ## A161936.P13094555682613145358

`xor(1, A161937(1+n))`
-/

namespace A161936.P13094555682613145358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161937 (1 + n))

end

end A161936.P13094555682613145358

/-! ## A161936.P5728335999822114581

`Δ[round(∑[A000354(n)/2])]`
-/

namespace A161936.P5728335999822114581
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000354 n : ℚ) / 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161936.P5728335999822114581

/-! ## A161936.P4423370191262879669

`A161937(1+n)-A033999(n)`
-/

namespace A161936.P4423370191262879669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161937 (1 + n) - A033999 n

end

end A161936.P4423370191262879669

/-! ## A161936.P18056594208922461211

`record[A342381(n)-A342381(n+1)]`
-/

namespace A161936.P18056594208922461211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342381 n - A342381 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161936.P18056594208922461211

/-! ## A161936.P10928180126081020232

`A000354(1+n)-A161937(n+1)`
-/

namespace A161936.P10928180126081020232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000354 (1 + n) - A161937 (n + 1)

end

end A161936.P10928180126081020232

/-! ## A161936.P3137839785194373824

`A342381(∑[n+1]+1)-A033999(n)`
-/

namespace A161936.P3137839785194373824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342381 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - A033999 n

end

end A161936.P3137839785194373824

/-! ## A161936.P6033210458594527079

`(A033999(n+1)+A000354(n+1))/2`
-/

namespace A161936.P6033210458594527079
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033999 (n + 1) + A000354 (n + 1) : ℚ) / 2

end

end A161936.P6033210458594527079

/-! ## A161936.P5584609110918222057

`A000354(n+1)-(n+1)*A000354(n)`
-/

namespace A161936.P5584609110918222057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000354 (n + 1) - (n + 1 : ℤ) * A000354 n

end

end A161936.P5584609110918222057

/-!
# A161937: The number of indirect isometries that are derangements of the (n-1)-dimensional facets of an n-cube.

The programs for A161937, there is no canonical definition to state claims against.
-/

/-! ## A161937.P7694983785834707553

`(2*a(n-1)+(-1)^n)*(n+1)` with `a(0)=1`
-/

namespace A161937.P7694983785834707553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 * a (n - 1) + (-1) ^ n) * (n + 1 : ℤ)

end

end A161937.P7694983785834707553

/-! ## A161937.P5517063659622596296

`(4*floor(a(n-1)/2)+1)*(n+1)` with `a(0)=1`
-/

namespace A161937.P5517063659622596296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (4 * ⌊(a (n - 1) : ℚ) / 2⌋ + 1) * (n + 1 : ℤ)

end

end A161937.P5517063659622596296

/-! ## A161937.P7154613116811001128

`(n+1)*(a(n-1)+xor(1, a(n-1)))` with `a(0)=1`
-/

namespace A161937.P7154613116811001128
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * (a (n - 1) + Nat.xor 1 (a (n - 1)))

end

end A161937.P7154613116811001128

/-! ## A161937.P10403141381224671439

`lcm(n+1, a(n-1)+xor(1, a(n-1)))` with `a(0)=1`
-/

namespace A161937.P10403141381224671439
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm (n + 1) (a (n - 1) + Nat.xor 1 (a (n - 1)))

end

end A161937.P10403141381224671439

/-! ## A161937.P12855610499894445113

`(n+1)*(1-2*(n%2-a(n-1)))` with `a(0)=1`
-/

namespace A161937.P12855610499894445113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) * (1 - 2 * (((n % 2 : ℕ) : ℤ) - a (n - 1)))

end

end A161937.P12855610499894445113

/-! ## A161937.P11249911203649007271

`(n+1)*∑{#}[n, (-1)^(n+#)*C(n, #)*#!*2^#]`
-/

namespace A161937.P11249911203649007271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ k ∈ Finset.range (f1 n + 1), (-1) ^ (n + k) * (Nat.choose n k : ℤ) * (Nat.factorial k : ℤ) * (2 ^ k : ℤ))

end

end A161937.P11249911203649007271

/-! ## A161937.P10374241648599811730

`xor(1, A161936(n+1))`
-/

namespace A161937.P10374241648599811730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161936 (n + 1))

end

end A161937.P10374241648599811730

/-! ## A161937.P17725281118173505104

`(n+1)*A000354(n)`
-/

namespace A161937.P17725281118173505104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000354 n

end

end A161937.P17725281118173505104

/-! ## A161937.P2156325924036590601

`A342381(∑[n+1]+1)`
-/

namespace A161937.P2156325924036590601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342381 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A161937.P2156325924036590601

/-! ## A161937.P1586516038489357742

`(n+1)*A334578(2*n)`
-/

namespace A161937.P1586516038489357742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A334578 (2 * n)

end

end A161937.P1586516038489357742

/-!
# A161938: a(n) = ((3+sqrt(2))*(2+sqrt(2))^n + (3-sqrt(2))*(2-sqrt(2))^n)/2.

The programs for A161938, the canonical program `A161938.P6161511071247587815` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161938 has offset 0).

The definition of A161938 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161938.P3707733850244420965

`ogf((3-4x)/(1-4x+2x^2))`
-/

namespace A161938.P3707733850244420965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -4] [1, -4, 2] n

end

end A161938.P3707733850244420965

namespace A161938

/-- `ogf((3-4x)/(1-4x+2x^2))` -/
def P3707733850244420965.Spec : Prop :=
  ∀ n, P3707733850244420965.a n = A161938 n

/-- Found by the tactic `generating_function`. -/
theorem P3707733850244420965.correct : P3707733850244420965.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161938, Nat.add_sub_cancel, A161938.P3707733850244420965.a, A161938.P6161511071247587815.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161938

/-! ## A161938.P6161511071247587815

`4*a(n-1)-2*a(n-2)` with `a(0)=3, a(1)=8`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161938

/-- `4*a(n-1)-2*a(n-2)` -/
def P6161511071247587815.Spec : Prop :=
  ∀ n, P6161511071247587815.a n = A161938 n

theorem P6161511071247587815.correct : P6161511071247587815.Spec := by
  intro n
  simp only [A161938]

end A161938

/-! ## A161938.P11534900651833630185

`∑[ceil((sqrt(2)+2)*a(n-1))]` with `a(0)=3, a(1)=5`
-/

namespace A161938.P11534900651833630185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 5] fun n f1 =>
  ⌈(Real.sqrt (2 : ℝ) + 2) * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161938.P11534900651833630185

namespace A161938

/-- `∑[ceil((sqrt(2)+2)*a(n-1))]` -/
def P11534900651833630185.Spec : Prop :=
  ∀ n, P11534900651833630185.a n = A161938 n

end A161938

/-! ## A161938.P15488680555571365964

`2*(2*a(n-1)-a(n-2))` with `a(0)=3, a(1)=8`
-/

namespace A161938.P15488680555571365964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  2 * (2 * a (n - 1) - a (n - 2))

end

end A161938.P15488680555571365964

namespace A161938

/-- `2*(2*a(n-1)-a(n-2))` -/
def P15488680555571365964.Spec : Prop :=
  ∀ n, P15488680555571365964.a n = A161938 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15488680555571365964.correct : P15488680555571365964.Spec := by
  intro n
  simp only [A161938, Nat.add_sub_cancel, A161938.P15488680555571365964.a, A161938.P6161511071247587815.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A161938

/-! ## A161938.P12028703434613771274

`((3+sqrt(2))*(2+sqrt(2))^n+(3-sqrt(2))*(2-sqrt(2))^n)/2`
-/

namespace A161938.P12028703434613771274
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + Real.sqrt (2 : ℝ)) * (2 + Real.sqrt (2 : ℝ)) ^ n + (3 - Real.sqrt (2 : ℝ)) * (2 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A161938.P12028703434613771274

namespace A161938

/-- `((3+sqrt(2))*(2+sqrt(2))^n+(3-sqrt(2))*(2-sqrt(2))^n)/2` -/
def P12028703434613771274.Spec : Prop :=
  ∀ n, P12028703434613771274.a n = (A161938 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12028703434613771274.correct : P12028703434613771274.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A161938, Nat.add_sub_cancel, A161938.P12028703434613771274.a, A161938.P6161511071247587815.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A161938, Nat.add_sub_cancel, A161938.P12028703434613771274.a, A161938.P6161511071247587815.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A161938

/-! ## A161938.P5240680927208257635

`∑[A111567(n)]+2`
-/

namespace A161938.P5240680927208257635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111567 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A161938.P5240680927208257635

namespace A161938

/-- `∑[A111567(n)]+2` -/
def P5240680927208257635.Spec : Prop :=
  ∀ n, P5240680927208257635.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5240680927208257635.correct : P5240680927208257635.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P5240680927208257635.f1, A161938.P5240680927208257635.a, A161938.P6161511071247587815.a] [A111567, A111567.P5018651694238807994.a]

end A161938

/-! ## A161938.P1566181556607792518

`A056236(n)+A007070(n)`
-/

namespace A161938.P1566181556607792518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056236 n + A007070 n

end

end A161938.P1566181556607792518

namespace A161938

/-- `A056236(n)+A007070(n)` -/
def P1566181556607792518.Spec : Prop :=
  ∀ n, P1566181556607792518.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1566181556607792518.correct : P1566181556607792518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P1566181556607792518.a, A161938.P6161511071247587815.a] [A007070, A007070.P13442380677436507997.a, A056236, A056236.P4307867653412060877.a]

end A161938

/-! ## A161938.P13847195284784500671

`A106731(n)+A048580(n)`
-/

namespace A161938.P13847195284784500671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106731 n + A048580 n

end

end A161938.P13847195284784500671

namespace A161938

/-- `A106731(n)+A048580(n)` -/
def P13847195284784500671.Spec : Prop :=
  ∀ n, P13847195284784500671.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13847195284784500671.correct : P13847195284784500671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P13847195284784500671.a, A161938.P6161511071247587815.a] [A048580, A048580.P9275668782280333019.a, A106731, A106731.P2851070938052538552.a]

end A161938

/-! ## A161938.P2889229440289962333

`A161941(n)+A007052(n)`
-/

namespace A161938.P2889229440289962333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161941 n + A007052 n

end

end A161938.P2889229440289962333

namespace A161938

/-- `A161941(n)+A007052(n)` -/
def P2889229440289962333.Spec : Prop :=
  ∀ n, P2889229440289962333.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2889229440289962333.correct : P2889229440289962333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P2889229440289962333.a, A161938.P6161511071247587815.a] [A007052, A007052.P1028179172353174515.a, A161941, A161941.P13477428835857928440.a]

end A161938

/-! ## A161938.P8757658077621649795

`A162269(n)-A056236(n)`
-/

namespace A161938.P8757658077621649795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162269 n - A056236 n

end

end A161938.P8757658077621649795

namespace A161938

/-- `A162269(n)-A056236(n)` -/
def P8757658077621649795.Spec : Prop :=
  ∀ n, P8757658077621649795.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8757658077621649795.correct : P8757658077621649795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P8757658077621649795.a, A161938.P6161511071247587815.a] [A056236, A056236.P4307867653412060877.a, A162269, A162269.P14473438648630511739.a]

end A161938

/-! ## A161938.P17487315409921298443

`A056236(n)+∑[A007052(n)]`
-/

namespace A161938.P17487315409921298443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007052 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056236 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161938.P17487315409921298443

namespace A161938

/-- `A056236(n)+∑[A007052(n)]` -/
def P17487315409921298443.Spec : Prop :=
  ∀ n, P17487315409921298443.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17487315409921298443.correct : P17487315409921298443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P17487315409921298443.f1, A161938.P17487315409921298443.a, A161938.P6161511071247587815.a] [A007052, A007052.P1028179172353174515.a, A056236, A056236.P4307867653412060877.a]

end A161938

/-! ## A161938.P2818701160409661581

`A161941(n)+∑[A003480(n)]`
-/

namespace A161938.P2818701160409661581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003480 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161941 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161938.P2818701160409661581

namespace A161938

/-- `A161941(n)+∑[A003480(n)]` -/
def P2818701160409661581.Spec : Prop :=
  ∀ n, P2818701160409661581.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2818701160409661581.correct : P2818701160409661581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P2818701160409661581.f1, A161938.P2818701160409661581.a, A161938.P6161511071247587815.a] [A003480, A003480.P4618945227281260986.a, A161941, A161941.P13477428835857928440.a]

end A161938

/-! ## A161938.P467699649136164003

`A006012(n+1)+A006012(n)`
-/

namespace A161938.P467699649136164003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006012 (n + 1) + A006012 n

end

end A161938.P467699649136164003

namespace A161938

/-- `A006012(n+1)+A006012(n)` -/
def P467699649136164003.Spec : Prop :=
  ∀ n, P467699649136164003.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P467699649136164003.correct : P467699649136164003.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P467699649136164003.a, A161938.P6161511071247587815.a] [A006012, A006012.P2662888881248971976.a]

end A161938

/-! ## A161938.P12913395068360911104

`A106731(n)+A007052(n+1)`
-/

namespace A161938.P12913395068360911104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106731 n + A007052 (n + 1)

end

end A161938.P12913395068360911104

namespace A161938

/-- `A106731(n)+A007052(n+1)` -/
def P12913395068360911104.Spec : Prop :=
  ∀ n, P12913395068360911104.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12913395068360911104.correct : P12913395068360911104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P12913395068360911104.a, A161938.P6161511071247587815.a] [A007052, A007052.P1028179172353174515.a, A106731, A106731.P2851070938052538552.a]

end A161938

/-! ## A161938.P4777178984613224299

`A048580(n)-A060995(n+1)`
-/

namespace A161938.P4777178984613224299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048580 n - A060995 (n + 1)

end

end A161938.P4777178984613224299

namespace A161938

/-- `A048580(n)-A060995(n+1)` -/
def P4777178984613224299.Spec : Prop :=
  ∀ n, P4777178984613224299.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4777178984613224299.correct : P4777178984613224299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P4777178984613224299.a, A161938.P6161511071247587815.a] [A048580, A048580.P9275668782280333019.a, A060995, A060995.P18033901739238950703.a]

end A161938

/-! ## A161938.P18440311632275003801

`A007070(n+1)-A111566(n)`
-/

namespace A161938.P18440311632275003801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007070 (n + 1) - A111566 n

end

end A161938.P18440311632275003801

namespace A161938

/-- `A007070(n+1)-A111566(n)` -/
def P18440311632275003801.Spec : Prop :=
  ∀ n, P18440311632275003801.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18440311632275003801.correct : P18440311632275003801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P18440311632275003801.a, A161938.P6161511071247587815.a] [A007070, A007070.P13442380677436507997.a, A111566, A111566.P8945683267204842856.a]

end A161938

/-! ## A161938.P5858675141579159587

`A204089(n+2)-A111566(n)`
-/

namespace A161938.P5858675141579159587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204089 (n + 2) - A111566 n

end

end A161938.P5858675141579159587

namespace A161938

/-- `A204089(n+2)-A111566(n)` -/
def P5858675141579159587.Spec : Prop :=
  ∀ n, P5858675141579159587.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5858675141579159587.correct : P5858675141579159587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P5858675141579159587.a, A161938.P6161511071247587815.a] [A111566, A111566.P8945683267204842856.a, A204089, A204089.P13946411282974147177.a]

end A161938

/-! ## A161938.P7046118596214539360

`A068912(2*n)+A056236(n)`
-/

namespace A161938.P7046118596214539360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068912 (2 * n) + A056236 n

end

end A161938.P7046118596214539360

namespace A161938

/-- `A068912(2*n)+A056236(n)` -/
def P7046118596214539360.Spec : Prop :=
  ∀ n, P7046118596214539360.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7046118596214539360.correct : P7046118596214539360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P7046118596214539360.a, A161938.P6161511071247587815.a] [A056236, A056236.P4307867653412060877.a, A068912, A068912.P9985970511912984352.a]

end A161938

/-! ## A161938.P14039865488755040791

`A161941(n)+A062113(2*n)`
-/

namespace A161938.P14039865488755040791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161941 n + A062113 (2 * n)

end

end A161938.P14039865488755040791

namespace A161938

/-- `A161941(n)+A062113(2*n)` -/
def P14039865488755040791.Spec : Prop :=
  ∀ n, P14039865488755040791.a n = A161938 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14039865488755040791.correct : P14039865488755040791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P14039865488755040791.a, A161938.P6161511071247587815.a] [A062113, A062113.P10854462351995447684.a, A161941, A161941.P13477428835857928440.a]

end A161938

/-! ## A161938.P12679954285489033312

`A007070(n)+A265185(n)/2`
-/

namespace A161938.P12679954285489033312
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007070 n : ℚ) + (A265185 n : ℚ) / 2

end

end A161938.P12679954285489033312

namespace A161938

/-- `A007070(n)+A265185(n)/2` -/
def P12679954285489033312.Spec : Prop :=
  ∀ n, P12679954285489033312.a n = (A161938 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12679954285489033312.correct : P12679954285489033312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161938] [A161938.P12679954285489033312.a, A161938.P6161511071247587815.a] [A007070, A007070.P13442380677436507997.a, A265185, A265185.P13911797425153417806.a, A056236, A056236.P4307867653412060877.a]

end A161938

/-!
# A161939: a(n) = ((3+sqrt(2))*(4+sqrt(2))^n + (3-sqrt(2))*(4-sqrt(2))^n)/2.

The programs for A161939, the canonical program `A161939.P10956973469760090824` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161939 has offset 0).

The definition of A161939 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((3+sqrt(2))*(4+sqrt(2))^n+(3-sqrt(2))*(4-sqrt(2))^n)/2` (program `A161939.P16582391969190951041`, by `A161939.P16582391969190951041.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161939.P176280090068584165

`ogf((3-10x)/(1-8x+14x^2))`
-/

namespace A161939.P176280090068584165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -10] [1, -8, 14] n

end

end A161939.P176280090068584165

namespace A161939

/-- `ogf((3-10x)/(1-8x+14x^2))` -/
def P176280090068584165.Spec : Prop :=
  ∀ n, P176280090068584165.a n = A161939 n

/-- Found by the tactic `generating_function`. -/
theorem P176280090068584165.correct : P176280090068584165.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161939, Nat.add_sub_cancel, A161939.P176280090068584165.a, A161939.P10956973469760090824.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161939

/-! ## A161939.P10956973469760090824

`8*a(n-1)-14*a(n-2)` with `a(0)=3, a(1)=14`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161939

/-- `8*a(n-1)-14*a(n-2)` -/
def P10956973469760090824.Spec : Prop :=
  ∀ n, P10956973469760090824.a n = A161939 n

theorem P10956973469760090824.correct : P10956973469760090824.Spec := by
  intro n
  simp only [A161939]

end A161939

/-! ## A161939.P16582391969190951041

`((3+sqrt(2))*(4+sqrt(2))^n+(3-sqrt(2))*(4-sqrt(2))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A161939.P16582391969190951041
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + Real.sqrt (2 : ℝ)) * (4 + Real.sqrt (2 : ℝ)) ^ n + (3 - Real.sqrt (2 : ℝ)) * (4 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A161939.P16582391969190951041

namespace A161939

/-- `((3+sqrt(2))*(4+sqrt(2))^n+(3-sqrt(2))*(4-sqrt(2))^n)/2` -/
def P16582391969190951041.Spec : Prop :=
  ∀ n, P16582391969190951041.a n = (A161939 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P16582391969190951041.correct : P16582391969190951041.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A161939, Nat.add_sub_cancel, A161939.P16582391969190951041.a, A161939.P10956973469760090824.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A161939, Nat.add_sub_cancel, A161939.P16582391969190951041.a, A161939.P10956973469760090824.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A161939

/-! ## A161939.P9503781338643424188

`Δ[A083879(n)]`
-/

namespace A161939.P9503781338643424188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161939.P9503781338643424188

namespace A161939

/-- `Δ[A083879(n)]` -/
def P9503781338643424188.Spec : Prop :=
  ∀ n, P9503781338643424188.a n = A161939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9503781338643424188.correct : P9503781338643424188.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161939] [A161939.P9503781338643424188.f1, A161939.P9503781338643424188.a, A161939.P10956973469760090824.a] [A083879, A083879.P7453172027590524861.a]

end A161939

/-! ## A161939.P8220732411540947125

`Δ[A161731(n)-A081180(n)]`
-/

namespace A161939.P8220732411540947125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161731 n - A081180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161939.P8220732411540947125

namespace A161939

/-- `Δ[A161731(n)-A081180(n)]` -/
def P8220732411540947125.Spec : Prop :=
  ∀ n, P8220732411540947125.a n = A161939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8220732411540947125.correct : P8220732411540947125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161939] [A161939.P8220732411540947125.f1, A161939.P8220732411540947125.a, A161939.P10956973469760090824.a] [A081180, A081180.P2827415332566419833.a, A161731, A161731.P8224761327095385122.a]

end A161939

/-! ## A161939.P1847135469032738052

`Δ[A161731(n)]-A164072(n)`
-/

namespace A161939.P1847135469032738052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161731 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A164072 n

end

end A161939.P1847135469032738052

namespace A161939

/-- `Δ[A161731(n)]-A164072(n)` -/
def P1847135469032738052.Spec : Prop :=
  ∀ n, P1847135469032738052.a n = A161939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1847135469032738052.correct : P1847135469032738052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161939] [A161939.P1847135469032738052.f1, A161939.P1847135469032738052.a, A161939.P10956973469760090824.a] [A161731, A161731.P8224761327095385122.a, A164072, A164072.P16721455752048996142.a]

end A161939

/-! ## A161939.P1181010113787731987

`A083879(n+1)-A083879(n)`
-/

namespace A161939.P1181010113787731987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083879 (n + 1) - A083879 n

end

end A161939.P1181010113787731987

namespace A161939

/-- `A083879(n+1)-A083879(n)` -/
def P1181010113787731987.Spec : Prop :=
  ∀ n, P1181010113787731987.a n = A161939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1181010113787731987.correct : P1181010113787731987.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161939] [A161939.P1181010113787731987.a, A161939.P10956973469760090824.a] [A083879, A083879.P7453172027590524861.a]

end A161939

/-! ## A161939.P2314418773710066676

`A083879(n)+2*A161731(n)`
-/

namespace A161939.P2314418773710066676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083879 n + 2 * A161731 n

end

end A161939.P2314418773710066676

namespace A161939

/-- `A083879(n)+2*A161731(n)` -/
def P2314418773710066676.Spec : Prop :=
  ∀ n, P2314418773710066676.a n = A161939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2314418773710066676.correct : P2314418773710066676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161939] [A161939.P2314418773710066676.a, A161939.P10956973469760090824.a] [A083879, A083879.P7453172027590524861.a, A161731, A161731.P8224761327095385122.a]

end A161939

/-! ## A161939.P10415032584955308064

`A163604(n)-2*A081180(n)`
-/

namespace A161939.P10415032584955308064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163604 n - 2 * A081180 n

end

end A161939.P10415032584955308064

namespace A161939

/-- `A163604(n)-2*A081180(n)` -/
def P10415032584955308064.Spec : Prop :=
  ∀ n, P10415032584955308064.a n = A161939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10415032584955308064.correct : P10415032584955308064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161939] [A161939.P10415032584955308064.a, A161939.P10956973469760090824.a] [A081180, A081180.P2827415332566419833.a, A163604, A163604.P3823398551746103365.a]

end A161939

/-! ## A161939.P8343400235604398999

`4*A161731(n)-A163350(n)`
-/

namespace A161939.P8343400235604398999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A161731 n - A163350 n

end

end A161939.P8343400235604398999

namespace A161939

/-- `4*A161731(n)-A163350(n)` -/
def P8343400235604398999.Spec : Prop :=
  ∀ n, P8343400235604398999.a n = A161939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8343400235604398999.correct : P8343400235604398999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161939] [A161939.P8343400235604398999.a, A161939.P10956973469760090824.a] [A161731, A161731.P8224761327095385122.a, A163350, A163350.P994586948647026021.a]

end A161939

/-! ## A161939.P1825557032917769565

`A164535(n)-6*A081180(n)`
-/

namespace A161939.P1825557032917769565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164535 n - 6 * A081180 n

end

end A161939.P1825557032917769565

namespace A161939

/-- `A164535(n)-6*A081180(n)` -/
def P1825557032917769565.Spec : Prop :=
  ∀ n, P1825557032917769565.a n = A161939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1825557032917769565.correct : P1825557032917769565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161939] [A161939.P1825557032917769565.a, A161939.P10956973469760090824.a] [A081180, A081180.P2827415332566419833.a, A164535, A164535.P10695555516728367104.a]

end A161939

/-! ## A161939.P13944369957769071270

`record[A083879(A007599(n))]-A083879(n)`
-/

namespace A161939.P13944369957769071270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083879 (A007599 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A083879 n

end

end A161939.P13944369957769071270

namespace A161939

/-- `record[A083879(A007599(n))]-A083879(n)` -/
def P13944369957769071270.Spec : Prop :=
  ∀ n, P13944369957769071270.a n = A161939 n

end A161939

/-! ## A161939.P1429146832042193628

`Δ[A164537(n)]%A164537(n)`
-/

namespace A161939.P1429146832042193628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164537 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A164537 n)

end

end A161939.P1429146832042193628

namespace A161939

/-- `Δ[A164537(n)]%A164537(n)` -/
def P1429146832042193628.Spec : Prop :=
  ∀ n, P1429146832042193628.a n = A161939 n

end A161939

/-! ## A161939.P4734636905158882817

`Δ[A164034(n)-Δ[A081180(n)]]`
-/

namespace A161939.P4734636905158882817
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081180 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164034 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161939.P4734636905158882817

namespace A161939

/-- `Δ[A164034(n)-Δ[A081180(n)]]` -/
def P4734636905158882817.Spec : Prop :=
  ∀ n, P4734636905158882817.a n = A161939 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4734636905158882817.correct : P4734636905158882817.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161939] [A161939.P4734636905158882817.f2, A161939.P4734636905158882817.f1, A161939.P4734636905158882817.a, A161939.P10956973469760090824.a] [A081180, A081180.P2827415332566419833.a, A164034, A164034.P12590372083620005269.a]

end A161939

/-! ## A161939.P18417880453334194253

`∑{#}[n, (-1)^(n-#)*C(n, #)*A161940(#)]`
-/

namespace A161939.P18417880453334194253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A161940 k : ℚ)

end

end A161939.P18417880453334194253

namespace A161939

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A161940(#)]` -/
def P18417880453334194253.Spec : Prop :=
  ∀ n, P18417880453334194253.a n = (A161939 n : ℚ)

end A161939

/-!
# A161940: a(n) = ((3+sqrt(2))*(5+sqrt(2))^n + (3-sqrt(2))*(5-sqrt(2))^n)/2.

The programs for A161940, the canonical program `A161940.P16933620252695616613` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161940 has offset 0).

The definition of A161940 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((3+sqrt(2))*(5+sqrt(2))^n+(3-sqrt(2))*(5-sqrt(2))^n)/2` (program `A161940.P15914616565863971770`, by `A161940.P15914616565863971770.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161940.P3450058011629544628

`ogf((3-13x)/(1-10x+23x^2))`
-/

namespace A161940.P3450058011629544628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -13] [1, -10, 23] n

end

end A161940.P3450058011629544628

namespace A161940

/-- `ogf((3-13x)/(1-10x+23x^2))` -/
def P3450058011629544628.Spec : Prop :=
  ∀ n, P3450058011629544628.a n = A161940 n

/-- Found by the tactic `generating_function`. -/
theorem P3450058011629544628.correct : P3450058011629544628.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161940, Nat.add_sub_cancel, A161940.P3450058011629544628.a, A161940.P16933620252695616613.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161940

/-! ## A161940.P16933620252695616613

`10*a(n-1)-23*a(n-2)` with `a(0)=3, a(1)=17`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161940

/-- `10*a(n-1)-23*a(n-2)` -/
def P16933620252695616613.Spec : Prop :=
  ∀ n, P16933620252695616613.a n = A161940 n

theorem P16933620252695616613.correct : P16933620252695616613.Spec := by
  intro n
  simp only [A161940]

end A161940

/-! ## A161940.P15914616565863971770

`((3+sqrt(2))*(5+sqrt(2))^n+(3-sqrt(2))*(5-sqrt(2))^n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A161940.P15914616565863971770
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + Real.sqrt (2 : ℝ)) * (5 + Real.sqrt (2 : ℝ)) ^ n + (3 - Real.sqrt (2 : ℝ)) * (5 - Real.sqrt (2 : ℝ)) ^ n) / 2

end

end A161940.P15914616565863971770

namespace A161940

/-- `((3+sqrt(2))*(5+sqrt(2))^n+(3-sqrt(2))*(5-sqrt(2))^n)/2` -/
def P15914616565863971770.Spec : Prop :=
  ∀ n, P15914616565863971770.a n = (A161940 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P15914616565863971770.correct : P15914616565863971770.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A161940, Nat.add_sub_cancel, A161940.P15914616565863971770.a, A161940.P16933620252695616613.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A161940, Nat.add_sub_cancel, A161940.P15914616565863971770.a, A161940.P16933620252695616613.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A161940

/-! ## A161940.P10043054491404085477

`∑{#}[n, C(n, #)*A161939(#)]`
-/

namespace A161940.P10043054491404085477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A161939 k

end

end A161940.P10043054491404085477

namespace A161940

/-- `∑{#}[n, C(n, #)*A161939(#)]` -/
def P10043054491404085477.Spec : Prop :=
  ∀ n, P10043054491404085477.a n = A161940 n

end A161940

/-! ## A161940.P9600454028501672071

`A161947(n)+A161734(n)`
-/

namespace A161940.P9600454028501672071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161947 n + A161734 n

end

end A161940.P9600454028501672071

namespace A161940

/-- `A161947(n)+A161734(n)` -/
def P9600454028501672071.Spec : Prop :=
  ∀ n, P9600454028501672071.a n = A161940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9600454028501672071.correct : P9600454028501672071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161940] [A161940.P9600454028501672071.a, A161940.P16933620252695616613.a] [A161734, A161734.P17907890004486119413.a, A161947, A161947.P2424963393875316085.a]

end A161940

/-! ## A161940.P16818249158798476643

`Δ[A083880(n)]-A083880(n)`
-/

namespace A161940.P16818249158798476643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083880 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A083880 n

end

end A161940.P16818249158798476643

namespace A161940

/-- `Δ[A083880(n)]-A083880(n)` -/
def P16818249158798476643.Spec : Prop :=
  ∀ n, P16818249158798476643.a n = A161940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16818249158798476643.correct : P16818249158798476643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161940] [A161940.P16818249158798476643.f1, A161940.P16818249158798476643.a, A161940.P16933620252695616613.a] [A083880, A083880.P16163792197747829543.a]

end A161940

/-! ## A161940.P17305511776720350904

`A163605(n)-2*A081182(n)`
-/

namespace A161940.P17305511776720350904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163605 n - 2 * A081182 n

end

end A161940.P17305511776720350904

namespace A161940

/-- `A163605(n)-2*A081182(n)` -/
def P17305511776720350904.Spec : Prop :=
  ∀ n, P17305511776720350904.a n = A161940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17305511776720350904.correct : P17305511776720350904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161940] [A161940.P17305511776720350904.a, A161940.P16933620252695616613.a] [A081182, A081182.P1222866382750923493.a, A163605, A163605.P2247594589615427050.a]

end A161940

/-! ## A161940.P7063296047264849282

`2*A164035(n)-A163349(n)`
-/

namespace A161940.P7063296047264849282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A164035 n - A163349 n

end

end A161940.P7063296047264849282

namespace A161940

/-- `2*A164035(n)-A163349(n)` -/
def P7063296047264849282.Spec : Prop :=
  ∀ n, P7063296047264849282.a n = A161940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7063296047264849282.correct : P7063296047264849282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161940] [A161940.P7063296047264849282.a, A161940.P16933620252695616613.a] [A163349, A163349.P16910989090411848669.a, A164035, A164035.P9036332813467205424.a]

end A161940

/-! ## A161940.P9023487773737712776

`3*A161734(n)-A081182(n)`
-/

namespace A161940.P9023487773737712776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A161734 n - A081182 n

end

end A161940.P9023487773737712776

namespace A161940

/-- `3*A161734(n)-A081182(n)` -/
def P9023487773737712776.Spec : Prop :=
  ∀ n, P9023487773737712776.a n = A161940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9023487773737712776.correct : P9023487773737712776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161940] [A161940.P9023487773737712776.a, A161940.P16933620252695616613.a] [A081182, A081182.P1222866382750923493.a, A161734, A161734.P17907890004486119413.a]

end A161940

/-! ## A161940.P17777548499228292616

`4*A161734(n)-A163346(n)`
-/

namespace A161940.P17777548499228292616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A161734 n - A163346 n

end

end A161940.P17777548499228292616

namespace A161940

/-- `4*A161734(n)-A163346(n)` -/
def P17777548499228292616.Spec : Prop :=
  ∀ n, P17777548499228292616.a n = A161940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17777548499228292616.correct : P17777548499228292616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161940] [A161940.P17777548499228292616.a, A161940.P16933620252695616613.a] [A161734, A161734.P17907890004486119413.a, A163346, A163346.P6694761611504199943.a]

end A161940

/-! ## A161940.P3285521217853662454

`5*A161734(n)-A164035(n)`
-/

namespace A161940.P3285521217853662454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A161734 n - A164035 n

end

end A161940.P3285521217853662454

namespace A161940

/-- `5*A161734(n)-A164035(n)` -/
def P3285521217853662454.Spec : Prop :=
  ∀ n, P3285521217853662454.a n = A161940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3285521217853662454.correct : P3285521217853662454.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161940] [A161940.P3285521217853662454.a, A161940.P16933620252695616613.a] [A161734, A161734.P17907890004486119413.a, A164035, A164035.P9036332813467205424.a]

end A161940

/-! ## A161940.P16196321205673940963

`A164536(n)-6*A081182(n)`
-/

namespace A161940.P16196321205673940963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164536 n - 6 * A081182 n

end

end A161940.P16196321205673940963

namespace A161940

/-- `A164536(n)-6*A081182(n)` -/
def P16196321205673940963.Spec : Prop :=
  ∀ n, P16196321205673940963.a n = A161940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16196321205673940963.correct : P16196321205673940963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161940] [A161940.P16196321205673940963.a, A161940.P16933620252695616613.a] [A081182, A081182.P1222866382750923493.a, A164536, A164536.P17129536928590548975.a]

end A161940

/-! ## A161940.P7249044039873928022

`A083880(n+1)-2*A083880(n)`
-/

namespace A161940.P7249044039873928022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083880 (n + 1) - 2 * A083880 n

end

end A161940.P7249044039873928022

namespace A161940

/-- `A083880(n+1)-2*A083880(n)` -/
def P7249044039873928022.Spec : Prop :=
  ∀ n, P7249044039873928022.a n = A161940 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7249044039873928022.correct : P7249044039873928022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161940] [A161940.P7249044039873928022.a, A161940.P16933620252695616613.a] [A083880, A083880.P16163792197747829543.a]

end A161940

/-! ## A161940.P5513363770054283776

`Δ[A164538(n)]%A164538(n)`
-/

namespace A161940.P5513363770054283776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164538 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A164538 n)

end

end A161940.P5513363770054283776

namespace A161940

/-- `Δ[A164538(n)]%A164538(n)` -/
def P5513363770054283776.Spec : Prop :=
  ∀ n, P5513363770054283776.a n = A161940 n

end A161940

/-!
# A161941: a(n) = ((4+sqrt(2))*(2+sqrt(2))^n + (4-sqrt(2))*(2-sqrt(2))^n)/4.

The programs for A161941, the canonical program `A161941.P13477428835857928440` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161941 has offset 0).

The definition of A161941 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161941.P7237417929695889483

`ogf((2-3x)/(1-4x+2x^2))`
-/

namespace A161941.P7237417929695889483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3] [1, -4, 2] n

end

end A161941.P7237417929695889483

namespace A161941

/-- `ogf((2-3x)/(1-4x+2x^2))` -/
def P7237417929695889483.Spec : Prop :=
  ∀ n, P7237417929695889483.a n = A161941 n

/-- Found by the tactic `generating_function`. -/
theorem P7237417929695889483.correct : P7237417929695889483.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161941, Nat.add_sub_cancel, A161941.P7237417929695889483.a, A161941.P13477428835857928440.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161941

/-! ## A161941.P13477428835857928440

`4*a(n-1)-2*a(n-2)` with `a(0)=2, a(1)=5`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161941

/-- `4*a(n-1)-2*a(n-2)` -/
def P13477428835857928440.Spec : Prop :=
  ∀ n, P13477428835857928440.a n = A161941 n

theorem P13477428835857928440.correct : P13477428835857928440.Spec := by
  intro n
  simp only [A161941]

end A161941

/-! ## A161941.P11889842769935341865

`∑[ceil((2+sqrt(2))*a(n-1))]` with `a(0)=2, a(1)=3`
-/

namespace A161941.P11889842769935341865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  ⌈(2 + Real.sqrt (2 : ℝ)) * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161941.P11889842769935341865

namespace A161941

/-- `∑[ceil((2+sqrt(2))*a(n-1))]` -/
def P11889842769935341865.Spec : Prop :=
  ∀ n, P11889842769935341865.a n = A161941 n

end A161941

/-! ## A161941.P17606612962579703175

`2*(2*a(n-1)-a(n-2))` with `a(0)=2, a(1)=5`
-/

namespace A161941.P17606612962579703175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  2 * (2 * a (n - 1) - a (n - 2))

end

end A161941.P17606612962579703175

namespace A161941

/-- `2*(2*a(n-1)-a(n-2))` -/
def P17606612962579703175.Spec : Prop :=
  ∀ n, P17606612962579703175.a n = A161941 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17606612962579703175.correct : P17606612962579703175.Spec := by
  intro n
  simp only [A161941, Nat.add_sub_cancel, A161941.P17606612962579703175.a, A161941.P13477428835857928440.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A161941

/-! ## A161941.P6798790650783613750

`A001882(Δ[n²])`
-/

namespace A161941.P6798790650783613750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001882 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A161941.P6798790650783613750

namespace A161941

/-- `A001882(Δ[n²])` -/
def P6798790650783613750.Spec : Prop :=
  ∀ n, P6798790650783613750.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6798790650783613750.correct : P6798790650783613750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P6798790650783613750.f1, A161941.P6798790650783613750.a, A161941.P13477428835857928440.a] [A001882, A001882.P2143820425762026234.a]

end A161941

/-! ## A161941.P4482710026084724118

`A001882(2*n)+a(n-1)` with `a(0)=2`
-/

namespace A161941.P4482710026084724118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A001882 (2 * n) + a (n - 1)

end

end A161941.P4482710026084724118

namespace A161941

/-- `A001882(2*n)+a(n-1)` -/
def P4482710026084724118.Spec : Prop :=
  ∀ n, P4482710026084724118.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4482710026084724118.correct : P4482710026084724118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P4482710026084724118.a, A161941.P13477428835857928440.a] [A001882, A001882.P2143820425762026234.a]

end A161941

/-! ## A161941.P17329151375202875138

`A007052(n)+A006012(n)`
-/

namespace A161941.P17329151375202875138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007052 n + A006012 n

end

end A161941.P17329151375202875138

namespace A161941

/-- `A007052(n)+A006012(n)` -/
def P17329151375202875138.Spec : Prop :=
  ∀ n, P17329151375202875138.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17329151375202875138.correct : P17329151375202875138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P17329151375202875138.a, A161941.P13477428835857928440.a] [A006012, A006012.P2662888881248971976.a, A007052, A007052.P1028179172353174515.a]

end A161941

/-! ## A161941.P18181688550629170822

`A030436(2*n)+A007052(n)`
-/

namespace A161941.P18181688550629170822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030436 (2 * n) + A007052 n

end

end A161941.P18181688550629170822

namespace A161941

/-- `A030436(2*n)+A007052(n)` -/
def P18181688550629170822.Spec : Prop :=
  ∀ n, P18181688550629170822.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18181688550629170822.correct : P18181688550629170822.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P18181688550629170822.a, A161941.P13477428835857928440.a] [A007052, A007052.P1028179172353174515.a, A030436, A030436.P1358741159160658929.a]

end A161941

/-! ## A161941.P17917959600359631708

`A062113(2*n)+A006012(n)`
-/

namespace A161941.P17917959600359631708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062113 (2 * n) + A006012 n

end

end A161941.P17917959600359631708

namespace A161941

/-- `A062113(2*n)+A006012(n)` -/
def P17917959600359631708.Spec : Prop :=
  ∀ n, P17917959600359631708.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17917959600359631708.correct : P17917959600359631708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P17917959600359631708.a, A161941.P13477428835857928440.a] [A006012, A006012.P2662888881248971976.a, A062113, A062113.P10854462351995447684.a]

end A161941

/-! ## A161941.P8627536519174483497

`A007052(n)+A056236(n)/2`
-/

namespace A161941.P8627536519174483497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007052 n : ℚ) + (A056236 n : ℚ) / 2

end

end A161941.P8627536519174483497

namespace A161941

/-- `A007052(n)+A056236(n)/2` -/
def P8627536519174483497.Spec : Prop :=
  ∀ n, P8627536519174483497.a n = (A161941 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8627536519174483497.correct : P8627536519174483497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P8627536519174483497.a, A161941.P13477428835857928440.a] [A007052, A007052.P1028179172353174515.a, A056236, A056236.P4307867653412060877.a]

end A161941

/-! ## A161941.P7271055756313555276

`A056236(n)-A106731(n)/2`
-/

namespace A161941.P7271055756313555276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056236 n : ℚ) - (A106731 n : ℚ) / 2

end

end A161941.P7271055756313555276

namespace A161941

/-- `A056236(n)-A106731(n)/2` -/
def P7271055756313555276.Spec : Prop :=
  ∀ n, P7271055756313555276.a n = (A161941 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7271055756313555276.correct : P7271055756313555276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P7271055756313555276.a, A161941.P13477428835857928440.a] [A056236, A056236.P4307867653412060877.a, A106731, A106731.P2851070938052538552.a]

end A161941

/-! ## A161941.P2604639477255414908

`A030436(2*n+1)+A006012(n)`
-/

namespace A161941.P2604639477255414908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030436 (2 * n + 1) + A006012 n

end

end A161941.P2604639477255414908

namespace A161941

/-- `A030436(2*n+1)+A006012(n)` -/
def P2604639477255414908.Spec : Prop :=
  ∀ n, P2604639477255414908.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2604639477255414908.correct : P2604639477255414908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P2604639477255414908.a, A161941.P13477428835857928440.a] [A006012, A006012.P2662888881248971976.a, A030436, A030436.P1358741159160658929.a]

end A161941

/-! ## A161941.P17569687563018855367

`A062112(2*n+1)+A007052(n)`
-/

namespace A161941.P17569687563018855367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062112 (2 * n + 1) + A007052 n

end

end A161941.P17569687563018855367

namespace A161941

/-- `A062112(2*n+1)+A007052(n)` -/
def P17569687563018855367.Spec : Prop :=
  ∀ n, P17569687563018855367.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17569687563018855367.correct : P17569687563018855367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P17569687563018855367.a, A161941.P13477428835857928440.a] [A007052, A007052.P1028179172353174515.a, A062112, A062112.P3126490636662587271.a]

end A161941

/-! ## A161941.P13398544301904313131

`A121720(2*(n+1))+A006012(n)`
-/

namespace A161941.P13398544301904313131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121720 (2 * (n + 1)) + A006012 n

end

end A161941.P13398544301904313131

namespace A161941

/-- `A121720(2*(n+1))+A006012(n)` -/
def P13398544301904313131.Spec : Prop :=
  ∀ n, P13398544301904313131.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13398544301904313131.correct : P13398544301904313131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P13398544301904313131.a, A161941.P13477428835857928440.a] [A006012, A006012.P2662888881248971976.a, A121720, A121720.P4971787196179316548.a]

end A161941

/-! ## A161941.P5818643767475227322

`A006012(n+1)-A062112(2*n)`
-/

namespace A161941.P5818643767475227322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006012 (n + 1) - A062112 (2 * n)

end

end A161941.P5818643767475227322

namespace A161941

/-- `A006012(n+1)-A062112(2*n)` -/
def P5818643767475227322.Spec : Prop :=
  ∀ n, P5818643767475227322.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5818643767475227322.correct : P5818643767475227322.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P5818643767475227322.a, A161941.P13477428835857928440.a] [A006012, A006012.P2662888881248971976.a, A062112, A062112.P3126490636662587271.a]

end A161941

/-! ## A161941.P8184285690629624301

`A056236(n)+A060995(n+1)/2`
-/

namespace A161941.P8184285690629624301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056236 n : ℚ) + (A060995 (n + 1) : ℚ) / 2

end

end A161941.P8184285690629624301

namespace A161941

/-- `A056236(n)+A060995(n+1)/2` -/
def P8184285690629624301.Spec : Prop :=
  ∀ n, P8184285690629624301.a n = (A161941 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8184285690629624301.correct : P8184285690629624301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P8184285690629624301.a, A161941.P13477428835857928440.a] [A056236, A056236.P4307867653412060877.a, A060995, A060995.P18033901739238950703.a]

end A161941

/-! ## A161941.P4600981002235492424

`A030436(2*n)+Δ[A062112(2*n)]`
-/

namespace A161941.P4600981002235492424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062112 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030436 (2 * n) + (f1 (n + 1) - f1 n)

end

end A161941.P4600981002235492424

namespace A161941

/-- `A030436(2*n)+Δ[A062112(2*n)]` -/
def P4600981002235492424.Spec : Prop :=
  ∀ n, P4600981002235492424.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4600981002235492424.correct : P4600981002235492424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P4600981002235492424.f1, A161941.P4600981002235492424.a, A161941.P13477428835857928440.a] [A030436, A030436.P1358741159160658929.a, A062112, A062112.P3126490636662587271.a]

end A161941

/-! ## A161941.P14651577559814805932

`A030436(2*n+1)+A030436(2*n)`
-/

namespace A161941.P14651577559814805932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030436 (2 * n + 1) + A030436 (2 * n)

end

end A161941.P14651577559814805932

namespace A161941

/-- `A030436(2*n+1)+A030436(2*n)` -/
def P14651577559814805932.Spec : Prop :=
  ∀ n, P14651577559814805932.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14651577559814805932.correct : P14651577559814805932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P14651577559814805932.a, A161941.P13477428835857928440.a] [A030436, A030436.P1358741159160658929.a]

end A161941

/-! ## A161941.P11275207257043042869

`A062113(2*n)+A062112(2*n+1)`
-/

namespace A161941.P11275207257043042869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062113 (2 * n) + A062112 (2 * n + 1)

end

end A161941.P11275207257043042869

namespace A161941

/-- `A062113(2*n)+A062112(2*n+1)` -/
def P11275207257043042869.Spec : Prop :=
  ∀ n, P11275207257043042869.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11275207257043042869.correct : P11275207257043042869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P11275207257043042869.a, A161941.P13477428835857928440.a] [A062112, A062112.P3126490636662587271.a, A062113, A062113.P10854462351995447684.a]

end A161941

/-! ## A161941.P5860238015199683152

`A121720(2*(n+1))+A062112(2*n+1)`
-/

namespace A161941.P5860238015199683152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121720 (2 * (n + 1)) + A062112 (2 * n + 1)

end

end A161941.P5860238015199683152

namespace A161941

/-- `A121720(2*(n+1))+A062112(2*n+1)` -/
def P5860238015199683152.Spec : Prop :=
  ∀ n, P5860238015199683152.a n = A161941 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5860238015199683152.correct : P5860238015199683152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161941] [A161941.P5860238015199683152.a, A161941.P13477428835857928440.a] [A062112, A062112.P3126490636662587271.a, A121720, A121720.P4971787196179316548.a]

end A161941

/-!
# A161942: Odd part of sum of divisors of n.

The programs for A161942, the canonical program `A161942.P13275340347351870099` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161942 has offset 1).

The definition of A161942 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161942.P13275340347351870099

`A337194(n+1)-1`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A161942

/-- `A337194(n+1)-1` -/
def P13275340347351870099.Spec : Prop :=
  ∀ n, P13275340347351870099.a n = A161942 (n + 1)

theorem P13275340347351870099.correct : P13275340347351870099.Spec := by
  intro n
  simp only [A161942, Nat.add_sub_cancel]

end A161942

/-! ## A161942.P15197226473693561929

`A000265(A000203(n+1))`
-/

namespace A161942.P15197226473693561929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A000203 (n + 1)).toNat

end

end A161942.P15197226473693561929

namespace A161942

/-- `A000265(A000203(n+1))` -/
def P15197226473693561929.Spec : Prop :=
  ∀ n, P15197226473693561929.a n = A161942 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15197226473693561929.correct : P15197226473693561929.Spec := by
  intro n
  simp only [A161942, Nat.add_sub_cancel, A161942.P15197226473693561929.a, A161942.P13275340347351870099.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000265, A000265.P16482698636471710744.a, A337194, A337194.P4155582429332426889.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A161942

/-! ## A161942.P13740246805149063212

`A000265(∑{d}[1+n, #])`
-/

namespace A161942.P13740246805149063212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A161942.P13740246805149063212

namespace A161942

/-- `A000265(∑{d}[1+n, #])` -/
def P13740246805149063212.Spec : Prop :=
  ∀ n, P13740246805149063212.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P3408445679009269339

`A171435(2*∑{d}[n+1, #])`
-/

namespace A161942.P3408445679009269339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (2 * (∑ d ∈ Nat.divisors (f1 n), d))

end

end A161942.P3408445679009269339

namespace A161942

/-- `A171435(2*∑{d}[n+1, #])` -/
def P3408445679009269339.Spec : Prop :=
  ∀ n, P3408445679009269339.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P5911774053472988834

`A342671(n+1)*A348992(n+1)`
-/

namespace A161942.P5911774053472988834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342671 (n + 1) * A348992 (n + 1)

end

end A161942.P5911774053472988834

namespace A161942

/-- `A342671(n+1)*A348992(n+1)` -/
def P5911774053472988834.Spec : Prop :=
  ∀ n, P5911774053472988834.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P12868453567441132703

`A336457(n+1)*A379473(n+1)`
-/

namespace A161942.P12868453567441132703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336457 (n + 1) * A379473 (n + 1)

end

end A161942.P12868453567441132703

namespace A161942

/-- `A336457(n+1)*A379473(n+1)` -/
def P12868453567441132703.Spec : Prop :=
  ∀ n, P12868453567441132703.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P3957185390994571468

`A000203(n+1)/A082903(n+1)`
-/

namespace A161942.P3957185390994571468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A082903 (n + 1) : ℚ)

end

end A161942.P3957185390994571468

namespace A161942

/-- `A000203(n+1)/A082903(n+1)` -/
def P3957185390994571468.Spec : Prop :=
  ∀ n, P3957185390994571468.a n = (A161942 (n + 1) : ℚ)

end A161942

/-! ## A161942.P4987308923493895059

`lcm(A348992(n+1), A351544(n+1))`
-/

namespace A161942.P4987308923493895059
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A348992 (n + 1)) (A351544 (n + 1))

end

end A161942.P4987308923493895059

namespace A161942

/-- `lcm(A348992(n+1), A351544(n+1))` -/
def P4987308923493895059.Spec : Prop :=
  ∀ n, (P4987308923493895059.a n : ℤ) = A161942 (n + 1)

end A161942

/-! ## A161942.P16390749685116709892

`A003961(A350073(n+1))`
-/

namespace A161942.P16390749685116709892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A350073 (n + 1)).toNat

end

end A161942.P16390749685116709892

namespace A161942

/-- `A003961(A350073(n+1))` -/
def P16390749685116709892.Spec : Prop :=
  ∀ n, P16390749685116709892.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P14542847770518010538

`A354091(A354095(n+1))`
-/

namespace A161942.P14542847770518010538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354091 (A354095 (n + 1)).toNat

end

end A161942.P14542847770518010538

namespace A161942

/-- `A354091(A354095(n+1))` -/
def P14542847770518010538.Spec : Prop :=
  ∀ n, P14542847770518010538.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P12780345235958809977

`A014681(A337194(n+1))`
-/

namespace A161942.P12780345235958809977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A337194 (n + 1)).toNat

end

end A161942.P12780345235958809977

namespace A161942

/-- `A014681(A337194(n+1))` -/
def P12780345235958809977.Spec : Prop :=
  ∀ n, P12780345235958809977.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P5745560535091511615

`A353412(2*A000203(n+1))`
-/

namespace A161942.P5745560535091511615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353412 (2 * A000203 (n + 1)).toNat

end

end A161942.P5745560535091511615

namespace A161942

/-- `A353412(2*A000203(n+1))` -/
def P5745560535091511615.Spec : Prop :=
  ∀ n, P5745560535091511615.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P4092786640063508634

`A086767(A002659(n+1))`
-/

namespace A161942.P4092786640063508634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086767 (A002659 (n + 1)).toNat

end

end A161942.P4092786640063508634

namespace A161942

/-- `A086767(A002659(n+1))` -/
def P4092786640063508634.Spec : Prop :=
  ∀ n, P4092786640063508634.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P2479245980439036613

`A028234(A074400(n+1))`
-/

namespace A161942.P2479245980439036613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (A074400 (n + 1)).toNat

end

end A161942.P2479245980439036613

namespace A161942

/-- `A028234(A074400(n+1))` -/
def P2479245980439036613.Spec : Prop :=
  ∀ n, P2479245980439036613.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P1605121841538793901

`A093803(A239050(n+1))`
-/

namespace A161942.P1605121841538793901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093803 (A239050 (n + 1)).toNat

end

end A161942.P1605121841538793901

namespace A161942

/-- `A093803(A239050(n+1))` -/
def P1605121841538793901.Spec : Prop :=
  ∀ n, P1605121841538793901.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P16564636429833013789

`A127197(A067161(n+1))`
-/

namespace A161942.P16564636429833013789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127197 (A067161 (n + 1)).toNat

end

end A161942.P16564636429833013789

namespace A161942

/-- `A127197(A067161(n+1))` -/
def P16564636429833013789.Spec : Prop :=
  ∀ n, P16564636429833013789.a n = A161942 (n + 1)

end A161942

/-! ## A161942.P7256119079198336362

`gcd(∏[2*n+1], ∑{d}[n+1, #])`
-/

namespace A161942.P7256119079198336362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (∏ j ∈ Finset.range (n + 1), f1 j) (∑ d ∈ Nat.divisors (f2 n), d)

end

end A161942.P7256119079198336362

namespace A161942

/-- `gcd(∏[2*n+1], ∑{d}[n+1, #])` -/
def P7256119079198336362.Spec : Prop :=
  ∀ n, (P7256119079198336362.a n : ℤ) = A161942 (n + 1)

end A161942

/-!
# A161943: Number of different equations that can be made by summing numbers from 1 to n and using every number not more than once.

The programs for A161943, there is no canonical definition to state claims against.
-/

/-! ## A161943.P14861907998873815212

`∑[Δ[A007576(n)]/2]`
-/

namespace A161943.P14861907998873815212
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007576 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161943.P14861907998873815212

/-! ## A161943.P10617682168428728274

`floor(A007576(n+1)/2)`
-/

namespace A161943.P10617682168428728274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A007576 (n + 1) : ℚ) / 2⌋

end

end A161943.P10617682168428728274

/-! ## A161943.P9778247521226409634

`A004524(A007576(n+1))`
-/

namespace A161943.P9778247521226409634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A007576 (n + 1)).toNat

end

end A161943.P9778247521226409634

/-! ## A161943.P10504378439890313935

`A381781(A192663(n))`
-/

namespace A161943.P10504378439890313935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381781 (A192663 n).toNat

end

end A161943.P10504378439890313935

/-!
# A161944: a(n) = ((4+sqrt(2))*(3+sqrt(2))^n + (4-sqrt(2))*(3-sqrt(2))^n)/4.

The programs for A161944, the canonical program `A161944.P3131211168790516510` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161944 has offset 0).

The definition of A161944 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((4+sqrt(2))*(3+sqrt(2))^n+(4-sqrt(2))*(3-sqrt(2))^n)/4` (program `A161944.P2501771887666919676`, by `A161944.P2501771887666919676.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161944.P7609218375049877630

`ogf((2-5x)/(1-6x+7x^2))`
-/

namespace A161944.P7609218375049877630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -5] [1, -6, 7] n

end

end A161944.P7609218375049877630

namespace A161944

/-- `ogf((2-5x)/(1-6x+7x^2))` -/
def P7609218375049877630.Spec : Prop :=
  ∀ n, P7609218375049877630.a n = A161944 n

/-- Found by the tactic `generating_function`. -/
theorem P7609218375049877630.correct : P7609218375049877630.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161944, Nat.add_sub_cancel, A161944.P7609218375049877630.a, A161944.P3131211168790516510.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161944

/-! ## A161944.P3131211168790516510

`6*a(n-1)-7*a(n-2)` with `a(0)=2, a(1)=7`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161944

/-- `6*a(n-1)-7*a(n-2)` -/
def P3131211168790516510.Spec : Prop :=
  ∀ n, P3131211168790516510.a n = A161944 n

theorem P3131211168790516510.correct : P3131211168790516510.Spec := by
  intro n
  simp only [A161944]

end A161944

/-! ## A161944.P2501771887666919676

`((4+sqrt(2))*(3+sqrt(2))^n+(4-sqrt(2))*(3-sqrt(2))^n)/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A161944.P2501771887666919676
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((4 + Real.sqrt (2 : ℝ)) * (3 + Real.sqrt (2 : ℝ)) ^ n + (4 - Real.sqrt (2 : ℝ)) * (3 - Real.sqrt (2 : ℝ)) ^ n) / 4

end

end A161944.P2501771887666919676

namespace A161944

/-- `((4+sqrt(2))*(3+sqrt(2))^n+(4-sqrt(2))*(3-sqrt(2))^n)/4` -/
def P2501771887666919676.Spec : Prop :=
  ∀ n, P2501771887666919676.a n = (A161944 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2501771887666919676.correct : P2501771887666919676.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A161944, Nat.add_sub_cancel, A161944.P2501771887666919676.a, A161944.P3131211168790516510.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A161944, Nat.add_sub_cancel, A161944.P2501771887666919676.a, A161944.P3131211168790516510.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A161944

/-! ## A161944.P9599420712294576796

`∑{#}[n, C(n, #)*A161941(#)]`
-/

namespace A161944.P9599420712294576796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A161941 k

end

end A161944.P9599420712294576796

namespace A161944

/-- `∑{#}[n, C(n, #)*A161941(#)]` -/
def P9599420712294576796.Spec : Prop :=
  ∀ n, P9599420712294576796.a n = A161944 n

end A161944

/-! ## A161944.P15774684343699079605

`A086351(n)+A083878(n)`
-/

namespace A161944.P15774684343699079605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086351 n + A083878 n

end

end A161944.P15774684343699079605

namespace A161944

/-- `A086351(n)+A083878(n)` -/
def P15774684343699079605.Spec : Prop :=
  ∀ n, P15774684343699079605.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15774684343699079605.correct : P15774684343699079605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P15774684343699079605.a, A161944.P3131211168790516510.a] [A083878, A083878.P9255728644352349424.a, A086351, A086351.P5732003736721579715.a, A081179, A081179.P11786165712224295539.a]

end A161944

/-! ## A161944.P2536794000915118574

`A163606(n)-∑[A102285(n)]`
-/

namespace A161944.P2536794000915118574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163606 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161944.P2536794000915118574

namespace A161944

/-- `A163606(n)-∑[A102285(n)]` -/
def P2536794000915118574.Spec : Prop :=
  ∀ n, P2536794000915118574.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2536794000915118574.correct : P2536794000915118574.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P2536794000915118574.f1, A161944.P2536794000915118574.a, A161944.P3131211168790516510.a] [A102285, A102285.P2644579289363652315.a, A163606, A163606.P404356851543253425.a]

end A161944

/-! ## A161944.P11254531071531494527

`Δ[A083878(n)]-A081179(n)`
-/

namespace A161944.P11254531071531494527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083878 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A081179 n

end

end A161944.P11254531071531494527

namespace A161944

/-- `Δ[A083878(n)]-A081179(n)` -/
def P11254531071531494527.Spec : Prop :=
  ∀ n, P11254531071531494527.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11254531071531494527.correct : P11254531071531494527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P11254531071531494527.f1, A161944.P11254531071531494527.a, A161944.P3131211168790516510.a] [A081179, A081179.P11786165712224295539.a, A083878, A083878.P9255728644352349424.a]

end A161944

/-! ## A161944.P9488612918846313191

`A034999(n+1)-A081179(n)`
-/

namespace A161944.P9488612918846313191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034999 (n + 1) - A081179 n

end

end A161944.P9488612918846313191

namespace A161944

/-- `A034999(n+1)-A081179(n)` -/
def P9488612918846313191.Spec : Prop :=
  ∀ n, P9488612918846313191.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9488612918846313191.correct : P9488612918846313191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P9488612918846313191.a, A161944.P3131211168790516510.a] [A034999, A034999.P17711535715265857596.a, A081179, A081179.P11786165712224295539.a]

end A161944

/-! ## A161944.P12555823842848021253

`A163606(n)-A081179(n+1)`
-/

namespace A161944.P12555823842848021253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163606 n - A081179 (n + 1)

end

end A161944.P12555823842848021253

namespace A161944

/-- `A163606(n)-A081179(n+1)` -/
def P12555823842848021253.Spec : Prop :=
  ∀ n, P12555823842848021253.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12555823842848021253.correct : P12555823842848021253.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P12555823842848021253.a, A161944.P3131211168790516510.a] [A081179, A081179.P11786165712224295539.a, A163606, A163606.P404356851543253425.a]

end A161944

/-! ## A161944.P17263149239774599816

`2*A086351(n)-A081179(n)`
-/

namespace A161944.P17263149239774599816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A086351 n - A081179 n

end

end A161944.P17263149239774599816

namespace A161944

/-- `2*A086351(n)-A081179(n)` -/
def P17263149239774599816.Spec : Prop :=
  ∀ n, P17263149239774599816.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17263149239774599816.correct : P17263149239774599816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P17263149239774599816.a, A161944.P3131211168790516510.a] [A081179, A081179.P11786165712224295539.a, A086351, A086351.P5732003736721579715.a]

end A161944

/-! ## A161944.P2901401074137954286

`A164033(n)-2*A081179(n)`
-/

namespace A161944.P2901401074137954286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164033 n - 2 * A081179 n

end

end A161944.P2901401074137954286

namespace A161944

/-- `A164033(n)-2*A081179(n)` -/
def P2901401074137954286.Spec : Prop :=
  ∀ n, P2901401074137954286.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2901401074137954286.correct : P2901401074137954286.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P2901401074137954286.a, A161944.P3131211168790516510.a] [A081179, A081179.P11786165712224295539.a, A164033, A164033.P16803040542595088710.a]

end A161944

/-! ## A161944.P3939980401870119640

`A086351(n+1)-2*A102285(n)`
-/

namespace A161944.P3939980401870119640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086351 (n + 1) - 2 * A102285 n

end

end A161944.P3939980401870119640

namespace A161944

/-- `A086351(n+1)-2*A102285(n)` -/
def P3939980401870119640.Spec : Prop :=
  ∀ n, P3939980401870119640.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3939980401870119640.correct : P3939980401870119640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P3939980401870119640.a, A161944.P3131211168790516510.a] [A086351, A086351.P5732003736721579715.a, A102285, A102285.P2644579289363652315.a, A081179, A081179.P11786165712224295539.a]

end A161944

/-! ## A161944.P6550047033643265598

`A163606(n)-A081179(n)-A102285(n)`
-/

namespace A161944.P6550047033643265598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163606 n - A081179 n - A102285 n

end

end A161944.P6550047033643265598

namespace A161944

/-- `A163606(n)-A081179(n)-A102285(n)` -/
def P6550047033643265598.Spec : Prop :=
  ∀ n, P6550047033643265598.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6550047033643265598.correct : P6550047033643265598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P6550047033643265598.a, A161944.P3131211168790516510.a] [A081179, A081179.P11786165712224295539.a, A102285, A102285.P2644579289363652315.a, A163606, A163606.P404356851543253425.a]

end A161944

/-! ## A161944.P2303408209565500883

`A000129(n+1)+A084155(n+1)+A084155(n)`
-/

namespace A161944.P2303408209565500883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) + (A084155 (n + 1) + A084155 n)

end

end A161944.P2303408209565500883

namespace A161944

/-- `A000129(n+1)+A084155(n+1)+A084155(n)` -/
def P2303408209565500883.Spec : Prop :=
  ∀ n, P2303408209565500883.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2303408209565500883.correct : P2303408209565500883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P2303408209565500883.a, A161944.P3131211168790516510.a] [A000129, A000129.P3563729298025900801.a, A084155, A084155.P15414191081316675539.a]

end A161944

/-! ## A161944.P2450106824595270094

`A086351(n+1)-(A086351(n)+A081179(n+1))`
-/

namespace A161944.P2450106824595270094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086351 (n + 1) - (A086351 n + A081179 (n + 1))

end

end A161944.P2450106824595270094

namespace A161944

/-- `A086351(n+1)-(A086351(n)+A081179(n+1))` -/
def P2450106824595270094.Spec : Prop :=
  ∀ n, P2450106824595270094.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2450106824595270094.correct : P2450106824595270094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P2450106824595270094.a, A161944.P3131211168790516510.a] [A081179, A081179.P11786165712224295539.a, A086351, A086351.P5732003736721579715.a]

end A161944

/-! ## A161944.P12851886887137235734

`∑[A164037(n)]+2-A164037(n)`
-/

namespace A161944.P12851886887137235734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164037 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A164037 n)

end

end A161944.P12851886887137235734

namespace A161944

/-- `∑[A164037(n)]+2-A164037(n)` -/
def P12851886887137235734.Spec : Prop :=
  ∀ n, P12851886887137235734.a n = A161944 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12851886887137235734.correct : P12851886887137235734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P12851886887137235734.f1, A161944.P12851886887137235734.a, A161944.P3131211168790516510.a] [A164037, A164037.P11886895226651760235.a]

end A161944

/-! ## A161944.P2977507044843236842

`Δ[A162270(n)/2-A102285(n)]`
-/

namespace A161944.P2977507044843236842
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162270 n : ℚ) / 2 - (A102285 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161944.P2977507044843236842

namespace A161944

/-- `Δ[A162270(n)/2-A102285(n)]` -/
def P2977507044843236842.Spec : Prop :=
  ∀ n, P2977507044843236842.a n = (A161944 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2977507044843236842.correct : P2977507044843236842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P2977507044843236842.f1, A161944.P2977507044843236842.a, A161944.P3131211168790516510.a] [A102285, A102285.P2644579289363652315.a, A162270, A162270.P299828216089557535.a]

end A161944

/-! ## A161944.P13433926020080734775

`Δ[A163348(n)/2]-A163348(n)`
-/

namespace A161944.P13433926020080734775
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163348 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A163348 n : ℚ)

end

end A161944.P13433926020080734775

namespace A161944

/-- `Δ[A163348(n)/2]-A163348(n)` -/
def P13433926020080734775.Spec : Prop :=
  ∀ n, P13433926020080734775.a n = (A161944 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13433926020080734775.correct : P13433926020080734775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161944] [A161944.P13433926020080734775.f1, A161944.P13433926020080734775.a, A161944.P3131211168790516510.a] [A163348, A163348.P6387643395593519922.a]

end A161944

/-! ## A161944.P14580965772233113466

`A164033(n+3)%Δ[A164033(n)]`
-/

namespace A161944.P14580965772233113466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164033 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A164033 (n + 3)) (f1 (n + 1) - f1 n)

end

end A161944.P14580965772233113466

namespace A161944

/-- `A164033(n+3)%Δ[A164033(n)]` -/
def P14580965772233113466.Spec : Prop :=
  ∀ n, P14580965772233113466.a n = A161944 n

end A161944

/-! ## A161944.P16498480547351864406

`∑{#}[n, (-1)^(n-#)*C(n, #)*A162356(#)]`
-/

namespace A161944.P16498480547351864406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A162356 k : ℚ)

end

end A161944.P16498480547351864406

namespace A161944

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A162356(#)]` -/
def P16498480547351864406.Spec : Prop :=
  ∀ n, P16498480547351864406.a n = (A161944 n : ℚ)

end A161944

/-!
# A161945: Numbers k such that the three consecutive odd numbers {k,k+2,k+4} are all composite.

The programs for A161945, the canonical program `A161945.P6716022411705922474` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161945 has offset 1).

The definition of A161945 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A099019, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A161945.P6716022411705922474

`A099019(n+1)-2`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A161945

/-- `A099019(n+1)-2` -/
def P6716022411705922474.Spec : Prop :=
  ∀ n, P6716022411705922474.a n = A161945 (n + 1)

theorem P6716022411705922474.correct : P6716022411705922474.Spec := by
  intro n
  simp only [A161945, Nat.add_sub_cancel]

end A161945

/-! ## A161945.P10883871699244610360

`A129822(1+3*n)`
-/

namespace A161945.P10883871699244610360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129822 (1 + 3 * n)

end

end A161945.P10883871699244610360

namespace A161945

/-- `A129822(1+3*n)` -/
def P10883871699244610360.Spec : Prop :=
  ∀ n, P10883871699244610360.a n = A161945 (n + 1)

end A161945

/-! ## A161945.P12864051092008803043

`record[A129822(n+1)/dr((n²+8)²)]`
-/

namespace A161945.P12864051092008803043
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129822 (n + 1) : ℚ) / (SequenceMachineLib.digitalRoot ((n ^ 2 + 8) ^ 2 : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161945.P12864051092008803043

namespace A161945

/-- `record[A129822(n+1)/dr((n²+8)²)]` -/
def P12864051092008803043.Spec : Prop :=
  ∀ n, P12864051092008803043.a n = (A161945 (n + 1) : ℚ)

end A161945

/-! ## A161945.P3248552616037163228

`A129822(A008486(n+1))-4`
-/

namespace A161945.P3248552616037163228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129822 (A008486 (n + 1)).toNat - 4

end

end A161945.P3248552616037163228

namespace A161945

/-- `A129822(A008486(n+1))-4` -/
def P3248552616037163228.Spec : Prop :=
  ∀ n, P3248552616037163228.a n = A161945 (n + 1)

end A161945

/-! ## A161945.P5280554665739584570

`lt[4, A007920(n^(n%2))]`
-/

namespace A161945.P5280554665739584570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (n ^ (n % 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161945.P5280554665739584570

namespace A161945

/-- `lt[4, A007920(n^(n%2))]` -/
def P5280554665739584570.Spec : Prop :=
  ∀ n, (P5280554665739584570.a n : ℤ) = A161945 (n + 1)

end A161945

/-! ## A161945.P561924697883026639

`lt[9, A266222(A007920(n))]`
-/

namespace A161945.P561924697883026639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266222 (A007920 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161945.P561924697883026639

namespace A161945

/-- `lt[9, A266222(A007920(n))]` -/
def P561924697883026639.Spec : Prop :=
  ∀ n, (P561924697883026639.a n : ℤ) = A161945 (n + 1)

end A161945

/-! ## A161945.P5427254603274285442

`A023444(A099019(n+1))`
-/

namespace A161945.P5427254603274285442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A099019 (n + 1)).toNat

end

end A161945.P5427254603274285442

namespace A161945

/-- `A023444(A099019(n+1))` -/
def P5427254603274285442.Spec : Prop :=
  ∀ n, P5427254603274285442.a n = A161945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5427254603274285442.correct : P5427254603274285442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161945] [A161945.P5427254603274285442.a, A161945.P6716022411705922474.a] [A023444, A023444.P8712163668128210297.a, A099019, A099019.P264222523887219230.f1, A099019.P264222523887219230.f2, A099019.P264222523887219230.a, A269345, A269345.P4206844201345878076.a, A061673, A061673.P6703242266188128252.f1, A061673.P6703242266188128252.f2, A061673.P6703242266188128252.a, A175851, A175851.P13592010490707745070.a]

end A161945

/-! ## A161945.P18039665111506961794

`A023447(A099019(n+1)+3)`
-/

namespace A161945.P18039665111506961794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023447 (A099019 (n + 1) + 3).toNat

end

end A161945.P18039665111506961794

namespace A161945

/-- `A023447(A099019(n+1)+3)` -/
def P18039665111506961794.Spec : Prop :=
  ∀ n, P18039665111506961794.a n = A161945 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18039665111506961794.correct : P18039665111506961794.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161945] [A161945.P18039665111506961794.a, A161945.P6716022411705922474.a] [A023447, A023447.P1511845102663344607.a, A099019, A099019.P264222523887219230.f1, A099019.P264222523887219230.f2, A099019.P264222523887219230.a, A269345, A269345.P4206844201345878076.a, A061673, A061673.P6703242266188128252.f1, A061673.P6703242266188128252.f2, A061673.P6703242266188128252.a, A175851, A175851.P13592010490707745070.a]

end A161945

/-! ## A161945.P17041527376414369999

`A283555(n+1)-7`
-/

namespace A161945.P17041527376414369999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283555 (n + 1) - 7

end

end A161945.P17041527376414369999

namespace A161945

/-- `A283555(n+1)-7` -/
def P17041527376414369999.Spec : Prop :=
  ∀ n, P17041527376414369999.a n = A161945 (n + 1)

end A161945

/-! ## A161945.P16073036109446632420

`A023449(A283555(n+1))`
-/

namespace A161945.P16073036109446632420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023449 (A283555 (n + 1)).toNat

end

end A161945.P16073036109446632420

namespace A161945

/-- `A023449(A283555(n+1))` -/
def P16073036109446632420.Spec : Prop :=
  ∀ n, P16073036109446632420.a n = A161945 (n + 1)

end A161945

/-!
# A161946: Odd part of sum of unitary divisors of n.

The programs for A161946, the canonical program `A161946.P965283892318521115` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161946 has offset 1).

The definition of A161946 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161946.P965283892318521115

`A000265(A034448(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A161946

/-- `A000265(A034448(n+1))` -/
def P965283892318521115.Spec : Prop :=
  ∀ n, P965283892318521115.a n = A161946 (n + 1)

theorem P965283892318521115.correct : P965283892318521115.Spec := by
  intro n
  simp only [A161946, Nat.add_sub_cancel]

end A161946

/-! ## A161946.P8208368509137822786

`∏{p}[n+1, A000265(#^val(n+1, #)+1)]`
-/

namespace A161946.P8208368509137822786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A000265 (p ^ SequenceMachineLib.valuation (n + 1) p + 1)

end

end A161946.P8208368509137822786

namespace A161946

/-- `∏{p}[n+1, A000265(#^val(n+1, #)+1)]` -/
def P8208368509137822786.Spec : Prop :=
  ∀ n, P8208368509137822786.a n = A161946 (n + 1)

end A161946

/-! ## A161946.P4272479825964014082

`A171435(2*A034448(n+1))`
-/

namespace A161946.P4272479825964014082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (2 * A034448 (n + 1)).toNat

end

end A161946.P4272479825964014082

namespace A161946

/-- `A171435(2*A034448(n+1))` -/
def P4272479825964014082.Spec : Prop :=
  ∀ n, P4272479825964014082.a n = A161946 (n + 1)

end A161946

/-! ## A161946.P11783709055514245747

`A153733(A034448(n+1)-1)+1`
-/

namespace A161946.P11783709055514245747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153733 (A034448 (n + 1) - 1).toNat + 1

end

end A161946.P11783709055514245747

namespace A161946

/-- `A153733(A034448(n+1)-1)+1` -/
def P11783709055514245747.Spec : Prop :=
  ∀ n, P11783709055514245747.a n = A161946 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11783709055514245747.correct : P11783709055514245747.Spec := by
  sequence_tactic Tactics.window7_closers_references [A161946] [A161946.P11783709055514245747.a, A161946.P965283892318521115.a] [A000265, A000265.P16482698636471710744.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A153733, A153733.P10755713114946739736.a, A254503, A254503.P16877197465467938331.a, A331739, A331739.P457850794578440847.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, A000010, A000010.P4673923239450215316.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a]

end A161946

/-! ## A161946.P14026359136559268380

`A034448(n+1)/A006519(A107749(n+1))`
-/

namespace A161946.P14026359136559268380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A034448 (n + 1) : ℚ) / (A006519 (A107749 (n + 1)).toNat : ℚ)

end

end A161946.P14026359136559268380

namespace A161946

/-- `A034448(n+1)/A006519(A107749(n+1))` -/
def P14026359136559268380.Spec : Prop :=
  ∀ n, P14026359136559268380.a n = (A161946 (n + 1) : ℚ)

end A161946

/-! ## A161946.P3802168602289409771

`A139391(2*A034448(n+1))`
-/

namespace A161946.P3802168602289409771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139391 (2 * A034448 (n + 1)).toNat

end

end A161946.P3802168602289409771

namespace A161946

/-- `A139391(2*A034448(n+1))` -/
def P3802168602289409771.Spec : Prop :=
  ∀ n, P3802168602289409771.a n = A161946 (n + 1)

end A161946

/-! ## A161946.P694789182451048168

`A028234(A343569(n+1))`
-/

namespace A161946.P694789182451048168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (A343569 (n + 1)).toNat

end

end A161946.P694789182451048168

namespace A161946

/-- `A028234(A343569(n+1))` -/
def P694789182451048168.Spec : Prop :=
  ∀ n, P694789182451048168.a n = A161946 (n + 1)

end A161946

/-! ## A161946.P2902896549462011947

`gcd(A034448(n+1), A323499(n+2))`
-/

namespace A161946.P2902896549462011947
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A034448 (n + 1)) (A323499 (n + 2))

end

end A161946.P2902896549462011947

namespace A161946

/-- `gcd(A034448(n+1), A323499(n+2))` -/
def P2902896549462011947.Spec : Prop :=
  ∀ n, (P2902896549462011947.a n : ℤ) = A161946 (n + 1)

end A161946

/-!
# A161947: a(n) = ((4+sqrt(2))*(5+sqrt(2))^n + (4-sqrt(2))*(5-sqrt(2))^n)/4.

The programs for A161947, the canonical program `A161947.P2424963393875316085` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161947 has offset 0).

The definition of A161947 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((4+sqrt(2))*(5+sqrt(2))^n+(4-sqrt(2))*(5-sqrt(2))^n)/4` (program `A161947.P8728578672225633516`, by `A161947.P8728578672225633516.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161947.P14135787409250961256

`ogf((2-9x)/(1-10x+23x^2))`
-/

namespace A161947.P14135787409250961256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -9] [1, -10, 23] n

end

end A161947.P14135787409250961256

namespace A161947

/-- `ogf((2-9x)/(1-10x+23x^2))` -/
def P14135787409250961256.Spec : Prop :=
  ∀ n, P14135787409250961256.a n = A161947 n

/-- Found by the tactic `generating_function`. -/
theorem P14135787409250961256.correct : P14135787409250961256.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161947, Nat.add_sub_cancel, A161947.P14135787409250961256.a, A161947.P2424963393875316085.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161947

/-! ## A161947.P2424963393875316085

`10*a(n-1)-23*a(n-2)` with `a(0)=2, a(1)=11`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161947

/-- `10*a(n-1)-23*a(n-2)` -/
def P2424963393875316085.Spec : Prop :=
  ∀ n, P2424963393875316085.a n = A161947 n

theorem P2424963393875316085.correct : P2424963393875316085.Spec := by
  intro n
  simp only [A161947]

end A161947

/-! ## A161947.P8728578672225633516

`((4+sqrt(2))*(5+sqrt(2))^n+(4-sqrt(2))*(5-sqrt(2))^n)/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A161947.P8728578672225633516
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((4 + Real.sqrt (2 : ℝ)) * (5 + Real.sqrt (2 : ℝ)) ^ n + (4 - Real.sqrt (2 : ℝ)) * (5 - Real.sqrt (2 : ℝ)) ^ n) / 4

end

end A161947.P8728578672225633516

namespace A161947

/-- `((4+sqrt(2))*(5+sqrt(2))^n+(4-sqrt(2))*(5-sqrt(2))^n)/4` -/
def P8728578672225633516.Spec : Prop :=
  ∀ n, P8728578672225633516.a n = (A161947 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P8728578672225633516.correct : P8728578672225633516.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A161947, Nat.add_sub_cancel, A161947.P8728578672225633516.a, A161947.P2424963393875316085.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A161947, Nat.add_sub_cancel, A161947.P8728578672225633516.a, A161947.P2424963393875316085.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A161947

/-! ## A161947.P2317540279472286132

`Δ[A083880(n)/2]`
-/

namespace A161947.P2317540279472286132
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083880 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161947.P2317540279472286132

namespace A161947

/-- `Δ[A083880(n)/2]` -/
def P2317540279472286132.Spec : Prop :=
  ∀ n, P2317540279472286132.a n = (A161947 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2317540279472286132.correct : P2317540279472286132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161947] [A161947.P2317540279472286132.f1, A161947.P2317540279472286132.a, A161947.P2424963393875316085.a] [A083880, A083880.P16163792197747829543.a]

end A161947

/-! ## A161947.P10736752744983899411

`∑{#}[n, C(n, #)*A162356(#)]`
-/

namespace A161947.P10736752744983899411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A162356 k

end

end A161947.P10736752744983899411

namespace A161947

/-- `∑{#}[n, C(n, #)*A162356(#)]` -/
def P10736752744983899411.Spec : Prop :=
  ∀ n, P10736752744983899411.a n = A161947 n

end A161947

/-! ## A161947.P7710228199254396319

`A163605(n)-A164031(n)`
-/

namespace A161947.P7710228199254396319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163605 n - A164031 n

end

end A161947.P7710228199254396319

namespace A161947

/-- `A163605(n)-A164031(n)` -/
def P7710228199254396319.Spec : Prop :=
  ∀ n, P7710228199254396319.a n = A161947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7710228199254396319.correct : P7710228199254396319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161947] [A161947.P7710228199254396319.a, A161947.P2424963393875316085.a] [A163605, A163605.P2247594589615427050.a, A164031, A164031.P2951985782430388968.a]

end A161947

/-! ## A161947.P3353566305593978971

`2*A161734(n)-A081182(n)`
-/

namespace A161947.P3353566305593978971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A161734 n - A081182 n

end

end A161947.P3353566305593978971

namespace A161947

/-- `2*A161734(n)-A081182(n)` -/
def P3353566305593978971.Spec : Prop :=
  ∀ n, P3353566305593978971.a n = A161947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3353566305593978971.correct : P3353566305593978971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161947] [A161947.P3353566305593978971.a, A161947.P2424963393875316085.a] [A081182, A081182.P1222866382750923493.a, A161734, A161734.P17907890004486119413.a]

end A161947

/-! ## A161947.P12697240737627994914

`A164035(n)-2*A081182(n)`
-/

namespace A161947.P12697240737627994914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164035 n - 2 * A081182 n

end

end A161947.P12697240737627994914

namespace A161947

/-- `A164035(n)-2*A081182(n)` -/
def P12697240737627994914.Spec : Prop :=
  ∀ n, P12697240737627994914.a n = A161947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12697240737627994914.correct : P12697240737627994914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161947] [A161947.P12697240737627994914.a, A161947.P2424963393875316085.a] [A081182, A081182.P1222866382750923493.a, A164035, A164035.P9036332813467205424.a]

end A161947

/-! ## A161947.P16898452964011238014

`3*A161734(n)-A163346(n)`
-/

namespace A161947.P16898452964011238014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A161734 n - A163346 n

end

end A161947.P16898452964011238014

namespace A161947

/-- `3*A161734(n)-A163346(n)` -/
def P16898452964011238014.Spec : Prop :=
  ∀ n, P16898452964011238014.a n = A161947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16898452964011238014.correct : P16898452964011238014.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161947] [A161947.P16898452964011238014.a, A161947.P2424963393875316085.a] [A161734, A161734.P17907890004486119413.a, A163346, A163346.P6694761611504199943.a]

end A161947

/-! ## A161947.P4364571690519482240

`4*A161734(n)-A164035(n)`
-/

namespace A161947.P4364571690519482240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A161734 n - A164035 n

end

end A161947.P4364571690519482240

namespace A161947

/-- `4*A161734(n)-A164035(n)` -/
def P4364571690519482240.Spec : Prop :=
  ∀ n, P4364571690519482240.a n = A161947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4364571690519482240.correct : P4364571690519482240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161947] [A161947.P4364571690519482240.a, A161947.P2424963393875316085.a] [A161734, A161734.P17907890004486119413.a, A164035, A164035.P9036332813467205424.a]

end A161947

/-! ## A161947.P10665437512795421127

`5*A161734(n)-A163605(n)`
-/

namespace A161947.P10665437512795421127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A161734 n - A163605 n

end

end A161947.P10665437512795421127

namespace A161947

/-- `5*A161734(n)-A163605(n)` -/
def P10665437512795421127.Spec : Prop :=
  ∀ n, P10665437512795421127.a n = A161947 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10665437512795421127.correct : P10665437512795421127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161947] [A161947.P10665437512795421127.a, A161947.P2424963393875316085.a] [A161734, A161734.P17907890004486119413.a, A163605, A163605.P2247594589615427050.a]

end A161947

/-! ## A161947.P1183636012577468306

`Δ[A163346(n)/2-A081182(n)]`
-/

namespace A161947.P1183636012577468306
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163346 n : ℚ) / 2 - (A081182 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161947.P1183636012577468306

namespace A161947

/-- `Δ[A163346(n)/2-A081182(n)]` -/
def P1183636012577468306.Spec : Prop :=
  ∀ n, P1183636012577468306.a n = (A161947 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1183636012577468306.correct : P1183636012577468306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161947] [A161947.P1183636012577468306.f1, A161947.P1183636012577468306.a, A161947.P2424963393875316085.a] [A081182, A081182.P1222866382750923493.a, A163346, A163346.P6694761611504199943.a]

end A161947

/-! ## A161947.P8942647919219818563

`Δ[A163346(n)/2]-A163349(n)`
-/

namespace A161947.P8942647919219818563
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163346 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A163349 n : ℚ)

end

end A161947.P8942647919219818563

namespace A161947

/-- `Δ[A163346(n)/2]-A163349(n)` -/
def P8942647919219818563.Spec : Prop :=
  ∀ n, P8942647919219818563.a n = (A161947 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8942647919219818563.correct : P8942647919219818563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161947] [A161947.P8942647919219818563.f1, A161947.P8942647919219818563.a, A161947.P2424963393875316085.a] [A163346, A163346.P6694761611504199943.a, A163349, A163349.P16910989090411848669.a]

end A161947

/-! ## A161947.P7991866798727686249

`Δ[A164038(n)/2-A164035(n)]`
-/

namespace A161947.P7991866798727686249
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164038 n : ℚ) / 2 - (A164035 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161947.P7991866798727686249

namespace A161947

/-- `Δ[A164038(n)/2-A164035(n)]` -/
def P7991866798727686249.Spec : Prop :=
  ∀ n, P7991866798727686249.a n = (A161947 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7991866798727686249.correct : P7991866798727686249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161947] [A161947.P7991866798727686249.f1, A161947.P7991866798727686249.a, A161947.P2424963393875316085.a] [A164035, A164035.P9036332813467205424.a, A164038, A164038.P14058139703454652454.a]

end A161947

/-! ## A161947.P6240397200928633461

`A164031(n+1)%(A164035(n)+A081182(n+1))`
-/

namespace A161947.P6240397200928633461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A164031 (n + 1)) (A164035 n + A081182 (n + 1))

end

end A161947.P6240397200928633461

namespace A161947

/-- `A164031(n+1)%(A164035(n)+A081182(n+1))` -/
def P6240397200928633461.Spec : Prop :=
  ∀ n, P6240397200928633461.a n = A161947 n

end A161947

/-!
# A161948: Base-11 Armstrong or narcissistic numbers (written in base 10).

The programs for A161948, there is no canonical definition to state claims against.
-/

/-! ## A161948.P16919540809207978607

`∑[A121828(A210713(n)!)]`
-/

namespace A161948.P16919540809207978607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121828 (Nat.factorial (A210713 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161948.P16919540809207978607

/-! ## A161948.P10407069280542514908

`∑[A342516(A147454(n+1))]`
-/

namespace A161948.P10407069280542514908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342516 (A147454 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161948.P10407069280542514908

/-! ## A161948.P9227761800167305519

`A194186(∑[A294138(n)])+n+1`
-/

namespace A161948.P9227761800167305519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294138 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194186 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + (n + 1 : ℤ)

end

end A161948.P9227761800167305519

/-! ## A161948.P17476451323002770517

`record[A351870(n+1)%A007535(n+2)]`
-/

namespace A161948.P17476451323002770517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A351870 (n + 1)) (A007535 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161948.P17476451323002770517

/-! ## A161948.P7656221110188378163

`A049810(3*n+1)^A185284(3*n+4)+n`
-/

namespace A161948.P7656221110188378163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049810 (3 * n + 1) : ℚ) ^ (A185284 (3 * n + 4) : ℤ) + (n : ℚ)

end

end A161948.P7656221110188378163

/-!
# A161949: Base-12 Armstrong or narcissistic numbers (written in base 10).

The programs for A161949, there is no canonical definition to state claims against.
-/

/-! ## A161949.P8259824867321550973

`∑[A337547(∑[A326627(n)])]`
-/

namespace A161949.P8259824867321550973
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326627 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337547 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161949.P8259824867321550973

/-! ## A161949.P18383338513434851840

`∑[A268444(∑[A034560(3*n+1)])]`
-/

namespace A161949.P18383338513434851840
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034560 (3 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268444 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161949.P18383338513434851840

/-! ## A161949.P6139496853879562089

`∑[A224839(A068045(n)^A122458(n))]`
-/

namespace A161949.P6139496853879562089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224839 (SequenceMachineLib.roundAway ((A068045 n : ℚ) ^ (A122458 n : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161949.P6139496853879562089

/-! ## A161949.P16549760283403621007

`∑[A224839(A068045(n)^A001511(n+1))]`
-/

namespace A161949.P16549760283403621007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224839 (SequenceMachineLib.roundAway ((A068045 n : ℚ) ^ (A001511 (n + 1) : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161949.P16549760283403621007

/-!
# A161950: Base-13 Armstrong or narcissistic numbers (written in base 10).

The programs for A161950, there is no canonical definition to state claims against.
-/

/-! ## A161950.P12285222938186624835

`A004896(n+2)%(A240177(A187829(n+1))+A213518(n+1))`
-/

namespace A161950.P12285222938186624835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004896 (n + 2)) (A240177 (A187829 (n + 1)).toNat + A213518 (n + 1))

end

end A161950.P12285222938186624835

/-! ## A161950.P16502844342166849146

`∑[A317968(A326594(n))]`
-/

namespace A161950.P16502844342166849146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317968 (A326594 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161950.P16502844342166849146

/-! ## A161950.P10649995872252221019

`∑[A317968(A326595(n))]`
-/

namespace A161950.P10649995872252221019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317968 (A326595 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161950.P10649995872252221019

/-! ## A161950.P6723657565484689715

`A322058(A033886(n))+n`
-/

namespace A161950.P6723657565484689715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322058 (A033886 n).toNat + (n : ℤ)

end

end A161950.P6723657565484689715

/-! ## A161950.P16453182072649841260

`∑[A066060(A029110(n)!)]`
-/

namespace A161950.P16453182072649841260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066060 (Nat.factorial (A029110 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161950.P16453182072649841260

/-!
# A161951: Base-14 Armstrong or narcissistic numbers (written in base 10).

The programs for A161951, there is no canonical definition to state claims against.
-/

/-! ## A161951.P663943346485401054

`A256968(C(n, 12))+n+1`
-/

namespace A161951.P663943346485401054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256968 (Nat.choose n 12) + (n + 1 : ℤ)

end

end A161951.P663943346485401054

/-! ## A161951.P15568724568807686726

`A000041(C(2^∑{digits}[n, #%C(n, #)], n+2))+n`
-/

namespace A161951.P15568724568807686726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (Nat.choose (2 ^ ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x % Nat.choose n x).sum) (n + 2)) + (n : ℤ)

end

end A161951.P15568724568807686726

/-! ## A161951.P3750898097820854102

`A213621(A185344(n))+n`
-/

namespace A161951.P3750898097820854102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213621 (A185344 n).toNat + (n : ℤ)

end

end A161951.P3750898097820854102

/-! ## A161951.P492387814333109861

`A124530(A343346(n))+n`
-/

namespace A161951.P492387814333109861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124530 (A343346 n).toNat + (n : ℤ)

end

end A161951.P492387814333109861

/-! ## A161951.P9442157013740949211

`A008545(A089455(n+1))+n`
-/

namespace A161951.P9442157013740949211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008545 (A089455 (n + 1)).toNat + (n : ℤ)

end

end A161951.P9442157013740949211

/-!
# A161952: Base-15 Armstrong or narcissistic numbers (written in base 10).

The programs for A161952, there is no canonical definition to state claims against.
-/

/-! ## A161952.P3094092482163712782

`A099392(n+1)^A185284(A056827(n))+n`
-/

namespace A161952.P3094092482163712782
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099392 (n + 1) : ℚ) ^ (A185284 (A056827 n).toNat : ℤ) + (n : ℚ)

end

end A161952.P3094092482163712782

/-! ## A161952.P10102166557231029907

`A007590(n)*A185294(A039071(n+1))+n+1`
-/

namespace A161952.P10102166557231029907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007590 n * A185294 (A039071 (n + 1)).toNat + (n + 1 : ℤ)

end

end A161952.P10102166557231029907

/-! ## A161952.P4814536159506396053

`A318672(∑[n+1]²)*n+1`
-/

namespace A161952.P4814536159506396053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318672 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2) * (n : ℤ) + 1

end

end A161952.P4814536159506396053

/-! ## A161952.P7924668639999441262

`(7*n+1)^A172543(n+1)+n`
-/

namespace A161952.P7924668639999441262
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 * n + 1 : ℚ) ^ (A172543 (n + 1) : ℤ) + (n : ℚ)

end

end A161952.P7924668639999441262

/-! ## A161952.P9236481099138981721

`gcd(∑[or(1, n)]-n, A253134(2*n+3))+n`
-/

namespace A161952.P9236481099138981721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)) (A253134 (2 * n + 3)) + n

end

end A161952.P9236481099138981721

/-!
# A161953: Base-16 Armstrong or narcissistic numbers (written in base 10).

The programs for A161953, there is no canonical definition to state claims against.
-/

/-! ## A161953.P2431905065839734383

`A291688(A184955(n))+n`
-/

namespace A161953.P2431905065839734383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291688 (A184955 n).toNat + (n : ℤ)

end

end A161953.P2431905065839734383

/-! ## A161953.P9633356190430135053

`A276752(A205295(n))+n`
-/

namespace A161953.P9633356190430135053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276752 (A205295 n).toNat + (n : ℤ)

end

end A161953.P9633356190430135053

/-! ## A161953.P12913827524500055124

`∑[A311879(A390782(n))]-3`
-/

namespace A161953.P12913827524500055124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311879 (A390782 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 3

end

end A161953.P12913827524500055124

/-! ## A161953.P11598284697734354211

`record[gcd(A007723(n), A113678(n))]`
-/

namespace A161953.P11598284697734354211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007723 n) (A113678 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161953.P11598284697734354211

/-! ## A161953.P283757014630928043

`A205321(A205295(n)!)+1+n`
-/

namespace A161953.P283757014630928043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205321 (Nat.factorial (A205295 n).toNat) + 1 + (n : ℤ)

end

end A161953.P283757014630928043

/-!
# A161954: Number of reduced words of length n in the Weyl group B_27.

The programs for A161954, there is no canonical definition to state claims against.
-/

/-! ## A161954.P13196055011021775234

`A185284(A326687(n+3))+A162369(n)`
-/

namespace A161954.P13196055011021775234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A326687 (n + 3)).toNat + A162369 n

end

end A161954.P13196055011021775234

/-!
# A161955: TITO2(n): The operation A161594 in binary, digit-reversals carried out in base 2.

The programs for A161955, the canonical program `A161955.P5474332085272729031` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161955 has offset 1).

The definition of A161955 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A030101, A162742, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A161955.P5474332085272729031

`A030101(A162742(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A161955

/-- `A030101(A162742(n+1))` -/
def P5474332085272729031.Spec : Prop :=
  ∀ n, P5474332085272729031.a n = A161955 (n + 1)

theorem P5474332085272729031.correct : P5474332085272729031.Spec := by
  intro n
  simp only [A161955, Nat.add_sub_cancel]

end A161955

/-! ## A161955.P918685408671426230

`A057889(A235027(n+1)/A006519(n+1))`
-/

namespace A161955.P918685408671426230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057889 (SequenceMachineLib.roundAway ((A235027 (n + 1) : ℚ) / (A006519 (n + 1) : ℚ))).toNat

end

end A161955.P918685408671426230

namespace A161955

/-- `A057889(A235027(n+1)/A006519(n+1))` -/
def P918685408671426230.Spec : Prop :=
  ∀ n, P918685408671426230.a n = A161955 (n + 1)

end A161955

/-! ## A161955.P16865412528494903599

`A165789(A235027((n+1)/ceil(xor(n, n+1)/2)))`
-/

namespace A161955.P16865412528494903599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165789 (A235027 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (⌈(Nat.xor n (n + 1) : ℚ) / 2⌉ : ℚ))).toNat).toNat

end

end A161955.P16865412528494903599

namespace A161955

/-- `A165789(A235027((n+1)/ceil(xor(n, n+1)/2)))` -/
def P16865412528494903599.Spec : Prop :=
  ∀ n, P16865412528494903599.a n = A161955 (n + 1)

end A161955

/-! ## A161955.P11818761829825002501

`A325401(2*A162742(n+1))`
-/

namespace A161955.P11818761829825002501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325401 (2 * A162742 (n + 1)).toNat

end

end A161955.P11818761829825002501

namespace A161955

/-- `A325401(2*A162742(n+1))` -/
def P11818761829825002501.Spec : Prop :=
  ∀ n, P11818761829825002501.a n = A161955 (n + 1)

end A161955

/-!
# A161956: Number of reduced words of length n in the Weyl group B_28.

The programs for A161956, there is no canonical definition to state claims against.
-/

/-! ## A161956.P1877753892796847488

`A185284(A008507(n+1)+5)+A162370(n)`
-/

namespace A161956.P1877753892796847488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A008507 (n + 1) + 5).toNat + A162370 n

end

end A161956.P1877753892796847488

/-!
# A161957: Fixed points of A161955.

The programs for A161957, there is no canonical definition to state claims against.
-/

/-! ## A161957.P3570934367435757612

`eq[n, A161955(or(1, n))]`
-/

namespace A161957.P3570934367435757612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161955 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161957.P3570934367435757612

/-! ## A161957.P6768673047212997116

`eq[n, A161955(round(acot(n)+n))]`
-/

namespace A161957.P6768673047212997116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161955 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161957.P6768673047212997116

/-! ## A161957.P17024334405668787522

`record[gcd(1+n, A161955(n+1))]`
-/

namespace A161957.P17024334405668787522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A161955 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161957.P17024334405668787522

/-! ## A161957.P11826793860382591612

`eq[n, A161955(round(sqrt(n²+1)))]`
-/

namespace A161957.P11826793860382591612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161955 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161957.P11826793860382591612

/-! ## A161957.P5031156019173286562

`record[A161955(2*(n+1))%(n+2)]`
-/

namespace A161957.P5031156019173286562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A161955 (2 * (n + 1))) (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161957.P5031156019173286562

/-! ## A161957.P1698702587127972468

`eq[xor(1, n)+1, A057889(A235027(n))]`
-/

namespace A161957.P1698702587127972468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057889 (A235027 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161957.P1698702587127972468

/-!
# A161958: a(n) = smallest composite number which is the sum of n consecutive composite numbers.

The programs for A161958, there is no canonical definition to state claims against.
-/

/-! ## A161958.P3072191792924398950

`A122865(A280754(n+5))+A073621(n+1)`
-/

namespace A161958.P3072191792924398950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122865 (A280754 (n + 5)).toNat + A073621 (n + 1)

end

end A161958.P3072191792924398950

/-!
# A161962: Odd numbers k such that phi(k) < phi(k+1).

The programs for A161962, there is no canonical definition to state claims against.
-/

/-! ## A161962.P17300618654213108358

`2*A001836(n+1)-1`
-/

namespace A161962.P17300618654213108358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001836 (n + 1) - 1

end

end A161962.P17300618654213108358

/-! ## A161962.P3351582803630930756

`record[A000265(A078776(1+n)-1)]`
-/

namespace A161962.P3351582803630930756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A078776 (1 + n) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161962.P3351582803630930756

/-! ## A161962.P10685887058823854344

`A000217(A001836(n+1))-A000217(A001836(n+1)-2)`
-/

namespace A161962.P10685887058823854344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A001836 (n + 1)).toNat - A000217 (A001836 (n + 1) - 2).toNat

end

end A161962.P10685887058823854344

/-! ## A161962.P3610388391980687094

`A004273(A001836(n+1))`
-/

namespace A161962.P3610388391980687094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A001836 (n + 1)).toNat

end

end A161962.P3610388391980687094

/-! ## A161962.P4081028065005284196

`A005408(A001836(n+1)-1)`
-/

namespace A161962.P4081028065005284196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A001836 (n + 1) - 1).toNat

end

end A161962.P4081028065005284196

/-! ## A161962.P3686462964243692939

`A005843(A001836(n+1)-1)+1`
-/

namespace A161962.P3686462964243692939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A001836 (n + 1) - 1).toNat + 1

end

end A161962.P3686462964243692939

/-!
# A161963: Even numbers n for which phi(n) > phi(n+1).

The programs for A161963, there is no canonical definition to state claims against.
-/

/-! ## A161963.P1165848753600626702

`2*A001837(n+1)`
-/

namespace A161963.P1165848753600626702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001837 (n + 1)

end

end A161963.P1165848753600626702

/-! ## A161963.P9489719093393656974

`A001837(C(n+1, n))+A001837(n+1)`
-/

namespace A161963.P9489719093393656974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001837 (Nat.choose (n + 1) n) + A001837 (n + 1)

end

end A161963.P9489719093393656974

/-! ## A161963.P3126453205584821677

`A001837(A000027(n+1))+A001837(n+1)`
-/

namespace A161963.P3126453205584821677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001837 (A000027 (n + 1)).toNat + A001837 (n + 1)

end

end A161963.P3126453205584821677

/-! ## A161963.P14761429984309397808

`A001837(n+1)+A001837((n+1)%A001837(n+1))`
-/

namespace A161963.P14761429984309397808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001837 (n + 1) + A001837 (Int.tmod (n + 1 : ℤ) (A001837 (n + 1))).toNat

end

end A161963.P14761429984309397808

/-! ## A161963.P13029301595776296531

`∑{d}[A001837(n+1), A000010(#)+A000010(#)]`
-/

namespace A161963.P13029301595776296531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001837 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (A000010 d + A000010 d)

end

end A161963.P13029301595776296531

/-! ## A161963.P15386441043366038295

`record[A000265(A328056(n+1))+1]`
-/

namespace A161963.P15386441043366038295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A328056 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161963.P15386441043366038295

/-! ## A161963.P17098247930017366305

`filter[A067887(n+1), A120325(#)]`
-/

namespace A161963.P17098247930017366305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067887 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A120325 (f1 j).toNat = 1) n)

end

end A161963.P17098247930017366305

/-! ## A161963.P13341765437527392315

`filter[A067887(n+1), A353525(#)]`
-/

namespace A161963.P13341765437527392315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067887 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353525 (f1 j).toNat = 1) n)

end

end A161963.P13341765437527392315

/-! ## A161963.P1609953127230309244

`filter[A067887(n+1), A353529(#)]`
-/

namespace A161963.P1609953127230309244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067887 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353529 (f1 j).toNat = 1) n)

end

end A161963.P1609953127230309244

/-! ## A161963.P11950790917329097201

`A004277(A001837(n+1))`
-/

namespace A161963.P11950790917329097201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A001837 (n + 1)).toNat

end

end A161963.P11950790917329097201

/-!
# A161964: Prime(n) raised to the nonprime(n)-th power.

The programs for A161964, the canonical program `A161964.P4214855072703663802` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161964 has offset 1).

The definition of A161964 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161964.P4214855072703663802

`A000040(n+1)^A141468(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A161964

/-- `A000040(n+1)^A141468(n+1)` -/
def P4214855072703663802.Spec : Prop :=
  ∀ n, P4214855072703663802.a n = (A161964 (n + 1) : ℚ)

end A161964

/-! ## A161964.P1916780411894445176

`p?[n-(-1)^n]^comp[p?[xor(1, n)]]`
-/

namespace A161964.P1916780411894445176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

end

end A161964.P1916780411894445176

namespace A161964

/-- `p?[n-(-1)^n]^comp[p?[xor(1, n)]]` -/
def P1916780411894445176.Spec : Prop :=
  ∀ n, P1916780411894445176.a n = A161964 (n + 1)

end A161964

/-! ## A161964.P11039647710066848012

`p?[xor(1, n)+1]^comp[p?[n%3+n]]`
-/

namespace A161964.P11039647710066848012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

end

end A161964.P11039647710066848012

namespace A161964

/-- `p?[xor(1, n)+1]^comp[p?[n%3+n]]` -/
def P11039647710066848012.Spec : Prop :=
  ∀ n, (P11039647710066848012.a n : ℤ) = A161964 (n + 1)

end A161964

/-! ## A161964.P5894812263911680771

`p?[n-(-1)^n]^comp[p?[n-(-1)^n]]`
-/

namespace A161964.P5894812263911680771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

end

end A161964.P5894812263911680771

namespace A161964

/-- `p?[n-(-1)^n]^comp[p?[n-(-1)^n]]` -/
def P5894812263911680771.Spec : Prop :=
  ∀ n, P5894812263911680771.a n = A161964 (n + 1)

end A161964

/-! ## A161964.P1300096037351774862

`(A006093(n+1)+1)^comp[p?[xor(1, n)]]`
-/

namespace A161964.P1300096037351774862
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) ^ SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161964.P1300096037351774862

namespace A161964

/-- `(A006093(n+1)+1)^comp[p?[xor(1, n)]]` -/
def P1300096037351774862.Spec : Prop :=
  ∀ n, P1300096037351774862.a n = A161964 (n + 1)

end A161964

/-!
# A161966: Primes in A161849 in order of appearance.

The programs for A161966, the canonical program `A161966.P5838704644377921539` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161966 has offset 1).

The definition of A161966 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161966.P5838704644377921539

`p?[A069859(n+1)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A161966

/-- `p?[A069859(n+1)]` -/
def P5838704644377921539.Spec : Prop :=
  ∀ n, P5838704644377921539.a n = A161966 (n + 1)

theorem P5838704644377921539.correct : P5838704644377921539.Spec := by
  intro n
  simp only [A161966, Nat.add_sub_cancel]

end A161966

/-! ## A161966.P6561449906000384915

`A069859(A154369(1+n))`
-/

namespace A161966.P6561449906000384915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069859 (A154369 (1 + n)).toNat

end

end A161966.P6561449906000384915

namespace A161966

/-- `A069859(A154369(1+n))` -/
def P6561449906000384915.Spec : Prop :=
  ∀ n, P6561449906000384915.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P17409451178361705105

`p?[A006530(n+1)%A020639(n+1)]`
-/

namespace A161966.P17409451178361705105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006530 (n + 1)) (A020639 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P17409451178361705105

namespace A161966

/-- `p?[A006530(n+1)%A020639(n+1)]` -/
def P17409451178361705105.Spec : Prop :=
  ∀ n, P17409451178361705105.a n = A161966 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17409451178361705105.correct : P17409451178361705105.Spec := by
  sequence_tactic Tactics.offset_window_closers [A161966] [A161966.P17409451178361705105.f1, A161966.P17409451178361705105.a, A161966.P5838704644377921539.f1, A161966.P5838704644377921539.a] []

end A161966

/-! ## A161966.P11019864248598061883

`p?[A161849(n+1)]`
-/

namespace A161966.P11019864248598061883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P11019864248598061883

namespace A161966

/-- `p?[A161849(n+1)]` -/
def P11019864248598061883.Spec : Prop :=
  ∀ n, P11019864248598061883.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P7501265986029696676

`filter[A161849(n+1), A003415(#)]`
-/

namespace A161966.P7501265986029696676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A003415 (f1 j).toNat = 1) n)

end

end A161966.P7501265986029696676

namespace A161966

/-- `filter[A161849(n+1), A003415(#)]` -/
def P7501265986029696676.Spec : Prop :=
  ∀ n, P7501265986029696676.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P17870206501508630802

`p?[A052369(n+1)%A056608(n+1)]`
-/

namespace A161966.P17870206501508630802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A052369 (n + 1)) (A056608 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P17870206501508630802

namespace A161966

/-- `p?[A052369(n+1)%A056608(n+1)]` -/
def P17870206501508630802.Spec : Prop :=
  ∀ n, P17870206501508630802.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P12613981651207062629

`p?[A101257(A088835(n+1))]`
-/

namespace A161966.P12613981651207062629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101257 (A088835 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P12613981651207062629

namespace A161966

/-- `p?[A101257(A088835(n+1))]` -/
def P12613981651207062629.Spec : Prop :=
  ∀ n, P12613981651207062629.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P13710755572862247740

`p?[A046665(n+1)%A020639(n+1)]`
-/

namespace A161966.P13710755572862247740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046665 (n + 1)) (A020639 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P13710755572862247740

namespace A161966

/-- `p?[A046665(n+1)%A020639(n+1)]` -/
def P13710755572862247740.Spec : Prop :=
  ∀ n, P13710755572862247740.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P7507120443476864841

`p?[A070229(n+1)%A020639(n+1)]`
-/

namespace A161966.P7507120443476864841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070229 (n + 1)) (A020639 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P7507120443476864841

namespace A161966

/-- `p?[A070229(n+1)%A020639(n+1)]` -/
def P7507120443476864841.Spec : Prop :=
  ∀ n, P7507120443476864841.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P8539542116587003051

`p?[A074320(n+1)%A020639(n+1)]`
-/

namespace A161966.P8539542116587003051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074320 (n + 1)) (A020639 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P8539542116587003051

namespace A161966

/-- `p?[A074320(n+1)%A020639(n+1)]` -/
def P8539542116587003051.Spec : Prop :=
  ∀ n, P8539542116587003051.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P3878908600495546748

`p?[A085392(n+1)%A020639(n+1)]`
-/

namespace A161966.P3878908600495546748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A085392 (n + 1)) (A020639 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P3878908600495546748

namespace A161966

/-- `p?[A085392(n+1)%A020639(n+1)]` -/
def P3878908600495546748.Spec : Prop :=
  ∀ n, P3878908600495546748.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P3374689502622579808

`p?[((n+1)/A052126(n+1))%A020639(n+1)]`
-/

namespace A161966.P3374689502622579808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A052126 (n + 1) : ℚ))) (A020639 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P3374689502622579808

namespace A161966

/-- `p?[((n+1)/A052126(n+1))%A020639(n+1)]` -/
def P3374689502622579808.Spec : Prop :=
  ∀ n, P3374689502622579808.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P1651013298782213836

`p?[(A253560(n+1)/(n+1))%A020639(n+1)]`
-/

namespace A161966.P1651013298782213836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A253560 (n + 1) : ℚ) / (n + 1 : ℚ))) (A020639 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P1651013298782213836

namespace A161966

/-- `p?[(A253560(n+1)/(n+1))%A020639(n+1)]` -/
def P1651013298782213836.Spec : Prop :=
  ∀ n, P1651013298782213836.a n = A161966 (n + 1)

end A161966

/-! ## A161966.P7385307514843411426

`p?[(A051664(n+1)-A070536(n+1))%A020639(n+1)]`
-/

namespace A161966.P7385307514843411426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051664 (n + 1) - A070536 (n + 1)) (A020639 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161966.P7385307514843411426

namespace A161966

/-- `p?[(A051664(n+1)-A070536(n+1))%A020639(n+1)]` -/
def P7385307514843411426.Spec : Prop :=
  ∀ n, P7385307514843411426.a n = A161966 (n + 1)

end A161966

/-!
# A161967: E.g.f. satisfies: A(x) = exp( x*exp( x*A'(x)/A(x) ) ), where A'(x)/A(x) = d/dx log(A(x)).

The programs for A161967, there is no canonical definition to state claims against.
-/

/-! ## A161967.P15923178008624778333

`A372654(n^ceil((n/2)²))`
-/

namespace A161967.P15923178008624778333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372654 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌈((n : ℚ) / 2) ^ 2⌉ : ℤ))).toNat

end

end A161967.P15923178008624778333

/-!
# A161968: E.g.f. L(x) satisfies: L(x) = x*exp(x*d/dx L(x)), where L(x) is the logarithm of e.g.f. of A161967.

The programs for A161968, there is no canonical definition to state claims against.
-/

/-! ## A161968.P8271880005094836929

`(n+1)*A156326(n)`
-/

namespace A161968.P8271880005094836929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A156326 n

end

end A161968.P8271880005094836929

/-! ## A161968.P474024394585232581

`A156326(n)*A135278(A000217(n))`
-/

namespace A161968.P474024394585232581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156326 n * A135278 (A000217 n).toNat

end

end A161968.P474024394585232581

/-! ## A161968.P13641271659740167832

`A156326(n)*A331590(A000124(n))`
-/

namespace A161968.P13641271659740167832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156326 n * A331590 (A000124 n).toNat

end

end A161968.P13641271659740167832

/-! ## A161968.P11805193274312281434

`A156326(n)*A308500(A000096(n))`
-/

namespace A161968.P11805193274312281434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156326 n * A308500 (A000096 n).toNat

end

end A161968.P11805193274312281434

/-! ## A161968.P18136422938486564114

`A156326(n)*A280700(A007283(n))`
-/

namespace A161968.P18136422938486564114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156326 n * A280700 (A007283 n).toNat

end

end A161968.P18136422938486564114

/-!
# A161969: Expansion of f(q)^8 in powers of q where f() is a Ramanujan theta function.

The programs for A161969, there is no canonical definition to state claims against.
-/

/-! ## A161969.P14983117953498962933

`(-1)^n*A000731(n)`
-/

namespace A161969.P14983117953498962933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A000731 n

end

end A161969.P14983117953498962933

/-! ## A161969.P5086041534390861460

`A000731(n)*A033999(n)`
-/

namespace A161969.P5086041534390861460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000731 n * A033999 n

end

end A161969.P5086041534390861460

/-! ## A161969.P5787729126688411701

`A000731(n)*A062157(n+1)`
-/

namespace A161969.P5787729126688411701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000731 n * A062157 (n + 1)

end

end A161969.P5787729126688411701

/-! ## A161969.P7157598209174143965

`A000731(n)*A309873(n+1)`
-/

namespace A161969.P7157598209174143965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000731 n * A309873 (n + 1)

end

end A161969.P7157598209174143965

/-! ## A161969.P14440354747195652281

`A000731(n)*A000735(n)/A209676(n)`
-/

namespace A161969.P14440354747195652281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000731 n * A000735 n : ℚ) / (A209676 n : ℚ)

end

end A161969.P14440354747195652281

/-! ## A161969.P3300350745377321910

`A000731(n)*A280328(n)/A280384(n)`
-/

namespace A161969.P3300350745377321910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000731 n * A280328 n : ℚ) / (A280384 n : ℚ)

end

end A161969.P3300350745377321910

/-! ## A161969.P1524452459255195391

`A000731(n)/A033999(n+2)`
-/

namespace A161969.P1524452459255195391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000731 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A161969.P1524452459255195391

/-! ## A161969.P14419922922715082286

`∑{#}[n, A187076(#)*A187076(n-#)]`
-/

namespace A161969.P14419922922715082286
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A187076 k * A187076 (n - k)

end

end A161969.P14419922922715082286

/-! ## A161969.P7975743145825118695

`A153729(n)/(2*and(1, n)+1)`
-/

namespace A161969.P7975743145825118695
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (2 * Nat.land 1 n + 1 : ℚ)

end

end A161969.P7975743145825118695

/-! ## A161969.P14328102645208616441

`A153729(n)/A010684(n)`
-/

namespace A161969.P14328102645208616441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (A010684 n : ℚ)

end

end A161969.P14328102645208616441

/-! ## A161969.P2900840928601749141

`A153729(n)/A053381(n)`
-/

namespace A161969.P2900840928601749141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (A053381 n : ℚ)

end

end A161969.P2900840928601749141

/-! ## A161969.P8987787771475172678

`A153729(n)/A056753(n)`
-/

namespace A161969.P8987787771475172678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (A056753 n : ℚ)

end

end A161969.P8987787771475172678

/-! ## A161969.P14101860103517036462

`A153729(n)/Δ[A042948(n)]`
-/

namespace A161969.P14101860103517036462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042948 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A161969.P14101860103517036462

/-! ## A161969.P7298142606995594491

`A153729(n)/A037227(n+1)`
-/

namespace A161969.P7298142606995594491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (A037227 (n + 1) : ℚ)

end

end A161969.P7298142606995594491

/-! ## A161969.P14589677314279984357

`A153729(n)/A038712(n+1)`
-/

namespace A161969.P14589677314279984357
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (A038712 (n + 1) : ℚ)

end

end A161969.P14589677314279984357

/-! ## A161969.P12692976277133097383

`A153729(n)/A090740(n+1)`
-/

namespace A161969.P12692976277133097383
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (A090740 (n + 1) : ℚ)

end

end A161969.P12692976277133097383

/-! ## A161969.P3061213384623393655

`A153729(n)/A094603(n+1)`
-/

namespace A161969.P3061213384623393655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (A094603 (n + 1) : ℚ)

end

end A161969.P3061213384623393655

/-! ## A161969.P204719596530114004

`A153729(n)/A112132(n+1)`
-/

namespace A161969.P204719596530114004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (A112132 (n + 1) : ℚ)

end

end A161969.P204719596530114004

/-! ## A161969.P17167473037230951412

`A153729(n)/A115364(n+1)`
-/

namespace A161969.P17167473037230951412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (A115364 (n + 1) : ℚ)

end

end A161969.P17167473037230951412

/-! ## A161969.P6469346613575021562

`A153729(n)/A233267(n+1)`
-/

namespace A161969.P6469346613575021562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153729 n : ℚ) / (A233267 (n + 1) : ℚ)

end

end A161969.P6469346613575021562

/-!
# A161971: E.g.f. satisfies: A(x) = exp( x*exp( x*A'(x) ) ), where A'(x) = d/dx A(x).

The programs for A161971, there is no canonical definition to state claims against.
-/

/-! ## A161971.P8241036701398244271

`A231729(9*C(n, 2)+n+2)`
-/

namespace A161971.P8241036701398244271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231729 (9 * Nat.choose n 2 + n + 2)

end

end A161971.P8241036701398244271

/-!
# A161973: Primes in A136251 in order of appearance.

The programs for A161973, there is no canonical definition to state claims against.
-/

/-! ## A161973.P12723219722298536437

`p?[A136251(n+1)]`
-/

namespace A161973.P12723219722298536437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161973.P12723219722298536437

/-! ## A161973.P14267839921170608996

`p?[A070635(p?[xor(1, n)])]`
-/

namespace A161973.P14267839921170608996
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161973.P14267839921170608996

/-! ## A161973.P3060173845333286227

`p?[A070635(p?[2*n+1])]`
-/

namespace A161973.P3060173845333286227
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161973.P3060173845333286227

/-! ## A161973.P12304853183121121132

`p?[A070635(A128059(n))]`
-/

namespace A161973.P12304853183121121132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (A128059 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161973.P12304853183121121132

/-! ## A161973.P4688751386118994275

`p?[A070635(A000040(n+1))]`
-/

namespace A161973.P4688751386118994275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161973.P4688751386118994275

/-! ## A161973.P16059324641725937234

`p?[A070635(A000430(n+1))]`
-/

namespace A161973.P16059324641725937234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (A000430 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161973.P16059324641725937234

/-! ## A161973.P9537145214915777673

`filter[A136251(n+1), A257000(#)]`
-/

namespace A161973.P9537145214915777673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257000 (f1 j).toNat = 1) n)

end

end A161973.P9537145214915777673

/-! ## A161973.P10448681152875793775

`p?[A070635(record[A000010(n+1)+1])]`
-/

namespace A161973.P10448681152875793775
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161973.P10448681152875793775

/-! ## A161973.P15843709437792448477

`p?[A070635(eq[2, A000005(n+2)]+2)]`
-/

namespace A161973.P15843709437792448477
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161973.P15843709437792448477

/-! ## A161973.P7593668246464284631

`p?[A000040(n+1)%A007605(n+1)]`
-/

namespace A161973.P7593668246464284631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) (A007605 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161973.P7593668246464284631

/-!
# A161974: a(n) = number of equalities of the form A010060(n+k) = A010060(n), k=1,2,3.

The programs for A161974, the canonical program `A161974.P7041484557952222456` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161974 has offset 0).

The definition of A161974 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161974.P7041484557952222456

`(xor(n+3, n)%3)!`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161974

/-- `(xor(n+3, n)%3)!` -/
def P7041484557952222456.Spec : Prop :=
  ∀ n, (P7041484557952222456.a n : ℤ) = A161974 n

theorem P7041484557952222456.correct : P7041484557952222456.Spec := by
  intro n
  simp only [A161974]

end A161974

/-! ## A161974.P5054361671253642249

`gcd(2, val(∑[4*n+6], 2))`
-/

namespace A161974.P5054361671253642249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 2)

end

end A161974.P5054361671253642249

namespace A161974

/-- `gcd(2, val(∑[4*n+6], 2))` -/
def P5054361671253642249.Spec : Prop :=
  ∀ n, (P5054361671253642249.a n : ℤ) = A161974 n

end A161974

/-! ## A161974.P3573983708307307765

`xor(xor(1, n)+1, n+3)%3`
-/

namespace A161974.P3573983708307307765
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (Nat.xor 1 n + 1) (n + 3) % 3

end

end A161974.P3573983708307307765

namespace A161974

/-- `xor(xor(1, n)+1, n+3)%3` -/
def P3573983708307307765.Spec : Prop :=
  ∀ n, (P3573983708307307765.a n : ℤ) = A161974 n

end A161974

/-! ## A161974.P6941157013845458304

`val(∑[2*n+3], 2)%2+1`
-/

namespace A161974.P6941157013845458304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 2 % 2 + 1

end

end A161974.P6941157013845458304

namespace A161974

/-- `val(∑[2*n+3], 2)%2+1` -/
def P6941157013845458304.Spec : Prop :=
  ∀ n, (P6941157013845458304.a n : ℤ) = A161974 n

end A161974

/-! ## A161974.P7938370347665336531

`(2^val((n+3)*(n+1), 2))%3`
-/

namespace A161974.P7938370347665336531
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation ((n + 3) * (n + 1)) 2 % 3

end

end A161974.P7938370347665336531

namespace A161974

/-- `(2^val((n+3)*(n+1), 2))%3` -/
def P7938370347665336531.Spec : Prop :=
  ∀ n, (P7938370347665336531.a n : ℤ) = A161974 n

end A161974

/-! ## A161974.P13435901520990217725

`and(1, Δ[val(floor(n/2)+1, 2)])+1`
-/

namespace A161974.P13435901520990217725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (⌊(n : ℚ) / 2⌋ + 1).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) + 1

end

end A161974.P13435901520990217725

namespace A161974

/-- `and(1, Δ[val(floor(n/2)+1, 2)])+1` -/
def P13435901520990217725.Spec : Prop :=
  ∀ n, P13435901520990217725.a n = A161974 n

end A161974

/-! ## A161974.P8860313312789768246

`Δ[Δ[val(n+1, 2)]%2]%2+1`
-/

namespace A161974.P8860313312789768246
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 2 + 1

end

end A161974.P8860313312789768246

namespace A161974

/-- `Δ[Δ[val(n+1, 2)]%2]%2+1` -/
def P8860313312789768246.Spec : Prop :=
  ∀ n, P8860313312789768246.a n = A161974 n

end A161974

/-! ## A161974.P9774761869346220316

`Δ[or(n+2, -(n+1))]²%3+1`
-/

namespace A161974.P9774761869346220316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 2 : ℤ) (-(n + 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) - f1 n) ^ 2) 3 + 1

end

end A161974.P9774761869346220316

namespace A161974

/-- `Δ[or(n+2, -(n+1))]²%3+1` -/
def P9774761869346220316.Spec : Prop :=
  ∀ n, P9774761869346220316.a n = A161974 n

end A161974

/-! ## A161974.P15375814280824188328

`gcd(2, A095922(n))`
-/

namespace A161974.P15375814280824188328
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A095922 n)

end

end A161974.P15375814280824188328

namespace A161974

/-- `gcd(2, A095922(n))` -/
def P15375814280824188328.Spec : Prop :=
  ∀ n, (P15375814280824188328.a n : ℤ) = A161974 n

end A161974

/-! ## A161974.P1616217395075781822

`gcd(4, A068310(n+2))`
-/

namespace A161974.P1616217395075781822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 4 (A068310 (n + 2))

end

end A161974.P1616217395075781822

namespace A161974

/-- `gcd(4, A068310(n+2))` -/
def P1616217395075781822.Spec : Prop :=
  ∀ n, (P1616217395075781822.a n : ℤ) = A161974 n

end A161974

/-! ## A161974.P8739501501861435815

`A030392(xor(n, n+3))`
-/

namespace A161974.P8739501501861435815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030392 (Nat.xor n (n + 3))

end

end A161974.P8739501501861435815

namespace A161974

/-- `A030392(xor(n, n+3))` -/
def P8739501501861435815.Spec : Prop :=
  ∀ n, P8739501501861435815.a n = A161974 n

end A161974

/-! ## A161974.P12639173488267000207

`A096285(xor(n, n+3))`
-/

namespace A161974.P12639173488267000207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096285 (Nat.xor n (n + 3))

end

end A161974.P12639173488267000207

namespace A161974

/-- `A096285(xor(n, n+3))` -/
def P12639173488267000207.Spec : Prop :=
  ∀ n, P12639173488267000207.a n = A161974 n

end A161974

/-! ## A161974.P1391901844809889277

`A100428(xor(n, n+3))`
-/

namespace A161974.P1391901844809889277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100428 (Nat.xor n (n + 3))

end

end A161974.P1391901844809889277

namespace A161974

/-- `A100428(xor(n, n+3))` -/
def P1391901844809889277.Spec : Prop :=
  ∀ n, P1391901844809889277.a n = A161974 n

end A161974

/-! ## A161974.P17703544407565283558

`A101608(xor(n, n+3))`
-/

namespace A161974.P17703544407565283558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101608 (Nat.xor n (n + 3))

end

end A161974.P17703544407565283558

namespace A161974

/-- `A101608(xor(n, n+3))` -/
def P17703544407565283558.Spec : Prop :=
  ∀ n, P17703544407565283558.a n = A161974 n

end A161974

/-! ## A161974.P10534706329020982372

`A101825(xor(n, n+3))`
-/

namespace A161974.P10534706329020982372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101825 (Nat.xor n (n + 3))

end

end A161974.P10534706329020982372

namespace A161974

/-- `A101825(xor(n, n+3))` -/
def P10534706329020982372.Spec : Prop :=
  ∀ n, P10534706329020982372.a n = A161974 n

end A161974

/-! ## A161974.P16078574637674119151

`A107751(xor(n, n+3))`
-/

namespace A161974.P16078574637674119151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107751 (Nat.xor n (n + 3))

end

end A161974.P16078574637674119151

namespace A161974

/-- `A107751(xor(n, n+3))` -/
def P16078574637674119151.Spec : Prop :=
  ∀ n, P16078574637674119151.a n = A161974 n

end A161974

/-! ## A161974.P7863954237562043792

`A139434(xor(n, n+3))`
-/

namespace A161974.P7863954237562043792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139434 (Nat.xor n (n + 3))

end

end A161974.P7863954237562043792

namespace A161974

/-- `A139434(xor(n, n+3))` -/
def P7863954237562043792.Spec : Prop :=
  ∀ n, P7863954237562043792.a n = A161974 n

end A161974

/-! ## A161974.P6760184617423214669

`A177702(xor(n, n+3))`
-/

namespace A161974.P6760184617423214669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177702 (Nat.xor n (n + 3))

end

end A161974.P6760184617423214669

namespace A161974

/-- `A177702(xor(n, n+3))` -/
def P6760184617423214669.Spec : Prop :=
  ∀ n, P6760184617423214669.a n = A161974 n

end A161974

/-! ## A161974.P4171723577230696269

`A245477(xor(n, n+3))`
-/

namespace A161974.P4171723577230696269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245477 (Nat.xor n (n + 3))

end

end A161974.P4171723577230696269

namespace A161974

/-- `A245477(xor(n, n+3))` -/
def P4171723577230696269.Spec : Prop :=
  ∀ n, P4171723577230696269.a n = A161974 n

end A161974

/-! ## A161974.P16403722467383790226

`A394091(xor(n, n+3))`
-/

namespace A161974.P16403722467383790226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394091 (Nat.xor n (n + 3))

end

end A161974.P16403722467383790226

namespace A161974

/-- `A394091(xor(n, n+3))` -/
def P16403722467383790226.Spec : Prop :=
  ∀ n, P16403722467383790226.a n = A161974 n

end A161974

/-!
# A161975: Sum_{x=sum of prime factors of n-th composite..n-th composite} x.

The programs for A161975, the canonical program `A161975.P15136247777327515862` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161975 has offset 1).

The definition of A161975 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161975.P15136247777327515862

`A000217(A002808(n+1))-A000217(A046343(n+1)-1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A161975

/-- `A000217(A002808(n+1))-A000217(A046343(n+1)-1)` -/
def P15136247777327515862.Spec : Prop :=
  ∀ n, P15136247777327515862.a n = A161975 (n + 1)

theorem P15136247777327515862.correct : P15136247777327515862.Spec := by
  intro n
  simp only [A161975, Nat.add_sub_cancel]

end A161975

/-!
# A161979: a(1)=1. a(n) = the smallest integer > a(n-1) containing {the string made by reversing the order of the binary digits of n, and removing leading 0's} as a substring when a(n) is written in binary.

The programs for A161979, there is no canonical definition to state claims against.
-/

/-! ## A161979.P1717942152256424434

`∑[A035931(A081668(n))]`
-/

namespace A161979.P1717942152256424434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035931 (A081668 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161979.P1717942152256424434

/-! ## A161979.P4170483278807945291

`eq[A151701(n), A387043(n+1)]`
-/

namespace A161979.P4170483278807945291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151701 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387043 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161979.P4170483278807945291

/-! ## A161979.P17845109445628993106

`∑[∏{d}[A325166(A078898(n)!), #]]`
-/

namespace A161979.P17845109445628993106
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325166 (Nat.factorial (A078898 n).toNat)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n).natAbs, d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161979.P17845109445628993106

/-! ## A161979.P15491995195096552914

`∑[A035931(A000984(A025480(n)))]`
-/

namespace A161979.P15491995195096552914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035931 (A000984 (A025480 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161979.P15491995195096552914

/-! ## A161979.P14755534171065123660

`∑[A035931(A028310(A126869(n)))]`
-/

namespace A161979.P14755534171065123660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035931 (A028310 (A126869 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161979.P14755534171065123660

/-!
# A161980: a(n) = the smallest positive multiple of n containing {the string made by reversing the order of the binary digits of n, and removing leading 0's} as a substring when a(n) is written in binary.

The programs for A161980, there is no canonical definition to state claims against.
-/

/-! ## A161980.P665193722997484672

`lcm(1+n, A165790(A000265(n+1)))`
-/

namespace A161980.P665193722997484672
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (1 + n : ℤ) (A165790 (A000265 (n + 1)).toNat)

end

end A161980.P665193722997484672

/-! ## A161980.P16440722002887924172

`A006519(n+1)*A165790(A000265(n+1))`
-/

namespace A161980.P16440722002887924172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n + 1) * A165790 (A000265 (n + 1)).toNat

end

end A161980.P16440722002887924172

/-! ## A161980.P6130063545808382922

`A118824(2*(n+1))*A165790(A000265(n+1))`
-/

namespace A161980.P6130063545808382922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118824 (2 * (n + 1)) * A165790 (A000265 (n + 1)).toNat

end

end A161980.P6130063545808382922

/-! ## A161980.P4084338149804192521

`(n+1)*A049586(A130755(n))`
-/

namespace A161980.P4084338149804192521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A049586 (A130755 n).toNat

end

end A161980.P4084338149804192521

/-! ## A161980.P7737073656366123197

`(n+1)*A322356(A167305(n+3))`
-/

namespace A161980.P7737073656366123197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A322356 (A167305 (n + 3)).toNat

end

end A161980.P7737073656366123197

/-!
# A161981: A006128(n) mod n.

The programs for A161981, the canonical program `A161981.P709944606542412488` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161981 has offset 1).

The definition of A161981 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161981.P709944606542412488

`A006128(n+1)%(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A161981

/-- `A006128(n+1)%(n+1)` -/
def P709944606542412488.Spec : Prop :=
  ∀ n, P709944606542412488.a n = A161981 (n + 1)

theorem P709944606542412488.correct : P709944606542412488.Spec := by
  intro n
  simp only [A161981, Nat.add_sub_cancel]

end A161981

/-! ## A161981.P5397691279753990361

`A225596(n+1)%(n+1)`
-/

namespace A161981.P5397691279753990361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A225596 (n + 1)) (n + 1 : ℤ)

end

end A161981.P5397691279753990361

namespace A161981

/-- `A225596(n+1)%(n+1)` -/
def P5397691279753990361.Spec : Prop :=
  ∀ n, P5397691279753990361.a n = A161981 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5397691279753990361.correct : P5397691279753990361.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161981] [A161981.P5397691279753990361.a, A161981.P709944606542412488.a] [A006128, A006128.P752518303130217585.f1, A006128.P752518303130217585.a, A225596, A225596.P6388650695697552304.a, A008284, A008284.P13080708486953753476.a]

end A161981

/-! ## A161981.P422032892205711294

`∑[A138137(n+1)]%(n+1)`
-/

namespace A161981.P422032892205711294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138137 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (n + 1 : ℤ)

end

end A161981.P422032892205711294

namespace A161981

/-- `∑[A138137(n+1)]%(n+1)` -/
def P422032892205711294.Spec : Prop :=
  ∀ n, P422032892205711294.a n = A161981 (n + 1)

end A161981

/-! ## A161981.P12393970898127552534

`(A211978(n+1)/2)%(n+1)`
-/

namespace A161981.P12393970898127552534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A211978 (n + 1) : ℚ) / 2)) (n + 1 : ℤ)

end

end A161981.P12393970898127552534

namespace A161981

/-- `(A211978(n+1)/2)%(n+1)` -/
def P12393970898127552534.Spec : Prop :=
  ∀ n, P12393970898127552534.a n = A161981 (n + 1)

end A161981

/-! ## A161981.P16102268150817064949

`Δ[A284870(n)]%(n+1)`
-/

namespace A161981.P16102268150817064949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (n + 1 : ℤ)

end

end A161981.P16102268150817064949

namespace A161981

/-- `Δ[A284870(n)]%(n+1)` -/
def P16102268150817064949.Spec : Prop :=
  ∀ n, P16102268150817064949.a n = A161981 (n + 1)

end A161981

/-! ## A161981.P5742146759813298704

`Δ[A124920(n+1)]%(n+1)`
-/

namespace A161981.P5742146759813298704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124920 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (n + 1 : ℤ)

end

end A161981.P5742146759813298704

namespace A161981

/-- `Δ[A124920(n+1)]%(n+1)` -/
def P5742146759813298704.Spec : Prop :=
  ∀ n, P5742146759813298704.a n = A161981 (n + 1)

end A161981

/-! ## A161981.P7194012503698787798

`(n*A196087(n+1))%(n+1)`
-/

namespace A161981.P7194012503698787798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) * A196087 (n + 1)) (n + 1 : ℤ)

end

end A161981.P7194012503698787798

namespace A161981

/-- `(n*A196087(n+1))%(n+1)` -/
def P7194012503698787798.Spec : Prop :=
  ∀ n, P7194012503698787798.a n = A161981 (n + 1)

end A161981

/-! ## A161981.P4144312491999793596

`A181187(∑[n]+1)%(n+1)`
-/

namespace A161981.P4144312491999793596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A181187 (∑ j ∈ Finset.range (n + 1), f1 j + 1)) (n + 1 : ℤ)

end

end A161981.P4144312491999793596

namespace A161981

/-- `A181187(∑[n]+1)%(n+1)` -/
def P4144312491999793596.Spec : Prop :=
  ∀ n, P4144312491999793596.a n = A161981 (n + 1)

end A161981

/-! ## A161981.P3091952960053959164

`A210485(∑[n+2])%(n+1)`
-/

namespace A161981.P3091952960053959164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A210485 (∑ j ∈ Finset.range (n + 1), f1 j)) (n + 1 : ℤ)

end

end A161981.P3091952960053959164

namespace A161981

/-- `A210485(∑[n+2])%(n+1)` -/
def P3091952960053959164.Spec : Prop :=
  ∀ n, P3091952960053959164.a n = A161981 (n + 1)

end A161981

/-!
# A161982: Numbers with base-16 digits only from the set {6,8,9,12=C}.

The programs for A161982, there is no canonical definition to state claims against.
-/

/-! ## A161982.P4966867940850360367

`A051345(n+1)+A010710(A290340(n+1))`
-/

namespace A161982.P4966867940850360367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051345 (n + 1) + A010710 (A290340 (n + 1)).toNat

end

end A161982.P4966867940850360367

/-! ## A161982.P16607356177331863084

`A068119(A366496(n))+A001633(2*(n+2))`
-/

namespace A161982.P16607356177331863084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068119 (A366496 n).toNat + A001633 (2 * (n + 2))

end

end A161982.P16607356177331863084

/-!
# A161983: Irregular triangle read by rows: the group of 2n + 1 integers starting at A014105(n).

The programs for A161983, the canonical program `A161983.P7486085872780093251` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161983 has offset 0).

The definition of A161983 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161983.P7486085872780093251

`n+floor(sqrt(n))*(floor(sqrt(n))+1)`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161983

/-- `n+floor(sqrt(n))*(floor(sqrt(n))+1)` -/
def P7486085872780093251.Spec : Prop :=
  ∀ n, (P7486085872780093251.a n : ℤ) = A161983 n

theorem P7486085872780093251.correct : P7486085872780093251.Spec := by
  intro n
  simp only [A161983]

end A161983

/-! ## A161983.P12345029931238485470

`eq[0, row(n)%2]`
-/

namespace A161983.P12345029931238485470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161983.P12345029931238485470

namespace A161983

/-- `eq[0, row(n)%2]` -/
def P12345029931238485470.Spec : Prop :=
  ∀ n, (P12345029931238485470.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P10624788276445238106

`lt[1, gcd(2, row(n))]`
-/

namespace A161983.P10624788276445238106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (SequenceMachineLib.triRow n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161983.P10624788276445238106

namespace A161983

/-- `lt[1, gcd(2, row(n))]` -/
def P10624788276445238106.Spec : Prop :=
  ∀ n, (P10624788276445238106.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P17060691079299246311

`eq[0, and(1, row(n))]`
-/

namespace A161983.P17060691079299246311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.triRow n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161983.P17060691079299246311

namespace A161983

/-- `eq[0, and(1, row(n))]` -/
def P17060691079299246311.Spec : Prop :=
  ∀ n, (P17060691079299246311.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P9548441774554293417

`lt[and(1, row(n)), 1]`
-/

namespace A161983.P9548441774554293417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.triRow n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161983.P9548441774554293417

namespace A161983

/-- `lt[and(1, row(n)), 1]` -/
def P9548441774554293417.Spec : Prop :=
  ∀ n, (P9548441774554293417.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P12569566671155668770

`eq[1, (-1)^row(n)]`
-/

namespace A161983.P12569566671155668770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161983.P12569566671155668770

namespace A161983

/-- `eq[1, (-1)^row(n)]` -/
def P12569566671155668770.Spec : Prop :=
  ∀ n, (P12569566671155668770.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P17163263018062217411

`lt[1, -(T(n-1,k)+T(n-1,k-1))]` with `a(0)=2`
-/

namespace A161983.P17163263018062217411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  -(SequenceMachineLib.triUp f2 n + SequenceMachineLib.triUpLeft f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161983.P17163263018062217411

namespace A161983

/-- `lt[1, -(T(n-1,k)+T(n-1,k-1))]` -/
def P17163263018062217411.Spec : Prop :=
  ∀ n, (P17163263018062217411.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P13234014045730351792

`lt[1, 2-(T(n-1,k)+T(n-1,k-1))]` with `a(0)=2`
-/

namespace A161983.P13234014045730351792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  2 - (SequenceMachineLib.triUp f2 n + SequenceMachineLib.triUpLeft f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161983.P13234014045730351792

namespace A161983

/-- `lt[1, 2-(T(n-1,k)+T(n-1,k-1))]` -/
def P13234014045730351792.Spec : Prop :=
  ∀ n, (P13234014045730351792.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P7796835615551328630

`fp[fp[∑[2*n]]²]+n`
-/

namespace A161983.P7796835615551328630
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0 ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + n

end

end A161983.P7796835615551328630

namespace A161983

/-- `fp[fp[∑[2*n]]²]+n` -/
def P7796835615551328630.Spec : Prop :=
  ∀ n, (P7796835615551328630.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P13109325268760756218

`comp[fp[n²+n]²+n]`
-/

namespace A161983.P13109325268760756218
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0 ^ 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161983.P13109325268760756218

namespace A161983

/-- `comp[fp[n²+n]²+n]` -/
def P13109325268760756218.Spec : Prop :=
  ∀ n, (P13109325268760756218.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P15417882713524677595

`record[lcm(2, round(sqrt(2*n)))+n]`
-/

namespace A161983.P15417882713524677595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161983.P15417882713524677595

namespace A161983

/-- `record[lcm(2, round(sqrt(2*n)))+n]` -/
def P15417882713524677595.Spec : Prop :=
  ∀ n, (P15417882713524677595.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P12567089034222095629

`lt[0, round(sqrt(2*(n+1)))%2]`
-/

namespace A161983.P12567089034222095629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161983.P12567089034222095629

namespace A161983

/-- `lt[0, round(sqrt(2*(n+1)))%2]` -/
def P12567089034222095629.Spec : Prop :=
  ∀ n, (P12567089034222095629.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P14970004616563034476

`eq[1, round(sqrt(2*n+1))%2]`
-/

namespace A161983.P14970004616563034476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ))) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161983.P14970004616563034476

namespace A161983

/-- `eq[1, round(sqrt(2*n+1))%2]` -/
def P14970004616563034476.Spec : Prop :=
  ∀ n, (P14970004616563034476.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P7634174613373163547

`eq[0, val(round(sqrt(2*(n+1))), 2)]`
-/

namespace A161983.P7634174613373163547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161983.P7634174613373163547

namespace A161983

/-- `eq[0, val(round(sqrt(2*(n+1))), 2)]` -/
def P7634174613373163547.Spec : Prop :=
  ∀ n, (P7634174613373163547.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P2001076730432830499

`lt[val(round(sqrt(2*(n+1))), 2), 1]`
-/

namespace A161983.P2001076730432830499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))).toNat 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161983.P2001076730432830499

namespace A161983

/-- `lt[val(round(sqrt(2*(n+1))), 2), 1]` -/
def P2001076730432830499.Spec : Prop :=
  ∀ n, (P2001076730432830499.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P7822222637475677444

`eq[1, and(1, round(sqrt(2*(n+1))))]`
-/

namespace A161983.P7822222637475677444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161983.P7822222637475677444

namespace A161983

/-- `eq[1, and(1, round(sqrt(2*(n+1))))]` -/
def P7822222637475677444.Spec : Prop :=
  ∀ n, (P7822222637475677444.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P15475248505801682194

`comp[A162917(n+1)]`
-/

namespace A161983.P15475248505801682194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162917 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A161983.P15475248505801682194

namespace A161983

/-- `comp[A162917(n+1)]` -/
def P15475248505801682194.Spec : Prop :=
  ∀ n, (P15475248505801682194.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P15191855474801936030

`∪[A292565(n+1), A292564(n)]`
-/

namespace A161983.P15191855474801936030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292565 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292564 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161983.P15191855474801936030

namespace A161983

/-- `∪[A292565(n+1), A292564(n)]` -/
def P15191855474801936030.Spec : Prop :=
  ∀ n, (P15191855474801936030.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P2506542669110007225

`lt[0, T(n,k-1)-T(n-1,k)]` with `a(0)=1`
-/

namespace A161983.P2506542669110007225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.triLeft f2 n - SequenceMachineLib.triUp f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161983.P2506542669110007225

namespace A161983

/-- `lt[0, T(n,k-1)-T(n-1,k)]` -/
def P2506542669110007225.Spec : Prop :=
  ∀ n, (P2506542669110007225.a n : ℤ) = A161983 n

end A161983

/-! ## A161983.P9265883893752204329

`fp[∑[fp[∑[n]]%2]]`
-/

namespace A161983.P9265883893752204329
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f3 j) 0 % 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A161983.P9265883893752204329

namespace A161983

/-- `fp[∑[fp[∑[n]]%2]]` -/
def P9265883893752204329.Spec : Prop :=
  ∀ n, (P9265883893752204329.a n : ℤ) = A161983 n

end A161983

/-!
# A161984: Table read by rows: the number n followed by the odd numbers from n(n-1)+1 to (n-1)(n+2)+1.

The programs for A161984, the canonical program `A161984.P11462578962919127866` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161984 has offset 0).

The definition of A161984 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161984.P11462578962919127866

`2*A271439(n)-A167407(n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A161984

/-- `2*A271439(n)-A167407(n)` -/
def P11462578962919127866.Spec : Prop :=
  ∀ n, P11462578962919127866.a n = A161984 n

theorem P11462578962919127866.correct : P11462578962919127866.Spec := by
  intro n
  simp only [A161984]

end A161984

/-! ## A161984.P318796613352907478

`A005408(A271439(n))-A155124(n)`
-/

namespace A161984.P318796613352907478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A271439 n).toNat - A155124 n

end

end A161984.P318796613352907478

namespace A161984

/-- `A005408(A271439(n))-A155124(n)` -/
def P318796613352907478.Spec : Prop :=
  ∀ n, P318796613352907478.a n = A161984 n

end A161984

/-! ## A161984.P6717570467141178970

`A005843(A271439(n))-A167407(n)`
-/

namespace A161984.P6717570467141178970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A271439 n).toNat - A167407 n

end

end A161984.P6717570467141178970

namespace A161984

/-- `A005843(A271439(n))-A167407(n)` -/
def P6717570467141178970.Spec : Prop :=
  ∀ n, P6717570467141178970.a n = A161984 n

end A161984

/-! ## A161984.P967726304249517163

`A004524(A198954(n))+A004273(A271439(n))`
-/

namespace A161984.P967726304249517163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A198954 n).toNat + A004273 (A271439 n).toNat

end

end A161984.P967726304249517163

namespace A161984

/-- `A004524(A198954(n))+A004273(A271439(n))` -/
def P967726304249517163.Spec : Prop :=
  ∀ n, P967726304249517163.a n = A161984 n

end A161984

/-! ## A161984.P3955099022412433708

`A005408(A271439(n))+-A155124(n)%A000040(n+1)`
-/

namespace A161984.P3955099022412433708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A271439 n).toNat + Int.tmod (-A155124 n) (A000040 (n + 1))

end

end A161984.P3955099022412433708

namespace A161984

/-- `A005408(A271439(n))+-A155124(n)%A000040(n+1)` -/
def P3955099022412433708.Spec : Prop :=
  ∀ n, P3955099022412433708.a n = A161984 n

end A161984

/-!
# A161986: a(n) = k+r where k is composite(n) and r is (largest prime divisor of k) mod (smallest prime divisor of k).

The programs for A161986, the canonical program `A161986.P5020992612035978483` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161986 has offset 1).

The definition of A161986 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161986.P5020992612035978483

`A161849(1+n)+Δ[A053767(n)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A161986

/-- `A161849(1+n)+Δ[A053767(n)]` -/
def P5020992612035978483.Spec : Prop :=
  ∀ n, P5020992612035978483.a n = A161986 (n + 1)

theorem P5020992612035978483.correct : P5020992612035978483.Spec := by
  intro n
  simp only [A161986, Nat.add_sub_cancel]

end A161986

/-! ## A161986.P8010103563836802536

`A161849(1+n)+A002808(n+1)`
-/

namespace A161986.P8010103563836802536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161849 (1 + n) + A002808 (n + 1)

end

end A161986.P8010103563836802536

namespace A161986

/-- `A161849(1+n)+A002808(n+1)` -/
def P8010103563836802536.Spec : Prop :=
  ∀ n, P8010103563836802536.a n = A161986 (n + 1)

end A161986

/-! ## A161986.P17637010792085512473

`A161849(1+n)+A018252(n+2)`
-/

namespace A161986.P17637010792085512473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161849 (1 + n) + A018252 (n + 2)

end

end A161986.P17637010792085512473

namespace A161986

/-- `A161849(1+n)+A018252(n+2)` -/
def P17637010792085512473.Spec : Prop :=
  ∀ n, P17637010792085512473.a n = A161986 (n + 1)

end A161986

/-! ## A161986.P16180542188950902005

`A069859(Δ[A053767(n)])+A002808(n+1)`
-/

namespace A161986.P16180542188950902005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069859 (f1 (n + 1) - f1 n).toNat + A002808 (n + 1)

end

end A161986.P16180542188950902005

namespace A161986

/-- `A069859(Δ[A053767(n)])+A002808(n+1)` -/
def P16180542188950902005.Spec : Prop :=
  ∀ n, P16180542188950902005.a n = A161986 (n + 1)

end A161986

/-! ## A161986.P6098746465044889620

`A161849(n+1)+A056608(n+1)*A160180(n+1)`
-/

namespace A161986.P6098746465044889620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161849 (n + 1) + A056608 (n + 1) * A160180 (n + 1)

end

end A161986.P6098746465044889620

namespace A161986

/-- `A161849(n+1)+A056608(n+1)*A160180(n+1)` -/
def P6098746465044889620.Spec : Prop :=
  ∀ n, P6098746465044889620.a n = A161986 (n + 1)

end A161986

/-! ## A161986.P10265232472448364475

`A002808(n+1)+A052369(n+1)%A056608(n+1)`
-/

namespace A161986.P10265232472448364475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1) + Int.tmod (A052369 (n + 1)) (A056608 (n + 1))

end

end A161986.P10265232472448364475

namespace A161986

/-- `A002808(n+1)+A052369(n+1)%A056608(n+1)` -/
def P10265232472448364475.Spec : Prop :=
  ∀ n, P10265232472448364475.a n = A161986 (n + 1)

end A161986

/-! ## A161986.P12613475750597726481

`A069859(A065090(n+3))+A065090(n+3)`
-/

namespace A161986.P12613475750597726481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069859 (A065090 (n + 3)).toNat + A065090 (n + 3)

end

end A161986.P12613475750597726481

namespace A161986

/-- `A069859(A065090(n+3))+A065090(n+3)` -/
def P12613475750597726481.Spec : Prop :=
  ∀ n, P12613475750597726481.a n = A161986 (n + 1)

end A161986

/-! ## A161986.P4235054125422334359

`A002808(n+1)+A111426(n+1)%A056608(n+1)`
-/

namespace A161986.P4235054125422334359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1) + Int.tmod (A111426 (n + 1)) (A056608 (n + 1))

end

end A161986.P4235054125422334359

namespace A161986

/-- `A002808(n+1)+A111426(n+1)%A056608(n+1)` -/
def P4235054125422334359.Spec : Prop :=
  ∀ n, P4235054125422334359.a n = A161986 (n + 1)

end A161986

/-!
# A161989: Numbers having more than 2 or fewer than 2 ones in their binary representation.

The programs for A161989, the canonical program `A161989.P17124297221809156559` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161989 has offset 1).

The definition of A161989 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161989.P307729298557034964

`comp[eq[3, a(and(n-1, n))+1]]` with `a(0)=1`
-/

namespace A161989.P307729298557034964
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  f3 (Int.land ((n : ℤ) - 1) (n : ℤ)).toNat + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161989.P307729298557034964

namespace A161989

/-- `comp[eq[3, a(and(n-1, n))+1]]` -/
def P307729298557034964.Spec : Prop :=
  ∀ n, (P307729298557034964.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P6313628988033274307

`comp[2^col(n)+2^(row(n)+1)]`
-/

namespace A161989.P6313628988033274307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triCol n + 2 ^ (SequenceMachineLib.triRow n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161989.P6313628988033274307

namespace A161989

/-- `comp[2^col(n)+2^(row(n)+1)]` -/
def P6313628988033274307.Spec : Prop :=
  ∀ n, (P6313628988033274307.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P895170105823404045

`comp[eq[n, a(n-1)+val(n, 2)]]` with `a(0)=4, a(1)=2`
-/

namespace A161989.P895170105823404045
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.rec [4, 2] fun n f3 =>
  f3 (n - 1) + SequenceMachineLib.valuation n 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161989.P895170105823404045

namespace A161989

/-- `comp[eq[n, a(n-1)+val(n, 2)]]` -/
def P895170105823404045.Spec : Prop :=
  ∀ n, (P895170105823404045.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P7282873924468481807

`comp[eq[1, a(floor(n/2))+n%2]]` with `a(0)=-1`
-/

namespace A161989.P7282873924468481807
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f3 =>
  f3 ⌊(n : ℚ) / 2⌋.toNat + ((n % 2 : ℕ) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161989.P7282873924468481807

namespace A161989

/-- `comp[eq[1, a(floor(n/2))+n%2]]` -/
def P7282873924468481807.Spec : Prop :=
  ∀ n, (P7282873924468481807.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P5059841303019654733

`comp[and(n+1+2^(floor(log2(n+1))+1), -(n+1))]`
-/

namespace A161989.P5059841303019654733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 + 2 ^ (Nat.log 2 (n + 1) + 1) : ℤ) (-(n + 1 : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A161989.P5059841303019654733

namespace A161989

/-- `comp[and(n+1+2^(floor(log2(n+1))+1), -(n+1))]` -/
def P5059841303019654733.Spec : Prop :=
  ∀ n, (P5059841303019654733.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P4143781077987191890

`comp[A018900(1+n)]`
-/

namespace A161989.P4143781077987191890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018900 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A161989.P4143781077987191890

namespace A161989

/-- `comp[A018900(1+n)]` -/
def P4143781077987191890.Spec : Prop :=
  ∀ n, (P4143781077987191890.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P10416102386958234186

`comp[A048639(n+1)]`
-/

namespace A161989.P10416102386958234186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048639 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A161989.P10416102386958234186

namespace A161989

/-- `comp[A048639(n+1)]` -/
def P10416102386958234186.Spec : Prop :=
  ∀ n, (P10416102386958234186.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P3686598830856681493

`comp[eq[2, A050315(n)]]`
-/

namespace A161989.P3686598830856681493
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050315 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161989.P3686598830856681493

namespace A161989

/-- `comp[eq[2, A050315(n)]]` -/
def P3686598830856681493.Spec : Prop :=
  ∀ n, (P3686598830856681493.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P4212071454519816728

`comp[eq[4, A001316(n)]]`
-/

namespace A161989.P4212071454519816728
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161989.P4212071454519816728

namespace A161989

/-- `comp[eq[4, A001316(n)]]` -/
def P4212071454519816728.Spec : Prop :=
  ∀ n, (P4212071454519816728.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P6989787940417318350

`comp[A239303(2*(n+1))]`
-/

namespace A161989.P6989787940417318350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239303 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A161989.P6989787940417318350

namespace A161989

/-- `comp[A239303(2*(n+1))]` -/
def P6989787940417318350.Spec : Prop :=
  ∀ n, (P6989787940417318350.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P8386148893050406362

`comp[A173786(A007401(n+1))]`
-/

namespace A161989.P8386148893050406362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173786 (A007401 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A161989.P8386148893050406362

namespace A161989

/-- `comp[A173786(A007401(n+1))]` -/
def P8386148893050406362.Spec : Prop :=
  ∀ n, (P8386148893050406362.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P5894283683049161797

`eq[1, A284391(A001316(n)+5)]`
-/

namespace A161989.P5894283683049161797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284391 (A001316 n + 5).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161989.P5894283683049161797

namespace A161989

/-- `eq[1, A284391(A001316(n)+5)]` -/
def P5894283683049161797.Spec : Prop :=
  ∀ n, (P5894283683049161797.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P17124297221809156559

`eq[4, A001316(A001316(n)+4)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A161989

/-- `eq[4, A001316(A001316(n)+4)]` -/
def P17124297221809156559.Spec : Prop :=
  ∀ n, (P17124297221809156559.a n : ℤ) = A161989 (n + 1)

theorem P17124297221809156559.correct : P17124297221809156559.Spec := by
  intro n
  simp only [A161989, Nat.add_sub_cancel]

end A161989

/-! ## A161989.P8043042592863018871

`∪[A084345(n+1), A075930(n)]`
-/

namespace A161989.P8043042592863018871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084345 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075930 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161989.P8043042592863018871

namespace A161989

/-- `∪[A084345(n+1), A075930(n)]` -/
def P8043042592863018871.Spec : Prop :=
  ∀ n, (P8043042592863018871.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P11134796315799114082

`∪[A072823(n+1), A114398(n)]`
-/

namespace A161989.P11134796315799114082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072823 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114398 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161989.P11134796315799114082

namespace A161989

/-- `∪[A072823(n+1), A114398(n)]` -/
def P11134796315799114082.Spec : Prop :=
  ∀ n, (P11134796315799114082.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P10691619935685772465

`∪[A072823(n+1), A131577(n)]`
-/

namespace A161989.P10691619935685772465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072823 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161989.P10691619935685772465

namespace A161989

/-- `∪[A072823(n+1), A131577(n)]` -/
def P10691619935685772465.Spec : Prop :=
  ∀ n, (P10691619935685772465.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P15707655305166472141

`∪[A072823(n+1), A155559(n)]`
-/

namespace A161989.P15707655305166472141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072823 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161989.P15707655305166472141

namespace A161989

/-- `∪[A072823(n+1), A155559(n)]` -/
def P15707655305166472141.Spec : Prop :=
  ∀ n, (P15707655305166472141.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P9610115247344973567

`∪[A072823(n+1), A260488(n)]`
-/

namespace A161989.P9610115247344973567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072823 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260488 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161989.P9610115247344973567

namespace A161989

/-- `∪[A072823(n+1), A260488(n)]` -/
def P9610115247344973567.Spec : Prop :=
  ∀ n, (P9610115247344973567.a n : ℤ) = A161989 (n + 1)

end A161989

/-! ## A161989.P3776471392068292912

`∪[A000069(n+1), A084345(n+1)]`
-/

namespace A161989.P3776471392068292912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084345 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161989.P3776471392068292912

namespace A161989

/-- `∪[A000069(n+1), A084345(n+1)]` -/
def P3776471392068292912.Spec : Prop :=
  ∀ n, (P3776471392068292912.a n : ℤ) = A161989 (n + 1)

end A161989

/-!
# A161990: Composites which have the same largest prime factor as their index.

The programs for A161990, there is no canonical definition to state claims against.
-/

/-! ## A161990.P13098627154990332713

`A002808(A161925(1+n))`
-/

namespace A161990.P13098627154990332713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (A161925 (1 + n)).toNat

end

end A161990.P13098627154990332713

/-! ## A161990.P4404889094004963406

`A018252(A161925(1+n)+1)`
-/

namespace A161990.P4404889094004963406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (A161925 (1 + n) + 1).toNat

end

end A161990.P4404889094004963406

/-! ## A161990.P18440694807907743471

`A141468(A161925(1+n)+2)`
-/

namespace A161990.P18440694807907743471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (A161925 (1 + n) + 2).toNat

end

end A161990.P18440694807907743471

/-! ## A161990.P15886438154267327578

`A065090(A161925(n+1)+2)`
-/

namespace A161990.P15886438154267327578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (A161925 (n + 1) + 2).toNat

end

end A161990.P15886438154267327578

/-! ## A161990.P18322673248222163808

`A067747(2*A161925(n+1))`
-/

namespace A161990.P18322673248222163808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067747 (2 * A161925 (n + 1)).toNat

end

end A161990.P18322673248222163808

/-!
# A161992: Numbers which squared are a sum of 3 distinct nonzero squares.

The programs for A161992, the canonical program `A161992.P10031527527583126831` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161992 has offset 1).

The definition of A161992 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161992.P16429877670506018880

`comp[2*T(n-2,k)]` with `a(0)=1, a(1)=3, a(2)=5`
-/

namespace A161992.P16429877670506018880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 5] fun n f1 =>
  2 * SequenceMachineLib.triUp2 f1 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161992.P16429877670506018880

namespace A161992

/-- `comp[2*T(n-2,k)]` -/
def P16429877670506018880.Spec : Prop :=
  ∀ n, (P16429877670506018880.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P8897577651573123301

`comp[2*T(n-2,k-1)]` with `a(0)=5, a(1)=1, a(2)=3`
-/

namespace A161992.P8897577651573123301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 1, 3] fun n f1 =>
  2 * SequenceMachineLib.triUp2Left f1 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161992.P8897577651573123301

namespace A161992

/-- `comp[2*T(n-2,k-1)]` -/
def P8897577651573123301.Spec : Prop :=
  ∀ n, (P8897577651573123301.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P10031527527583126831

`lt[5*and(n, -n), n]`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161992

/-- `lt[5*and(n, -n), n]` -/
def P10031527527583126831.Spec : Prop :=
  ∀ n, (P10031527527583126831.a n : ℤ) = A161992 (n + 1)

theorem P10031527527583126831.correct : P10031527527583126831.Spec := by
  intro n
  simp only [A161992, Nat.add_sub_cancel]

end A161992

/-! ## A161992.P8106644856254046788

`lt[and(n, -n), n/5]`
-/

namespace A161992.P8106644856254046788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A161992.P8106644856254046788

namespace A161992

/-- `lt[and(n, -n), n/5]` -/
def P8106644856254046788.Spec : Prop :=
  ∀ n, (P8106644856254046788.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P13507355716102435464

`comp[2*T(n-1,k-1)]` with `a(0)=0, a(1)=1, a(2)=5, a(3)=3`
-/

namespace A161992.P13507355716102435464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 5, 3] fun n f1 =>
  2 * SequenceMachineLib.triUpLeft f1 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161992.P13507355716102435464

namespace A161992

/-- `comp[2*T(n-1,k-1)]` -/
def P13507355716102435464.Spec : Prop :=
  ∀ n, (P13507355716102435464.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P10814303427292871209

`comp[2*T(n-1,k)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=3, a(5)=5`
-/

namespace A161992.P10814303427292871209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 3, 5] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161992.P10814303427292871209

namespace A161992

/-- `comp[2*T(n-1,k)]` -/
def P10814303427292871209.Spec : Prop :=
  ∀ n, (P10814303427292871209.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P3182758950654894580

`comp[2*a(n-3)]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5`
-/

namespace A161992.P3182758950654894580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 5] fun n f1 =>
  2 * f1 (n - 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A161992.P3182758950654894580

namespace A161992

/-- `comp[2*a(n-3)]` -/
def P3182758950654894580.Spec : Prop :=
  ∀ n, (P3182758950654894580.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P9501795995742425600

`lt[3, (n-2)/xor(n, n-1)]`
-/

namespace A161992.P9501795995742425600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) / (Int.xor (n : ℤ) ((n : ℤ) - 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A161992.P9501795995742425600

namespace A161992

/-- `lt[3, (n-2)/xor(n, n-1)]` -/
def P9501795995742425600.Spec : Prop :=
  ∀ n, (P9501795995742425600.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P1195628932650223160

`lt[3*xor(n, n-1), n-3]`
-/

namespace A161992.P1195628932650223160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * Int.xor (n : ℤ) ((n : ℤ) - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161992.P1195628932650223160

namespace A161992

/-- `lt[3*xor(n, n-1), n-3]` -/
def P1195628932650223160.Spec : Prop :=
  ∀ n, (P1195628932650223160.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P16379840244794399235

`lt[3, A306286(n)]`
-/

namespace A161992.P16379840244794399235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306286 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161992.P16379840244794399235

namespace A161992

/-- `lt[3, A306286(n)]` -/
def P16379840244794399235.Spec : Prop :=
  ∀ n, (P16379840244794399235.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P12470290911982462690

`lt[4, A264596(n)]`
-/

namespace A161992.P12470290911982462690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264596 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161992.P12470290911982462690

namespace A161992

/-- `lt[4, A264596(n)]` -/
def P12470290911982462690.Spec : Prop :=
  ∀ n, (P12470290911982462690.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P1939426344845241475

`lt[4, A286378(n)]`
-/

namespace A161992.P1939426344845241475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286378 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161992.P1939426344845241475

namespace A161992

/-- `lt[4, A286378(n)]` -/
def P1939426344845241475.Spec : Prop :=
  ∀ n, (P1939426344845241475.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P5203209115599856739

`lt[4, A323889(n)]`
-/

namespace A161992.P5203209115599856739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323889 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161992.P5203209115599856739

namespace A161992

/-- `lt[4, A323889(n)]` -/
def P5203209115599856739.Spec : Prop :=
  ∀ n, (P5203209115599856739.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P9848118903275954396

`lt[4, A331743(n)]`
-/

namespace A161992.P9848118903275954396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331743 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161992.P9848118903275954396

namespace A161992

/-- `lt[4, A331743(n)]` -/
def P9848118903275954396.Spec : Prop :=
  ∀ n, (P9848118903275954396.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P5457242152771812963

`lt[2, A103391(n+1)-2]`
-/

namespace A161992.P5457242152771812963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (n + 1) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161992.P5457242152771812963

namespace A161992

/-- `lt[2, A103391(n+1)-2]` -/
def P5457242152771812963.Spec : Prop :=
  ∀ n, (P5457242152771812963.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P1362726693346519112

`comp[A029747(n+1)-1]+1`
-/

namespace A161992.P1362726693346519112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029747 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A161992.P1362726693346519112

namespace A161992

/-- `comp[A029747(n+1)-1]+1` -/
def P1362726693346519112.Spec : Prop :=
  ∀ n, (P1362726693346519112.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P15240640573622352858

`eq[5, 5%A000265(n+1)]+1`
-/

namespace A161992.P15240640573622352858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 5 (A000265 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A161992.P15240640573622352858

namespace A161992

/-- `eq[5, 5%A000265(n+1)]+1` -/
def P15240640573622352858.Spec : Prop :=
  ∀ n, (P15240640573622352858.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P10665108076760283872

`∪[A004169(n+1), A341329(n+1)]`
-/

namespace A161992.P10665108076760283872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161992.P10665108076760283872

namespace A161992

/-- `∪[A004169(n+1), A341329(n+1)]` -/
def P10665108076760283872.Spec : Prop :=
  ∀ n, (P10665108076760283872.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P1305309718122886919

`∪[A093642(n+1), A279622(n+1)]`
-/

namespace A161992.P1305309718122886919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093642 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279622 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161992.P1305309718122886919

namespace A161992

/-- `∪[A093642(n+1), A279622(n+1)]` -/
def P1305309718122886919.Spec : Prop :=
  ∀ n, (P1305309718122886919.a n : ℤ) = A161992 (n + 1)

end A161992

/-! ## A161992.P17405183600807968131

`∪[A105441(n+1), A279622(n+1)]`
-/

namespace A161992.P17405183600807968131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105441 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279622 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A161992.P17405183600807968131

namespace A161992

/-- `∪[A105441(n+1), A279622(n+1)]` -/
def P17405183600807968131.Spec : Prop :=
  ∀ n, (P17405183600807968131.a n : ℤ) = A161992 (n + 1)

end A161992

/-!
# A161993: A006005 (shifted) convolved with all of its regularly "aerated" variants.

The programs for A161993, there is no canonical definition to state claims against.
-/

/-! ## A161993.P15454181696022830753

`or(A097098(A000079(n)), A153732(n))`
-/

namespace A161993.P15454181696022830753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A097098 (A000079 n).toNat) (A153732 n)

end

end A161993.P15454181696022830753

/-! ## A161993.P6294636565660722315

`A072292(A399996(n+1))+A000079(n)`
-/

namespace A161993.P6294636565660722315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072292 (A399996 (n + 1)).toNat + A000079 n

end

end A161993.P6294636565660722315

/-! ## A161993.P8664321750431829095

`A239956(3*n)+A003056(A083100(n))`
-/

namespace A161993.P8664321750431829095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239956 (3 * n) + A003056 (A083100 n).toNat

end

end A161993.P8664321750431829095

/-!
# A161994: Composites with an even remainder if divided by the sum of their prime factors.

The programs for A161994, there is no canonical definition to state claims against.
-/

/-! ## A161994.P12422812606397570365

`lt[A269719(n+1), A003415(n)²²]`
-/

namespace A161994.P12422812606397570365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269719 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003415 n ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161994.P12422812606397570365

/-! ## A161994.P17267499762929245236

`lt[A007953(A168235(n+1)), A003415(n)]`
-/

namespace A161994.P17267499762929245236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A168235 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161994.P17267499762929245236

/-! ## A161994.P13053354876957382040

`lt[A020738(A202979(n+1)), A000001(n)]`
-/

namespace A161994.P13053354876957382040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020738 (A202979 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000001 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161994.P13053354876957382040

/-! ## A161994.P4715086905948682885

`lt[A193432(A000292(n+2)), A140185(n)]`
-/

namespace A161994.P4715086905948682885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193432 (A000292 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140185 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161994.P4715086905948682885

/-! ## A161994.P6586290650803534464

`lt[A092861(A320196(n+1)), A003415(3*n)]`
-/

namespace A161994.P6586290650803534464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092861 (A320196 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A161994.P6586290650803534464

/-!
# A161996: A (negated) characteristic function of twin composite odd numbers.

The programs for A161996, the canonical program `A161996.P3418427153135750794` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161996 has offset 1).

The definition of A161996 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161996.P7511229958059928121

`Δ[fp[A377540(n+1)]]`
-/

namespace A161996.P7511229958059928121
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377540 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A161996.P7511229958059928121

namespace A161996

/-- `Δ[fp[A377540(n+1)]]` -/
def P7511229958059928121.Spec : Prop :=
  ∀ n, P7511229958059928121.a n = A161996 (n + 1)

end A161996

/-! ## A161996.P13792741781698357098

`char[A024699(n+1)-1]`
-/

namespace A161996.P13792741781698357098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024699 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A161996.P13792741781698357098

namespace A161996

/-- `char[A024699(n+1)-1]` -/
def P13792741781698357098.Spec : Prop :=
  ∀ n, (P13792741781698357098.a n : ℤ) = A161996 (n + 1)

end A161996

/-! ## A161996.P5710419580466815567

`char[floor(A067076(n+1)/3)]`
-/

namespace A161996.P5710419580466815567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A067076 (n + 1) : ℚ) / 3⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A161996.P5710419580466815567

namespace A161996

/-- `char[floor(A067076(n+1)/3)]` -/
def P5710419580466815567.Spec : Prop :=
  ∀ n, (P5710419580466815567.a n : ℤ) = A161996 (n + 1)

end A161996

/-! ## A161996.P14490763587149853081

`floor(root(Δ[A100637(2*n)], 3))`
-/

namespace A161996.P14490763587149853081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100637 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) - f1 n : ℝ) ^ (1 / (3 : ℝ))⌋

end

end A161996.P14490763587149853081

namespace A161996

/-- `floor(root(Δ[A100637(2*n)], 3))` -/
def P14490763587149853081.Spec : Prop :=
  ∀ n, P14490763587149853081.a n = A161996 (n + 1)

end A161996

/-! ## A161996.P5082635874543902886

`char[floor(A238526(1+n)/6)]`
-/

namespace A161996.P5082635874543902886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A238526 (1 + n) : ℚ) / 6⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A161996.P5082635874543902886

namespace A161996

/-- `char[floor(A238526(1+n)/6)]` -/
def P5082635874543902886.Spec : Prop :=
  ∀ n, (P5082635874543902886.a n : ℤ) = A161996 (n + 1)

end A161996

/-! ## A161996.P15526471958290143138

`char[comp[A060461(1+n)-1]]`
-/

namespace A161996.P15526471958290143138
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060461 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A161996.P15526471958290143138

namespace A161996

/-- `char[comp[A060461(1+n)-1]]` -/
def P15526471958290143138.Spec : Prop :=
  ∀ n, (P15526471958290143138.a n : ℤ) = A161996 (n + 1)

end A161996

/-! ## A161996.P9380634385005080490

`char[floor((A000040(n+1)-2)/6)]`
-/

namespace A161996.P9380634385005080490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (n + 1) - 2 : ℚ) / 6⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A161996.P9380634385005080490

namespace A161996

/-- `char[floor((A000040(n+1)-2)/6)]` -/
def P9380634385005080490.Spec : Prop :=
  ∀ n, (P9380634385005080490.a n : ℤ) = A161996 (n + 1)

end A161996

/-! ## A161996.P3418427153135750794

`A000045(Δ[A100637(2*n)])`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A161996

/-- `A000045(Δ[A100637(2*n)])` -/
def P3418427153135750794.Spec : Prop :=
  ∀ n, P3418427153135750794.a n = A161996 (n + 1)

theorem P3418427153135750794.correct : P3418427153135750794.Spec := by
  intro n
  simp only [A161996, Nat.add_sub_cancel]

end A161996

/-! ## A161996.P1138163025519785015

`A000196(Δ[A100637(2*n)])`
-/

namespace A161996.P1138163025519785015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100637 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (f1 (n + 1) - f1 n).toNat

end

end A161996.P1138163025519785015

namespace A161996

/-- `A000196(Δ[A100637(2*n)])` -/
def P1138163025519785015.Spec : Prop :=
  ∀ n, P1138163025519785015.a n = A161996 (n + 1)

end A161996

/-! ## A161996.P18387239665279109646

`max(A167020(n+1), A167021(n+1))`
-/

namespace A161996.P18387239665279109646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A167020 (n + 1)) (A167021 (n + 1))

end

end A161996.P18387239665279109646

namespace A161996

/-- `max(A167020(n+1), A167021(n+1))` -/
def P18387239665279109646.Spec : Prop :=
  ∀ n, P18387239665279109646.a n = A161996 (n + 1)

end A161996

/-! ## A161996.P13146326492287931426

`A075743(A075743(2*(n+1))+2*n+1)`
-/

namespace A161996.P13146326492287931426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075743 (A075743 (2 * (n + 1)) + (2 * n : ℤ) + 1).toNat

end

end A161996.P13146326492287931426

namespace A161996

/-- `A075743(A075743(2*(n+1))+2*n+1)` -/
def P13146326492287931426.Spec : Prop :=
  ∀ n, P13146326492287931426.a n = A161996 (n + 1)

end A161996

/-! ## A161996.P11267082762037102845

`gcd(A156706(2*n+1), A156706(2*(n+1)))`
-/

namespace A161996.P11267082762037102845
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A156706 (2 * n + 1)) (A156706 (2 * (n + 1)))

end

end A161996.P11267082762037102845

namespace A161996

/-- `gcd(A156706(2*n+1), A156706(2*(n+1)))` -/
def P11267082762037102845.Spec : Prop :=
  ∀ n, (P11267082762037102845.a n : ℤ) = A161996 (n + 1)

end A161996

/-! ## A161996.P15215027286287037288

`char[floor((A006530(n+1)-2)/6)]`
-/

namespace A161996.P15215027286287037288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006530 (n + 1) - 2 : ℚ) / 6⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A161996.P15215027286287037288

namespace A161996

/-- `char[floor((A006530(n+1)-2)/6)]` -/
def P15215027286287037288.Spec : Prop :=
  ∀ n, (P15215027286287037288.a n : ℤ) = A161996 (n + 1)

end A161996

/-! ## A161996.P2377959283078244163

`char[floor(n/3)*A010051(2*n+3)]`
-/

namespace A161996.P2377959283078244163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋ * A010051 (2 * n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A161996.P2377959283078244163

namespace A161996

/-- `char[floor(n/3)*A010051(2*n+3)]` -/
def P2377959283078244163.Spec : Prop :=
  ∀ n, (P2377959283078244163.a n : ℤ) = A161996 (n + 1)

end A161996

/-! ## A161996.P1747805010048618570

`char[floor((n+1)/A305801(2*n+1))-1]`
-/

namespace A161996.P1747805010048618570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / (A305801 (2 * n + 1) : ℚ)⌋ - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A161996.P1747805010048618570

namespace A161996

/-- `char[floor((n+1)/A305801(2*n+1))-1]` -/
def P1747805010048618570.Spec : Prop :=
  ∀ n, (P1747805010048618570.a n : ℤ) = A161996 (n + 1)

end A161996

/-! ## A161996.P965174863022544804

`floor(atan(Δ[A118749(2*n+1)]))`
-/

namespace A161996.P965174863022544804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118749 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (f1 (n + 1) - f1 n : ℝ)⌋

end

end A161996.P965174863022544804

namespace A161996

/-- `floor(atan(Δ[A118749(2*n+1)]))` -/
def P965174863022544804.Spec : Prop :=
  ∀ n, P965174863022544804.a n = A161996 (n + 1)

end A161996

/-! ## A161996.P14635225159037656730

`char[round(A060264(n)/6)-1]`
-/

namespace A161996.P14635225159037656730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A060264 n : ℚ) / 6) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A161996.P14635225159037656730

namespace A161996

/-- `char[round(A060264(n)/6)-1]` -/
def P14635225159037656730.Spec : Prop :=
  ∀ n, (P14635225159037656730.a n : ℤ) = A161996 (n + 1)

end A161996

/-! ## A161996.P11631501667327468868

`round(3/A020483(3*n+1))`
-/

namespace A161996.P11631501667327468868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (3 / (A020483 (3 * n + 1) : ℚ))

end

end A161996.P11631501667327468868

namespace A161996

/-- `round(3/A020483(3*n+1))` -/
def P11631501667327468868.Spec : Prop :=
  ∀ n, P11631501667327468868.a n = A161996 (n + 1)

end A161996

/-! ## A161996.P14879509672183698476

`floor(1/A060268(3*(n+1)))`
-/

namespace A161996.P14879509672183698476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (A060268 (3 * (n + 1)) : ℚ)⌋

end

end A161996.P14879509672183698476

namespace A161996

/-- `floor(1/A060268(3*(n+1)))` -/
def P14879509672183698476.Spec : Prop :=
  ∀ n, P14879509672183698476.a n = A161996 (n + 1)

end A161996

/-! ## A161996.P9418843350294546355

`char[A241165(p?[2*n+1])]`
-/

namespace A161996.P9418843350294546355
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241165 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A161996.P9418843350294546355

namespace A161996

/-- `char[A241165(p?[2*n+1])]` -/
def P9418843350294546355.Spec : Prop :=
  ∀ n, (P9418843350294546355.a n : ℤ) = A161996 (n + 1)

end A161996

/-!
# A161999: For n even a(n) = a(n-1) + 10*a(n-2), for n odd a(n) = a(n-3) + 10 a(n-2); with a(1) = 0, a(2) = 1.

The programs for A161999, the canonical program `A161999.P832693226404572067` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161999 has offset 1).

The definition of A161999 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161999.P832693226404572067

`20*a(n-2)-99*a(n-4)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=10`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161999

/-- `20*a(n-2)-99*a(n-4)` -/
def P832693226404572067.Spec : Prop :=
  ∀ n, P832693226404572067.a n = A161999 (n + 1)

theorem P832693226404572067.correct : P832693226404572067.Spec := by
  intro n
  simp only [A161999, Nat.add_sub_cancel]

end A161999

/-! ## A161999.P972770980560368023

`ogf((x+x^2-10x^3)/(1-20x^2+99x^4))`
-/

namespace A161999.P972770980560368023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, -10] [1, 0, -20, 0, 99] n

end

end A161999.P972770980560368023

namespace A161999

/-- `ogf((x+x^2-10x^3)/(1-20x^2+99x^4))` -/
def P972770980560368023.Spec : Prop :=
  ∀ n, P972770980560368023.a n = A161999 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P972770980560368023.correct : P972770980560368023.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A161999, Nat.add_sub_cancel, A161999.P972770980560368023.a, A161999.P832693226404572067.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A161999

/-! ## A161999.P6714783962798118642

`A321005(∑[A003699(n+1)+A046144(n+1)])`
-/

namespace A161999.P6714783962798118642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003699 (n + 1) + A046144 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321005 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A161999.P6714783962798118642

namespace A161999

/-- `A321005(∑[A003699(n+1)+A046144(n+1)])` -/
def P6714783962798118642.Spec : Prop :=
  ∀ n, P6714783962798118642.a n = A161999 (n + 1)

end A161999

