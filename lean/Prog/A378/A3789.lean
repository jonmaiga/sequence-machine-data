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
import Seq.B000.C012
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C042
import Seq.B000.C048
import Seq.B000.C051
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
import Seq.B001.C012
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
import Seq.B003.C003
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
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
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
# A378900: Squares of numbers divisible by the squares of two distinct primes.

The programs for A378900, there is no canonical definition to state claims against.
-/

/-! ## A378900.P17865616450240600759

`A036785(n+1)²`
-/

namespace A378900.P17865616450240600759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036785 (n + 1) ^ 2

end

end A378900.P17865616450240600759

/-! ## A378900.P1569790173251299462

`A036785(A000027(n+1))^2`
-/

namespace A378900.P1569790173251299462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036785 (A000027 (n + 1)).toNat ^ 2

end

end A378900.P1569790173251299462

/-! ## A378900.P13633097918574254863

`∪[A378768(n+1), A378984(n+1)]`
-/

namespace A378900.P13633097918574254863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378984 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P13633097918574254863

/-! ## A378900.P836628107162910441

`∪[A072412(n+1), A072413(n+1)]²`
-/

namespace A378900.P836628107162910441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072412 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072413 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378900.P836628107162910441

/-! ## A378900.P3823855311135984343

`∪[A318720(n+1), A338539(n+1)]²`
-/

namespace A378900.P3823855311135984343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378900.P3823855311135984343

/-! ## A378900.P12245203441887128669

`∩[A376936(n+1), n²]`
-/

namespace A378900.P12245203441887128669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A378900.P12245203441887128669

/-! ## A378900.P14951002015766698670

`∩[A062320(n+1), A376936(n+1)]`
-/

namespace A378900.P14951002015766698670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062320 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P14951002015766698670

/-! ## A378900.P5515396418742190674

`∩[A321070(n+1), A376936(n+1)]`
-/

namespace A378900.P5515396418742190674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321070 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P5515396418742190674

/-! ## A378900.P1916602190952223505

`∩[A062312(n+1), A376936(n+1)]`
-/

namespace A378900.P1916602190952223505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P1916602190952223505

/-! ## A378900.P8442638701437183714

`∩[A161753(n+1), A376936(n+1)]`
-/

namespace A378900.P8442638701437183714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161753 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P8442638701437183714

/-! ## A378900.P14253558174061147078

`∩[A328558(n+1), A376936(n+1)]`
-/

namespace A378900.P14253558174061147078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328558 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P14253558174061147078

/-! ## A378900.P11758060920357468190

`∩[A169580(n+1), A376936(n+1)]`
-/

namespace A378900.P11758060920357468190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169580 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P11758060920357468190

/-! ## A378900.P2557942647006010061

`∩[A319388(n+1), A376936(n+1)]`
-/

namespace A378900.P2557942647006010061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319388 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P2557942647006010061

/-! ## A378900.P7581232845876222237

`A000290(A036785(1+n))`
-/

namespace A378900.P7581232845876222237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A036785 (1 + n)).toNat

end

end A378900.P7581232845876222237

/-! ## A378900.P5184750110479667182

`lt[1, A056170(A028310(n))]²`
-/

namespace A378900.P5184750110479667182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 2

end

end A378900.P5184750110479667182

/-! ## A378900.P9542342974857573548

`∩[A000290(n), A376936(n+1)]`
-/

namespace A378900.P9542342974857573548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P9542342974857573548

/-! ## A378900.P1479046857638741288

`A020725(lt[1, A056170(n+1)])²`
-/

namespace A378900.P1479046857638741288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) ^ 2

end

end A378900.P1479046857638741288

/-! ## A378900.P5369594058962378307

`A153152(lt[1, A056170(n+1)])²`
-/

namespace A378900.P5369594058962378307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) ^ 2

end

end A378900.P5369594058962378307

/-! ## A378900.P4276411512323446213

`∩[A085960(n+1), A376936(n+1)]`
-/

namespace A378900.P4276411512323446213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P4276411512323446213

/-! ## A378900.P15629608809255795763

`∩[A347535(n+1), A376936(n+1)]`
-/

namespace A378900.P15629608809255795763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347535 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376936 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378900.P15629608809255795763

/-!
# A378901: a(n) = 0 if s(n) is nonprime, a(n) = 1 if s(n) is prime, where s = A005117.

The programs for A378901, the canonical program `A378901.P7411796872779903862` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378901 has offset 1).

The definition of A378901 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378901.P4415904078790723269

`char[A112929(1+n)]`
-/

namespace A378901.P4415904078790723269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112929 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A378901.P4415904078790723269

namespace A378901

/-- `char[A112929(1+n)]` -/
def P4415904078790723269.Spec : Prop :=
  ∀ n, (P4415904078790723269.a n : ℤ) = A378901 (n + 1)

end A378901

/-! ## A378901.P13821429439435576518

`∑{e}[A372112(1+n), #]`
-/

namespace A378901.P13821429439435576518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372112 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A378901.P13821429439435576518

namespace A378901

/-- `∑{e}[A372112(1+n), #]` -/
def P13821429439435576518.Spec : Prop :=
  ∀ n, (P13821429439435576518.a n : ℤ) = A378901 (n + 1)

end A378901

/-! ## A378901.P5445230266259427137

`Δ[fp[A071403(n+1)]]`
-/

namespace A378901.P5445230266259427137
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071403 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A378901.P5445230266259427137

namespace A378901

/-- `Δ[fp[A071403(n+1)]]` -/
def P5445230266259427137.Spec : Prop :=
  ∀ n, P5445230266259427137.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P7411796872779903862

`col(C(2, A072047(n+1)))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378901

/-- `col(C(2, A072047(n+1)))` -/
def P7411796872779903862.Spec : Prop :=
  ∀ n, (P7411796872779903862.a n : ℤ) = A378901 (n + 1)

theorem P7411796872779903862.correct : P7411796872779903862.Spec := by
  intro n
  simp only [A378901, Nat.add_sub_cancel]

end A378901

/-! ## A378901.P16111544317104359725

`A010051(A005117(n+1))`
-/

namespace A378901.P16111544317104359725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A005117 (n + 1)).toNat

end

end A378901.P16111544317104359725

namespace A378901

/-- `A010051(A005117(n+1))` -/
def P16111544317104359725.Spec : Prop :=
  ∀ n, P16111544317104359725.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P16482490587244895641

`A005369(A072048(n+1))`
-/

namespace A378901.P16482490587244895641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005369 (A072048 (n + 1)).toNat

end

end A378901.P16482490587244895641

namespace A378901

/-- `A005369(A072048(n+1))` -/
def P16482490587244895641.Spec : Prop :=
  ∀ n, P16482490587244895641.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P7402561641831077565

`A063524(A068328(n+1))`
-/

namespace A378901.P7402561641831077565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A068328 (n + 1)).toNat

end

end A378901.P7402561641831077565

namespace A378901

/-- `A063524(A068328(n+1))` -/
def P7402561641831077565.Spec : Prop :=
  ∀ n, P7402561641831077565.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P11383617338981784877

`A001221(A372112(n+1))`
-/

namespace A378901.P11383617338981784877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A372112 (n + 1)).toNat

end

end A378901.P11383617338981784877

namespace A378901

/-- `A001221(A372112(n+1))` -/
def P11383617338981784877.Spec : Prop :=
  ∀ n, P11383617338981784877.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P8037897682111789945

`A209229(A072048(n+1)-1)`
-/

namespace A378901.P8037897682111789945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (A072048 (n + 1) - 1).toNat

end

end A378901.P8037897682111789945

namespace A378901

/-- `A209229(A072048(n+1)-1)` -/
def P8037897682111789945.Spec : Prop :=
  ∀ n, P8037897682111789945.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P10139995871191745061

`A069513(A005117(2*n+1-n))`
-/

namespace A378901.P10139995871191745061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069513 (A005117 (2 * n + 1 - n)).toNat

end

end A378901.P10139995871191745061

namespace A378901

/-- `A069513(A005117(2*n+1-n))` -/
def P10139995871191745061.Spec : Prop :=
  ∀ n, P10139995871191745061.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P14840959364387229840

`A062822(n+1)%A372112(n+1)`
-/

namespace A378901.P14840959364387229840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062822 (n + 1)) (A372112 (n + 1))

end

end A378901.P14840959364387229840

namespace A378901

/-- `A062822(n+1)%A372112(n+1)` -/
def P14840959364387229840.Spec : Prop :=
  ∀ n, P14840959364387229840.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P12674040710584724146

`A068328(n+1)%A372112(n+1)`
-/

namespace A378901.P12674040710584724146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A068328 (n + 1)) (A372112 (n + 1))

end

end A378901.P12674040710584724146

namespace A378901

/-- `A068328(n+1)%A372112(n+1)` -/
def P12674040710584724146.Spec : Prop :=
  ∀ n, P12674040710584724146.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P11347019910857248508

`A077619(n+1)%A372112(n+1)`
-/

namespace A378901.P11347019910857248508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A077619 (n + 1)) (A372112 (n + 1))

end

end A378901.P11347019910857248508

namespace A378901

/-- `A077619(n+1)%A372112(n+1)` -/
def P11347019910857248508.Spec : Prop :=
  ∀ n, P11347019910857248508.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P6512899089770176191

`A327521(n+1)%A372112(n+1)`
-/

namespace A378901.P6512899089770176191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327521 (n + 1)) (A372112 (n + 1))

end

end A378901.P6512899089770176191

namespace A378901

/-- `A327521(n+1)%A372112(n+1)` -/
def P6512899089770176191.Spec : Prop :=
  ∀ n, P6512899089770176191.a n = A378901 (n + 1)

end A378901

/-! ## A378901.P3525436083202709043

`char[record[A265675(n+2)]]`
-/

namespace A378901.P3525436083202709043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265675 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A378901.P3525436083202709043

namespace A378901

/-- `char[record[A265675(n+2)]]` -/
def P3525436083202709043.Spec : Prop :=
  ∀ n, (P3525436083202709043.a n : ℤ) = A378901 (n + 1)

end A378901

/-! ## A378901.P4799847344625762095

`char[fp[A243290(n+1)]]`
-/

namespace A378901.P4799847344625762095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243290 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A378901.P4799847344625762095

namespace A378901

/-- `char[fp[A243290(n+1)]]` -/
def P4799847344625762095.Spec : Prop :=
  ∀ n, (P4799847344625762095.a n : ℤ) = A378901 (n + 1)

end A378901

/-! ## A378901.P11288779245682587386

`char[fp[A265675(n+1)]]`
-/

namespace A378901.P11288779245682587386
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265675 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A378901.P11288779245682587386

namespace A378901

/-- `char[fp[A265675(n+1)]]` -/
def P11288779245682587386.Spec : Prop :=
  ∀ n, (P11288779245682587386.a n : ℤ) = A378901 (n + 1)

end A378901

/-! ## A378901.P10388049953581880258

`char[fp[A319246(n+1)]]`
-/

namespace A378901.P10388049953581880258
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319246 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A378901.P10388049953581880258

namespace A378901

/-- `char[fp[A319246(n+1)]]` -/
def P10388049953581880258.Spec : Prop :=
  ∀ n, (P10388049953581880258.a n : ℤ) = A378901 (n + 1)

end A378901

/-! ## A378901.P509802577280009154

`char[eq[1, A068328(n+1)]]`
-/

namespace A378901.P509802577280009154
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068328 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A378901.P509802577280009154

namespace A378901

/-- `char[eq[1, A068328(n+1)]]` -/
def P509802577280009154.Spec : Prop :=
  ∀ n, (P509802577280009154.a n : ℤ) = A378901 (n + 1)

end A378901

/-! ## A378901.P1072597966656922899

`char[fp[A111060(n+1)]]`
-/

namespace A378901.P1072597966656922899
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111060 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A378901.P1072597966656922899

namespace A378901

/-- `char[fp[A111060(n+1)]]` -/
def P1072597966656922899.Spec : Prop :=
  ∀ n, (P1072597966656922899.a n : ℤ) = A378901 (n + 1)

end A378901

/-!
# A378904: 2*a(n) are the gaps that correspond to A350100(n).

The programs for A378904, there is no canonical definition to state claims against.
-/

/-! ## A378904.P10432282163296179568

`record[A058043(n+2)/2]`
-/

namespace A378904.P10432282163296179568
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A058043 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378904.P10432282163296179568

/-! ## A378904.P9078189089512445957

`A006370(record[A058043(n+2)])`
-/

namespace A378904.P9078189089512445957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058043 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A378904.P9078189089512445957

/-! ## A378904.P11054607308795030815

`A246277(record[A058043(n+2)])`
-/

namespace A378904.P11054607308795030815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058043 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A378904.P11054607308795030815

/-! ## A378904.P15590242690620596095

`A252463(record[A058043(n+2)])`
-/

namespace A378904.P15590242690620596095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058043 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252463 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A378904.P15590242690620596095

/-! ## A378904.P7795806081454917070

`A289435(record[A058043(n+2)])`
-/

namespace A378904.P7795806081454917070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058043 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289435 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A378904.P7795806081454917070

/-!
# A378905: a(n) is the number of odd squarefree semiprimes (A046388) < prime(n).

The programs for A378905, the canonical program `A378905.P1475850440631121097` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378905 has offset 1).

The definition of A378905 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378905.P1475850440631121097

`A302643(A000040(1+n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A378905

/-- `A302643(A000040(1+n))` -/
def P1475850440631121097.Spec : Prop :=
  ∀ n, P1475850440631121097.a n = A378905 (n + 1)

theorem P1475850440631121097.correct : P1475850440631121097.Spec := by
  intro n
  simp only [A378905, Nat.add_sub_cancel]

end A378905

/-! ## A378905.P15996127805485070960

`A146167(A098392(n+1))`
-/

namespace A378905.P15996127805485070960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146167 (A098392 (n + 1)).toNat

end

end A378905.P15996127805485070960

namespace A378905

/-- `A146167(A098392(n+1))` -/
def P15996127805485070960.Spec : Prop :=
  ∀ n, P15996127805485070960.a n = A378905 (n + 1)

end A378905

/-!
# A378907: Number of permutations of [n] with at least one hit on both main diagonals.

The programs for A378907, there is no canonical definition to state claims against.
-/

/-! ## A378907.P9307020208895528651

`A000142(n)-2*A000166(n)+A003471(n)`
-/

namespace A378907.P9307020208895528651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - 2 * A000166 n + A003471 n

end

end A378907.P9307020208895528651

/-!
# A378912: Irregular triangle read by rows: row n lists all positive m such that sigma(m) divides n, where sigma is the sum-of-divisors function (A000203).

The programs for A378912, there is no canonical definition to state claims against.
-/

/-! ## A378912.P17973713405281486010

`A000688(A386310(2*(n+2))+A005803(n))`
-/

namespace A378912.P17973713405281486010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (A386310 (2 * (n + 2)) + A005803 n).toNat

end

end A378912.P17973713405281486010

/-! ## A378912.P10322538151134735778

`A039997(A367675(2*(n+2))+A000010(n+1))`
-/

namespace A378912.P10322538151134735778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039997 (A367675 (2 * (n + 2)) + A000010 (n + 1)).toNat

end

end A378912.P10322538151134735778

/-! ## A378912.P2332344689655668259

`A175685(A120242(n+2))`
-/

namespace A378912.P2332344689655668259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175685 (A120242 (n + 2)).toNat

end

end A378912.P2332344689655668259

/-! ## A378912.P17307013618279102090

`A324924(A039870(n+2))`
-/

namespace A378912.P17307013618279102090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324924 (A039870 (n + 2)).toNat

end

end A378912.P17307013618279102090

/-! ## A378912.P4021447276016485756

`A184319(A293598(n+2))`
-/

namespace A378912.P4021447276016485756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184319 (A293598 (n + 2)).toNat

end

end A378912.P4021447276016485756

/-!
# A378913: a(n) = sum of all positive m such that sigma(m) divides n, where sigma is the sum-of-divisors function (A000203).

The programs for A378913, there is no canonical definition to state claims against.
-/

/-! ## A378913.P4720106119747083035

`∑{d}[1+n, A258913(#)]`
-/

namespace A378913.P4720106119747083035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A258913 d

end

end A378913.P4720106119747083035

/-!
# A378914: Smallest positive m such that sigma(m) does not divide n, where sigma is the sum-of-divisors function (A000203).

The programs for A378914, there is no canonical definition to state claims against.
-/

/-! ## A378914.P8885419000568132064

`A055881(A055881(n+1)*A158060(2*n+1))`
-/

namespace A378914.P8885419000568132064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055881 (A055881 (n + 1) * A158060 (2 * n + 1)).toNat

end

end A378914.P8885419000568132064

/-! ## A378914.P11598905929952569051

`A055881(A061085(n+1))`
-/

namespace A378914.P11598905929952569051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055881 (A061085 (n + 1)).toNat

end

end A378914.P11598905929952569051

/-! ## A378914.P14250633731621270123

`A245070(A100038(n+1))`
-/

namespace A378914.P14250633731621270123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245070 (A100038 (n + 1)).toNat

end

end A378914.P14250633731621270123

/-! ## A378914.P10232608808916410120

`A143490(A009926(n+1))`
-/

namespace A378914.P10232608808916410120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143490 (A009926 (n + 1)).toNat

end

end A378914.P10232608808916410120

/-! ## A378914.P2580255957626992980

`A055881(A033587(n+1))`
-/

namespace A378914.P2580255957626992980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055881 (A033587 (n + 1)).toNat

end

end A378914.P2580255957626992980

/-!
# A378915: Positive integers k such that k is not divisible by sigma(m) for any m >= 2, where sigma is the sum-of-divisors function (A000203).

The programs for A378915, the canonical program `A378915.P16503752880164424600` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378915 has offset 1).

The definition of A378915 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5467 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378915.P16503752880164424600

`eq[1, A074754(1+n)]+1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A378915

/-- `eq[1, A074754(1+n)]+1` -/
def P16503752880164424600.Spec : Prop :=
  ∀ n, (P16503752880164424600.a n : ℤ) = A378915 (n + 1)

theorem P16503752880164424600.correct : P16503752880164424600.Spec := by
  intro n
  simp only [A378915, Nat.add_sub_cancel]

end A378915

/-! ## A378915.P6753518445812978984

`eq[1, A319068(1+n)]+1`
-/

namespace A378915.P6753518445812978984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319068 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A378915.P6753518445812978984

namespace A378915

/-- `eq[1, A319068(1+n)]+1` -/
def P6753518445812978984.Spec : Prop :=
  ∀ n, (P6753518445812978984.a n : ℤ) = A378915 (n + 1)

end A378915

/-! ## A378915.P18432530873875930116

`lt[A319068(n+1), 2]+1`
-/

namespace A378915.P18432530873875930116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319068 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A378915.P18432530873875930116

namespace A378915

/-- `lt[A319068(n+1), 2]+1` -/
def P18432530873875930116.Spec : Prop :=
  ∀ n, (P18432530873875930116.a n : ℤ) = A378915 (n + 1)

end A378915

/-! ## A378915.P3714162684002011503

`record[A000027(n+1)/A319068(n+1)]`
-/

namespace A378915.P3714162684002011503
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A319068 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378915.P3714162684002011503

namespace A378915

/-- `record[A000027(n+1)/A319068(n+1)]` -/
def P3714162684002011503.Spec : Prop :=
  ∀ n, P3714162684002011503.a n = (A378915 (n + 1) : ℚ)

end A378915

/-! ## A378915.P2288793295910855714

`eq[1, ∑{d}[n, A054973(#)]]`
-/

namespace A378915.P2288793295910855714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), A054973 d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A378915.P2288793295910855714

namespace A378915

/-- `eq[1, ∑{d}[n, A054973(#)]]` -/
def P2288793295910855714.Spec : Prop :=
  ∀ n, (P2288793295910855714.a n : ℤ) = A378915 (n + 1)

end A378915

/-! ## A378915.P13845170537209504221

`eq[1, A378913(n+1)]+1`
-/

namespace A378915.P13845170537209504221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378913 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A378915.P13845170537209504221

namespace A378915

/-- `eq[1, A378913(n+1)]+1` -/
def P13845170537209504221.Spec : Prop :=
  ∀ n, (P13845170537209504221.a n : ℤ) = A378915 (n + 1)

end A378915

/-! ## A378915.P17073664275820712894

`lt[7, A063375(3+floor(12/A378913(n+1)))]+1`
-/

namespace A378915.P17073664275820712894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063375 (3 + ⌊12 / (A378913 (n + 1) : ℚ)⌋).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A378915.P17073664275820712894

namespace A378915

/-- `lt[7, A063375(3+floor(12/A378913(n+1)))]+1` -/
def P17073664275820712894.Spec : Prop :=
  ∀ n, (P17073664275820712894.a n : ℤ) = A378915 (n + 1)

end A378915

/-! ## A378915.P17491195051332968294

`1+A142150(record[2*n/A319068(n+1)])`
-/

namespace A378915.P17491195051332968294
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / (A319068 (n + 1) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A142150 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat

end

end A378915.P17491195051332968294

namespace A378915

/-- `1+A142150(record[2*n/A319068(n+1)])` -/
def P17491195051332968294.Spec : Prop :=
  ∀ n, P17491195051332968294.a n = A378915 (n + 1)

end A378915

/-! ## A378915.P10391193291150143941

`record[A241838(2*n+1)/A319068(n+1)]`
-/

namespace A378915.P10391193291150143941
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A241838 (2 * n + 1) : ℚ) / (A319068 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378915.P10391193291150143941

namespace A378915

/-- `record[A241838(2*n+1)/A319068(n+1)]` -/
def P10391193291150143941.Spec : Prop :=
  ∀ n, P10391193291150143941.a n = (A378915 (n + 1) : ℚ)

end A378915

/-! ## A378915.P14291756802684987199

`record[A008619(n)/A319068(A008619(n))]`
-/

namespace A378915.P14291756802684987199
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008619 n : ℚ) / (A319068 (A008619 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378915.P14291756802684987199

namespace A378915

/-- `record[A008619(n)/A319068(A008619(n))]` -/
def P14291756802684987199.Spec : Prop :=
  ∀ n, P14291756802684987199.a n = (A378915 (n + 1) : ℚ)

end A378915

/-!
# A378916: a(n) is the smallest positive integer having n decompositions of twice its value into sums of two noncomposite numbers.

The programs for A378916, the canonical program `A378916.P18111289938732481497` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378916 has offset 1).

The definition of A378916 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 387 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378916.P18111289938732481497

`fo[A001031(n+1)-1]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A378916

/-- `fo[A001031(n+1)-1]+1` -/
def P18111289938732481497.Spec : Prop :=
  ∀ n, (P18111289938732481497.a n : ℤ) = A378916 (n + 1)

theorem P18111289938732481497.correct : P18111289938732481497.Spec := by
  intro n
  simp only [A378916, Nat.add_sub_cancel]

end A378916

/-!
# A378917: a(n) is the smallest positive integer having n decompositions of twice its value into ordered sums of two odd primes.

The programs for A378917, there is no canonical definition to state claims against.
-/

/-! ## A378917.P5953293152567691343

`A298990(n)+char[1]`
-/

namespace A378917.P5953293152567691343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298990 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A378917.P5953293152567691343

/-! ## A378917.P3666116030808801093

`or(A000035(n), A298990(n))`
-/

namespace A378917.P3666116030808801093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000035 n) (A298990 n)

end

end A378917.P3666116030808801093

/-! ## A378917.P1345171515570053334

`or(A063524(n), A298990(n))`
-/

namespace A378917.P1345171515570053334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A063524 n) (A298990 n)

end

end A378917.P1345171515570053334

/-! ## A378917.P2030312671797038063

`or(A298990(n), A379275(n))`
-/

namespace A378917.P2030312671797038063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A298990 n) (A379275 n)

end

end A378917.P2030312671797038063

/-! ## A378917.P3965870178666066759

`or(A019590(n+1), A298990(n))`
-/

namespace A378917.P3965870178666066759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A019590 (n + 1)) (A298990 n)

end

end A378917.P3965870178666066759

/-! ## A378917.P16962349880837877451

`A035026(n+1)+A298990(n)-A002372(n+1)`
-/

namespace A378917.P16962349880837877451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035026 (n + 1) + (A298990 n - A002372 (n + 1))

end

end A378917.P16962349880837877451

/-! ## A378917.P6194650918813093343

`xor(A063524(∑[n]), A298990(n))`
-/

namespace A378917.P6194650918813093343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A063524 (∑ j ∈ Finset.range (n + 1), f1 j)) (A298990 n)

end

end A378917.P6194650918813093343

/-! ## A378917.P16379691499013242880

`fo[A002372(n+1)]+1`
-/

namespace A378917.P16379691499013242880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002372 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A378917.P16379691499013242880

/-!
# A378918: Indices of octagonal pyramidal numbers that are both octagonal and octagonal pyramidal.

The programs for A378918, there is no canonical definition to state claims against.
-/

/-! ## A378918.P16254947876409914555

`ceil(root(A344376(n+1)+1, 3))-1`
-/

namespace A378918.P16254947876409914555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A344376 (n + 1) + 1 : ℝ) ^ (1 / (3 : ℝ))⌉ - 1

end

end A378918.P16254947876409914555

/-!
# A378919: G.f. A(x) satisfies A(x) = 1 + x*A(x)^6/(1 + x*A(x)).

The programs for A378919, there is no canonical definition to state claims against.
-/

/-! ## A378919.P9710425584657880878

`A336708(eq[6, A025581(n)])`
-/

namespace A378919.P9710425584657880878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336708 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A378919.P9710425584657880878

/-!
# A378920: G.f. A(x) satisfies A(x) = 1 + x*A(x)^6/(1 + x*A(x)^2).

The programs for A378920, there is no canonical definition to state claims against.
-/

/-! ## A378920.P18035762856889441488

`or(A029032(n), A110654(A355349(n)))`
-/

namespace A378920.P18035762856889441488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A029032 n) (A110654 (A355349 n).toNat)

end

end A378920.P18035762856889441488

/-! ## A378920.P12609552275100396168

`or(A032742(A355349(n)), A051953(n+1))`
-/

namespace A378920.P12609552275100396168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A032742 (A355349 n).toNat) (A051953 (n + 1))

end

end A378920.P12609552275100396168

/-!
# A378921: Number of binary n X n matrices that do not possess both horizontal and vertical symmetry.

The programs for A378921, the canonical program `A378921.P7692019774090697772` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378921 has offset 0).

The definition of A378921 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378921.P7692019774090697772

`2^n²-2^ceil(n/2)²`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378921

/-- `2^n²-2^ceil(n/2)²` -/
def P7692019774090697772.Spec : Prop :=
  ∀ n, P7692019774090697772.a n = (A378921 n : ℚ)

end A378921

/-!
# A378922: Number of minimal edge cuts in the n-antiprism graph.

The programs for A378922, the canonical program `A378922.P11278662101119650117` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378922 has offset 0).

The definition of A378922 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378922.P8369983854167214543

`ogf((1-4x+12x^2-7x^3+6x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A378922.P8369983854167214543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 12, -7, 6] [1, -5, 10, -10, 5, -1] n

end

end A378922.P8369983854167214543

namespace A378922

/-- `ogf((1-4x+12x^2-7x^3+6x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P8369983854167214543.Spec : Prop :=
  ∀ n, P8369983854167214543.a n = A378922 n

/-- Found by the tactic `generating_function`. -/
theorem P8369983854167214543.correct : P8369983854167214543.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378922, Nat.add_sub_cancel, A378922.P8369983854167214543.a, A378922.P11278662101119650117.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A378922

/-! ## A378922.P13660383695940038216

`(2*n^4-3*n^3+13*n²-12*n+6)/6`
-/

namespace A378922.P13660383695940038216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n ^ 4 : ℤ) - (3 * n ^ 3 : ℤ) + (13 * n ^ 2 : ℤ) - (12 * n : ℤ) + 6 : ℚ) / 6

end

end A378922.P13660383695940038216

namespace A378922

/-- `(2*n^4-3*n^3+13*n²-12*n+6)/6` -/
def P13660383695940038216.Spec : Prop :=
  ∀ n, P13660383695940038216.a n = (A378922 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13660383695940038216.correct : P13660383695940038216.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A378922, Nat.add_sub_cancel, A378922.P13660383695940038216.a, A378922.P11278662101119650117.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A378922, Nat.add_sub_cancel, A378922.P13660383695940038216.a, A378922.P11278662101119650117.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A378922

/-! ## A378922.P11278662101119650117

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=7, a(3)=28, a(4)=81`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378922

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P11278662101119650117.Spec : Prop :=
  ∀ n, P11278662101119650117.a n = A378922 n

theorem P11278662101119650117.correct : P11278662101119650117.Spec := by
  intro n
  simp only [A378922]

end A378922

/-!
# A378923: Number of minimal edge cuts in the n-cycle complement and (n+1)-wheel complement graphs.

The programs for A378923, the canonical program `A378923.P4103482515785348990` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378923 has offset 3).

The definition of A378923 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378923.P4103482515785348990

`ogf((2x+2x^2-8x^3+7x^4+5x^5-6x^6)/(1-4x+5x^2-2x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378923

/-- `ogf((2x+2x^2-8x^3+7x^4+5x^5-6x^6)/(1-4x+5x^2-2x^3))` -/
def P4103482515785348990.Spec : Prop :=
  ∀ n, P4103482515785348990.a n = A378923 (n + 3)

theorem P4103482515785348990.correct : P4103482515785348990.Spec := by
  intro n
  simp only [A378923, Nat.add_sub_cancel]

end A378923

/-! ## A378923.P1972314168972542662

`A345915(A018004(n))-n`
-/

namespace A378923.P1972314168972542662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345915 (A018004 n).toNat - (n : ℤ)

end

end A378923.P1972314168972542662

namespace A378923

/-- `A345915(A018004(n))-n` -/
def P1972314168972542662.Spec : Prop :=
  ∀ n, P1972314168972542662.a n = A378923 (n + 3)

end A378923

/-!
# A378924: Number of minimal edge cuts in the n-Plummer-Toft graph.

The programs for A378924, the canonical program `A378924.P2384146242071832080` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378924 has offset 0).

The definition of A378924 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378924.P2384146242071832080

`ogf((12-38x+36x^2-11x^3)/(1-5x+9x^2-7x^3+2x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378924

/-- `ogf((12-38x+36x^2-11x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P2384146242071832080.Spec : Prop :=
  ∀ n, P2384146242071832080.a n = A378924 n

theorem P2384146242071832080.correct : P2384146242071832080.Spec := by
  intro n
  simp only [A378924]

end A378924

/-! ## A378924.P14997681003515380429

`5*2^n+(n+2)*(n+7)/2`
-/

namespace A378924.P14997681003515380429
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * 2 ^ n : ℚ) + ((n + 2) * (n + 7) : ℚ) / 2

end

end A378924.P14997681003515380429

namespace A378924

/-- `5*2^n+(n+2)*(n+7)/2` -/
def P14997681003515380429.Spec : Prop :=
  ∀ n, P14997681003515380429.a n = (A378924 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14997681003515380429.correct : P14997681003515380429.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378924, Nat.add_sub_cancel, A378924.P14997681003515380429.a, A378924.P2384146242071832080.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A378924

/-! ## A378924.P11756851960604160939

`Δ[A034857(n+1)+A020714(n)]`
-/

namespace A378924.P11756851960604160939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034857 (n + 1) + A020714 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378924.P11756851960604160939

namespace A378924

/-- `Δ[A034857(n+1)+A020714(n)]` -/
def P11756851960604160939.Spec : Prop :=
  ∀ n, P11756851960604160939.a n = A378924 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11756851960604160939.correct : P11756851960604160939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378924] [A378924.P11756851960604160939.f1, A378924.P11756851960604160939.a, A378924.P2384146242071832080.a] [A020714, A020714.P4672987561035728998.a, A034857, A034857.P3747301016411614854.a]

end A378924

/-!
# A378927: Positive numbers whose squares have at most three digits less than 9.

The programs for A378927, there is no canonical definition to state claims against.
-/

/-! ## A378927.P7762698926328276530

`lt[A264991(A350948(n)), A061204(n+1)]`
-/

namespace A378927.P7762698926328276530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264991 (A350948 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061204 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A378927.P7762698926328276530

/-! ## A378927.P1612781917590301649

`lt[A242882(n), A108302(n²)]`
-/

namespace A378927.P1612781917590301649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242882 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108302 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A378927.P1612781917590301649

/-! ## A378927.P1632189428944789088

`lt[A033461(A204922(2*(n+2))), n]`
-/

namespace A378927.P1632189428944789088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033461 (A204922 (2 * (n + 2))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A378927.P1632189428944789088

/-! ## A378927.P5181423611613834344

`lt[A035699(A080653(n+1)), A004159(n)]`
-/

namespace A378927.P5181423611613834344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035699 (A080653 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004159 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A378927.P5181423611613834344

/-! ## A378927.P18075288986603922169

`lt[A000700(n), A000010(A380845(n+1))]`
-/

namespace A378927.P18075288986603922169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A380845 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A378927.P18075288986603922169

/-!
# A378929: Number of steps it takes for the chain of f(n) = n * d(n) / gcd(n, d(n))^2 to reach a cycle from a starting number n.

The programs for A378929, there is no canonical definition to state claims against.
-/

/-! ## A378929.P16738158097022662665

`A066099(A262586(3*n))-A320656(n+1)`
-/

namespace A378929.P16738158097022662665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (A262586 (3 * n)).toNat - A320656 (n + 1)

end

end A378929.P16738158097022662665

/-! ## A378929.P1194883600414915205

`A268386(n+1)-A328308(6*A065856(n))`
-/

namespace A378929.P1194883600414915205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268386 (n + 1) - A328308 (6 * A065856 n).toNat

end

end A378929.P1194883600414915205

/-! ## A378929.P16506970166165810606

`xor(A000035(A204512(n+1)), A268387(n+1))`
-/

namespace A378929.P16506970166165810606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 (A204512 (n + 1)).toNat) (A268387 (n + 1))

end

end A378929.P16506970166165810606

/-! ## A378929.P16243000120838652089

`A124763(A003415(3*n+1)+64)`
-/

namespace A378929.P16243000120838652089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124763 (A003415 (3 * n + 1) + 64).toNat

end

end A378929.P16243000120838652089

/-! ## A378929.P11107959356503653799

`A268386(n+1)-A079998(A002524(n))`
-/

namespace A378929.P11107959356503653799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268386 (n + 1) - A079998 (A002524 n).toNat

end

end A378929.P11107959356503653799

/-!
# A378930: a(n) = n * d(n) / gcd(n, d(n))^2, where d = A000005.

The programs for A378930, the canonical program `A378930.P6933035363972546027` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378930 has offset 1).

The definition of A378930 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A009230, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A378930.P6933035363972546027

`A009230(n+1)/A009191(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A378930

/-- `A009230(n+1)/A009191(n+1)` -/
def P6933035363972546027.Spec : Prop :=
  ∀ n, P6933035363972546027.a n = (A378930 (n + 1) : ℚ)

end A378930

/-! ## A378930.P898593513249292433

`A038040(n+1)/A009191(n+1)²`
-/

namespace A378930.P898593513249292433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038040 (n + 1) : ℚ) / (A009191 (n + 1) ^ 2 : ℚ)

end

end A378930.P898593513249292433

namespace A378930

/-- `A038040(n+1)/A009191(n+1)²` -/
def P898593513249292433.Spec : Prop :=
  ∀ n, P898593513249292433.a n = (A378930 (n + 1) : ℚ)

end A378930

/-! ## A378930.P9268007027980856503

`lcm(n+1, ∏{e}[n+1, #+1])²/∑{d}[n+1, lcm(#, n+1)]`
-/

namespace A378930.P9268007027980856503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 1) (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) ^ 2 : ℚ) / ((∑ d ∈ Nat.divisors (f2 n), Nat.lcm d (n + 1) : ℕ) : ℚ)

end

end A378930.P9268007027980856503

namespace A378930

/-- `lcm(n+1, ∏{e}[n+1, #+1])²/∑{d}[n+1, lcm(#, n+1)]` -/
def P9268007027980856503.Spec : Prop :=
  ∀ n, P9268007027980856503.a n = (A378930 (n + 1) : ℚ)

end A378930

/-! ## A378930.P12154284640502034005

`∑{d}[n+1, lcm(#, n+1)]/A009191(n+1)²`
-/

namespace A378930.P12154284640502034005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), Nat.lcm d (n + 1) : ℕ) : ℚ) / (A009191 (n + 1) ^ 2 : ℚ)

end

end A378930.P12154284640502034005

namespace A378930

/-- `∑{d}[n+1, lcm(#, n+1)]/A009191(n+1)²` -/
def P12154284640502034005.Spec : Prop :=
  ∀ n, P12154284640502034005.a n = (A378930 (n + 1) : ℚ)

end A378930

/-! ## A378930.P13270138489780480789

`A090387(1+n)*A090395(n+1)`
-/

namespace A378930.P13270138489780480789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090387 (1 + n) * A090395 (n + 1)

end

end A378930.P13270138489780480789

namespace A378930

/-- `A090387(1+n)*A090395(n+1)` -/
def P13270138489780480789.Spec : Prop :=
  ∀ n, P13270138489780480789.a n = A378930 (n + 1)

end A378930

/-! ## A378930.P7533293502251223986

`lcm(A090387(n+1), A090395(n+1))`
-/

namespace A378930.P7533293502251223986
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A090387 (n + 1)) (A090395 (n + 1))

end

end A378930.P7533293502251223986

namespace A378930

/-- `lcm(A090387(n+1), A090395(n+1))` -/
def P7533293502251223986.Spec : Prop :=
  ∀ n, (P7533293502251223986.a n : ℤ) = A378930 (n + 1)

end A378930

/-! ## A378930.P9906005914966511266

`A009230(n+1)²/A038040(n+1)`
-/

namespace A378930.P9906005914966511266
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009230 (n + 1) ^ 2 : ℚ) / (A038040 (n + 1) : ℚ)

end

end A378930.P9906005914966511266

namespace A378930

/-- `A009230(n+1)²/A038040(n+1)` -/
def P9906005914966511266.Spec : Prop :=
  ∀ n, P9906005914966511266.a n = (A378930 (n + 1) : ℚ)

end A378930

/-! ## A378930.P14713635515221400366

`A009230(n+1)/gcd(n²+n, A306671(n+1))`
-/

namespace A378930.P14713635515221400366
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009230 (n + 1) : ℚ) / (Int.gcd (n ^ 2 + n : ℤ) (A306671 (n + 1)) : ℚ)

end

end A378930.P14713635515221400366

namespace A378930

/-- `A009230(n+1)/gcd(n²+n, A306671(n+1))` -/
def P14713635515221400366.Spec : Prop :=
  ∀ n, P14713635515221400366.a n = (A378930 (n + 1) : ℚ)

end A378930

/-! ## A378930.P13916451296119113729

`A000005(n+1)/A009191(n+1)*A090395(n+1)`
-/

namespace A378930.P13916451296119113729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / (A009191 (n + 1) : ℚ) * (A090395 (n + 1) : ℚ)

end

end A378930.P13916451296119113729

namespace A378930

/-- `A000005(n+1)/A009191(n+1)*A090395(n+1)` -/
def P13916451296119113729.Spec : Prop :=
  ∀ n, P13916451296119113729.a n = (A378930 (n + 1) : ℚ)

end A378930

/-! ## A378930.P965815836285447263

`A009230(n+1)/gcd(A009230(n+1), A049820(n+1))`
-/

namespace A378930.P965815836285447263
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009230 (n + 1) : ℚ) / (Int.gcd (A009230 (n + 1)) (A049820 (n + 1)) : ℚ)

end

end A378930.P965815836285447263

namespace A378930

/-- `A009230(n+1)/gcd(A009230(n+1), A049820(n+1))` -/
def P965815836285447263.Spec : Prop :=
  ∀ n, P965815836285447263.a n = (A378930 (n + 1) : ℚ)

end A378930

/-! ## A378930.P10436164390799130619

`lcm(A009191(n+1), A352482(n+1))/A009191(n+1)`
-/

namespace A378930.P10436164390799130619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A009191 (n + 1)) (A352482 (n + 1)) : ℚ) / (A009191 (n + 1) : ℚ)

end

end A378930.P10436164390799130619

namespace A378930

/-- `lcm(A009191(n+1), A352482(n+1))/A009191(n+1)` -/
def P10436164390799130619.Spec : Prop :=
  ∀ n, P10436164390799130619.a n = (A378930 (n + 1) : ℚ)

end A378930

/-!
# A378932: Array read by antidiagonals: T(m,n) is the number of minimal edge cuts in the grid graph P_m X P_n.

The programs for A378932, there is no canonical definition to state claims against.
-/

/-! ## A378932.P17263929184683805259

`A141611(n)-A055642(A022176(n))`
-/

namespace A378932.P17263929184683805259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141611 n - A055642 (A022176 n).toNat

end

end A378932.P17263929184683805259

/-! ## A378932.P17959436149017478737

`A141611(n)-A055642(A022180(n))`
-/

namespace A378932.P17959436149017478737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141611 n - A055642 (A022180 n).toNat

end

end A378932.P17959436149017478737

/-! ## A378932.P15554468428385519247

`A141611(n)-A055642(A022181(n))`
-/

namespace A378932.P15554468428385519247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141611 n - A055642 (A022181 n).toNat

end

end A378932.P15554468428385519247

/-! ## A378932.P16999575563767577570

`A141611(n)-A055642(A176627(n))`
-/

namespace A378932.P16999575563767577570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141611 n - A055642 (A176627 n).toNat

end

end A378932.P16999575563767577570

/-! ## A378932.P18220196984739113291

`A141611(n)-A358371(A157272(n))`
-/

namespace A378932.P18220196984739113291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141611 n - A358371 (A157272 n).toNat

end

end A378932.P18220196984739113291

/-!
# A378933: Number of minimal edge cuts in the 3 X n grid graph.

The programs for A378933, the canonical program `A378933.P16579796149015174051` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378933 has offset 1).

The definition of A378933 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378933.P12500540007613808690

`16*2^(n+1)-(2*(n+1)^3+9*(n+1)²+73*(n+1)+96)/6`
-/

namespace A378933.P12500540007613808690
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (16 * 2 ^ (n + 1) : ℚ) - (2 * (n + 1) ^ 3 + 9 * (n + 1) ^ 2 + 73 * (n + 1) + 96 : ℚ) / 6

end

end A378933.P12500540007613808690

namespace A378933

/-- `16*2^(n+1)-(2*(n+1)^3+9*(n+1)²+73*(n+1)+96)/6` -/
def P12500540007613808690.Spec : Prop :=
  ∀ n, P12500540007613808690.a n = (A378933 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12500540007613808690.correct : P12500540007613808690.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378933, Nat.add_sub_cancel, A378933.P12500540007613808690.a, A378933.P16579796149015174051.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A378933

/-! ## A378933.P7499219059448651818

`A166761(n+1)/2`
-/

namespace A378933.P7499219059448651818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166761 (n + 1) : ℚ) / 2

end

end A378933.P7499219059448651818

namespace A378933

/-- `A166761(n+1)/2` -/
def P7499219059448651818.Spec : Prop :=
  ∀ n, P7499219059448651818.a n = (A378933 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7499219059448651818.correct : P7499219059448651818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378933, Nat.add_sub_cancel, A378933.P7499219059448651818.a, A378933.P16579796149015174051.a, A166761, A166761.P3500278217477133081.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, 3, -9, 6] [1, -6, 14, -16, 9, -2] [1] [1, -6, 14, -16, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [4, 6, -18, 12] [1, -6, 14, -16, 9, -2] [1] [1, -6, 14, -16, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A378933

/-! ## A378933.P16579796149015174051

`ogf((2+3x-9x^2+6x^3)/(1-6x+14x^2-16x^3+9x^4-2x^5))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378933

/-- `ogf((2+3x-9x^2+6x^3)/(1-6x+14x^2-16x^3+9x^4-2x^5))` -/
def P16579796149015174051.Spec : Prop :=
  ∀ n, P16579796149015174051.a n = A378933 (n + 1)

theorem P16579796149015174051.correct : P16579796149015174051.Spec := by
  intro n
  simp only [A378933, Nat.add_sub_cancel]

end A378933

/-! ## A378933.P1293097446099695733

`∑[n²+2*(a(n-1)+4)]` with `a(0)=2`
-/

namespace A378933.P1293097446099695733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  n ^ 2 + 2 * (f1 (n - 1) + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378933.P1293097446099695733

namespace A378933

/-- `∑[n²+2*(a(n-1)+4)]` -/
def P1293097446099695733.Spec : Prop :=
  ∀ n, (P1293097446099695733.a n : ℤ) = A378933 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1293097446099695733.correct : P1293097446099695733.Spec := by
  sequence_tactic Tactics.keepers_merged [A378933] [A378933.P1293097446099695733.f1, A378933.P1293097446099695733.a, A378933.P16579796149015174051.a] []

end A378933

/-! ## A378933.P12841197742119802389

`∑[A024012(n+4)+A005843(2*n+1)]`
-/

namespace A378933.P12841197742119802389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024012 (n + 4) + A005843 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378933.P12841197742119802389

namespace A378933

/-- `∑[A024012(n+4)+A005843(2*n+1)]` -/
def P12841197742119802389.Spec : Prop :=
  ∀ n, P12841197742119802389.a n = A378933 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12841197742119802389.correct : P12841197742119802389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378933] [A378933.P12841197742119802389.f1, A378933.P12841197742119802389.a, A378933.P16579796149015174051.a] [A005843, A005843.P3167286115683555970.a, A024012, A024012.P5170461396986632698.a]

end A378933

/-! ## A378933.P7223699055923090623

`(32*(2^(n+1)-1)-(n+1)*((n+1)*(2*(n+1)+9)+73)/3)*A378934(n+1)/A166766(n+1)`
-/

namespace A378933.P7223699055923090623
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((32 * ((2 ^ (n + 1) : ℤ) - 1) : ℚ) - ((n + 1) * ((n + 1) * (2 * (n + 1) + 9) + 73) : ℚ) / 3) * (A378934 (n + 1) : ℚ) / (A166766 (n + 1) : ℚ)

end

end A378933.P7223699055923090623

namespace A378933

/-- `(32*(2^(n+1)-1)-(n+1)*((n+1)*(2*(n+1)+9)+73)/3)*A378934(n+1)/A166766(n+1)` -/
def P7223699055923090623.Spec : Prop :=
  ∀ n, P7223699055923090623.a n = (A378933 (n + 1) : ℚ)

end A378933

/-!
# A378934: Number of minimal edge cuts in the 4 X n grid graph.

The programs for A378934, the canonical program `A378934.P12252832275920362439` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378934 has offset 1).

The definition of A378934 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378934.P3491464170227979219

`A166766(n+1)/2`
-/

namespace A378934.P3491464170227979219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A166766 (n + 1) : ℚ) / 2

end

end A378934.P3491464170227979219

namespace A378934

/-- `A166766(n+1)/2` -/
def P3491464170227979219.Spec : Prop :=
  ∀ n, P3491464170227979219.a n = (A378934 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3491464170227979219.correct : P3491464170227979219.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378934, Nat.add_sub_cancel, A378934.P3491464170227979219.a, A378934.P12252832275920362439.a, A166766, A166766.P430091320811816210.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [3, -2, -23, 26, 32, -2, -29, -18, -3] [1, -10, 37, -59, 27, 25, -21, -5, 4, 1] [1] [1, -10, 37, -59, 27, 25, -21, -5, 4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [6, -4, -46, 52, 64, -4, -58, -36, -6] [1, -10, 37, -59, 27, 25, -21, -5, 4, 1] [1] [1, -10, 37, -59, 27, 25, -21, -5, 4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A378934

/-! ## A378934.P12252832275920362439

`ogf((3-2x-23x^2+26x^3+32x^4-2x^5-29x^6-18x^7-3x^8)/(1-10x+37x^2-59x^3+27x^4+25x^5-21x^6-5x^7+4x^8+x^9))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378934

/-- `ogf((3-2x-23x^2+26x^3+32x^4-2x^5-29x^6-18x^7-3x^8)/(1-10x+37x^2-59x^3+27x^4+25x^5-21x^6-5x^7+4x^8+x^9))` -/
def P12252832275920362439.Spec : Prop :=
  ∀ n, P12252832275920362439.a n = A378934 (n + 1)

theorem P12252832275920362439.correct : P12252832275920362439.Spec := by
  intro n
  simp only [A378934, Nat.add_sub_cancel]

end A378934

/-! ## A378934.P1513998479582332360

`A378932(A141214(n+1))`
-/

namespace A378934.P1513998479582332360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378932 (A141214 (n + 1)).toNat

end

end A378934.P1513998479582332360

namespace A378934

/-- `A378932(A141214(n+1))` -/
def P1513998479582332360.Spec : Prop :=
  ∀ n, P1513998479582332360.a n = A378934 (n + 1)

end A378934

/-!
# A378935: Array read by antidiagonals: T(m,n) is the number of minimal edge cuts in the rook graph K_m X K_n.

The programs for A378935, there is no canonical definition to state claims against.
-/

/-! ## A378935.P3404010990532112599

`A184761(n+1)-A204217(A157221(n))`
-/

namespace A378935.P3404010990532112599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184761 (n + 1) - A204217 (A157221 n).toNat

end

end A378935.P3404010990532112599

/-! ## A378935.P9952827651097886657

`A208269(n+1)-A204217(A157221(n))`
-/

namespace A378935.P9952827651097886657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208269 (n + 1) - A204217 (A157221 n).toNat

end

end A378935.P9952827651097886657

/-!
# A378936: Number of minimal edge cuts in the n X n rook graph.

The programs for A378936, there is no canonical definition to state claims against.
-/

/-! ## A378936.P6468521983340325930

`A286189(n+1)+(2^n-1)²-2^((n+1)²-1)`
-/

namespace A378936.P6468521983340325930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286189 (n + 1) + ((2 ^ n : ℤ) - 1) ^ 2 : ℚ) - (2 : ℚ) ^ (((n + 1) ^ 2 : ℤ) - 1 : ℤ)

end

end A378936.P6468521983340325930

/-! ## A378936.P8771726689908173931

`A378935((n+1)²+n²)`
-/

namespace A378936.P8771726689908173931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378935 ((n + 1) ^ 2 + n ^ 2)

end

end A378936.P8771726689908173931

/-!
# A378937: Number of minimal edge cuts in the 2 X n rook graph.

The programs for A378937, the canonical program `A378937.P17130881782428691594` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378937 has offset 1).

The definition of A378937 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378937.P13333275681684748040

`2^(2*(n+1)-1)-3^(n+1)+5*2^n-3`
-/

namespace A378937.P13333275681684748040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((2 * (n + 1) : ℤ) - 1 : ℤ) - (3 ^ (n + 1) : ℚ) + (5 * 2 ^ n : ℚ) - 3

end

end A378937.P13333275681684748040

namespace A378937

/-- `2^(2*(n+1)-1)-3^(n+1)+5*2^n-3` -/
def P13333275681684748040.Spec : Prop :=
  ∀ n, P13333275681684748040.a n = (A378937 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13333275681684748040.correct : P13333275681684748040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378937, Nat.add_sub_cancel, A378937.P13333275681684748040.a, A378937.P17130881782428691594.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A378937

/-! ## A378937.P17130881782428691594

`ogf((1-4x-3x^2+24x^3)/(1-10x+35x^2-50x^3+24x^4))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378937

/-- `ogf((1-4x-3x^2+24x^3)/(1-10x+35x^2-50x^3+24x^4))` -/
def P17130881782428691594.Spec : Prop :=
  ∀ n, P17130881782428691594.a n = A378937 (n + 1)

theorem P17130881782428691594.correct : P17130881782428691594.Spec := by
  intro n
  simp only [A378937, Nat.add_sub_cancel]

end A378937

/-! ## A378937.P9358632099772823777

`A378935(∑[n+1]+2)`
-/

namespace A378937.P9358632099772823777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378935 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A378937.P9358632099772823777

namespace A378937

/-- `A378935(∑[n+1]+2)` -/
def P9358632099772823777.Spec : Prop :=
  ∀ n, P9358632099772823777.a n = A378937 (n + 1)

end A378937

/-! ## A378937.P2480695253113174389

`A051679(2^(n+1)+1)`
-/

namespace A378937.P2480695253113174389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051679 (2 ^ (n + 1) + 1)

end

end A378937.P2480695253113174389

namespace A378937

/-- `A051679(2^(n+1)+1)` -/
def P2480695253113174389.Spec : Prop :=
  ∀ n, P2480695253113174389.a n = A378937 (n + 1)

end A378937

/-!
# A378938: Array read by antidiagonals: T(m,n) is the number of Hamiltonian paths in an m X n grid which start in the top left corner.

The programs for A378938, there is no canonical definition to state claims against.
-/

/-! ## A378938.P339082994962005153

`A179926(2^(row(n)-col(n))*3^col(n))`
-/

namespace A378938.P339082994962005153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179926 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (3 ^ SequenceMachineLib.triCol n : ℚ))).toNat

end

end A378938.P339082994962005153

/-! ## A378938.P15693102298918830355

`A102705(A028657(n))`
-/

namespace A378938.P15693102298918830355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102705 (A028657 n).toNat

end

end A378938.P15693102298918830355

/-! ## A378938.P14895042110313105712

`A168134(A171699(n))`
-/

namespace A378938.P14895042110313105712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168134 (A171699 n).toNat

end

end A378938.P14895042110313105712

/-! ## A378938.P8544658217806276389

`A368365(A125806(n))`
-/

namespace A378938.P8544658217806276389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368365 (A125806 n).toNat

end

end A378938.P8544658217806276389

/-! ## A378938.P9512049607596564152

`A349294(A156354(n))`
-/

namespace A378938.P9512049607596564152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349294 (A156354 n).toNat

end

end A378938.P9512049607596564152

/-!
# A378939: Number of Schroeder paths of semilength n up to reversal.

The programs for A378939, the canonical program `A378939.P6683224254479120729` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378939 has offset 0).

The definition of A378939 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A110110, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A378939.P6683224254479120729

`(A006318(n)+A110110(n))/2`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378939

/-- `(A006318(n)+A110110(n))/2` -/
def P6683224254479120729.Spec : Prop :=
  ∀ n, P6683224254479120729.a n = (A378939 n : ℚ)

end A378939

/-! ## A378939.P1020468864761009132

`A006318(n)+A247623(n)-A001003(n)`
-/

namespace A378939.P1020468864761009132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006318 n + (A247623 n - A001003 n)

end

end A378939.P1020468864761009132

namespace A378939

/-- `A006318(n)+A247623(n)-A001003(n)` -/
def P1020468864761009132.Spec : Prop :=
  ∀ n, P1020468864761009132.a n = A378939 n

end A378939

/-! ## A378939.P8278091719308160654

`A025480(A110110(n)+A006318(n))`
-/

namespace A378939.P8278091719308160654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A110110 n + A006318 n).toNat

end

end A378939.P8278091719308160654

namespace A378939

/-- `A025480(A110110(n)+A006318(n))` -/
def P8278091719308160654.Spec : Prop :=
  ∀ n, P8278091719308160654.a n = A378939 n

end A378939

/-! ## A378939.P17879575552734300294

`A065033(A110110(n)+A006318(n))`
-/

namespace A378939.P17879575552734300294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A110110 n + A006318 n).toNat

end

end A378939.P17879575552734300294

namespace A378939

/-- `A065033(A110110(n)+A006318(n))` -/
def P17879575552734300294.Spec : Prop :=
  ∀ n, P17879575552734300294.a n = A378939 n

end A378939

/-!
# A378941: Number of Motzkin paths of length n up to reversal.

The programs for A378941, the canonical program `A378941.P15885144643371712513` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378941 has offset 0).

The definition of A378941 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 217 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378941.P15885144643371712513

`A001006(n)-A290265(n)/2`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A378941

/-- `A001006(n)-A290265(n)/2` -/
def P15885144643371712513.Spec : Prop :=
  ∀ n, P15885144643371712513.a n = (A378941 n : ℚ)

end A378941

/-!
# A378943: Numbers obtained from the tribonacci triangle formed by the number of connection points in the paths obtained by Pell walk on the square grid.

The programs for A378943, the canonical program `A378943.P11546352817730711155` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378943 has offset 1).

The definition of A378943 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378943.P9722299644876552575

`ogf((2+x)/(1-x-2x^2+x^4+x^5))`
-/

namespace A378943.P9722299644876552575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1] [1, -1, -2, 0, 1, 1] n

end

end A378943.P9722299644876552575

namespace A378943

/-- `ogf((2+x)/(1-x-2x^2+x^4+x^5))` -/
def P9722299644876552575.Spec : Prop :=
  ∀ n, P9722299644876552575.a n = A378943 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9722299644876552575.correct : P9722299644876552575.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A378943, Nat.add_sub_cancel, A378943.P9722299644876552575.a, A378943.P11546352817730711155.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A378943

/-! ## A378943.P11546352817730711155

`a(n-1)+2*a(n-2)-a(n-4)-a(n-5)` with `a(0)=2, a(1)=3, a(2)=7, a(3)=13, a(4)=25`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A378943

/-- `a(n-1)+2*a(n-2)-a(n-4)-a(n-5)` -/
def P11546352817730711155.Spec : Prop :=
  ∀ n, P11546352817730711155.a n = A378943 (n + 1)

theorem P11546352817730711155.correct : P11546352817730711155.Spec := by
  intro n
  simp only [A378943, Nat.add_sub_cancel]

end A378943

/-! ## A378943.P5369832849142900936

`∑[∑[A214899(n)-a(n-1)]]` with `a(0)=2`
-/

namespace A378943.P5369832849142900936
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A214899 n - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378943.P5369832849142900936

namespace A378943

/-- `∑[∑[A214899(n)-a(n-1)]]` -/
def P5369832849142900936.Spec : Prop :=
  ∀ n, P5369832849142900936.a n = A378943 (n + 1)

end A378943

/-! ## A378943.P13795336360160654229

`ceil(∑[A214825(n+1)]/2)`
-/

namespace A378943.P13795336360160654229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214825 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2⌉

end

end A378943.P13795336360160654229

namespace A378943

/-- `ceil(∑[A214825(n+1)]/2)` -/
def P13795336360160654229.Spec : Prop :=
  ∀ n, P13795336360160654229.a n = A378943 (n + 1)

end A378943

/-! ## A378943.P4906507404323106206

`ceil(A214899(n+3)/2)-1`
-/

namespace A378943.P4906507404323106206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A214899 (n + 3) : ℚ) / 2⌉ - 1

end

end A378943.P4906507404323106206

namespace A378943

/-- `ceil(A214899(n+3)/2)-1` -/
def P4906507404323106206.Spec : Prop :=
  ∀ n, P4906507404323106206.a n = A378943 (n + 1)

end A378943

/-!
# A378945: Record values in A378898.

The programs for A378945, there is no canonical definition to state claims against.
-/

/-! ## A378945.P6863934272653787883

`A378898(A378946(n+1))`
-/

namespace A378945.P6863934272653787883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378898 (A378946 (n + 1)).toNat

end

end A378945.P6863934272653787883

/-! ## A378945.P1868028882143130084

`record[A378898(n+1)]`
-/

namespace A378945.P1868028882143130084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378898 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378945.P1868028882143130084

/-! ## A378945.P6605068321530810301

`record[A089489(n+1)-(n+1)]`
-/

namespace A378945.P6605068321530810301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089489 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378945.P6605068321530810301

/-! ## A378945.P2724539923368757712

`record[A023443(A089489(n+1)-n)]`
-/

namespace A378945.P2724539923368757712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A089489 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378945.P2724539923368757712

/-! ## A378945.P3344553515481293961

`lt[A106683(A039953(2*(n+1))), A292252(n+1)]`
-/

namespace A378945.P3344553515481293961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106683 (A039953 (2 * (n + 1))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292252 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A378945.P3344553515481293961

/-!
# A378947: Number of row states in an automaton for the enumeration of the number of fixed polyominoes with bounding box of width n.

The programs for A378947, the canonical program `A378947.P16617902969389788858` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378947 has offset 0).

The definition of A378947 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 138 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378947.P16617902969389788858

`∑[A034929(∑[3+n])]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378947

/-- `∑[A034929(∑[3+n])]` -/
def P16617902969389788858.Spec : Prop :=
  ∀ n, P16617902969389788858.a n = A378947 n

theorem P16617902969389788858.correct : P16617902969389788858.Spec := by
  intro n
  simp only [A378947]

end A378947

/-! ## A378947.P7877607611562905442

`A243283(A150228(n+1))`
-/

namespace A378947.P7877607611562905442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243283 (A150228 (n + 1)).toNat

end

end A378947.P7877607611562905442

namespace A378947

/-- `A243283(A150228(n+1))` -/
def P7877607611562905442.Spec : Prop :=
  ∀ n, P7877607611562905442.a n = A378947 n

end A378947

/-! ## A378947.P14820787121161237421

`∑[row(A225493(A107595(n)))]`
-/

namespace A378947.P14820787121161237421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A225493 (A107595 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378947.P14820787121161237421

namespace A378947

/-- `∑[row(A225493(A107595(n)))]` -/
def P14820787121161237421.Spec : Prop :=
  ∀ n, (P14820787121161237421.a n : ℤ) = A378947 n

end A378947

/-!
# A378949: Numbers with monotonically increasing digits, increasing by only 0 or 1.

The programs for A378949, there is no canonical definition to state claims against.
-/

/-! ## A378949.P4056427279748658866

`∩[A009994(n+1), A032981(n+1)]`
-/

namespace A378949.P4056427279748658866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032981 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378949.P4056427279748658866

/-! ## A378949.P12832741161010057213

`∩[A134336(n+1), A009994(n+2)]`
-/

namespace A378949.P12832741161010057213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378949.P12832741161010057213

/-! ## A378949.P14500429883748019748

`∩[A009994(n+1), A252490(n+1)]`
-/

namespace A378949.P14500429883748019748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252490 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378949.P14500429883748019748

/-! ## A378949.P8957619265659656480

`record[A004185(A032981(n+1))]`
-/

namespace A378949.P8957619265659656480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 (A032981 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378949.P8957619265659656480

/-! ## A378949.P8027159869032924567

`record[A004185(A134336(n+2))]`
-/

namespace A378949.P8027159869032924567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 (A134336 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A378949.P8027159869032924567

/-!
# A378951: G.f. A(x) satisfies A(x) = ( 1 + x*A(x)^(5/3)/(1 + x*A(x)) )^3.

The programs for A378951, there is no canonical definition to state claims against.
-/

/-! ## A378951.P12852980776601408114

`A237585(A062886(n))`
-/

namespace A378951.P12852980776601408114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237585 (A062886 n).toNat

end

end A378951.P12852980776601408114

/-!
# A378952: G.f. A(x) satisfies A(x) = ( 1 + x*A(x)^2/(1 + x*A(x)^(4/3)) )^3.

The programs for A378952, there is no canonical definition to state claims against.
-/

/-! ## A378952.P6307083228174763097

`A260731(2*A036691(n))`
-/

namespace A378952.P6307083228174763097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260731 (2 * A036691 n).toNat

end

end A378952.P6307083228174763097

/-!
# A378954: G.f. A(x) satisfies A(x) = ( 1 + x*A(x)^3/(1 + x*A(x)^2) )^2.

The programs for A378954, there is no canonical definition to state claims against.
-/

/-! ## A378954.P8883030498678126316

`A309098(A018019(n))`
-/

namespace A378954.P8883030498678126316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309098 (A018019 n).toNat

end

end A378954.P8883030498678126316

/-!
# A378957: G.f. A(x) satisfies A(x) = ( (1 + x * A(x)^9) / (1 - x) )^(1/2).

The programs for A378957, there is no canonical definition to state claims against.
-/

/-! ## A378957.P5669049638312626943

`A190875(n)+A000378(A000357(n))`
-/

namespace A378957.P5669049638312626943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190875 n + A000378 (A000357 n).toNat

end

end A378957.P5669049638312626943

/-!
# A378958: G.f. A(x) satisfies A(x) = 1 + x/A(x) * (1 - A(x) + A(x)^4).

The programs for A378958, there is no canonical definition to state claims against.
-/

/-! ## A378958.P7976373281469723498

`A110656(A391059(n)+A026375(n))`
-/

namespace A378958.P7976373281469723498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A391059 n + A026375 n).toNat

end

end A378958.P7976373281469723498

/-! ## A378958.P9851285581548403279

`A339219(∑[∑[n]+2])`
-/

namespace A378958.P9851285581548403279
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339219 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A378958.P9851285581548403279

/-!
# A378959: Sum, in base 10, of the permutations of the digits of n, written in base 2.

The programs for A378959, the canonical program `A378959.P5432620633639023974` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378959 has offset 0).

The definition of A378959 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A090706, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A378959.P5432620633639023974

`A003817(n)*A090706(n)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A378959

/-- `A003817(n)*A090706(n)` -/
def P5432620633639023974.Spec : Prop :=
  ∀ n, P5432620633639023974.a n = A378959 n

theorem P5432620633639023974.correct : P5432620633639023974.Spec := by
  intro n
  simp only [A378959]

end A378959

/-! ## A378959.P12636883360011441585

`∑[n*char[2^n]]*A125644(A073137(n))`
-/

namespace A378959.P12636883360011441585
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A125644 (A073137 n).toNat

end

end A378959.P12636883360011441585

namespace A378959

/-- `∑[n*char[2^n]]*A125644(A073137(n))` -/
def P12636883360011441585.Spec : Prop :=
  ∀ n, P12636883360011441585.a n = A378959 n

end A378959

/-! ## A378959.P17566539694843557116

`A090706(n)*A092323(2*n+1)`
-/

namespace A378959.P17566539694843557116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090706 n * A092323 (2 * n + 1)

end

end A378959.P17566539694843557116

namespace A378959

/-- `A090706(n)*A092323(2*n+1)` -/
def P17566539694843557116.Spec : Prop :=
  ∀ n, P17566539694843557116.a n = A378959 n

end A378959

/-! ## A378959.P15774604585386513043

`A079073(2*n)-A079074(2*n)`
-/

namespace A378959.P15774604585386513043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079073 (2 * n) - A079074 (2 * n)

end

end A378959.P15774604585386513043

namespace A378959

/-- `A079073(2*n)-A079074(2*n)` -/
def P15774604585386513043.Spec : Prop :=
  ∀ n, P15774604585386513043.a n = A378959 n

end A378959

/-! ## A378959.P3949021997971422747

`A079073(A073137(2*n))`
-/

namespace A378959.P3949021997971422747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079073 (A073137 (2 * n)).toNat

end

end A378959.P3949021997971422747

namespace A378959

/-- `A079073(A073137(2*n))` -/
def P3949021997971422747.Spec : Prop :=
  ∀ n, P3949021997971422747.a n = A378959 n

end A378959

/-!
# A378961: Number of sets of nonzero triangular numbers whose largest element is the n-th triangular number and whose sum is a triangular number.

The programs for A378961, there is no canonical definition to state claims against.
-/

/-! ## A378961.P10175041299191040748

`or(A007814(A000682(n+2)), A080007(n))`
-/

namespace A378961.P10175041299191040748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007814 (A000682 (n + 2)).toNat) (A080007 n)

end

end A378961.P10175041299191040748

/-! ## A378961.P2960947602068577762

`A033676(∏{p}[A340702(2*n+3)+A003101(n), #])`
-/

namespace A378961.P2960947602068577762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340702 (2 * n + 3) + A003101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A378961.P2960947602068577762

/-!
# A378962: First differences of A378726.

The programs for A378962, the canonical program `A378962.P5441024568918404344` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378962 has offset 1).

The definition of A378962 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A378724, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A378962.P5441024568918404344

`A000340(A378724(n+2)-A378724(n+1)-1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378962

/-- `A000340(A378724(n+2)-A378724(n+1)-1)` -/
def P5441024568918404344.Spec : Prop :=
  ∀ n, P5441024568918404344.a n = A378962 (n + 1)

theorem P5441024568918404344.correct : P5441024568918404344.Spec := by
  intro n
  simp only [A378962, Nat.add_sub_cancel]

end A378962

/-! ## A378962.P5839594222508673367

`Δ[A378726(n+1)]`
-/

namespace A378962.P5839594222508673367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378726 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378962.P5839594222508673367

namespace A378962

/-- `Δ[A378726(n+1)]` -/
def P5839594222508673367.Spec : Prop :=
  ∀ n, P5839594222508673367.a n = A378962 (n + 1)

end A378962

/-! ## A378962.P755815497856014598

`A378726(2+n)-A378726(n+1)`
-/

namespace A378962.P755815497856014598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378726 (2 + n) - A378726 (n + 1)

end

end A378962.P755815497856014598

namespace A378962

/-- `A378726(2+n)-A378726(n+1)` -/
def P755815497856014598.Spec : Prop :=
  ∀ n, P755815497856014598.a n = A378962 (n + 1)

end A378962

/-!
# A378965: Semiperimeter of the unique primitive Pythagorean triple (x,y,z) such that (x-y+z)/2 is A002315(n) and such that its long leg and its hypotenuse are consecutive natural numbers.

The programs for A378965, the canonical program `A378965.P16390378883255238781` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378965 has offset 0).

The definition of A378965 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378965.P5307081983964345889

`ogf((1+50x-164x^2-18x^3+3x^4)/(1-41x+246x^2-246x^3+41x^4-x^5))`
-/

namespace A378965.P5307081983964345889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 50, -164, -18, 3] [1, -41, 246, -246, 41, -1] n

end

end A378965.P5307081983964345889

namespace A378965

/-- `ogf((1+50x-164x^2-18x^3+3x^4)/(1-41x+246x^2-246x^3+41x^4-x^5))` -/
def P5307081983964345889.Spec : Prop :=
  ∀ n, P5307081983964345889.a n = A378965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5307081983964345889.correct : P5307081983964345889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378965] [A378965.P5307081983964345889.a, A378965.P16390378883255238781.a] [A002315, A002315.P5084403563182278193.a]

end A378965

/-! ## A378965.P16390378883255238781

`A002315(n)*(2*A002315(n)-1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378965

/-- `A002315(n)*(2*A002315(n)-1)` -/
def P16390378883255238781.Spec : Prop :=
  ∀ n, P16390378883255238781.a n = A378965 n

theorem P16390378883255238781.correct : P16390378883255238781.Spec := by
  intro n
  simp only [A378965]

end A378965

/-! ## A378965.P6114995961211801708

`(A362545(n)+2*A377726(n)+1)/2`
-/

namespace A378965.P6114995961211801708
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A362545 n + 2 * A377726 n + 1 : ℚ) / 2

end

end A378965.P6114995961211801708

namespace A378965

/-- `(A362545(n)+2*A377726(n)+1)/2` -/
def P6114995961211801708.Spec : Prop :=
  ∀ n, P6114995961211801708.a n = (A378965 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6114995961211801708.correct : P6114995961211801708.Spec := by
  intro n
  simp only [A378965, Nat.add_sub_cancel, A378965.P6114995961211801708.a, A378965.P16390378883255238781.a, A002315, A002315.P5084403563182278193.a, A362545, A362545.P6428571546983445576.a, A377726, A377726.P10665330491965238398.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378965

/-! ## A378965.P6849212766415535522

`A377726(n)+A002315(n)`
-/

namespace A378965.P6849212766415535522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377726 n + A002315 n

end

end A378965.P6849212766415535522

namespace A378965

/-- `A377726(n)+A002315(n)` -/
def P6849212766415535522.Spec : Prop :=
  ∀ n, P6849212766415535522.a n = A378965 n

/-- Found by the tactic `unfold_references`. -/
theorem P6849212766415535522.correct : P6849212766415535522.Spec := by
  intro n
  simp only [A378965, Nat.add_sub_cancel, A378965.P6849212766415535522.a, A378965.P16390378883255238781.a, A002315, A002315.P5084403563182278193.a, A377726, A377726.P10665330491965238398.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378965

/-! ## A378965.P11242943060700556185

`A002315(n)*A362545(n)`
-/

namespace A378965.P11242943060700556185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n * A362545 n

end

end A378965.P11242943060700556185

namespace A378965

/-- `A002315(n)*A362545(n)` -/
def P11242943060700556185.Spec : Prop :=
  ∀ n, P11242943060700556185.a n = A378965 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11242943060700556185.correct : P11242943060700556185.Spec := by
  sequence_tactic Tactics.offset_window_closers [A378965] [A378965.P11242943060700556185.a, A378965.P16390378883255238781.a] []

end A378965

/-! ## A378965.P10821669912469915216

`A377726(n)+Δ[A001108(n)]`
-/

namespace A378965.P10821669912469915216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377726 n + (f1 (n + 1) - f1 n)

end

end A378965.P10821669912469915216

namespace A378965

/-- `A377726(n)+Δ[A001108(n)]` -/
def P10821669912469915216.Spec : Prop :=
  ∀ n, P10821669912469915216.a n = A378965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10821669912469915216.correct : P10821669912469915216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378965] [A378965.P10821669912469915216.f1, A378965.P10821669912469915216.a, A378965.P16390378883255238781.a] [A001108, A001108.P10275645002028030722.a, A002315, A002315.P5084403563182278193.a, A377726, A377726.P10665330491965238398.a]

end A378965

/-! ## A378965.P6737461928983556790

`Δ[A001108(n)]*A362545(n)`
-/

namespace A378965.P6737461928983556790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A362545 n

end

end A378965.P6737461928983556790

namespace A378965

/-- `Δ[A001108(n)]*A362545(n)` -/
def P6737461928983556790.Spec : Prop :=
  ∀ n, P6737461928983556790.a n = A378965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6737461928983556790.correct : P6737461928983556790.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378965] [A378965.P6737461928983556790.f1, A378965.P6737461928983556790.a, A378965.P16390378883255238781.a] [A001108, A001108.P10275645002028030722.a, A002315, A002315.P5084403563182278193.a, A362545, A362545.P6428571546983445576.a]

end A378965

/-! ## A378965.P7496678906104435322

`A379508(n)+1-A002315(n)`
-/

namespace A378965.P7496678906104435322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379508 n + 1 - A002315 n

end

end A378965.P7496678906104435322

namespace A378965

/-- `A379508(n)+1-A002315(n)` -/
def P7496678906104435322.Spec : Prop :=
  ∀ n, P7496678906104435322.a n = A378965 n

/-- Found by the tactic `unfold_references`. -/
theorem P7496678906104435322.correct : P7496678906104435322.Spec := by
  intro n
  simp only [A378965, Nat.add_sub_cancel, A378965.P7496678906104435322.a, A378965.P16390378883255238781.a, A002315, A002315.P5084403563182278193.a, A379508, A379508.P17211813283351291404.a, A362545, A362545.P6428571546983445576.a, A377726, A377726.P10665330491965238398.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378965

/-! ## A378965.P1809300659457523117

`A383734(n+1)-A002315(n)`
-/

namespace A378965.P1809300659457523117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383734 (n + 1) - A002315 n

end

end A378965.P1809300659457523117

namespace A378965

/-- `A383734(n+1)-A002315(n)` -/
def P1809300659457523117.Spec : Prop :=
  ∀ n, P1809300659457523117.a n = A378965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1809300659457523117.correct : P1809300659457523117.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378965] [A378965.P1809300659457523117.a, A378965.P16390378883255238781.a] [A002315, A002315.P5084403563182278193.a, A383734, A383734.P9758797150290240358.a]

end A378965

/-! ## A378965.P9337615949401294329

`A377726(n)+A001333(2*n+1)`
-/

namespace A378965.P9337615949401294329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377726 n + A001333 (2 * n + 1)

end

end A378965.P9337615949401294329

namespace A378965

/-- `A377726(n)+A001333(2*n+1)` -/
def P9337615949401294329.Spec : Prop :=
  ∀ n, P9337615949401294329.a n = A378965 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9337615949401294329.correct : P9337615949401294329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378965] [A378965.P9337615949401294329.a, A378965.P16390378883255238781.a] [A001333, A001333.P7655660048620087713.a, A002315, A002315.P5084403563182278193.a, A377726, A377726.P10665330491965238398.a]

end A378965

/-!
# A378966: Area of the unique primitive Pythagorean triple (x,y,z) such that (x-y+z)/2 is A002315(n) and such that its long leg and its hypotenuse are consecutive natural numbers.

The programs for A378966, the canonical program `A378966.P5970924612894975663` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378966 has offset 0).

The definition of A378966 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378966.P11367238127704468842

`A362545(n)*A377726(n)/2`
-/

namespace A378966.P11367238127704468842
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A362545 n * A377726 n : ℚ) / 2

end

end A378966.P11367238127704468842

namespace A378966

/-- `A362545(n)*A377726(n)/2` -/
def P11367238127704468842.Spec : Prop :=
  ∀ n, P11367238127704468842.a n = (A378966 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11367238127704468842.correct : P11367238127704468842.Spec := by
  intro n
  simp only [A378966, Nat.add_sub_cancel, A378966.P11367238127704468842.a, A378966.P5970924612894975663.a, A002315, A002315.P5084403563182278193.a, A362545, A362545.P6428571546983445576.a, A377726, A377726.P10665330491965238398.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378966

/-! ## A378966.P5970924612894975663

`A002315(n)*(A002315(n)-1)*(2*A002315(n)-1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378966

/-- `A002315(n)*(A002315(n)-1)*(2*A002315(n)-1)` -/
def P5970924612894975663.Spec : Prop :=
  ∀ n, P5970924612894975663.a n = A378966 n

theorem P5970924612894975663.correct : P5970924612894975663.Spec := by
  intro n
  simp only [A378966]

end A378966

/-! ## A378966.P15425449437246664938

`(A002315(n)-1)*A378965(n)`
-/

namespace A378966.P15425449437246664938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002315 n - 1) * A378965 n

end

end A378966.P15425449437246664938

namespace A378966

/-- `(A002315(n)-1)*A378965(n)` -/
def P15425449437246664938.Spec : Prop :=
  ∀ n, P15425449437246664938.a n = A378966 n

/-- Found by the tactic `unfold_references`. -/
theorem P15425449437246664938.correct : P15425449437246664938.Spec := by
  intro n
  simp only [A378966, Nat.add_sub_cancel, A378966.P15425449437246664938.a, A378966.P5970924612894975663.a, A002315, A002315.P5084403563182278193.a, A378965, A378965.P16390378883255238781.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378966

/-! ## A378966.P455503187220915459

`(A379508(n)-A378965(n))*A378965(n)`
-/

namespace A378966.P455503187220915459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A379508 n - A378965 n) * A378965 n

end

end A378966.P455503187220915459

namespace A378966

/-- `(A379508(n)-A378965(n))*A378965(n)` -/
def P455503187220915459.Spec : Prop :=
  ∀ n, P455503187220915459.a n = A378966 n

/-- Found by the tactic `unfold_references`. -/
theorem P455503187220915459.correct : P455503187220915459.Spec := by
  intro n
  simp only [A378966, Nat.add_sub_cancel, A378966.P455503187220915459.a, A378966.P5970924612894975663.a, A002315, A002315.P5084403563182278193.a, A378965, A378965.P16390378883255238781.a, A379508, A379508.P17211813283351291404.a, A362545, A362545.P6428571546983445576.a, A377726, A377726.P10665330491965238398.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378966

/-!
# A378970: Antidiagonal-sums of the array A378622(n,k) = n-th term of k-th differences of strict partition numbers (A000009).

The programs for A378970, there is no canonical definition to state claims against.
-/

/-! ## A378970.P12795993191941882578

`A000009(n+1)-A380412(n+1)`
-/

namespace A378970.P12795993191941882578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (n + 1) - A380412 (n + 1)

end

end A378970.P12795993191941882578

/-! ## A378970.P10855927734551254031

`A025147(n+1)+A025147(n)-A380412(n+1)`
-/

namespace A378970.P10855927734551254031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025147 (n + 1) + (A025147 n - A380412 (n + 1))

end

end A378970.P10855927734551254031

/-!
# A378972: Second differences of the strict partition numbers A000009.

The programs for A378972, there is no canonical definition to state claims against.
-/

/-! ## A378972.P12364777442096515555

`Δ[Δ[A000009(n)]]`
-/

namespace A378972.P12364777442096515555
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378972.P12364777442096515555

/-! ## A378972.P3084900329724636091

`Δ[A087897(1+n)]`
-/

namespace A378972.P3084900329724636091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378972.P3084900329724636091

/-! ## A378972.P423260599314989013

`A087897(n+2)-A087897(n+1)`
-/

namespace A378972.P423260599314989013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087897 (n + 2) - A087897 (n + 1)

end

end A378972.P423260599314989013

/-! ## A378972.P12500942956203180508

`Δ[Δ[A111133(n)]]`
-/

namespace A378972.P12500942956203180508
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111133 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378972.P12500942956203180508

/-! ## A378972.P5637454734785017665

`Δ[Δ[abs(A081360(n))]]`
-/

namespace A378972.P5637454734785017665
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081360 n|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378972.P5637454734785017665

/-! ## A378972.P10314051736052935334

`Δ[Δ[A035457(2*n)]]`
-/

namespace A378972.P10314051736052935334
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378972.P10314051736052935334

/-! ## A378972.P5355908598353376244

`Δ[Δ[A172033(2*n)]]`
-/

namespace A378972.P5355908598353376244
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172033 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378972.P5355908598353376244

/-! ## A378972.P3522497084401322934

`Δ[A116663(∑[n+1])]`
-/

namespace A378972.P3522497084401322934
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116663 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378972.P3522497084401322934

/-! ## A378972.P17607862848955120918

`Δ[A342531(2*(n+1)²)]`
-/

namespace A378972.P17607862848955120918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342531 (2 * (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A378972.P17607862848955120918

/-!
# A378978: Deficiency of even numbers: a(n) = 4*n - sigma(2*n).

The programs for A378978, the canonical program `A378978.P9528598505163762940` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378978 has offset 1).

The definition of A378978 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*(n+1)-A000203(2*(n+1))` (program `A378978.P9528598505163762940`, by `A378978.P9528598505163762940.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378978.P10075969272711393270

`A033879(2*(n+1))`
-/

namespace A378978.P10075969272711393270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (2 * (n + 1))

end

end A378978.P10075969272711393270

namespace A378978

/-- `A033879(2*(n+1))` -/
def P10075969272711393270.Spec : Prop :=
  ∀ n, P10075969272711393270.a n = A378978 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10075969272711393270.correct : P10075969272711393270.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378978] [A378978.P10075969272711393270.a, A378978.P9528598505163762940.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033879, A033879.P5965131822542929609.a]

end A378978

/-! ## A378978.P5727776402604214080

`4*(n+1)-A062731(n+1)`
-/

namespace A378978.P5727776402604214080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) - A062731 (n + 1)

end

end A378978.P5727776402604214080

namespace A378978

/-- `4*(n+1)-A062731(n+1)` -/
def P5727776402604214080.Spec : Prop :=
  ∀ n, P5727776402604214080.a n = A378978 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5727776402604214080.correct : P5727776402604214080.Spec := by
  intro n
  simp only [A378978, Nat.add_sub_cancel, A378978.P5727776402604214080.a, A378978.P9528598505163762940.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A062731, A062731.P15391118010266102110.a, A054785, A054785.P16543829673478475701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378978

/-! ## A378978.P9528598505163762940

`4*(n+1)-A000203(2*(n+1))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378978

/-- `4*(n+1)-A000203(2*(n+1))` -/
def P9528598505163762940.Spec : Prop :=
  ∀ n, P9528598505163762940.a n = A378978 (n + 1)

theorem P9528598505163762940.correct : P9528598505163762940.Spec := by
  intro n
  simp only [A378978, Nat.add_sub_cancel]

end A378978

/-! ## A378978.P1029783961926075641

`∑[4-Δ[∑{d}[2*n, #]]]`
-/

namespace A378978.P1029783961926075641
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378978.P1029783961926075641

namespace A378978

/-- `∑[4-Δ[∑{d}[2*n, #]]]` -/
def P1029783961926075641.Spec : Prop :=
  ∀ n, P1029783961926075641.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P14446462380616579900

`Δ[n²]-A346880(n+1)`
-/

namespace A378978.P14446462380616579900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A346880 (n + 1)

end

end A378978.P14446462380616579900

namespace A378978

/-- `Δ[n²]-A346880(n+1)` -/
def P14446462380616579900.Spec : Prop :=
  ∀ n, P14446462380616579900.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P6317694596990616816

`n+1-A296955(2*(n+1))`
-/

namespace A378978.P6317694596990616816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A296955 (2 * (n + 1))

end

end A378978.P6317694596990616816

namespace A378978

/-- `n+1-A296955(2*(n+1))` -/
def P6317694596990616816.Spec : Prop :=
  ∀ n, P6317694596990616816.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P11548151157274526415

`n+1-A318505(2*(n+1))`
-/

namespace A378978.P11548151157274526415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A318505 (2 * (n + 1))

end

end A378978.P11548151157274526415

namespace A378978

/-- `n+1-A318505(2*(n+1))` -/
def P11548151157274526415.Spec : Prop :=
  ∀ n, P11548151157274526415.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P3451191224643675684

`2*(n+1)-A346878(n+1)`
-/

namespace A378978.P3451191224643675684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A346878 (n + 1)

end

end A378978.P3451191224643675684

namespace A378978

/-- `2*(n+1)-A346878(n+1)` -/
def P3451191224643675684.Spec : Prop :=
  ∀ n, P3451191224643675684.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P3469495599625826465

`A003958(n+1)-A324044(2*(n+1))`
-/

namespace A378978.P3469495599625826465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (n + 1) - A324044 (2 * (n + 1))

end

end A378978.P3469495599625826465

namespace A378978

/-- `A003958(n+1)-A324044(2*(n+1))` -/
def P3469495599625826465.Spec : Prop :=
  ∀ n, P3469495599625826465.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P8399738516838378688

`A318878(n+1)-A318879(2*(n+1))`
-/

namespace A378978.P8399738516838378688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318878 (n + 1) - A318879 (2 * (n + 1))

end

end A378978.P8399738516838378688

namespace A378978

/-- `A318878(n+1)-A318879(2*(n+1))` -/
def P8399738516838378688.Spec : Prop :=
  ∀ n, P8399738516838378688.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P14442746658903328681

`A117966(A295882(2*(n+1)))`
-/

namespace A378978.P14442746658903328681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 (A295882 (2 * (n + 1))).toNat

end

end A378978.P14442746658903328681

namespace A378978

/-- `A117966(A295882(2*(n+1)))` -/
def P14442746658903328681.Spec : Prop :=
  ∀ n, P14442746658903328681.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P14941832257106541243

`A294898(2*(n+1))+A000120(n+1)`
-/

namespace A378978.P14941832257106541243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294898 (2 * (n + 1)) + A000120 (n + 1)

end

end A378978.P14941832257106541243

namespace A378978

/-- `A294898(2*(n+1))+A000120(n+1)` -/
def P14941832257106541243.Spec : Prop :=
  ∀ n, P14941832257106541243.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P9164302107061664306

`A120444(Δ[n²])+1`
-/

namespace A378978.P9164302107061664306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120444 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A378978.P9164302107061664306

namespace A378978

/-- `A120444(Δ[n²])+1` -/
def P9164302107061664306.Spec : Prop :=
  ∀ n, P9164302107061664306.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P9266853246030828211

`A235796(2*(n+1))+1`
-/

namespace A378978.P9266853246030828211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235796 (2 * (n + 1)) + 1

end

end A378978.P9266853246030828211

namespace A378978

/-- `A235796(2*(n+1))+1` -/
def P9266853246030828211.Spec : Prop :=
  ∀ n, P9266853246030828211.a n = A378978 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9266853246030828211.correct : P9266853246030828211.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378978] [A378978.P9266853246030828211.a, A378978.P9528598505163762940.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A235796, A235796.P5769590272751401819.a]

end A378978

/-! ## A378978.P14630729886023724021

`A157449(2*(n+1))-1`
-/

namespace A378978.P14630729886023724021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157449 (2 * (n + 1)) - 1

end

end A378978.P14630729886023724021

namespace A378978

/-- `A157449(2*(n+1))-1` -/
def P14630729886023724021.Spec : Prop :=
  ∀ n, P14630729886023724021.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P12529388151317392911

`1-A237588(2*(n+1))`
-/

namespace A378978.P12529388151317392911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A237588 (2 * (n + 1))

end

end A378978.P12529388151317392911

namespace A378978

/-- `1-A237588(2*(n+1))` -/
def P12529388151317392911.Spec : Prop :=
  ∀ n, P12529388151317392911.a n = A378978 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12529388151317392911.correct : P12529388151317392911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378978] [A378978.P12529388151317392911.a, A378978.P9528598505163762940.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A237588, A237588.P10590847318200798620.a]

end A378978

/-! ## A378978.P9280500719280685710

`A281626(2*(n+1))-2`
-/

namespace A378978.P9280500719280685710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281626 (2 * (n + 1)) - 2

end

end A378978.P9280500719280685710

namespace A378978

/-- `A281626(2*(n+1))-2` -/
def P9280500719280685710.Spec : Prop :=
  ∀ n, P9280500719280685710.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P8549082455645999382

`A005408(n)-A048050(2*(n+1))`
-/

namespace A378978.P8549082455645999382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - A048050 (2 * (n + 1))

end

end A378978.P8549082455645999382

namespace A378978

/-- `A005408(n)-A048050(2*(n+1))` -/
def P8549082455645999382.Spec : Prop :=
  ∀ n, P8549082455645999382.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P8116409198381579788

`A004277(n+1)-A001065(2*(n+1))`
-/

namespace A378978.P8116409198381579788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (n + 1) - A001065 (2 * (n + 1))

end

end A378978.P8116409198381579788

namespace A378978

/-- `A004277(n+1)-A001065(2*(n+1))` -/
def P8116409198381579788.Spec : Prop :=
  ∀ n, P8116409198381579788.a n = A378978 (n + 1)

end A378978

/-! ## A378978.P10970459747704755884

`A005843(n+1)-A001065(2*(n+1))`
-/

namespace A378978.P10970459747704755884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1) - A001065 (2 * (n + 1))

end

end A378978.P10970459747704755884

namespace A378978

/-- `A005843(n+1)-A001065(2*(n+1))` -/
def P10970459747704755884.Spec : Prop :=
  ∀ n, P10970459747704755884.a n = A378978 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10970459747704755884.correct : P10970459747704755884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378978] [A378978.P10970459747704755884.a, A378978.P9528598505163762940.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, A005843, A005843.P3167286115683555970.a]

end A378978

/-!
# A378979: Square array A(n, k) = 2*A246278(n, k) - sigma(A246278(n, k)), read by falling antidiagonals. Deficiency applied to the prime shift array.

The programs for A378979, there is no canonical definition to state claims against.
-/

/-! ## A378979.P15807321269611857847

`A372563(n+1)-A372562(n+1)`
-/

namespace A378979.P15807321269611857847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372563 (n + 1) - A372562 (n + 1)

end

end A378979.P15807321269611857847

/-! ## A378979.P12693058161940073123

`(A388284(n+1)-A341606(n+1))*A355925(n+1)`
-/

namespace A378979.P12693058161940073123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A388284 (n + 1) - A341606 (n + 1)) * A355925 (n + 1)

end

end A378979.P12693058161940073123

/-! ## A378979.P2796448653579542573

`A388285(n+1)-A341606(n+1)*A355925(n+1)`
-/

namespace A378979.P2796448653579542573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388285 (n + 1) - A341606 (n + 1) * A355925 (n + 1)

end

end A378979.P2796448653579542573

/-! ## A378979.P11517987755965076200

`A388285(n+1)-(A246275(n+1)+1)`
-/

namespace A378979.P11517987755965076200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388285 (n + 1) - (A246275 (n + 1) + 1)

end

end A378979.P11517987755965076200

/-! ## A378979.P15543265725414959268

`A388285(n+1)-A246278(n+2)`
-/

namespace A378979.P15543265725414959268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388285 (n + 1) - A246278 (n + 2)

end

end A378979.P15543265725414959268

/-! ## A378979.P3285708365854620394

`2*A246278(n+2)-A355927(n+1)`
-/

namespace A378979.P3285708365854620394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A246278 (n + 2) - A355927 (n + 1)

end

end A378979.P3285708365854620394

/-! ## A378979.P1412926875446768622

`A355925(n+1)*A388284(n+1)-A246278(n+2)`
-/

namespace A378979.P1412926875446768622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355925 (n + 1) * A388284 (n + 1) - A246278 (n + 2)

end

end A378979.P1412926875446768622

/-! ## A378979.P15145652231232024594

`A324055(A253551(n+1))`
-/

namespace A378979.P15145652231232024594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324055 (A253551 (n + 1)).toNat

end

end A378979.P15145652231232024594

/-! ## A378979.P7508927190808710010

`A033879(A246278(n+2))`
-/

namespace A378979.P7508927190808710010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (A246278 (n + 2)).toNat

end

end A378979.P7508927190808710010

/-!
# A378980: Numbers k such that (A003961(k)-2*k) divides (A003961(k)-sigma(k)), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and sigma is the sum of divisors function.

The programs for A378980, there is no canonical definition to state claims against.
-/

/-! ## A378980.P1515064677199068930

`eq[0, A378981(n+1)]+1`
-/

namespace A378980.P1515064677199068930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378981 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A378980.P1515064677199068930

/-! ## A378980.P47296400981398901

`eq[A000007(n), A378981(A028310(n))]`
-/

namespace A378980.P47296400981398901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378981 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A378980.P47296400981398901

/-! ## A378980.P3178528849118103000

`eq[A029395(n), A240873(n)]`
-/

namespace A378980.P3178528849118103000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029395 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240873 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A378980.P3178528849118103000

/-!
# A378981: a(n) = (A003961(n)-sigma(n)) mod (A003961(n)-2*n), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1).

The programs for A378981, the canonical program `A378981.P13160010712622335556` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378981 has offset 1).

The definition of A378981 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A003961(n+1)-A000203(n+1))%(A003961(n+1)-2*(n+1))` (program `A378981.P13160010712622335556`, by `A378981.P13160010712622335556.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378981.P9317637263759512786

`(A003961(n+1)-A000203(n+1))%(2*(n+1)-A003961(n+1))`
-/

namespace A378981.P9317637263759512786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003961 (n + 1) - A000203 (n + 1)) ((2 * (n + 1) : ℤ) - A003961 (n + 1))

end

end A378981.P9317637263759512786

namespace A378981

/-- `(A003961(n+1)-A000203(n+1))%(2*(n+1)-A003961(n+1))` -/
def P9317637263759512786.Spec : Prop :=
  ∀ n, P9317637263759512786.a n = A378981 (n + 1)

end A378981

/-! ## A378981.P13160010712622335556

`(A003961(n+1)-A000203(n+1))%(A003961(n+1)-2*(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A378981

/-- `(A003961(n+1)-A000203(n+1))%(A003961(n+1)-2*(n+1))` -/
def P13160010712622335556.Spec : Prop :=
  ∀ n, P13160010712622335556.a n = A378981 (n + 1)

theorem P13160010712622335556.correct : P13160010712622335556.Spec := by
  intro n
  simp only [A378981, Nat.add_sub_cancel]

end A378981

/-! ## A378981.P16042293926672760839

`A286385(n+1)%A252748(n+1)`
-/

namespace A378981.P16042293926672760839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A286385 (n + 1)) (A252748 (n + 1))

end

end A378981.P16042293926672760839

namespace A378981

/-- `A286385(n+1)%A252748(n+1)` -/
def P16042293926672760839.Spec : Prop :=
  ∀ n, P16042293926672760839.a n = A378981 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16042293926672760839.correct : P16042293926672760839.Spec := by
  sequence_tactic Tactics.offset_window_closers [A378981] [A378981.P16042293926672760839.a, A378981.P13160010712622335556.a] []

end A378981

/-! ## A378981.P1441628907495365143

`∑{d}[n+1, A337549(#)]%A252748(n+1)`
-/

namespace A378981.P1441628907495365143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ d ∈ Nat.divisors (f1 n), A337549 d) (A252748 (n + 1))

end

end A378981.P1441628907495365143

namespace A378981

/-- `∑{d}[n+1, A337549(#)]%A252748(n+1)` -/
def P1441628907495365143.Spec : Prop :=
  ∀ n, P1441628907495365143.a n = A378981 (n + 1)

end A378981

/-! ## A378981.P927971425855558101

`(A033879(n+1)+Δ[A252749(n)])%A252748(n+1)`
-/

namespace A378981.P927971425855558101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252749 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033879 (n + 1) + (f1 (n + 1) - f1 n)) (A252748 (n + 1))

end

end A378981.P927971425855558101

namespace A378981

/-- `(A033879(n+1)+Δ[A252749(n)])%A252748(n+1)` -/
def P927971425855558101.Spec : Prop :=
  ∀ n, P927971425855558101.a n = A378981 (n + 1)

end A378981

/-! ## A378981.P8436362312422260975

`(A108228(n+1)-A378751(n+1))%A252748(n+1)`
-/

namespace A378981.P8436362312422260975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108228 (n + 1) - A378751 (n + 1)) (A252748 (n + 1))

end

end A378981.P8436362312422260975

namespace A378981

/-- `(A108228(n+1)-A378751(n+1))%A252748(n+1)` -/
def P8436362312422260975.Spec : Prop :=
  ∀ n, P8436362312422260975.a n = A378981 (n + 1)

end A378981

/-! ## A378981.P7905343031909849022

`(A348937(n+1)-A343224(n+1))%A252748(n+1)`
-/

namespace A378981.P7905343031909849022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A348937 (n + 1) - A343224 (n + 1)) (A252748 (n + 1))

end

end A378981.P7905343031909849022

namespace A378981

/-- `(A348937(n+1)-A343224(n+1))%A252748(n+1)` -/
def P7905343031909849022.Spec : Prop :=
  ∀ n, P7905343031909849022.a n = A378981 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7905343031909849022.correct : P7905343031909849022.Spec := by
  intro n
  simp only [A378981, Nat.add_sub_cancel, A378981.P7905343031909849022.a, A378981.P13160010712622335556.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A252748, A252748.P2216043875100614995.a, A343224, A343224.P18101851413978261599.a, A348937, A348937.P9014571055681436291.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378981

/-! ## A378981.P14065473762315994154

`(2*A048673(n+1)-A088580(n+1))%A252748(n+1)`
-/

namespace A378981.P14065473762315994154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * A048673 (n + 1) - A088580 (n + 1)) (A252748 (n + 1))

end

end A378981.P14065473762315994154

namespace A378981

/-- `(2*A048673(n+1)-A088580(n+1))%A252748(n+1)` -/
def P14065473762315994154.Spec : Prop :=
  ∀ n, P14065473762315994154.a n = A378981 (n + 1)

end A378981

/-! ## A378981.P56071877577764913

`(A336853(n+1)-A001065(n+1))%∑{d}[n+1, A349754(#)]`
-/

namespace A378981.P56071877577764913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A336853 (n + 1) - A001065 (n + 1)) (∑ d ∈ Nat.divisors (f1 n), A349754 d)

end

end A378981.P56071877577764913

namespace A378981

/-- `(A336853(n+1)-A001065(n+1))%∑{d}[n+1, A349754(#)]` -/
def P56071877577764913.Spec : Prop :=
  ∀ n, P56071877577764913.a n = A378981 (n + 1)

end A378981

/-! ## A378981.P4277964600247594765

`(A285705(A048673(n+1))-1)%A252748(n+1)`
-/

namespace A378981.P4277964600247594765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A285705 (A048673 (n + 1)).toNat - 1) (A252748 (n + 1))

end

end A378981.P4277964600247594765

namespace A378981

/-- `(A285705(A048673(n+1))-1)%A252748(n+1)` -/
def P4277964600247594765.Spec : Prop :=
  ∀ n, P4277964600247594765.a n = A378981 (n + 1)

end A378981

/-!
# A378982: a(n) = (A003961(n)-(1+sigma(n))) mod (A003961(n)-2*n), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1).

The programs for A378982, the canonical program `A378982.P16224066309314701461` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378982 has offset 1).

The definition of A378982 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A003961(n+1)-(1+A000203(n+1)))%(A003961(n+1)-2*(n+1))` (program `A378982.P16224066309314701461`, by `A378982.P16224066309314701461.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378982.P11886958031421636624

`(A286385(n+1)-1)%A252748(n+1)`
-/

namespace A378982.P11886958031421636624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A286385 (n + 1) - 1) (A252748 (n + 1))

end

end A378982.P11886958031421636624

namespace A378982

/-- `(A286385(n+1)-1)%A252748(n+1)` -/
def P11886958031421636624.Spec : Prop :=
  ∀ n, P11886958031421636624.a n = A378982 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11886958031421636624.correct : P11886958031421636624.Spec := by
  intro n
  simp only [A378982, Nat.add_sub_cancel, A378982.P11886958031421636624.a, A378982.P16224066309314701461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A252748, A252748.P2216043875100614995.a, A286385, A286385.P7583078268767377745.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378982

/-! ## A378982.P16224066309314701461

`(A003961(n+1)-(1+A000203(n+1)))%(A003961(n+1)-2*(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A378982

/-- `(A003961(n+1)-(1+A000203(n+1)))%(A003961(n+1)-2*(n+1))` -/
def P16224066309314701461.Spec : Prop :=
  ∀ n, P16224066309314701461.a n = A378982 (n + 1)

theorem P16224066309314701461.correct : P16224066309314701461.Spec := by
  intro n
  simp only [A378982, Nat.add_sub_cancel]

end A378982

/-!
# A378983: Numbers k such that (A003961(k)-2*k) divides (A003961(k)-(1+sigma(k))), where A003961 is fully multiplicative with a(prime(i)) = prime(i+1), and sigma is the sum of divisors function.

The programs for A378983, the canonical program `A378983.P7472048348520994614` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378983 has offset 1).

The definition of A378983 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 549 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A378983.P7472048348520994614

`lt[A378982(n+1), 1]+1`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378983

/-- `lt[A378982(n+1), 1]+1` -/
def P7472048348520994614.Spec : Prop :=
  ∀ n, (P7472048348520994614.a n : ℤ) = A378983 (n + 1)

theorem P7472048348520994614.correct : P7472048348520994614.Spec := by
  intro n
  simp only [A378983, Nat.add_sub_cancel]

end A378983

/-!
# A378984: Squares in A378769.

The programs for A378984, there is no canonical definition to state claims against.
-/

/-! ## A378984.P1784419504091555173

`A378430(1+n)²`
-/

namespace A378984.P1784419504091555173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378430 (1 + n) ^ 2

end

end A378984.P1784419504091555173

/-! ## A378984.P10879202063505762683

`A378430(n+1)^2`
-/

namespace A378984.P10879202063505762683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378430 (n + 1) ^ 2

end

end A378984.P10879202063505762683

/-! ## A378984.P303858685914810539

`filter[A375055(n+1), A353625(#)]²`
-/

namespace A378984.P303858685914810539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375055 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353625 (f1 j).toNat = 1) n) ^ 2

end

end A378984.P303858685914810539

/-! ## A378984.P7056267652734472996

`∩[A036785(n+1), A375055(n+1)]²`
-/

namespace A378984.P7056267652734472996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375055 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378984.P7056267652734472996

/-! ## A378984.P12344886155051635548

`∩[A000977(n+1), A036785(n+1)]²`
-/

namespace A378984.P12344886155051635548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A378984.P12344886155051635548

/-! ## A378984.P16557190826869971047

`∩[A062320(n+1), A378769(n+1)]`
-/

namespace A378984.P16557190826869971047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062320 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378984.P16557190826869971047

/-! ## A378984.P1689539796951820460

`∩[A321070(n+1), A378769(n+1)]`
-/

namespace A378984.P1689539796951820460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321070 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378984.P1689539796951820460

/-! ## A378984.P15046000058758515699

`∩[A378769(n+1), A378900(n+1)]`
-/

namespace A378984.P15046000058758515699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378769 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378900 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378984.P15046000058758515699

/-! ## A378984.P15930673228445315678

`∩[A378769(n+1), A380857(n+1)]`
-/

namespace A378984.P15930673228445315678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378769 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380857 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378984.P15930673228445315678

/-! ## A378984.P9300916666102163967

`A000290(A378430(n+1))`
-/

namespace A378984.P9300916666102163967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A378430 (n + 1)).toNat

end

end A378984.P9300916666102163967

/-! ## A378984.P13265514097884106686

`∩[A378900(n+1), A395197(n+1)]`
-/

namespace A378984.P13265514097884106686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378900 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395197 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A378984.P13265514097884106686

/-!
# A378985: Number of iterations of x -> A003961(x) needed before the result is deficient, when starting from x = 2*n.

The programs for A378985, the canonical program `A378985.P6789501297804054790` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378985 has offset 1).

The definition of A378985 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A336835, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A378985.P6789501297804054790

`A336835(2*(n+1))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378985

/-- `A336835(2*(n+1))` -/
def P6789501297804054790.Spec : Prop :=
  ∀ n, P6789501297804054790.a n = A378985 (n + 1)

theorem P6789501297804054790.correct : P6789501297804054790.Spec := by
  intro n
  simp only [A378985, Nat.add_sub_cancel]

end A378985

/-! ## A378985.P13810026256772196089

`and(A015969(n+1), A104514(n+1))`
-/

namespace A378985.P13810026256772196089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A015969 (n + 1)) (A104514 (n + 1))

end

end A378985.P13810026256772196089

namespace A378985

/-- `and(A015969(n+1), A104514(n+1))` -/
def P13810026256772196089.Spec : Prop :=
  ∀ n, P13810026256772196089.a n = A378985 (n + 1)

end A378985

/-! ## A378985.P6214436310158416801

`and(A028372(n+1), A104514(n+1))`
-/

namespace A378985.P6214436310158416801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A028372 (n + 1)) (A104514 (n + 1))

end

end A378985.P6214436310158416801

namespace A378985

/-- `and(A028372(n+1), A104514(n+1))` -/
def P6214436310158416801.Spec : Prop :=
  ∀ n, P6214436310158416801.a n = A378985 (n + 1)

end A378985

/-! ## A378985.P8219118270669340163

`and(A104514(n+1), A273947(n+1))`
-/

namespace A378985.P8219118270669340163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A104514 (n + 1)) (A273947 (n + 1))

end

end A378985.P8219118270669340163

namespace A378985

/-- `and(A104514(n+1), A273947(n+1))` -/
def P8219118270669340163.Spec : Prop :=
  ∀ n, P8219118270669340163.a n = A378985 (n + 1)

end A378985

/-!
# A378986: a(n) = 2*phi(2*n) - 2*n, where phi is the Euler totient function.

The programs for A378986, the canonical program `A378986.P11070086807176810028` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378986 has offset 1).

The definition of A378986 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A000010(2*(n+1))-2*(n+1)` (program `A378986.P11070086807176810028`, by `A378986.P11070086807176810028.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378986.P5889504514043712042

`2*(A000010(2*(n+1))-(n+1))`
-/

namespace A378986.P5889504514043712042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000010 (2 * (n + 1)) - (n + 1 : ℤ))

end

end A378986.P5889504514043712042

namespace A378986

/-- `2*(A000010(2*(n+1))-(n+1))` -/
def P5889504514043712042.Spec : Prop :=
  ∀ n, P5889504514043712042.a n = A378986 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P5889504514043712042.correct : P5889504514043712042.Spec := by
  intro n
  simp only [A378986, Nat.add_sub_cancel, A378986.P5889504514043712042.a, A378986.P11070086807176810028.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A378986

/-! ## A378986.P11070086807176810028

`2*A000010(2*(n+1))-2*(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378986

/-- `2*A000010(2*(n+1))-2*(n+1)` -/
def P11070086807176810028.Spec : Prop :=
  ∀ n, P11070086807176810028.a n = A378986 (n + 1)

theorem P11070086807176810028.correct : P11070086807176810028.Spec := by
  intro n
  simp only [A378986, Nat.add_sub_cancel]

end A378986

/-! ## A378986.P11420822349675229161

`∑{d}[2*(n+1), A008683(#)*A033879(2*(n+1)/#)]`
-/

namespace A378986.P11420822349675229161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A033879 (SequenceMachineLib.roundAway ((2 * (n + 1) : ℚ) / (d : ℚ))).toNat

end

end A378986.P11420822349675229161

namespace A378986

/-- `∑{d}[2*(n+1), A008683(#)*A033879(2*(n+1)/#)]` -/
def P11420822349675229161.Spec : Prop :=
  ∀ n, P11420822349675229161.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P12797158148168921672

`A297114(2*(n+1))`
-/

namespace A378986.P12797158148168921672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297114 (2 * (n + 1))

end

end A378986.P12797158148168921672

namespace A378986

/-- `A297114(2*(n+1))` -/
def P12797158148168921672.Spec : Prop :=
  ∀ n, P12797158148168921672.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P3542827374024052154

`A083254(2*(n+1))`
-/

namespace A378986.P3542827374024052154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083254 (2 * (n + 1))

end

end A378986.P3542827374024052154

namespace A378986

/-- `A083254(2*(n+1))` -/
def P3542827374024052154.Spec : Prop :=
  ∀ n, P3542827374024052154.a n = A378986 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3542827374024052154.correct : P3542827374024052154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378986] [A378986.P3542827374024052154.a, A378986.P11070086807176810028.a] [A000010, A000010.P4673923239450215316.a, A083254, A083254.P7544960031424623367.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A378986

/-! ## A378986.P5506666328362070688

`2*(n+1-A053196(n+1))`
-/

namespace A378986.P5506666328362070688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) - A053196 (n + 1))

end

end A378986.P5506666328362070688

namespace A378986

/-- `2*(n+1-A053196(n+1))` -/
def P5506666328362070688.Spec : Prop :=
  ∀ n, P5506666328362070688.a n = A378986 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5506666328362070688.correct : P5506666328362070688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378986] [A378986.P5506666328362070688.a, A378986.P11070086807176810028.a] [A000010, A000010.P4673923239450215316.a, A053196, A053196.P5984243781687677578.a, A003557, A003557.P6364735403900941810.a, A051953, A051953.P11179276897610979764.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A378986

/-! ## A378986.P6929777570764261000

`2*(A062570(n+1)-(n+1))`
-/

namespace A378986.P6929777570764261000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A062570 (n + 1) - (n + 1 : ℤ))

end

end A378986.P6929777570764261000

namespace A378986

/-- `2*(A062570(n+1)-(n+1))` -/
def P6929777570764261000.Spec : Prop :=
  ∀ n, P6929777570764261000.a n = A378986 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6929777570764261000.correct : P6929777570764261000.Spec := by
  intro n
  simp only [A378986, Nat.add_sub_cancel, A378986.P6929777570764261000.a, A378986.P11070086807176810028.a, A000010, A000010.P4673923239450215316.a, A062570, A062570.P5428503589991079502.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378986

/-! ## A378986.P7102707593981778890

`1-A005408(A176095(n+1))`
-/

namespace A378986.P7102707593981778890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A005408 (A176095 (n + 1)).toNat

end

end A378986.P7102707593981778890

namespace A378986

/-- `1-A005408(A176095(n+1))` -/
def P7102707593981778890.Spec : Prop :=
  ∀ n, P7102707593981778890.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P15356670382478245395

`A113679(n)*A176095(n+1)`
-/

namespace A378986.P15356670382478245395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113679 n * A176095 (n + 1)

end

end A378986.P15356670382478245395

namespace A378986

/-- `A113679(n)*A176095(n+1)` -/
def P15356670382478245395.Spec : Prop :=
  ∀ n, P15356670382478245395.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P8502263819833992747

`A062570(n+1)-A053196(n+1)`
-/

namespace A378986.P8502263819833992747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062570 (n + 1) - A053196 (n + 1)

end

end A378986.P8502263819833992747

namespace A378986

/-- `A062570(n+1)-A053196(n+1)` -/
def P8502263819833992747.Spec : Prop :=
  ∀ n, P8502263819833992747.a n = A378986 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8502263819833992747.correct : P8502263819833992747.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378986] [A378986.P8502263819833992747.a, A378986.P11070086807176810028.a] [A000010, A000010.P4673923239450215316.a, A053196, A053196.P5984243781687677578.a, A062570, A062570.P5428503589991079502.a, A003557, A003557.P6364735403900941810.a, A051953, A051953.P11179276897610979764.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A378986

/-! ## A378986.P10085539277040457243

`A033879(2*(n+1))-A297159(2*(n+1))`
-/

namespace A378986.P10085539277040457243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (2 * (n + 1)) - A297159 (2 * (n + 1))

end

end A378986.P10085539277040457243

namespace A378986

/-- `A033879(2*(n+1))-A297159(2*(n+1))` -/
def P10085539277040457243.Spec : Prop :=
  ∀ n, P10085539277040457243.a n = A378986 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10085539277040457243.correct : P10085539277040457243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378986] [A378986.P10085539277040457243.a, A378986.P11070086807176810028.a] [A000010, A000010.P4673923239450215316.a, A033879, A033879.P5965131822542929609.a, A297159, A297159.P13683911670693545293.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A378986

/-! ## A378986.P15451757583530167257

`A117966(A297154(2*(n+1)))`
-/

namespace A378986.P15451757583530167257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 (A297154 (2 * (n + 1))).toNat

end

end A378986.P15451757583530167257

namespace A378986

/-- `A117966(A297154(2*(n+1)))` -/
def P15451757583530167257.Spec : Prop :=
  ∀ n, P15451757583530167257.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P12209559171377521543

`A005187(n+1)-A300244(2*(n+1))`
-/

namespace A378986.P12209559171377521543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (n + 1) - A300244 (2 * (n + 1))

end

end A378986.P12209559171377521543

namespace A378986

/-- `A005187(n+1)-A300244(2*(n+1))` -/
def P12209559171377521543.Spec : Prop :=
  ∀ n, P12209559171377521543.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P5327290680218012855

`A065620(A297153(2*(n+1)))`
-/

namespace A378986.P5327290680218012855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065620 (A297153 (2 * (n + 1))).toNat

end

end A378986.P5327290680218012855

namespace A378986

/-- `A065620(A297153(2*(n+1)))` -/
def P5327290680218012855.Spec : Prop :=
  ∀ n, P5327290680218012855.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P2992996033128061383

`A074057(2*(n+2))+1`
-/

namespace A378986.P2992996033128061383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074057 (2 * (n + 2)) + 1

end

end A378986.P2992996033128061383

namespace A378986

/-- `A074057(2*(n+2))+1` -/
def P2992996033128061383.Spec : Prop :=
  ∀ n, P2992996033128061383.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P9597385198516995176

`A140434(2*(n+1))-A005843(n+1)`
-/

namespace A378986.P9597385198516995176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140434 (2 * (n + 1)) - A005843 (n + 1)

end

end A378986.P9597385198516995176

namespace A378986

/-- `A140434(2*(n+1))-A005843(n+1)` -/
def P9597385198516995176.Spec : Prop :=
  ∀ n, P9597385198516995176.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P7026725403243475281

`A114285(2*n+1)+A062570(2*(n+1))`
-/

namespace A378986.P7026725403243475281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114285 (2 * n + 1) + A062570 (2 * (n + 1))

end

end A378986.P7026725403243475281

namespace A378986

/-- `A114285(2*n+1)+A062570(2*(n+1))` -/
def P7026725403243475281.Spec : Prop :=
  ∀ n, P7026725403243475281.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P11445534750631064920

`A079530(2*(n+1))-A079532(2*(n+1))`
-/

namespace A378986.P11445534750631064920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079530 (2 * (n + 1)) - A079532 (2 * (n + 1))

end

end A378986.P11445534750631064920

namespace A378986

/-- `A079530(2*(n+1))-A079532(2*(n+1))` -/
def P11445534750631064920.Spec : Prop :=
  ∀ n, P11445534750631064920.a n = A378986 (n + 1)

end A378986

/-! ## A378986.P17026166683249983722

`A179179(2*(n+1))-A057860(2*(n+1))`
-/

namespace A378986.P17026166683249983722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179179 (2 * (n + 1)) - A057860 (2 * (n + 1))

end

end A378986.P17026166683249983722

namespace A378986

/-- `A179179(2*(n+1))-A057860(2*(n+1))` -/
def P17026166683249983722.Spec : Prop :=
  ∀ n, P17026166683249983722.a n = A378986 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17026166683249983722.correct : P17026166683249983722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378986] [A378986.P17026166683249983722.a, A378986.P11070086807176810028.a] [A000010, A000010.P4673923239450215316.a, A057860, A057860.P15781516878484293447.a, A179179, A179179.P432816049346132752.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A003557, A003557.P6364735403900941810.a, A051953, A051953.P11179276897610979764.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A378986

/-! ## A378986.P3678653256195151349

`A209187(2*(n+1))-A051612(2*(n+1))`
-/

namespace A378986.P3678653256195151349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209187 (2 * (n + 1)) - A051612 (2 * (n + 1))

end

end A378986.P3678653256195151349

namespace A378986

/-- `A209187(2*(n+1))-A051612(2*(n+1))` -/
def P3678653256195151349.Spec : Prop :=
  ∀ n, P3678653256195151349.a n = A378986 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3678653256195151349.correct : P3678653256195151349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378986] [A378986.P3678653256195151349.a, A378986.P11070086807176810028.a] [A000010, A000010.P4673923239450215316.a, A051612, A051612.P4135239823752248514.a, A209187, A209187.P1822992089248699320.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A051953, A051953.P11179276897610979764.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A378986

/-!
# A378987: Odd bisection of A083254, where A083254(n) = 2*phi(n)-n.

The programs for A378987, the canonical program `A378987.P6480789479262422065` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378987 has offset 1).

The definition of A378987 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378987.P4276105875796831509

`A337544(A064216(n+1))`
-/

namespace A378987.P4276105875796831509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337544 (A064216 (n + 1)).toNat

end

end A378987.P4276105875796831509

namespace A378987

/-- `A337544(A064216(n+1))` -/
def P4276105875796831509.Spec : Prop :=
  ∀ n, P4276105875796831509.a n = A378987 (n + 1)

end A378987

/-! ## A378987.P6480789479262422065

`A083254(2*n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A378987

/-- `A083254(2*n+1)` -/
def P6480789479262422065.Spec : Prop :=
  ∀ n, P6480789479262422065.a n = A378987 (n + 1)

theorem P6480789479262422065.correct : P6480789479262422065.Spec := by
  intro n
  simp only [A378987, Nat.add_sub_cancel]

end A378987

/-! ## A378987.P15861944693100487424

`A378986(Δ[n²])+2*n+1`
-/

namespace A378987.P15861944693100487424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378986 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + (2 * n + 1 : ℤ)

end

end A378987.P15861944693100487424

namespace A378987

/-- `A378986(Δ[n²])+2*n+1` -/
def P15861944693100487424.Spec : Prop :=
  ∀ n, P15861944693100487424.a n = A378987 (n + 1)

end A378987

/-! ## A378987.P7670661801042478766

`A378986(2*n+1)+n+1+n`
-/

namespace A378987.P7670661801042478766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378986 (2 * n + 1) + (n + 1 : ℤ) + (n : ℤ)

end

end A378987.P7670661801042478766

namespace A378987

/-- `A378986(2*n+1)+n+1+n` -/
def P7670661801042478766.Spec : Prop :=
  ∀ n, P7670661801042478766.a n = A378987 (n + 1)

end A378987

/-! ## A378987.P4702036953980466127

`2*(A000010(2*n+1)-(n+1))+1`
-/

namespace A378987.P4702036953980466127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000010 (2 * n + 1) - (n + 1 : ℤ)) + 1

end

end A378987.P4702036953980466127

namespace A378987

/-- `2*(A000010(2*n+1)-(n+1))+1` -/
def P4702036953980466127.Spec : Prop :=
  ∀ n, P4702036953980466127.a n = A378987 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4702036953980466127.correct : P4702036953980466127.Spec := by
  intro n
  simp only [A378987, Nat.add_sub_cancel, A378987.P4702036953980466127.a, A378987.P6480789479262422065.a, A000010, A000010.P4673923239450215316.a, A083254, A083254.P7544960031424623367.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378987

/-! ## A378987.P4048464398165100353

`2*A037225(n)-A005408(n)`
-/

namespace A378987.P4048464398165100353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A037225 n - A005408 n

end

end A378987.P4048464398165100353

namespace A378987

/-- `2*A037225(n)-A005408(n)` -/
def P4048464398165100353.Spec : Prop :=
  ∀ n, P4048464398165100353.a n = A378987 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4048464398165100353.correct : P4048464398165100353.Spec := by
  intro n
  simp only [A378987, Nat.add_sub_cancel, A378987.P4048464398165100353.a, A378987.P6480789479262422065.a, A005408, A005408.P17437947328870227736.a, A037225, A037225.P9328900896830613636.a, A083254, A083254.P7544960031424623367.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378987

/-! ## A378987.P3629937261759891642

`A000010(A017113(n))-(2*n+1)`
-/

namespace A378987.P3629937261759891642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A017113 n).toNat - (2 * n + 1 : ℤ)

end

end A378987.P3629937261759891642

namespace A378987

/-- `A000010(A017113(n))-(2*n+1)` -/
def P3629937261759891642.Spec : Prop :=
  ∀ n, P3629937261759891642.a n = A378987 (n + 1)

end A378987

/-! ## A378987.P15075160616078611150

`A117966(A297154(2*n+1))`
-/

namespace A378987.P15075160616078611150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 (A297154 (2 * n + 1)).toNat

end

end A378987.P15075160616078611150

namespace A378987

/-- `A117966(A297154(2*n+1))` -/
def P15075160616078611150.Spec : Prop :=
  ∀ n, P15075160616078611150.a n = A378987 (n + 1)

end A378987

/-! ## A378987.P16358295713937601747

`A037225(n)-A176095(2*n+1)`
-/

namespace A378987.P16358295713937601747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037225 n - A176095 (2 * n + 1)

end

end A378987.P16358295713937601747

namespace A378987

/-- `A037225(n)-A176095(2*n+1)` -/
def P16358295713937601747.Spec : Prop :=
  ∀ n, P16358295713937601747.a n = A378987 (n + 1)

end A378987

/-! ## A378987.P4574324496433075060

`A297116(n+1)+A297114(2*n+1)`
-/

namespace A378987.P4574324496433075060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297116 (n + 1) + A297114 (2 * n + 1)

end

end A378987.P4574324496433075060

namespace A378987

/-- `A297116(n+1)+A297114(2*n+1)` -/
def P4574324496433075060.Spec : Prop :=
  ∀ n, P4574324496433075060.a n = A378987 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4574324496433075060.correct : P4574324496433075060.Spec := by
  intro n
  simp only [A378987, Nat.add_sub_cancel, A378987.P4574324496433075060.a, A378987.P6480789479262422065.a, A083254, A083254.P7544960031424623367.a, A297114, A297114.P2765220314566008295.a, A297116, A297116.P10389749861646648007.a, A000010, A000010.P4673923239450215316.a, A297111, A297111.P12742756148251447558.f1, A297111.P12742756148251447558.a, A297115, A297115.P17041612972225485539.a, A003557, A003557.P6364735403900941810.a, A005187, A005187.P3874015513960485494.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378987

/-! ## A378987.P10883037177346867693

`A297115(2*n+1)+A297114(2*n+1)`
-/

namespace A378987.P10883037177346867693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297115 (2 * n + 1) + A297114 (2 * n + 1)

end

end A378987.P10883037177346867693

namespace A378987

/-- `A297115(2*n+1)+A297114(2*n+1)` -/
def P10883037177346867693.Spec : Prop :=
  ∀ n, P10883037177346867693.a n = A378987 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10883037177346867693.correct : P10883037177346867693.Spec := by
  intro n
  simp only [A378987, Nat.add_sub_cancel, A378987.P10883037177346867693.a, A378987.P6480789479262422065.a, A083254, A083254.P7544960031424623367.a, A297114, A297114.P2765220314566008295.a, A297115, A297115.P17041612972225485539.a, A000010, A000010.P4673923239450215316.a, A297111, A297111.P12742756148251447558.f1, A297111.P12742756148251447558.a, A003557, A003557.P6364735403900941810.a, A005187, A005187.P3874015513960485494.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378987

/-! ## A378987.P4603048449738521110

`1+A074057(2*n+3)`
-/

namespace A378987.P4603048449738521110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A074057 (2 * n + 3)

end

end A378987.P4603048449738521110

namespace A378987

/-- `1+A074057(2*n+3)` -/
def P4603048449738521110.Spec : Prop :=
  ∀ n, P4603048449738521110.a n = A378987 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4603048449738521110.correct : P4603048449738521110.Spec := by
  intro n
  simp only [A378987, Nat.add_sub_cancel, A378987.P4603048449738521110.a, A378987.P6480789479262422065.a, A074057, A074057.P5713316463646011208.a, A083254, A083254.P7544960031424623367.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378987

/-! ## A378987.P208239290095529126

`A074057(n+3+n)+1`
-/

namespace A378987.P208239290095529126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074057 (n + 3 + n) + 1

end

end A378987.P208239290095529126

namespace A378987

/-- `A074057(n+3+n)+1` -/
def P208239290095529126.Spec : Prop :=
  ∀ n, P208239290095529126.a n = A378987 (n + 1)

end A378987

/-! ## A378987.P13483974320380296335

`filter[A083254(n+1), gcd(2, #)]`
-/

namespace A378987.P13483974320380296335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.gcd 2 (f1 j) = 1) n)

end

end A378987.P13483974320380296335

namespace A378987

/-- `filter[A083254(n+1), gcd(2, #)]` -/
def P13483974320380296335.Spec : Prop :=
  ∀ n, P13483974320380296335.a n = A378987 (n + 1)

end A378987

/-! ## A378987.P2186833841146561565

`filter[A083254(1+n), and(1, #)]`
-/

namespace A378987.P2186833841146561565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083254 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.land 1 (f1 j) = 1) n)

end

end A378987.P2186833841146561565

namespace A378987

/-- `filter[A083254(1+n), and(1, #)]` -/
def P2186833841146561565.Spec : Prop :=
  ∀ n, P2186833841146561565.a n = A378987 (n + 1)

end A378987

/-! ## A378987.P14767226416391986645

`A037225(n)-A051953(2*n+1)`
-/

namespace A378987.P14767226416391986645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037225 n - A051953 (2 * n + 1)

end

end A378987.P14767226416391986645

namespace A378987

/-- `A037225(n)-A051953(2*n+1)` -/
def P14767226416391986645.Spec : Prop :=
  ∀ n, P14767226416391986645.a n = A378987 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14767226416391986645.correct : P14767226416391986645.Spec := by
  intro n
  simp only [A378987, Nat.add_sub_cancel, A378987.P14767226416391986645.a, A378987.P6480789479262422065.a, A037225, A037225.P9328900896830613636.a, A051953, A051953.P11179276897610979764.a, A083254, A083254.P7544960031424623367.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378987

/-! ## A378987.P9907922332017199333

`A000010(2*n+1)-A051953(2*n+1)`
-/

namespace A378987.P9907922332017199333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 * n + 1) - A051953 (2 * n + 1)

end

end A378987.P9907922332017199333

namespace A378987

/-- `A000010(2*n+1)-A051953(2*n+1)` -/
def P9907922332017199333.Spec : Prop :=
  ∀ n, P9907922332017199333.a n = A378987 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9907922332017199333.correct : P9907922332017199333.Spec := by
  intro n
  simp only [A378987, Nat.add_sub_cancel, A378987.P9907922332017199333.a, A378987.P6480789479262422065.a, A000010, A000010.P4673923239450215316.a, A051953, A051953.P11179276897610979764.a, A083254, A083254.P7544960031424623367.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378987

/-! ## A378987.P14105755318027619722

`A079530(2*n+1)-A079532(2*n+1)`
-/

namespace A378987.P14105755318027619722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079530 (2 * n + 1) - A079532 (2 * n + 1)

end

end A378987.P14105755318027619722

namespace A378987

/-- `A079530(2*n+1)-A079532(2*n+1)` -/
def P14105755318027619722.Spec : Prop :=
  ∀ n, P14105755318027619722.a n = A378987 (n + 1)

end A378987

/-! ## A378987.P6525889149170572225

`A179179(2*n+1)-A057860(2*n+1)`
-/

namespace A378987.P6525889149170572225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179179 (2 * n + 1) - A057860 (2 * n + 1)

end

end A378987.P6525889149170572225

namespace A378987

/-- `A179179(2*n+1)-A057860(2*n+1)` -/
def P6525889149170572225.Spec : Prop :=
  ∀ n, P6525889149170572225.a n = A378987 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6525889149170572225.correct : P6525889149170572225.Spec := by
  intro n
  simp only [A378987, Nat.add_sub_cancel, A378987.P6525889149170572225.a, A378987.P6480789479262422065.a, A057860, A057860.P15781516878484293447.a, A083254, A083254.P7544960031424623367.a, A179179, A179179.P432816049346132752.a, A000010, A000010.P4673923239450215316.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A051953, A051953.P11179276897610979764.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378987

/-! ## A378987.P5605209080017831266

`A065620(A297153(2*n+1))`
-/

namespace A378987.P5605209080017831266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065620 (A297153 (2 * n + 1)).toNat

end

end A378987.P5605209080017831266

namespace A378987

/-- `A065620(A297153(2*n+1))` -/
def P5605209080017831266.Spec : Prop :=
  ∀ n, P5605209080017831266.a n = A378987 (n + 1)

end A378987

/-!
# A378988: a(n) = 2*n XOR 1+sigma(n), where XOR is bitwise-xor, A003987.

The programs for A378988, the canonical program `A378988.P157898391695695422` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378988 has offset 1).

The definition of A378988 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378988.P157898391695695422

`xor(n+1+n+1, 1+A000203(n+1))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378988

/-- `xor(n+1+n+1, 1+A000203(n+1))` -/
def P157898391695695422.Spec : Prop :=
  ∀ n, P157898391695695422.a n = A378988 (n + 1)

theorem P157898391695695422.correct : P157898391695695422.Spec := by
  intro n
  simp only [A378988, Nat.add_sub_cancel]

end A378988

/-! ## A378988.P12986270169012756258

`xor(1+∑{d}[1+n, #], 2*(n+1))`
-/

namespace A378988.P12986270169012756258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (1 + ∑ d ∈ Nat.divisors (f1 n), d) (2 * (n + 1))

end

end A378988.P12986270169012756258

namespace A378988

/-- `xor(1+∑{d}[1+n, #], 2*(n+1))` -/
def P12986270169012756258.Spec : Prop :=
  ∀ n, (P12986270169012756258.a n : ℤ) = A378988 (n + 1)

end A378988

/-! ## A378988.P15067451073624525262

`xor(2*(n+1), A088580(n+1))`
-/

namespace A378988.P15067451073624525262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * (n + 1) : ℤ) (A088580 (n + 1))

end

end A378988.P15067451073624525262

namespace A378988

/-- `xor(2*(n+1), A088580(n+1))` -/
def P15067451073624525262.Spec : Prop :=
  ∀ n, P15067451073624525262.a n = A378988 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15067451073624525262.correct : P15067451073624525262.Spec := by
  intro n
  simp only [A378988, Nat.add_sub_cancel, A378988.P15067451073624525262.a, A378988.P157898391695695422.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A088580, A088580.P3089093194242277422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378988

/-! ## A378988.P7127148589942978431

`xor(Δ[A160664(n)]+1, 2*(n+1))`
-/

namespace A378988.P7127148589942978431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (n + 1) - f1 n + 1) (2 * (n + 1) : ℤ)

end

end A378988.P7127148589942978431

namespace A378988

/-- `xor(Δ[A160664(n)]+1, 2*(n+1))` -/
def P7127148589942978431.Spec : Prop :=
  ∀ n, P7127148589942978431.a n = A378988 (n + 1)

end A378988

/-! ## A378988.P12888874114230853371

`xor(1+A000203(n+1), 2*(n+1))`
-/

namespace A378988.P12888874114230853371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (1 + A000203 (n + 1)) (2 * (n + 1) : ℤ)

end

end A378988.P12888874114230853371

namespace A378988

/-- `xor(1+A000203(n+1), 2*(n+1))` -/
def P12888874114230853371.Spec : Prop :=
  ∀ n, P12888874114230853371.a n = A378988 (n + 1)

end A378988

/-! ## A378988.P11324765085835648142

`xor(A005408(n)+1, ∑{d}[n+1, #]+1)`
-/

namespace A378988.P11324765085835648142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A005408 n + 1) ((∑ d ∈ Nat.divisors (f1 n), d + 1 : ℕ) : ℤ)

end

end A378988.P11324765085835648142

namespace A378988

/-- `xor(A005408(n)+1, ∑{d}[n+1, #]+1)` -/
def P11324765085835648142.Spec : Prop :=
  ∀ n, P11324765085835648142.a n = A378988 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11324765085835648142.correct : P11324765085835648142.Spec := by
  intro n
  simp only [A378988, Nat.add_sub_cancel, A378988.P11324765085835648142.f1, A378988.P11324765085835648142.a, A378988.P157898391695695422.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A005408, A005408.P17437947328870227736.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378988

/-! ## A378988.P14775050265944725860

`xor(A088580(n+1), A317440(n+1))`
-/

namespace A378988.P14775050265944725860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A088580 (n + 1)) (A317440 (n + 1))

end

end A378988.P14775050265944725860

namespace A378988

/-- `xor(A088580(n+1), A317440(n+1))` -/
def P14775050265944725860.Spec : Prop :=
  ∀ n, P14775050265944725860.a n = A378988 (n + 1)

end A378988

/-!
# A378989: Dirichlet inverse of the Möbius transform of binary weight of n.

The programs for A378989, there is no canonical definition to state claims against.
-/

/-! ## A378989.P17364784736515591513

`∑{d}[n+1, A378990(#)]`
-/

namespace A378989.P17364784736515591513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A378990 d

end

end A378989.P17364784736515591513

/-! ## A378989.P15782186322285346511

`∑{d}[n+1, A323912(#)*A379107((n+1)/#)]`
-/

namespace A378989.P15782186322285346511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A323912 d * A379107 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378989.P15782186322285346511

/-! ## A378989.P18079036325333035971

`A111616(A000404(2*n+1))*A166698(n+1)`
-/

namespace A378989.P18079036325333035971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111616 (A000404 (2 * n + 1)).toNat * A166698 (n + 1)

end

end A378989.P18079036325333035971

/-! ## A378989.P271932519224394047

`A055642(A308546(n+2))-A263297(n+1)`
-/

namespace A378989.P271932519224394047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A308546 (n + 2)).toNat - A263297 (n + 1)

end

end A378989.P271932519224394047

/-! ## A378989.P3637563101222491951

`(and(1, n)-1)^∑{e}[n+1, #]*A133780(A010070(n+1))`
-/

namespace A378989.P3637563101222491951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 1 n : ℤ) - 1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) * A133780 (A010070 (n + 1)).toNat

end

end A378989.P3637563101222491951

/-!
# A378990: Dirichlet inverse of the binary weight of n (A000120).

The programs for A378990, there is no canonical definition to state claims against.
-/

/-! ## A378990.P2100709399505022507

`∑{d}[n+1, A008683(#)*A378989((n+1)/#)]`
-/

namespace A378990.P2100709399505022507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A378989 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378990.P2100709399505022507

/-! ## A378990.P2545145638136488188

`∑{d}[n+1, A323910(#)*A379107((n+1)/#)]`
-/

namespace A378990.P2545145638136488188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A323910 d * A379107 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378990.P2545145638136488188

/-! ## A378990.P10944831881166652685

`A001511(A001405(n))*A358839(n+1)`
-/

namespace A378990.P10944831881166652685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A001405 n).toNat * A358839 (n + 1)

end

end A378990.P10944831881166652685

/-! ## A378990.P13694819587303260881

`A332292(A000217(n))*A358839(n+1)`
-/

namespace A378990.P13694819587303260881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332292 (A000217 n).toNat * A358839 (n + 1)

end

end A378990.P13694819587303260881

/-!
# A378991: Dirichlet inverse of the Möbius transform of A005187, where A005187(n) = 2*n - (number of 1's in binary representation of n).

The programs for A378991, there is no canonical definition to state claims against.
-/

/-! ## A378991.P8870767644676907196

`∑{d}[n+1, A346237(#)]`
-/

namespace A378991.P8870767644676907196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A346237 d

end

end A378991.P8870767644676907196

/-! ## A378991.P17807056542250677040

`∑{d}[n+1, A055615(#)*A378757((n+1)/#)]`
-/

namespace A378991.P17807056542250677040
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A378757 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A378991.P17807056542250677040

/-!
# A378992: a(n) = A011371(n) - A048881(n); The exponent of the highest power of 2 dividing the n-th factorial minus the exponent of the highest power of 2 dividing n-th Catalan number.

The programs for A378992, the canonical program `A378992.P17019904258361970119` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378992 has offset 0).

The definition of A378992 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A011371(n)-A048881(n)` (program `A378992.P17019904258361970119`, by `A378992.P17019904258361970119.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378992.P2916502783241144509

`A050605(n-1)+a(n-1)` with `a(0)=0, a(1)=0`
-/

namespace A378992.P2916502783241144509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  A050605 (n - 1) + a (n - 1)

end

end A378992.P2916502783241144509

namespace A378992

/-- `A050605(n-1)+a(n-1)` -/
def P2916502783241144509.Spec : Prop :=
  ∀ n, P2916502783241144509.a n = A378992 n

end A378992

/-! ## A378992.P17019904258361970119

`A011371(n)-A048881(n)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378992

/-- `A011371(n)-A048881(n)` -/
def P17019904258361970119.Spec : Prop :=
  ∀ n, P17019904258361970119.a n = A378992 n

theorem P17019904258361970119.correct : P17019904258361970119.Spec := by
  intro n
  simp only [A378992]

end A378992

/-! ## A378992.P18101074060255326584

`1+n-A000120(n)-A000120(1+n)`
-/

namespace A378992.P18101074060255326584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((n : ℤ) - A000120 n - A000120 (1 + n))

end

end A378992.P18101074060255326584

namespace A378992

/-- `1+n-A000120(n)-A000120(1+n)` -/
def P18101074060255326584.Spec : Prop :=
  ∀ n, P18101074060255326584.a n = A378992 n

/-- Found by the tactic `unfold_references`. -/
theorem P18101074060255326584.correct : P18101074060255326584.Spec := by
  intro n
  simp only [A378992, Nat.add_sub_cancel, A378992.P18101074060255326584.a, A378992.P17019904258361970119.a, A000120, A000120.P2816527436160941581.a, A011371, A011371.P12398255777927387864.a, A048881, A048881.P16567064232951496228.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378992

/-! ## A378992.P1161235861182314341

`a(n-1)+val(∑[n], 2)` with `a(0)=0`
-/

namespace A378992.P1161235861182314341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A378992.P1161235861182314341

namespace A378992

/-- `a(n-1)+val(∑[n], 2)` -/
def P1161235861182314341.Spec : Prop :=
  ∀ n, (P1161235861182314341.a n : ℤ) = A378992 n

end A378992

/-! ## A378992.P7149085747182400560

`∑[A136480(n)-1]`
-/

namespace A378992.P7149085747182400560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136480 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378992.P7149085747182400560

namespace A378992

/-- `∑[A136480(n)-1]` -/
def P7149085747182400560.Spec : Prop :=
  ∀ n, P7149085747182400560.a n = A378992 n

end A378992

/-! ## A378992.P7439019206075495912

`∑[A050605(abs(1-n))]`
-/

namespace A378992.P7439019206075495912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050605 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378992.P7439019206075495912

namespace A378992

/-- `∑[A050605(abs(1-n))]` -/
def P7439019206075495912.Spec : Prop :=
  ∀ n, P7439019206075495912.a n = A378992 n

end A378992

/-! ## A378992.P9144046578056549409

`A283208(n)-A092391(n)`
-/

namespace A378992.P9144046578056549409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283208 n - A092391 n

end

end A378992.P9144046578056549409

namespace A378992

/-- `A283208(n)-A092391(n)` -/
def P9144046578056549409.Spec : Prop :=
  ∀ n, P9144046578056549409.a n = A378992 n

/-- Found by the tactic `unfold_references`. -/
theorem P9144046578056549409.correct : P9144046578056549409.Spec := by
  intro n
  simp only [A378992, Nat.add_sub_cancel, A378992.P9144046578056549409.a, A378992.P17019904258361970119.a, A011371, A011371.P12398255777927387864.a, A048881, A048881.P16567064232951496228.a, A092391, A092391.P1831081500129819331.a, A283208, A283208.P4144003533356594521.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378992

/-! ## A378992.P17398819249342521435

`∑[A001511(A065033(n))-1]`
-/

namespace A378992.P17398819249342521435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A065033 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378992.P17398819249342521435

namespace A378992

/-- `∑[A001511(A065033(n))-1]` -/
def P17398819249342521435.Spec : Prop :=
  ∀ n, P17398819249342521435.a n = A378992 n

end A378992

/-! ## A378992.P13906653573166851172

`∑[A050605(n)]-A050605(n)`
-/

namespace A378992.P13906653573166851172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A050605 n

end

end A378992.P13906653573166851172

namespace A378992

/-- `∑[A050605(n)]-A050605(n)` -/
def P13906653573166851172.Spec : Prop :=
  ∀ n, P13906653573166851172.a n = A378992 n

end A378992

/-! ## A378992.P5938033280335836072

`A011371(n+1)-A000120(n)`
-/

namespace A378992.P5938033280335836072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (n + 1) - A000120 n

end

end A378992.P5938033280335836072

namespace A378992

/-- `A011371(n+1)-A000120(n)` -/
def P5938033280335836072.Spec : Prop :=
  ∀ n, P5938033280335836072.a n = A378992 n

/-- Found by the tactic `unfold_references`. -/
theorem P5938033280335836072.correct : P5938033280335836072.Spec := by
  intro n
  simp only [A378992, Nat.add_sub_cancel, A378992.P5938033280335836072.a, A378992.P17019904258361970119.a, A000120, A000120.P2816527436160941581.a, A011371, A011371.P12398255777927387864.a, A048881, A048881.P16567064232951496228.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378992

/-! ## A378992.P12074277246493275801

`n-(A048881(n)+A000120(n))`
-/

namespace A378992.P12074277246493275801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A048881 n + A000120 n)

end

end A378992.P12074277246493275801

namespace A378992

/-- `n-(A048881(n)+A000120(n))` -/
def P12074277246493275801.Spec : Prop :=
  ∀ n, P12074277246493275801.a n = A378992 n

/-- Found by the tactic `unfold_references`. -/
theorem P12074277246493275801.correct : P12074277246493275801.Spec := by
  intro n
  simp only [A378992, Nat.add_sub_cancel, A378992.P12074277246493275801.a, A378992.P17019904258361970119.a, A000120, A000120.P2816527436160941581.a, A011371, A011371.P12398255777927387864.a, A048881, A048881.P16567064232951496228.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378992

/-! ## A378992.P13335414028209550067

`A011371(n+1)-log2(A001316(n))`
-/

namespace A378992.P13335414028209550067
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A011371 (n + 1) : ℝ) - Real.logb 2 (A001316 n : ℝ)

end

end A378992.P13335414028209550067

namespace A378992

/-- `A011371(n+1)-log2(A001316(n))` -/
def P13335414028209550067.Spec : Prop :=
  ∀ n, P13335414028209550067.a n = (A378992 n : ℝ)

end A378992

/-! ## A378992.P6732032947550651087

`∑[A007814(n+1)]-A000120(n)`
-/

namespace A378992.P6732032947550651087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000120 n

end

end A378992.P6732032947550651087

namespace A378992

/-- `∑[A007814(n+1)]-A000120(n)` -/
def P6732032947550651087.Spec : Prop :=
  ∀ n, P6732032947550651087.a n = A378992 n

end A378992

/-! ## A378992.P15283218931325517802

`A113474(n+1)-A063787(n+1)`
-/

namespace A378992.P15283218931325517802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113474 (n + 1) - A063787 (n + 1)

end

end A378992.P15283218931325517802

namespace A378992

/-- `A113474(n+1)-A063787(n+1)` -/
def P15283218931325517802.Spec : Prop :=
  ∀ n, P15283218931325517802.a n = A378992 n

end A378992

/-! ## A378992.P5025398175753431680

`A011371(n+1)+A073642(n)-A029931(n)`
-/

namespace A378992.P5025398175753431680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (n + 1) + (A073642 n - A029931 n)

end

end A378992.P5025398175753431680

namespace A378992

/-- `A011371(n+1)+A073642(n)-A029931(n)` -/
def P5025398175753431680.Spec : Prop :=
  ∀ n, P5025398175753431680.a n = A378992 n

end A378992

/-! ## A378992.P3937183074320527299

`A011371(n+1)+A272666(n)-A008588(n)`
-/

namespace A378992.P3937183074320527299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (n + 1) + (A272666 n - A008588 n)

end

end A378992.P3937183074320527299

namespace A378992

/-- `A011371(n+1)+A272666(n)-A008588(n)` -/
def P3937183074320527299.Spec : Prop :=
  ∀ n, P3937183074320527299.a n = A378992 n

/-- Found by the tactic `unfold_references`. -/
theorem P3937183074320527299.correct : P3937183074320527299.Spec := by
  intro n
  simp only [A378992, Nat.add_sub_cancel, A378992.P3937183074320527299.a, A378992.P17019904258361970119.a, A008588, A008588.P12386450284809463491.a, A011371, A011371.P12398255777927387864.a, A048881, A048881.P16567064232951496228.a, A272666, A272666.P12795134577239707157.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378992

/-! ## A378992.P18225601959778901093

`A011371(n+1)-A001222(A278222(n))`
-/

namespace A378992.P18225601959778901093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 (n + 1) - A001222 (A278222 n).toNat

end

end A378992.P18225601959778901093

namespace A378992

/-- `A011371(n+1)-A001222(A278222(n))` -/
def P18225601959778901093.Spec : Prop :=
  ∀ n, P18225601959778901093.a n = A378992 n

end A378992

/-! ## A378992.P6012631627142386272

`A113474(n+1)-A000120(2*n+1)`
-/

namespace A378992.P6012631627142386272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113474 (n + 1) - A000120 (2 * n + 1)

end

end A378992.P6012631627142386272

namespace A378992

/-- `A113474(n+1)-A000120(2*n+1)` -/
def P6012631627142386272.Spec : Prop :=
  ∀ n, P6012631627142386272.a n = A378992 n

end A378992

/-! ## A378992.P15403586423537318503

`∑[log2(gcd(2^n, ∑[n]))]`
-/

namespace A378992.P15403586423537318503
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd (2 ^ n) (∑ j ∈ Finset.range (n + 1), f2 j) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378992.P15403586423537318503

namespace A378992

/-- `∑[log2(gcd(2^n, ∑[n]))]` -/
def P15403586423537318503.Spec : Prop :=
  ∀ n, P15403586423537318503.a n = (A378992 n : ℝ)

end A378992

/-! ## A378992.P11805497984679264939

`∑[A007814(A302436(∑[n]))]`
-/

namespace A378992.P11805497984679264939
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A302436 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A378992.P11805497984679264939

namespace A378992

/-- `∑[A007814(A302436(∑[n]))]` -/
def P11805497984679264939.Spec : Prop :=
  ∀ n, P11805497984679264939.a n = A378992 n

end A378992

/-!
# A378993: a(n) = n - omega(n), where omega = A001221.

The programs for A378993, the canonical program `A378993.P12473165963195423861` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378993 has offset 1).

The definition of A378993 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1-A001221(n+1)` (program `A378993.P12473165963195423861`, by `A378993.P12473165963195423861.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378993.P12473165963195423861

`n+1-A001221(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378993

/-- `n+1-A001221(n+1)` -/
def P12473165963195423861.Spec : Prop :=
  ∀ n, P12473165963195423861.a n = A378993 (n + 1)

theorem P12473165963195423861.correct : P12473165963195423861.Spec := by
  intro n
  simp only [A378993, Nat.add_sub_cancel]

end A378993

/-! ## A378993.P9926323881866260532

`1-∑{p}[1+n, gcd(n, #)]+n`
-/

namespace A378993.P9926323881866260532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p : ℕ) : ℤ) + (n : ℤ)

end

end A378993.P9926323881866260532

namespace A378993

/-- `1-∑{p}[1+n, gcd(n, #)]+n` -/
def P9926323881866260532.Spec : Prop :=
  ∀ n, P9926323881866260532.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P17368728387140453688

`1-∑{e}[∏{p}[n+1, #], #]+n`
-/

namespace A378993.P17368728387140453688
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) + (n : ℤ)

end

end A378993.P17368728387140453688

namespace A378993

/-- `1-∑{e}[∏{p}[n+1, #], #]+n` -/
def P17368728387140453688.Spec : Prop :=
  ∀ n, P17368728387140453688.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P9389045566035597412

`∑{p}[n+1, or(#, -1)]+n+1`
-/

namespace A378993.P9389045566035597412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Int.lor (p : ℤ) (-1) + (n + 1 : ℤ)

end

end A378993.P9389045566035597412

namespace A378993

/-- `∑{p}[n+1, or(#, -1)]+n+1` -/
def P9389045566035597412.Spec : Prop :=
  ∀ n, P9389045566035597412.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P11998074682536936749

`∑{e}[n+1, or(#, -1)]+n+1`
-/

namespace A378993.P11998074682536936749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Int.lor (Nat.factorization (f1 n) p : ℤ) (-1) + (n + 1 : ℤ)

end

end A378993.P11998074682536936749

namespace A378993

/-- `∑{e}[n+1, or(#, -1)]+n+1` -/
def P11998074682536936749.Spec : Prop :=
  ∀ n, P11998074682536936749.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P1649679018844164718

`n+1-∑{p}[n+1, ceil(1/#)]`
-/

namespace A378993.P1649679018844164718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (p : ℚ)⌉

end

end A378993.P1649679018844164718

namespace A378993

/-- `n+1-∑{p}[n+1, ceil(1/#)]` -/
def P1649679018844164718.Spec : Prop :=
  ∀ n, P1649679018844164718.a n = A378993 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1649679018844164718.correct : P1649679018844164718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378993] [A378993.P1649679018844164718.f1, A378993.P1649679018844164718.a, A378993.P12473165963195423861.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a]

end A378993

/-! ## A378993.P1435226652619117544

`n+1-∑{e}[n+1, ceil(1/#)]`
-/

namespace A378993.P1435226652619117544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (Nat.factorization (f1 n) p : ℚ)⌉

end

end A378993.P1435226652619117544

namespace A378993

/-- `n+1-∑{e}[n+1, ceil(1/#)]` -/
def P1435226652619117544.Spec : Prop :=
  ∀ n, P1435226652619117544.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P7612782131913259054

`2-A083399(n+1)+n`
-/

namespace A378993.P7612782131913259054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A083399 (n + 1) + (n : ℤ)

end

end A378993.P7612782131913259054

namespace A378993

/-- `2-A083399(n+1)+n` -/
def P7612782131913259054.Spec : Prop :=
  ∀ n, P7612782131913259054.a n = A378993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7612782131913259054.correct : P7612782131913259054.Spec := by
  intro n
  simp only [A378993, Nat.add_sub_cancel, A378993.P7612782131913259054.a, A378993.P12473165963195423861.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A083399, A083399.P16148020281325742632.a, A000005, A000005.P16091521709108585461.a, A055212, A055212.P14412881054625885538.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A033273, A033273.P18420659424697249895.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378993

/-! ## A378993.P10208329711070766818

`or(1, n)-A005087(n+1)`
-/

namespace A378993.P10208329711070766818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) - A005087 (n + 1)

end

end A378993.P10208329711070766818

namespace A378993

/-- `or(1, n)-A005087(n+1)` -/
def P10208329711070766818.Spec : Prop :=
  ∀ n, P10208329711070766818.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P3136115595920111797

`2*(n+1)-A229109(n+1)`
-/

namespace A378993.P3136115595920111797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A229109 (n + 1)

end

end A378993.P3136115595920111797

namespace A378993

/-- `2*(n+1)-A229109(n+1)` -/
def P3136115595920111797.Spec : Prop :=
  ∀ n, P3136115595920111797.a n = A378993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3136115595920111797.correct : P3136115595920111797.Spec := by
  intro n
  simp only [A378993, Nat.add_sub_cancel, A378993.P3136115595920111797.a, A378993.P12473165963195423861.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A229109, A229109.P7396241872602068631.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378993

/-! ## A378993.P15653093484908919235

`n+1-A328260(n+1)/(n+1)`
-/

namespace A378993.P15653093484908919235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) - (A328260 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A378993.P15653093484908919235

namespace A378993

/-- `n+1-A328260(n+1)/(n+1)` -/
def P15653093484908919235.Spec : Prop :=
  ∀ n, P15653093484908919235.a n = (A378993 (n + 1) : ℚ)

end A378993

/-! ## A378993.P5024511887095110852

`A048272(A034444(n+1))+n`
-/

namespace A378993.P5024511887095110852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048272 (A034444 (n + 1)).toNat + (n : ℤ)

end

end A378993.P5024511887095110852

namespace A378993

/-- `A048272(A034444(n+1))+n` -/
def P5024511887095110852.Spec : Prop :=
  ∀ n, P5024511887095110852.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P4440426692444742084

`A351619(n+1)+A004442(n)`
-/

namespace A378993.P4440426692444742084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351619 (n + 1) + A004442 n

end

end A378993.P4440426692444742084

namespace A378993

/-- `A351619(n+1)+A004442(n)` -/
def P4440426692444742084.Spec : Prop :=
  ∀ n, P4440426692444742084.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P10162109878039310080

`A109613(n)-A005087(n+1)`
-/

namespace A378993.P10162109878039310080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n - A005087 (n + 1)

end

end A378993.P10162109878039310080

namespace A378993

/-- `A109613(n)-A005087(n+1)` -/
def P10162109878039310080.Spec : Prop :=
  ∀ n, P10162109878039310080.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P11068286137795187991

`A028310(n-A297155(n+1))`
-/

namespace A378993.P11068286137795187991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 ((n : ℤ) - A297155 (n + 1)).toNat

end

end A378993.P11068286137795187991

namespace A378993

/-- `A028310(n-A297155(n+1))` -/
def P11068286137795187991.Spec : Prop :=
  ∀ n, P11068286137795187991.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P12698259087406542955

`A317529(A034444(n+1)²)+n`
-/

namespace A378993.P12698259087406542955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317529 (A034444 (n + 1) ^ 2).toNat + (n : ℤ)

end

end A378993.P12698259087406542955

namespace A378993

/-- `A317529(A034444(n+1)²)+n` -/
def P12698259087406542955.Spec : Prop :=
  ∀ n, P12698259087406542955.a n = A378993 (n + 1)

end A378993

/-! ## A378993.P10613741532202432744

`A057860(n+1)+A000010(n+1)`
-/

namespace A378993.P10613741532202432744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057860 (n + 1) + A000010 (n + 1)

end

end A378993.P10613741532202432744

namespace A378993

/-- `A057860(n+1)+A000010(n+1)` -/
def P10613741532202432744.Spec : Prop :=
  ∀ n, P10613741532202432744.a n = A378993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10613741532202432744.correct : P10613741532202432744.Spec := by
  intro n
  simp only [A378993, Nat.add_sub_cancel, A378993.P10613741532202432744.a, A378993.P12473165963195423861.a, A000010, A000010.P4673923239450215316.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A057860, A057860.P15781516878484293447.a, A003557, A003557.P6364735403900941810.a, A051953, A051953.P11179276897610979764.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378993

/-! ## A378993.P8262202654650744510

`A049820(n+1)+A033273(n+1)`
-/

namespace A378993.P8262202654650744510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) + A033273 (n + 1)

end

end A378993.P8262202654650744510

namespace A378993

/-- `A049820(n+1)+A033273(n+1)` -/
def P8262202654650744510.Spec : Prop :=
  ∀ n, P8262202654650744510.a n = A378993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8262202654650744510.correct : P8262202654650744510.Spec := by
  intro n
  simp only [A378993, Nat.add_sub_cancel, A378993.P8262202654650744510.a, A378993.P12473165963195423861.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A033273, A033273.P18420659424697249895.a, A049820, A049820.P9428372222244335888.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378993

/-! ## A378993.P3407709440778739243

`A062298(n+1)+A048865(n+1)`
-/

namespace A378993.P3407709440778739243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062298 (n + 1) + A048865 (n + 1)

end

end A378993.P3407709440778739243

namespace A378993

/-- `A062298(n+1)+A048865(n+1)` -/
def P3407709440778739243.Spec : Prop :=
  ∀ n, P3407709440778739243.a n = A378993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3407709440778739243.correct : P3407709440778739243.Spec := by
  intro n
  simp only [A378993, Nat.add_sub_cancel, A378993.P3407709440778739243.a, A378993.P12473165963195423861.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A048865, A048865.P11145010694177444749.a, A062298, A062298.P8226643735375377344.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A378993

/-! ## A378993.P16177804618807818388

`A069345(n+1)+A046660(n+1)`
-/

namespace A378993.P16177804618807818388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069345 (n + 1) + A046660 (n + 1)

end

end A378993.P16177804618807818388

namespace A378993

/-- `A069345(n+1)+A046660(n+1)` -/
def P16177804618807818388.Spec : Prop :=
  ∀ n, P16177804618807818388.a n = A378993 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16177804618807818388.correct : P16177804618807818388.Spec := by
  intro n
  simp only [A378993, Nat.add_sub_cancel, A378993.P16177804618807818388.a, A378993.P12473165963195423861.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A046660, A046660.P3614759855976580945.a, A069345, A069345.P4010349656515474516.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378993

/-!
# A378994: a(n) = gcd(2*n, sigma(2*n)).

The programs for A378994, the canonical program `A378994.P13213573577854513567` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378994 has offset 1).

The definition of A378994 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(2*(n+1), A000203(2*(n+1)))` (program `A378994.P13213573577854513567`, by `A378994.P13213573577854513567.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A378994.P2751405793978072449

`2*(n+1)/A378996(n+1)`
-/

namespace A378994.P2751405793978072449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℚ) / (A378996 (n + 1) : ℚ)

end

end A378994.P2751405793978072449

namespace A378994

/-- `2*(n+1)/A378996(n+1)` -/
def P2751405793978072449.Spec : Prop :=
  ∀ n, P2751405793978072449.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P705301896041837271

`gcd(2*(n+1), A062731(n+1))`
-/

namespace A378994.P705301896041837271
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * (n + 1) : ℤ) (A062731 (n + 1))

end

end A378994.P705301896041837271

namespace A378994

/-- `gcd(2*(n+1), A062731(n+1))` -/
def P705301896041837271.Spec : Prop :=
  ∀ n, (P705301896041837271.a n : ℤ) = A378994 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P705301896041837271.correct : P705301896041837271.Spec := by
  intro n
  simp only [A378994, Nat.add_sub_cancel, A378994.P705301896041837271.a, A378994.P13213573577854513567.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A062731, A062731.P15391118010266102110.a, A054785, A054785.P16543829673478475701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378994

/-! ## A378994.P13213573577854513567

`gcd(2*(n+1), A000203(2*(n+1)))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A378994

/-- `gcd(2*(n+1), A000203(2*(n+1)))` -/
def P13213573577854513567.Spec : Prop :=
  ∀ n, (P13213573577854513567.a n : ℤ) = A378994 (n + 1)

theorem P13213573577854513567.correct : P13213573577854513567.Spec := by
  intro n
  simp only [A378994, Nat.add_sub_cancel]

end A378994

/-! ## A378994.P13243663238711510538

`A009194(2*(n+1))`
-/

namespace A378994.P13243663238711510538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009194 (2 * (n + 1))

end

end A378994.P13243663238711510538

namespace A378994

/-- `A009194(2*(n+1))` -/
def P13243663238711510538.Spec : Prop :=
  ∀ n, P13243663238711510538.a n = A378994 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13243663238711510538.correct : P13243663238711510538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378994] [A378994.P13243663238711510538.a, A378994.P13213573577854513567.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A009194, A009194.P14144043731484759061.a]

end A378994

/-! ## A378994.P10400732892156114970

`gcd(2*(1+n), ∑{d}[2*(1+n), #])`
-/

namespace A378994.P10400732892156114970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 * (1 + n)) (∑ d ∈ Nat.divisors (f1 n), d)

end

end A378994.P10400732892156114970

namespace A378994

/-- `gcd(2*(1+n), ∑{d}[2*(1+n), #])` -/
def P10400732892156114970.Spec : Prop :=
  ∀ n, (P10400732892156114970.a n : ℤ) = A378994 (n + 1)

end A378994

/-! ## A378994.P8077621921937179120

`gcd(A062731(n+1), A103517(n))`
-/

namespace A378994.P8077621921937179120
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A062731 (n + 1)) (A103517 n)

end

end A378994.P8077621921937179120

namespace A378994

/-- `gcd(A062731(n+1), A103517(n))` -/
def P8077621921937179120.Spec : Prop :=
  ∀ n, (P8077621921937179120.a n : ℤ) = A378994 (n + 1)

end A378994

/-! ## A378994.P4913090610924427637

`A062731(n+1)/A378995(n+1)`
-/

namespace A378994.P4913090610924427637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062731 (n + 1) : ℚ) / (A378995 (n + 1) : ℚ)

end

end A378994.P4913090610924427637

namespace A378994

/-- `A062731(n+1)/A378995(n+1)` -/
def P4913090610924427637.Spec : Prop :=
  ∀ n, P4913090610924427637.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P3252790867728404413

`gcd(A163300(n+1), A346878(n+1))`
-/

namespace A378994.P3252790867728404413
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A163300 (n + 1)) (A346878 (n + 1))

end

end A378994.P3252790867728404413

namespace A378994

/-- `gcd(A163300(n+1), A346878(n+1))` -/
def P3252790867728404413.Spec : Prop :=
  ∀ n, (P3252790867728404413.a n : ℤ) = A378994 (n + 1)

end A378994

/-! ## A378994.P13523788563602782184

`A388270(2*(n+1))/A000005(2*(n+1))`
-/

namespace A378994.P13523788563602782184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A388270 (2 * (n + 1)) : ℚ) / (A000005 (2 * (n + 1)) : ℚ)

end

end A378994.P13523788563602782184

namespace A378994

/-- `A388270(2*(n+1))/A000005(2*(n+1))` -/
def P13523788563602782184.Spec : Prop :=
  ∀ n, P13523788563602782184.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P1285602675735750487

`A324544(2*A250245(n+1))`
-/

namespace A378994.P1285602675735750487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324544 (2 * A250245 (n + 1)).toNat

end

end A378994.P1285602675735750487

namespace A378994

/-- `A324544(2*A250245(n+1))` -/
def P1285602675735750487.Spec : Prop :=
  ∀ n, P1285602675735750487.a n = A378994 (n + 1)

end A378994

/-! ## A378994.P3763874404300671117

`A000027(2*(n+1))/A017666(2*(n+1))`
-/

namespace A378994.P3763874404300671117
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (2 * (n + 1)) : ℚ) / (A017666 (2 * (n + 1)) : ℚ)

end

end A378994.P3763874404300671117

namespace A378994

/-- `A000027(2*(n+1))/A017666(2*(n+1))` -/
def P3763874404300671117.Spec : Prop :=
  ∀ n, P3763874404300671117.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P14248587414530812193

`A000203(2*(n+1))/A017665(2*(n+1))`
-/

namespace A378994.P14248587414530812193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (2 * (n + 1)) : ℚ) / (A017665 (2 * (n + 1)) : ℚ)

end

end A378994.P14248587414530812193

namespace A378994

/-- `A000203(2*(n+1))/A017665(2*(n+1))` -/
def P14248587414530812193.Spec : Prop :=
  ∀ n, P14248587414530812193.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P7222721988915124795

`A014681(2*n+1)/A017666(2*(n+1))`
-/

namespace A378994.P7222721988915124795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014681 (2 * n + 1) : ℚ) / (A017666 (2 * (n + 1)) : ℚ)

end

end A378994.P7222721988915124795

namespace A378994

/-- `A014681(2*n+1)/A017666(2*(n+1))` -/
def P7222721988915124795.Spec : Prop :=
  ∀ n, P7222721988915124795.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P15936080839447616364

`A020725(2*n+1)/A017666(2*(n+1))`
-/

namespace A378994.P15936080839447616364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020725 (2 * n + 1) : ℚ) / (A017666 (2 * (n + 1)) : ℚ)

end

end A378994.P15936080839447616364

namespace A378994

/-- `A020725(2*n+1)/A017666(2*(n+1))` -/
def P15936080839447616364.Spec : Prop :=
  ∀ n, P15936080839447616364.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P16390746374760814006

`A064987(2*(n+1))/A009242(2*(n+1))`
-/

namespace A378994.P16390746374760814006
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064987 (2 * (n + 1)) : ℚ) / (A009242 (2 * (n + 1)) : ℚ)

end

end A378994.P16390746374760814006

namespace A378994

/-- `A064987(2*(n+1))/A009242(2*(n+1))` -/
def P16390746374760814006.Spec : Prop :=
  ∀ n, P16390746374760814006.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P15782470317078194418

`A001065(2*(n+1))/A243473(2*(n+1))`
-/

namespace A378994.P15782470317078194418
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001065 (2 * (n + 1)) : ℚ) / (A243473 (2 * (n + 1)) : ℚ)

end

end A378994.P15782470317078194418

namespace A378994

/-- `A001065(2*(n+1))/A243473(2*(n+1))` -/
def P15782470317078194418.Spec : Prop :=
  ∀ n, P15782470317078194418.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P9450024655218170051

`A009242(2*(n+1))/A249670(2*(n+1))`
-/

namespace A378994.P9450024655218170051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009242 (2 * (n + 1)) : ℚ) / (A249670 (2 * (n + 1)) : ℚ)

end

end A378994.P9450024655218170051

namespace A378994

/-- `A009242(2*(n+1))/A249670(2*(n+1))` -/
def P9450024655218170051.Spec : Prop :=
  ∀ n, P9450024655218170051.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P12547817562539617349

`A249818(2*(n+1))/A017666(2*(n+1))`
-/

namespace A378994.P12547817562539617349
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249818 (2 * (n + 1)) : ℚ) / (A017666 (2 * (n + 1)) : ℚ)

end

end A378994.P12547817562539617349

namespace A378994

/-- `A249818(2*(n+1))/A017666(2*(n+1))` -/
def P12547817562539617349.Spec : Prop :=
  ∀ n, P12547817562539617349.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P14523000980386789856

`A401709(2*(n+1))/A401710(2*(n+1))`
-/

namespace A378994.P14523000980386789856
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A401709 (2 * (n + 1)) : ℚ) / (A401710 (2 * (n + 1)) : ℚ)

end

end A378994.P14523000980386789856

namespace A378994

/-- `A401709(2*(n+1))/A401710(2*(n+1))` -/
def P14523000980386789856.Spec : Prop :=
  ∀ n, P14523000980386789856.a n = (A378994 (n + 1) : ℚ)

end A378994

/-! ## A378994.P6302220681989772878

`gcd(A020725(2*n+1), A143348(2*(n+1)))`
-/

namespace A378994.P6302220681989772878
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A020725 (2 * n + 1)) (A143348 (2 * (n + 1)))

end

end A378994.P6302220681989772878

namespace A378994

/-- `gcd(A020725(2*n+1), A143348(2*(n+1)))` -/
def P6302220681989772878.Spec : Prop :=
  ∀ n, (P6302220681989772878.a n : ℤ) = A378994 (n + 1)

end A378994

/-!
# A378995: Numerator of sigma(2*n)/(2*n).

The programs for A378995, the canonical program `A378995.P10105459353425668716` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378995 has offset 1).

The definition of A378995 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378995.P10105459353425668716

`A062731(n+1)/A378994(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A378995

/-- `A062731(n+1)/A378994(n+1)` -/
def P10105459353425668716.Spec : Prop :=
  ∀ n, P10105459353425668716.a n = (A378995 (n + 1) : ℚ)

end A378995

/-! ## A378995.P6768699099205079346

`A017665(2*(n+1))`
-/

namespace A378995.P6768699099205079346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017665 (2 * (n + 1))

end

end A378995.P6768699099205079346

namespace A378995

/-- `A017665(2*(n+1))` -/
def P6768699099205079346.Spec : Prop :=
  ∀ n, P6768699099205079346.a n = A378995 (n + 1)

end A378995

/-! ## A378995.P7336345430943068519

`A062731(n+1)/gcd(A062731(n+1), A103517(n))`
-/

namespace A378995.P7336345430943068519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062731 (n + 1) : ℚ) / (Int.gcd (A062731 (n + 1)) (A103517 n) : ℚ)

end

end A378995.P7336345430943068519

namespace A378995

/-- `A062731(n+1)/gcd(A062731(n+1), A103517(n))` -/
def P7336345430943068519.Spec : Prop :=
  ∀ n, P7336345430943068519.a n = (A378995 (n + 1) : ℚ)

end A378995

/-! ## A378995.P10560964074481483616

`A062731(n+1)/A009194(2*(n+1))`
-/

namespace A378995.P10560964074481483616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062731 (n + 1) : ℚ) / (A009194 (2 * (n + 1)) : ℚ)

end

end A378995.P10560964074481483616

namespace A378995

/-- `A062731(n+1)/A009194(2*(n+1))` -/
def P10560964074481483616.Spec : Prop :=
  ∀ n, P10560964074481483616.a n = (A378995 (n + 1) : ℚ)

end A378995

/-! ## A378995.P15526287631015961237

`A243473(2*(n+1))+A017666(2*(n+1))`
-/

namespace A378995.P15526287631015961237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243473 (2 * (n + 1)) + A017666 (2 * (n + 1))

end

end A378995.P15526287631015961237

namespace A378995

/-- `A243473(2*(n+1))+A017666(2*(n+1))` -/
def P15526287631015961237.Spec : Prop :=
  ∀ n, P15526287631015961237.a n = A378995 (n + 1)

end A378995

/-! ## A378995.P4564421840282163602

`A401375(2*(n+1))*A401710(2*(n+1))`
-/

namespace A378995.P4564421840282163602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401375 (2 * (n + 1)) * A401710 (2 * (n + 1))

end

end A378995.P4564421840282163602

namespace A378995

/-- `A401375(2*(n+1))*A401710(2*(n+1))` -/
def P4564421840282163602.Spec : Prop :=
  ∀ n, P4564421840282163602.a n = A378995 (n + 1)

end A378995

/-! ## A378995.P5378273952143423426

`A009242(2*(n+1))/A000027(2*(n+1))`
-/

namespace A378995.P5378273952143423426
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009242 (2 * (n + 1)) : ℚ) / (A000027 (2 * (n + 1)) : ℚ)

end

end A378995.P5378273952143423426

namespace A378995

/-- `A009242(2*(n+1))/A000027(2*(n+1))` -/
def P5378273952143423426.Spec : Prop :=
  ∀ n, P5378273952143423426.a n = (A378995 (n + 1) : ℚ)

end A378995

/-! ## A378995.P112410364527080700

`A000203(2*(n+1))/A009194(2*(n+1))`
-/

namespace A378995.P112410364527080700
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (2 * (n + 1)) : ℚ) / (A009194 (2 * (n + 1)) : ℚ)

end

end A378995.P112410364527080700

namespace A378995

/-- `A000203(2*(n+1))/A009194(2*(n+1))` -/
def P112410364527080700.Spec : Prop :=
  ∀ n, P112410364527080700.a n = (A378995 (n + 1) : ℚ)

end A378995

/-! ## A378995.P18080639452144122581

`A249670(2*(n+1))/A017666(2*(n+1))`
-/

namespace A378995.P18080639452144122581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249670 (2 * (n + 1)) : ℚ) / (A017666 (2 * (n + 1)) : ℚ)

end

end A378995.P18080639452144122581

namespace A378995

/-- `A249670(2*(n+1))/A017666(2*(n+1))` -/
def P18080639452144122581.Spec : Prop :=
  ∀ n, P18080639452144122581.a n = (A378995 (n + 1) : ℚ)

end A378995

/-! ## A378995.P17400086432599489394

`A064840(2*(n+1))/A388270(2*(n+1))`
-/

namespace A378995.P17400086432599489394
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064840 (2 * (n + 1)) : ℚ) / (A388270 (2 * (n + 1)) : ℚ)

end

end A378995.P17400086432599489394

namespace A378995

/-- `A064840(2*(n+1))/A388270(2*(n+1))` -/
def P17400086432599489394.Spec : Prop :=
  ∀ n, P17400086432599489394.a n = (A378995 (n + 1) : ℚ)

end A378995

/-! ## A378995.P13332129604383460405

`A240923(2*(n+1))+A000203(A017666(2*(n+1)))`
-/

namespace A378995.P13332129604383460405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240923 (2 * (n + 1)) + A000203 (A017666 (2 * (n + 1))).toNat

end

end A378995.P13332129604383460405

namespace A378995

/-- `A240923(2*(n+1))+A000203(A017666(2*(n+1)))` -/
def P13332129604383460405.Spec : Prop :=
  ∀ n, P13332129604383460405.a n = A378995 (n + 1)

end A378995

/-! ## A378995.P605246557207442660

`A262610(A009242(2*(n+1))/A262610(2*(n+1)))`
-/

namespace A378995.P605246557207442660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262610 (SequenceMachineLib.roundAway ((A009242 (2 * (n + 1)) : ℚ) / (A262610 (2 * (n + 1)) : ℚ))).toNat

end

end A378995.P605246557207442660

namespace A378995

/-- `A262610(A009242(2*(n+1))/A262610(2*(n+1)))` -/
def P605246557207442660.Spec : Prop :=
  ∀ n, P605246557207442660.a n = A378995 (n + 1)

end A378995

/-! ## A378995.P17645342297150010127

`A341605(∑[n]+1)`
-/

namespace A378995.P17645342297150010127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341605 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A378995.P17645342297150010127

namespace A378995

/-- `A341605(∑[n]+1)` -/
def P17645342297150010127.Spec : Prop :=
  ∀ n, P17645342297150010127.a n = A378995 (n + 1)

end A378995

/-! ## A378995.P7946819938802742

`A388995(∑[n]+1)`
-/

namespace A378995.P7946819938802742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388995 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A378995.P7946819938802742

namespace A378995

/-- `A388995(∑[n]+1)` -/
def P7946819938802742.Spec : Prop :=
  ∀ n, P7946819938802742.a n = A378995 (n + 1)

end A378995

/-!
# A378996: Denominator of sigma(2*n)/(2*n).

The programs for A378996, the canonical program `A378996.P6732452737629520424` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378996 has offset 1).

The definition of A378996 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A017666, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A378996.P4385555956886537329

`2*(n+1)/A378994(n+1)`
-/

namespace A378996.P4385555956886537329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℚ) / (A378994 (n + 1) : ℚ)

end

end A378996.P4385555956886537329

namespace A378996

/-- `2*(n+1)/A378994(n+1)` -/
def P4385555956886537329.Spec : Prop :=
  ∀ n, P4385555956886537329.a n = (A378996 (n + 1) : ℚ)

end A378996

/-! ## A378996.P6732452737629520424

`A017666(2*(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A378996

/-- `A017666(2*(n+1))` -/
def P6732452737629520424.Spec : Prop :=
  ∀ n, P6732452737629520424.a n = A378996 (n + 1)

theorem P6732452737629520424.correct : P6732452737629520424.Spec := by
  intro n
  simp only [A378996, Nat.add_sub_cancel]

end A378996

/-! ## A378996.P7641337284170905920

`2*(1+n)/A378994(n+1)`
-/

namespace A378996.P7641337284170905920
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((1 + n : ℚ) / (A378994 (n + 1) : ℚ))

end

end A378996.P7641337284170905920

namespace A378996

/-- `2*(1+n)/A378994(n+1)` -/
def P7641337284170905920.Spec : Prop :=
  ∀ n, P7641337284170905920.a n = (A378996 (n + 1) : ℚ)

end A378996

/-! ## A378996.P15446054530169096742

`2*(n+1)/A009194(2*(n+1))`
-/

namespace A378996.P15446054530169096742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℚ) / (A009194 (2 * (n + 1)) : ℚ)

end

end A378996.P15446054530169096742

namespace A378996

/-- `2*(n+1)/A009194(2*(n+1))` -/
def P15446054530169096742.Spec : Prop :=
  ∀ n, P15446054530169096742.a n = (A378996 (n + 1) : ℚ)

end A378996

/-! ## A378996.P4458087940536030967

`A017665(2*(n+1))-A243473(2*(n+1))`
-/

namespace A378996.P4458087940536030967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017665 (2 * (n + 1)) - A243473 (2 * (n + 1))

end

end A378996.P4458087940536030967

namespace A378996

/-- `A017665(2*(n+1))-A243473(2*(n+1))` -/
def P4458087940536030967.Spec : Prop :=
  ∀ n, P4458087940536030967.a n = A378996 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4458087940536030967.correct : P4458087940536030967.Spec := by
  intro n
  simp only [A378996, Nat.add_sub_cancel, A378996.P4458087940536030967.a, A378996.P6732452737629520424.a, A017665, A017665.P10472874730912373225.a, A017666, A017666.P16572893466817104564.a, A243473, A243473.P145029483165858518.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A388283, A388283.P448465908817760903.a, A390582, A390582.P9712316944901875088.a, A009194, A009194.P14144043731484759061.a, A033879, A033879.P5965131822542929609.a, A033885, A033885.P621255430935931612.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A378996

/-! ## A378996.P3244886992850553141

`A009242(2*(n+1))/A000203(2*(n+1))`
-/

namespace A378996.P3244886992850553141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009242 (2 * (n + 1)) : ℚ) / (A000203 (2 * (n + 1)) : ℚ)

end

end A378996.P3244886992850553141

namespace A378996

/-- `A009242(2*(n+1))/A000203(2*(n+1))` -/
def P3244886992850553141.Spec : Prop :=
  ∀ n, P3244886992850553141.a n = (A378996 (n + 1) : ℚ)

end A378996

/-! ## A378996.P5431536863544848142

`A249670(2*(n+1))/A017665(2*(n+1))`
-/

namespace A378996.P5431536863544848142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249670 (2 * (n + 1)) : ℚ) / (A017665 (2 * (n + 1)) : ℚ)

end

end A378996.P5431536863544848142

namespace A378996

/-- `A249670(2*(n+1))/A017665(2*(n+1))` -/
def P5431536863544848142.Spec : Prop :=
  ∀ n, P5431536863544848142.a n = (A378996 (n + 1) : ℚ)

end A378996

/-! ## A378996.P7952081937143882481

`A038040(2*(n+1))/A388270(2*(n+1))`
-/

namespace A378996.P7952081937143882481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038040 (2 * (n + 1)) : ℚ) / (A388270 (2 * (n + 1)) : ℚ)

end

end A378996.P7952081937143882481

namespace A378996

/-- `A038040(2*(n+1))/A388270(2*(n+1))` -/
def P7952081937143882481.Spec : Prop :=
  ∀ n, P7952081937143882481.a n = (A378996 (n + 1) : ℚ)

end A378996

/-! ## A378996.P5213286119299300255

`A341606(∑[n]+1)`
-/

namespace A378996.P5213286119299300255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341606 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A378996.P5213286119299300255

namespace A378996

/-- `A341606(∑[n]+1)` -/
def P5213286119299300255.Spec : Prop :=
  ∀ n, P5213286119299300255.a n = A378996 (n + 1)

end A378996

/-! ## A378996.P13399531771611475398

`A388996(∑[n]+1)`
-/

namespace A378996.P13399531771611475398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388996 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A378996.P13399531771611475398

namespace A378996

/-- `A388996(∑[n]+1)` -/
def P13399531771611475398.Spec : Prop :=
  ∀ n, P13399531771611475398.a n = A378996 (n + 1)

end A378996

/-!
# A378997: Dirichlet inverse of A057723.

The programs for A378997, there is no canonical definition to state claims against.
-/

/-! ## A378997.P14536466904904018642

`∏{p}[n+1, -#]*A189023(floor(2^n/(n+1)))`
-/

namespace A378997.P14536466904904018642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ))) * A189023 ⌊(2 ^ n : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A378997.P14536466904904018642

/-! ## A378997.P17631543845554061366

`∏{p}[n+1, #]*A008836(A254440(n+1))`
-/

namespace A378997.P17631543845554061366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) * A008836 (A254440 (n + 1)).toNat

end

end A378997.P17631543845554061366

/-! ## A378997.P17265655032181557914

`sqrt(A078615(n+1))*A008836(A254440(n+1))`
-/

namespace A378997.P17265655032181557914
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A078615 (n + 1) : ℝ) * (A008836 (A254440 (n + 1)).toNat : ℝ)

end

end A378997.P17265655032181557914

/-! ## A378997.P3211089188755437714

`∏{p}[n+1, -#]*A099443(A334721(n+1))`
-/

namespace A378997.P3211089188755437714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ))) * A099443 (A334721 (n + 1)).toNat

end

end A378997.P3211089188755437714

/-! ## A378997.P14982058475421551772

`∏{p}[n+1, -#]*A285062(A242532(n+2))`
-/

namespace A378997.P14982058475421551772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ))) * A285062 (A242532 (n + 2)).toNat

end

end A378997.P14982058475421551772

/-!
# A378998: Number of trailing 1-bits in the binary representation of sigma(n).

The programs for A378998, the canonical program `A378998.P7086565219959481475` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378998 has offset 1).

The definition of A378998 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378998.P3607897480059720955

`val(A000203(n+1)+1, 2)`
-/

namespace A378998.P3607897480059720955
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000203 (n + 1) + 1).toNat 2

end

end A378998.P3607897480059720955

namespace A378998

/-- `val(A000203(n+1)+1, 2)` -/
def P3607897480059720955.Spec : Prop :=
  ∀ n, (P3607897480059720955.a n : ℤ) = A378998 (n + 1)

end A378998

/-! ## A378998.P7086565219959481475

`A007814(A088580(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A378998

/-- `A007814(A088580(n+1))` -/
def P7086565219959481475.Spec : Prop :=
  ∀ n, P7086565219959481475.a n = A378998 (n + 1)

theorem P7086565219959481475.correct : P7086565219959481475.Spec := by
  intro n
  simp only [A378998, Nat.add_sub_cancel]

end A378998

/-! ## A378998.P695276177371771650

`val(1+∑{d}[1+n, #], 2)`
-/

namespace A378998.P695276177371771650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + ∑ d ∈ Nat.divisors (f1 n), d) 2

end

end A378998.P695276177371771650

namespace A378998

/-- `val(1+∑{d}[1+n, #], 2)` -/
def P695276177371771650.Spec : Prop :=
  ∀ n, (P695276177371771650.a n : ℤ) = A378998 (n + 1)

end A378998

/-! ## A378998.P17035260764575521160

`val(A088580(1+n), 2)`
-/

namespace A378998.P17035260764575521160
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A088580 (1 + n)).toNat 2

end

end A378998.P17035260764575521160

namespace A378998

/-- `val(A088580(1+n), 2)` -/
def P17035260764575521160.Spec : Prop :=
  ∀ n, (P17035260764575521160.a n : ℤ) = A378998 (n + 1)

end A378998

/-! ## A378998.P9412488252269828437

`val(1+Δ[A160664(n)], 2)`
-/

namespace A378998.P9412488252269828437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + (f1 (n + 1) - f1 n)).toNat 2

end

end A378998.P9412488252269828437

namespace A378998

/-- `val(1+Δ[A160664(n)], 2)` -/
def P9412488252269828437.Spec : Prop :=
  ∀ n, (P9412488252269828437.a n : ℤ) = A378998 (n + 1)

end A378998

/-! ## A378998.P4969879201200477059

`val(A155085(n+1)-n, 2)`
-/

namespace A378998.P4969879201200477059
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A155085 (n + 1) - (n : ℤ)).toNat 2

end

end A378998.P4969879201200477059

namespace A378998

/-- `val(A155085(n+1)-n, 2)` -/
def P4969879201200477059.Spec : Prop :=
  ∀ n, (P4969879201200477059.a n : ℤ) = A378998 (n + 1)

end A378998

/-! ## A378998.P14029310170035784947

`A053866(n+1)*A337195(n+1)`
-/

namespace A378998.P14029310170035784947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053866 (n + 1) * A337195 (n + 1)

end

end A378998.P14029310170035784947

namespace A378998

/-- `A053866(n+1)*A337195(n+1)` -/
def P14029310170035784947.Spec : Prop :=
  ∀ n, P14029310170035784947.a n = A378998 (n + 1)

end A378998

/-! ## A378998.P2982005662194450263

`lcm(A143259(n+1), A337195(n+1))`
-/

namespace A378998.P2982005662194450263
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A143259 (n + 1)) (A337195 (n + 1))

end

end A378998.P2982005662194450263

namespace A378998

/-- `lcm(A143259(n+1), A337195(n+1))` -/
def P2982005662194450263.Spec : Prop :=
  ∀ n, (P2982005662194450263.a n : ℤ) = A378998 (n + 1)

end A378998

/-! ## A378998.P6660172891961750720

`and(1, A361147(n+1))*A337195(n+1)`
-/

namespace A378998.P6660172891961750720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A361147 (n + 1)) * A337195 (n + 1)

end

end A378998.P6660172891961750720

namespace A378998

/-- `and(1, A361147(n+1))*A337195(n+1)` -/
def P6660172891961750720.Spec : Prop :=
  ∀ n, P6660172891961750720.a n = A378998 (n + 1)

end A378998

/-! ## A378998.P1094480924780555506

`A006666(A088580(n+1)/A332459(n+1))`
-/

namespace A378998.P1094480924780555506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006666 (SequenceMachineLib.roundAway ((A088580 (n + 1) : ℚ) / (A332459 (n + 1) : ℚ))).toNat

end

end A378998.P1094480924780555506

namespace A378998

/-- `A006666(A088580(n+1)/A332459(n+1))` -/
def P1094480924780555506.Spec : Prop :=
  ∀ n, P1094480924780555506.a n = A378998 (n + 1)

end A378998

/-! ## A378998.P13417789591272201217

`A332454(n+1)-A006666(A332459(n+1))`
-/

namespace A378998.P13417789591272201217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332454 (n + 1) - A006666 (A332459 (n + 1)).toNat

end

end A378998.P13417789591272201217

namespace A378998

/-- `A332454(n+1)-A006666(A332459(n+1))` -/
def P13417789591272201217.Spec : Prop :=
  ∀ n, P13417789591272201217.a n = A378998 (n + 1)

end A378998

/-! ## A378998.P16222020548653840372

`A050605(A074400(n+1))`
-/

namespace A378998.P16222020548653840372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050605 (A074400 (n + 1)).toNat

end

end A378998.P16222020548653840372

namespace A378998

/-- `A050605(A074400(n+1))` -/
def P16222020548653840372.Spec : Prop :=
  ∀ n, P16222020548653840372.a n = A378998 (n + 1)

end A378998

/-!
# A378999: Number of trailing 1-bits in the binary representation of sigma(n^2).

The programs for A378999, the canonical program `A378999.P10244368131065604543` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A378999 has offset 1).

The definition of A378999 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A378999.P412194708240520091

`val(A000203((n+1)²)+1, 2)`
-/

namespace A378999.P412194708240520091
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000203 ((n + 1) ^ 2) + 1).toNat 2

end

end A378999.P412194708240520091

namespace A378999

/-- `val(A000203((n+1)²)+1, 2)` -/
def P412194708240520091.Spec : Prop :=
  ∀ n, (P412194708240520091.a n : ℤ) = A378999 (n + 1)

end A378999

/-! ## A378999.P10244368131065604543

`A378998(A000290(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A378999

/-- `A378998(A000290(n+1))` -/
def P10244368131065604543.Spec : Prop :=
  ∀ n, P10244368131065604543.a n = A378999 (n + 1)

theorem P10244368131065604543.correct : P10244368131065604543.Spec := by
  intro n
  simp only [A378999, Nat.add_sub_cancel]

end A378999

/-! ## A378999.P8391262281724942436

`A007814(1+A065764(n+1))`
-/

namespace A378999.P8391262281724942436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (1 + A065764 (n + 1)).toNat

end

end A378999.P8391262281724942436

namespace A378999

/-- `A007814(1+A065764(n+1))` -/
def P8391262281724942436.Spec : Prop :=
  ∀ n, P8391262281724942436.a n = A378999 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8391262281724942436.correct : P8391262281724942436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378999] [A378999.P8391262281724942436.a, A378999.P10244368131065604543.a] [A000290, A000290.P12206242496348924484.a, A007814, A007814.P13537437864234730737.a, A065764, A065764.P16236740945723656355.a, A378998, A378998.P7086565219959481475.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001511, A001511.P17146462531039486101.a, A088580, A088580.P3089093194242277422.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a]

end A378999

/-! ## A378999.P15014290133649538582

`val(1+∑{d}[(n+1)², #], 2)`
-/

namespace A378999.P15014290133649538582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + ∑ d ∈ Nat.divisors (f1 n), d) 2

end

end A378999.P15014290133649538582

namespace A378999

/-- `val(1+∑{d}[(n+1)², #], 2)` -/
def P15014290133649538582.Spec : Prop :=
  ∀ n, (P15014290133649538582.a n : ℤ) = A378999 (n + 1)

end A378999

/-! ## A378999.P12300161924963441181

`val(∑{d}[n+1+(n+1)*n, #]+1, 2)`
-/

namespace A378999.P12300161924963441181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + (n + 1) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∑ d ∈ Nat.divisors (f1 n), d + 1) 2

end

end A378999.P12300161924963441181

namespace A378999

/-- `val(∑{d}[n+1+(n+1)*n, #]+1, 2)` -/
def P12300161924963441181.Spec : Prop :=
  ∀ n, (P12300161924963441181.a n : ℤ) = A378999 (n + 1)

end A378999

/-! ## A378999.P8835132173489818481

`A378998((n+1)²)`
-/

namespace A378999.P8835132173489818481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378998 ((n + 1) ^ 2)

end

end A378999.P8835132173489818481

namespace A378999

/-- `A378998((n+1)²)` -/
def P8835132173489818481.Spec : Prop :=
  ∀ n, P8835132173489818481.a n = A378999 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8835132173489818481.correct : P8835132173489818481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A378999] [A378999.P8835132173489818481.a, A378999.P10244368131065604543.a] [A000290, A000290.P12206242496348924484.a, A378998, A378998.P7086565219959481475.a, A007814, A007814.P13537437864234730737.a, A088580, A088580.P3089093194242277422.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a]

end A378999

/-! ## A378999.P7771832128847666504

`A337195((n+1)²)`
-/

namespace A378999.P7771832128847666504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337195 ((n + 1) ^ 2)

end

end A378999.P7771832128847666504

namespace A378999

/-- `A337195((n+1)²)` -/
def P7771832128847666504.Spec : Prop :=
  ∀ n, P7771832128847666504.a n = A378999 (n + 1)

end A378999

/-! ## A378999.P17087558338865278304

`A050603(A065764(n+1))`
-/

namespace A378999.P17087558338865278304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050603 (A065764 (n + 1)).toNat

end

end A378999.P17087558338865278304

namespace A378999

/-- `A050603(A065764(n+1))` -/
def P17087558338865278304.Spec : Prop :=
  ∀ n, P17087558338865278304.a n = A378999 (n + 1)

end A378999

/-! ## A378999.P7142084656381944343

`A007814(A337194((n+1)²))`
-/

namespace A378999.P7142084656381944343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A337194 ((n + 1) ^ 2)).toNat

end

end A378999.P7142084656381944343

namespace A378999

/-- `A007814(A337194((n+1)²))` -/
def P7142084656381944343.Spec : Prop :=
  ∀ n, P7142084656381944343.a n = A378999 (n + 1)

end A378999

