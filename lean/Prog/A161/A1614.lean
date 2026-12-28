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
import Seq.B000.C015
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
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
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
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C010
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A161400: Positive integers that are palindromes (of even length) in binary, each made by concatenating two identical binary palindromes.

The programs for A161400, the canonical program `A161400.P17131858128479350872` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161400 has offset 1).

The definition of A161400 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 205 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161400.P4431672432278693477

`(A175920(A006995(n+2))+2)*A006995(n+2)`
-/

namespace A161400.P4431672432278693477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A175920 (A006995 (n + 2)).toNat + 2) * A006995 (n + 2)

end

end A161400.P4431672432278693477

namespace A161400

/-- `(A175920(A006995(n+2))+2)*A006995(n+2)` -/
def P4431672432278693477.Spec : Prop :=
  ∀ n, P4431672432278693477.a n = A161400 (n + 1)

end A161400

/-! ## A161400.P17131858128479350872

`A076877(A082662(n+1))*A175298(A082662(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A161400

/-- `A076877(A082662(n+1))*A175298(A082662(n+1))` -/
def P17131858128479350872.Spec : Prop :=
  ∀ n, P17131858128479350872.a n = A161400 (n + 1)

theorem P17131858128479350872.correct : P17131858128479350872.Spec := by
  intro n
  simp only [A161400, Nat.add_sub_cancel]

end A161400

/-! ## A161400.P11840137960132019490

`A020330(record[A265509(n)])`
-/

namespace A161400.P11840137960132019490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265509 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020330 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A161400.P11840137960132019490

namespace A161400

/-- `A020330(record[A265509(n)])` -/
def P11840137960132019490.Spec : Prop :=
  ∀ n, P11840137960132019490.a n = A161400 (n + 1)

end A161400

/-! ## A161400.P6156799051263068156

`A048701(A006995(n+2))`
-/

namespace A161400.P6156799051263068156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048701 (A006995 (n + 2)).toNat

end

end A161400.P6156799051263068156

namespace A161400

/-- `A048701(A006995(n+2))` -/
def P6156799051263068156.Spec : Prop :=
  ∀ n, P6156799051263068156.a n = A161400 (n + 1)

end A161400

/-! ## A161400.P11860621826786036621

`∩[A020330(n+1), A048701(n)]`
-/

namespace A161400.P11860621826786036621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048701 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161400.P11860621826786036621

namespace A161400

/-- `∩[A020330(n+1), A048701(n)]` -/
def P11860621826786036621.Spec : Prop :=
  ∀ n, (P11860621826786036621.a n : ℤ) = A161400 (n + 1)

end A161400

/-! ## A161400.P9930305805605041105

`∩[A020330(n+1), A373941(n+1)]`
-/

namespace A161400.P9930305805605041105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161400.P9930305805605041105

namespace A161400

/-- `∩[A020330(n+1), A373941(n+1)]` -/
def P9930305805605041105.Spec : Prop :=
  ∀ n, (P9930305805605041105.a n : ℤ) = A161400 (n + 1)

end A161400

/-! ## A161400.P907714001102035613

`∩[A020330(n+1), A306740(n+1)]`
-/

namespace A161400.P907714001102035613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306740 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161400.P907714001102035613

namespace A161400

/-- `∩[A020330(n+1), A306740(n+1)]` -/
def P907714001102035613.Spec : Prop :=
  ∀ n, (P907714001102035613.a n : ℤ) = A161400 (n + 1)

end A161400

/-! ## A161400.P18240061022539571051

`∩[A020330(n+1), A175544(n+1)]`
-/

namespace A161400.P18240061022539571051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161400.P18240061022539571051

namespace A161400

/-- `∩[A020330(n+1), A175544(n+1)]` -/
def P18240061022539571051.Spec : Prop :=
  ∀ n, (P18240061022539571051.a n : ℤ) = A161400 (n + 1)

end A161400

/-! ## A161400.P6020869419027523926

`∩[A006995(n+1), A020330(n+1)]`
-/

namespace A161400.P6020869419027523926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020330 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161400.P6020869419027523926

namespace A161400

/-- `∩[A006995(n+1), A020330(n+1)]` -/
def P6020869419027523926.Spec : Prop :=
  ∀ n, (P6020869419027523926.a n : ℤ) = A161400 (n + 1)

end A161400

/-! ## A161400.P11439955785045466446

`∩[A020330(n+1), A180204(n+1)]`
-/

namespace A161400.P11439955785045466446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180204 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161400.P11439955785045466446

namespace A161400

/-- `∩[A020330(n+1), A180204(n+1)]` -/
def P11439955785045466446.Spec : Prop :=
  ∀ n, (P11439955785045466446.a n : ℤ) = A161400 (n + 1)

end A161400

/-! ## A161400.P7332122107972278787

`∩[A175468(n+1), A175544(n+1)]`
-/

namespace A161400.P7332122107972278787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161400.P7332122107972278787

namespace A161400

/-- `∩[A175468(n+1), A175544(n+1)]` -/
def P7332122107972278787.Spec : Prop :=
  ∀ n, (P7332122107972278787.a n : ℤ) = A161400 (n + 1)

end A161400

/-! ## A161400.P985845800046017039

`∩[A175468(n+1), A373941(n+1)]`
-/

namespace A161400.P985845800046017039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373941 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161400.P985845800046017039

namespace A161400

/-- `∩[A175468(n+1), A373941(n+1)]` -/
def P985845800046017039.Spec : Prop :=
  ∀ n, (P985845800046017039.a n : ℤ) = A161400 (n + 1)

end A161400

/-!
# A161401: Numbers n such that the count of primes among the permutations of the digits of n is greater than 1.

The programs for A161401, there is no canonical definition to state claims against.
-/

/-! ## A161401.P16595297049830529102

`lt[1, A039999(1+n)]+1`
-/

namespace A161401.P16595297049830529102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A161401.P16595297049830529102

/-! ## A161401.P7092952375235451387

`lt[1, A039999(A028310(n))]`
-/

namespace A161401.P7092952375235451387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161401.P7092952375235451387

/-! ## A161401.P11908326645163505172

`A020725(lt[1, A039999(1+n)])`
-/

namespace A161401.P11908326645163505172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A161401.P11908326645163505172

/-! ## A161401.P16917258793822872734

`A222257(lt[1, A039999(1+n)])`
-/

namespace A161401.P16917258793822872734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222257 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A161401.P16917258793822872734

/-! ## A161401.P15115936308334171898

`eq[2, A178623(a(A039999(n)))]` with `a(0)=0, a(1)=0`
-/

namespace A161401.P15115936308334171898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  A178623 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161401.P15115936308334171898

/-! ## A161401.P12589232411640355347

`eq[2, A152669(a(A039999(n)))]` with `a(0)=3, a(1)=3`
-/

namespace A161401.P12589232411640355347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n f2 =>
  A152669 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161401.P12589232411640355347

/-! ## A161401.P4503162377441563

`eq[2, A065033(a(A039999(n)))]` with `a(0)=7, a(1)=8`
-/

namespace A161401.P4503162377441563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [7, 8] fun n f2 =>
  A065033 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161401.P4503162377441563

/-! ## A161401.P2934391391539497202

`eq[2, A000010(a(A039999(n)))]` with `a(0)=8, a(1)=8`
-/

namespace A161401.P2934391391539497202
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [8, 8] fun n f2 =>
  A000010 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161401.P2934391391539497202

/-! ## A161401.P861353915809960749

`eq[2, A000720(a(A039999(n)))]` with `a(0)=8, a(1)=8`
-/

namespace A161401.P861353915809960749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [8, 8] fun n f2 =>
  A000720 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161401.P861353915809960749

/-! ## A161401.P5620258605652104474

`eq[2, A003557(a(A039999(n)))]` with `a(0)=8, a(1)=8`
-/

namespace A161401.P5620258605652104474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [8, 8] fun n f2 =>
  A003557 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161401.P5620258605652104474

/-! ## A161401.P5588620746433803841

`lt[1, A039999(A233583(1+n))]`
-/

namespace A161401.P5588620746433803841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (A233583 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161401.P5588620746433803841

/-!
# A161402: Numbers having more than 2 primes among the permutations of their digits.

The programs for A161402, there is no canonical definition to state claims against.
-/

/-! ## A161402.P1711853494805476398

`lt[2, A039999(n+1)]+1`
-/

namespace A161402.P1711853494805476398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A161402.P1711853494805476398

/-! ## A161402.P18057296367441385568

`lt[2, A039999(A028310(n))]`
-/

namespace A161402.P18057296367441385568
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161402.P18057296367441385568

/-! ## A161402.P16183864440275866519

`A020725(lt[2, A039999(n+1)])`
-/

namespace A161402.P16183864440275866519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A161402.P16183864440275866519

/-! ## A161402.P2356758359747345872

`A222257(lt[2, A039999(n+1)])`
-/

namespace A161402.P2356758359747345872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222257 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A161402.P2356758359747345872

/-! ## A161402.P14703360515030862770

`eq[2, A152669(a(A039999(n)))]` with `a(0)=3, a(1)=3, a(2)=3`
-/

namespace A161402.P14703360515030862770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 3, 3] fun n f2 =>
  A152669 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161402.P14703360515030862770

/-! ## A161402.P16215459398141036778

`eq[2, A000010(a(A039999(n)))]` with `a(0)=5, a(1)=5, a(2)=8`
-/

namespace A161402.P16215459398141036778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [5, 5, 8] fun n f2 =>
  A000010 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161402.P16215459398141036778

/-! ## A161402.P211205820725278704

`eq[2, A178623(a(A039999(n)))]` with `a(0)=4, a(1)=7, a(2)=8`
-/

namespace A161402.P211205820725278704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 7, 8] fun n f2 =>
  A178623 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161402.P211205820725278704

/-! ## A161402.P1569811806505104984

`eq[2, A065033(a(A039999(n)))]` with `a(0)=5, a(1)=7, a(2)=8`
-/

namespace A161402.P1569811806505104984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [5, 7, 8] fun n f2 =>
  A065033 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161402.P1569811806505104984

/-! ## A161402.P8555074926549483644

`eq[2, A000720(a(A039999(n)))]` with `a(0)=5, a(1)=8, a(2)=8`
-/

namespace A161402.P8555074926549483644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [5, 8, 8] fun n f2 =>
  A000720 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161402.P8555074926549483644

/-! ## A161402.P10824118491457925584

`eq[2, A086161(a(A039999(n)))]` with `a(0)=5, a(1)=8, a(2)=8`
-/

namespace A161402.P10824118491457925584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [5, 8, 8] fun n f2 =>
  A086161 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161402.P10824118491457925584

/-!
# A161403: Numbers n such that the count of primes among the permutations of the digits of n is greater than 3.

The programs for A161403, there is no canonical definition to state claims against.
-/

/-! ## A161403.P8645293959710375222

`lt[3, A039999(A028310(n))]`
-/

namespace A161403.P8645293959710375222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A161403.P8645293959710375222

/-! ## A161403.P7023678833285377188

`A020725(lt[3, A039999(n+1)])`
-/

namespace A161403.P7023678833285377188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A161403.P7023678833285377188

/-! ## A161403.P18374038397591415216

`A222257(lt[3, A039999(n+1)])`
-/

namespace A161403.P18374038397591415216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222257 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A161403.P18374038397591415216

/-! ## A161403.P10544322790532348549

`eq[2, A178623(a(A039999(n)))]` with `a(0)=0, a(1)=0, a(2)=7, a(3)=8`
-/

namespace A161403.P10544322790532348549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 7, 8] fun n f2 =>
  A178623 (f2 (A039999 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161403.P10544322790532348549

/-! ## A161403.P11287378082270343504

`eq[4, A039999(A233583(n+1))]`
-/

namespace A161403.P11287378082270343504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161403.P11287378082270343504

/-!
# A161404: Numbers having more than 7 primes among the permutations of their digits.

The programs for A161404, there is no canonical definition to state claims against.
-/

/-! ## A161404.P9126329055068335371

`A222257(lt[7, A039999(n+1)])`
-/

namespace A161404.P9126329055068335371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222257 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A161404.P9126329055068335371

/-!
# A161407: Number of partitions of n^2 into parts smaller than n.

The programs for A161407, there is no canonical definition to state claims against.
-/

/-! ## A161407.P14003854355429399784

`A316353((1+abs(1-n))²)`
-/

namespace A161407.P14003854355429399784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316353 ((1 + |1 - (n : ℤ)|) ^ 2).toNat

end

end A161407.P14003854355429399784

/-! ## A161407.P7132860205777842682

`A316353(A253909(n))+A000007(n)`
-/

namespace A161407.P7132860205777842682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316353 (A253909 n).toNat + A000007 n

end

end A161407.P7132860205777842682

/-! ## A161407.P5415217863721859465

`A054977(n)-(1-A316353(A253909(n)))`
-/

namespace A161407.P5415217863721859465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n - (1 - A316353 (A253909 n).toNat)

end

end A161407.P5415217863721859465

/-! ## A161407.P16747152037391796434

`1-(A057427(n)-A316353(A253909(n)))`
-/

namespace A161407.P16747152037391796434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A057427 n - A316353 (A253909 n).toNat)

end

end A161407.P16747152037391796434

/-!
# A161408: Number of partitions of n^2 into parts greater than n.

The programs for A161408, there is no canonical definition to state claims against.
-/

/-! ## A161408.P12622653807438932509

`A303810(A336535(n+1)-n)`
-/

namespace A161408.P12622653807438932509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303810 (A336535 (n + 1) - (n : ℤ)).toNat

end

end A161408.P12622653807438932509

/-! ## A161408.P5147731572606506120

`A026794(A163102(n)+A000217(n+1))`
-/

namespace A161408.P5147731572606506120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026794 (A163102 n + A000217 (n + 1)).toNat

end

end A161408.P5147731572606506120

/-! ## A161408.P959497095952424944

`A033182(A094789(n+1)+10)`
-/

namespace A161408.P959497095952424944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033182 (A094789 (n + 1) + 10).toNat

end

end A161408.P959497095952424944

/-! ## A161408.P3955167985637736688

`A023193(A061396(n))-A096268(n)`
-/

namespace A161408.P3955167985637736688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A061396 n).toNat - A096268 n

end

end A161408.P3955167985637736688

/-!
# A161409: Number of reduced words of length n in the Weyl group E_6 on 6 generators and order 51840.

The programs for A161409, there is no canonical definition to state claims against.
-/

/-! ## A161409.P17612099725180073908

`A343222(A261005(n))+A216175(n+1)`
-/

namespace A161409.P17612099725180073908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343222 (A261005 n).toNat + A216175 (n + 1)

end

end A161409.P17612099725180073908

/-! ## A161409.P15696511519236138881

`A002415(n+2)-A094382(A049401(n))`
-/

namespace A161409.P15696511519236138881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002415 (n + 2) - A094382 (A049401 n).toNat

end

end A161409.P15696511519236138881

/-! ## A161409.P17631342927474417221

`A260803(A342556(2*n))+A162209(n)`
-/

namespace A161409.P17631342927474417221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260803 (A342556 (2 * n)).toNat + A162209 n

end

end A161409.P17631342927474417221

/-!
# A161410: Number of reduced words of length n in the infinite affine Weyl group (E_6)^{~} on 7 generators.

The programs for A161410, there is no canonical definition to state claims against.
-/

/-! ## A161410.P9260783533106169142

`∑[∑[A299899(A228050(n+1))]]`
-/

namespace A161410.P9260783533106169142
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299899 (A228050 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161410.P9260783533106169142

/-! ## A161410.P14678832768910659940

`∑[∑[A003056((n+1)*C(n+7, 7))]]`
-/

namespace A161410.P14678832768910659940
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 ((n + 1) * Nat.choose (n + 7) 7)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161410.P14678832768910659940

/-!
# A161411: First differences of A160410.

The programs for A161411, the canonical program `A161411.P3251608708821509679` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161411 has offset 1).

The definition of A161411 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161411.P3251608708821509679

`A048883(n)*4`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A161411

/-- `A048883(n)*4` -/
def P3251608708821509679.Spec : Prop :=
  ∀ n, P3251608708821509679.a n = A161411 (n + 1)

theorem P3251608708821509679.correct : P3251608708821509679.Spec := by
  intro n
  simp only [A161411, Nat.add_sub_cancel]

end A161411

/-! ## A161411.P11082781396737020668

`3*a(and(n-1, n))` with `a(0)=4`
-/

namespace A161411.P11082781396737020668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  3 * a (Int.land ((n : ℤ) - 1) (n : ℤ)).toNat

end

end A161411.P11082781396737020668

namespace A161411

/-- `3*a(and(n-1, n))` -/
def P11082781396737020668.Spec : Prop :=
  ∀ n, (P11082781396737020668.a n : ℤ) = A161411 (n + 1)

end A161411

/-! ## A161411.P8068354253867561518

`3*a(or(n, -n)+n)` with `a(0)=4`
-/

namespace A161411.P8068354253867561518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  3 * a (Int.lor (n : ℤ) (-(n : ℤ)) + (n : ℤ)).toNat

end

end A161411.P8068354253867561518

namespace A161411

/-- `3*a(or(n, -n)+n)` -/
def P8068354253867561518.Spec : Prop :=
  ∀ n, (P8068354253867561518.a n : ℤ) = A161411 (n + 1)

end A161411

/-! ## A161411.P14123550840155006898

`3*a(n-2^floor(log2(n)))` with `a(0)=4`
-/

namespace A161411.P14123550840155006898
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  3 * a (n - 2 ^ Nat.log 2 n)

end

end A161411.P14123550840155006898

namespace A161411

/-- `3*a(n-2^floor(log2(n)))` -/
def P14123550840155006898.Spec : Prop :=
  ∀ n, (P14123550840155006898.a n : ℤ) = A161411 (n + 1)

end A161411

/-! ## A161411.P17824573902328706139

`6/abs(2/a(and(n, n-1)))` with `a(0)=4`
-/

namespace A161411.P17824573902328706139
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4] fun n a =>
  6 / |2 / a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat|

end

end A161411.P17824573902328706139

namespace A161411

/-- `6/abs(2/a(and(n, n-1)))` -/
def P17824573902328706139.Spec : Prop :=
  ∀ n, P17824573902328706139.a n = (A161411 (n + 1) : ℚ)

end A161411

/-! ## A161411.P16552322167941472252

`(3-(-1)^n)*a(floor(n/2))+(1-(-1)^n)/2-(a(floor(n/2))+n%2)` with `a(0)=4`
-/

namespace A161411.P16552322167941472252
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4] fun n a =>
  (3 - (-1) ^ n : ℚ) * a ⌊(n : ℚ) / 2⌋.toNat + (1 - (-1) ^ n : ℚ) / 2 - (a ⌊(n : ℚ) / 2⌋.toNat + ((n % 2 : ℕ) : ℚ))

end

end A161411.P16552322167941472252

namespace A161411

/-- `(3-(-1)^n)*a(floor(n/2))+(1-(-1)^n)/2-(a(floor(n/2))+n%2)` -/
def P16552322167941472252.Spec : Prop :=
  ∀ n, P16552322167941472252.a n = (A161411 (n + 1) : ℚ)

end A161411

/-! ## A161411.P1728801657638320641

`4*(A151712(n)-1)`
-/

namespace A161411.P1728801657638320641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A151712 n - 1)

end

end A161411.P1728801657638320641

namespace A161411

/-- `4*(A151712(n)-1)` -/
def P1728801657638320641.Spec : Prop :=
  ∀ n, P1728801657638320641.a n = A161411 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1728801657638320641.correct : P1728801657638320641.Spec := by
  sequence_tactic Tactics.unfold_references [A161411] [A161411.P1728801657638320641.a, A161411.P3251608708821509679.a] [A048883, A048883.P5685372570370684853.a, A151712, A151712.P17763347096143698757.a, A053644, A053644.P1707366427427647095.a] {features := []}

end A161411

/-! ## A161411.P15064416221079110565

`4*3^A000120(n)`
-/

namespace A161411.P15064416221079110565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * (3 : ℚ) ^ (A000120 n : ℤ)

end

end A161411.P15064416221079110565

namespace A161411

/-- `4*3^A000120(n)` -/
def P15064416221079110565.Spec : Prop :=
  ∀ n, P15064416221079110565.a n = (A161411 (n + 1) : ℚ)

end A161411

/-! ## A161411.P17192460220747537995

`4/3*A162349(n+1)`
-/

namespace A161411.P17192460220747537995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) / 3 * (A162349 (n + 1) : ℚ)

end

end A161411.P17192460220747537995

namespace A161411

/-- `4/3*A162349(n+1)` -/
def P17192460220747537995.Spec : Prop :=
  ∀ n, P17192460220747537995.a n = (A161411 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17192460220747537995.correct : P17192460220747537995.Spec := by
  sequence_tactic Tactics.unfold_references [A161411] [A161411.P17192460220747537995.a, A161411.P3251608708821509679.a] [A048883, A048883.P5685372570370684853.a, A162349, A162349.P17912543935636946866.a, A053644, A053644.P1707366427427647095.a] {features := []}

end A161411

/-! ## A161411.P15613089208728220221

`A003959(A160713(n))`
-/

namespace A161411.P15613089208728220221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A160713 n).toNat

end

end A161411.P15613089208728220221

namespace A161411

/-- `A003959(A160713(n))` -/
def P15613089208728220221.Spec : Prop :=
  ∀ n, P15613089208728220221.a n = A161411 (n + 1)

end A161411

/-! ## A161411.P17510600150053036501

`A003946(A000120(n)+1)`
-/

namespace A161411.P17510600150053036501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 (A000120 n + 1).toNat

end

end A161411.P17510600150053036501

namespace A161411

/-- `A003946(A000120(n)+1)` -/
def P17510600150053036501.Spec : Prop :=
  ∀ n, P17510600150053036501.a n = A161411 (n + 1)

end A161411

/-! ## A161411.P6764072161978421171

`2*A025192(A000120(n)+1)`
-/

namespace A161411.P6764072161978421171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A025192 (A000120 n + 1).toNat

end

end A161411.P6764072161978421171

namespace A161411

/-- `2*A025192(A000120(n)+1)` -/
def P6764072161978421171.Spec : Prop :=
  ∀ n, P6764072161978421171.a n = A161411 (n + 1)

end A161411

/-! ## A161411.P6131582084346184634

`A068911(2*(A000120(n)+1))`
-/

namespace A161411.P6131582084346184634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068911 (2 * (A000120 n + 1)).toNat

end

end A161411.P6131582084346184634

namespace A161411

/-- `A068911(2*(A000120(n)+1))` -/
def P6131582084346184634.Spec : Prop :=
  ∀ n, P6131582084346184634.a n = A161411 (n + 1)

end A161411

/-! ## A161411.P16236642698372935124

`2*2*A006046(A001316(n))`
-/

namespace A161411.P16236642698372935124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 * A006046 (A001316 n).toNat)

end

end A161411.P16236642698372935124

namespace A161411

/-- `2*2*A006046(A001316(n))` -/
def P16236642698372935124.Spec : Prop :=
  ∀ n, P16236642698372935124.a n = A161411 (n + 1)

end A161411

/-! ## A161411.P12778873976864874928

`A162349(n+1)+A048883(n)`
-/

namespace A161411.P12778873976864874928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162349 (n + 1) + A048883 n

end

end A161411.P12778873976864874928

namespace A161411

/-- `A162349(n+1)+A048883(n)` -/
def P12778873976864874928.Spec : Prop :=
  ∀ n, P12778873976864874928.a n = A161411 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12778873976864874928.correct : P12778873976864874928.Spec := by
  sequence_tactic Tactics.unfold_references [A161411] [A161411.P12778873976864874928.a, A161411.P3251608708821509679.a] [A048883, A048883.P5685372570370684853.a, A162349, A162349.P17912543935636946866.a, A053644, A053644.P1707366427427647095.a] {features := []}

end A161411

/-! ## A161411.P15201267635247388233

`Δ[A160410(n)]`
-/

namespace A161411.P15201267635247388233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160410 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161411.P15201267635247388233

namespace A161411

/-- `Δ[A160410(n)]` -/
def P15201267635247388233.Spec : Prop :=
  ∀ n, P15201267635247388233.a n = A161411 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15201267635247388233.correct : P15201267635247388233.Spec := by
  sequence_tactic Tactics.window7_closers_references [A161411] [A161411.P15201267635247388233.f1, A161411.P15201267635247388233.a, A161411.P3251608708821509679.a] [A048883, A048883.P5685372570370684853.a, A160410, A160410.P2265682032129566440.f1, A160410.P2265682032129566440.a, A053644, A053644.P1707366427427647095.a]

end A161411

/-! ## A161411.P14779276658989637482

`2*A003972(A131136(n+1))`
-/

namespace A161411.P14779276658989637482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003972 (A131136 (n + 1)).toNat

end

end A161411.P14779276658989637482

namespace A161411

/-- `2*A003972(A131136(n+1))` -/
def P14779276658989637482.Spec : Prop :=
  ∀ n, P14779276658989637482.a n = A161411 (n + 1)

end A161411

/-! ## A161411.P14542640218760988348

`A160410(n+1)-A160410(n)`
-/

namespace A161411.P14542640218760988348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160410 (n + 1) - A160410 n

end

end A161411.P14542640218760988348

namespace A161411

/-- `A160410(n+1)-A160410(n)` -/
def P14542640218760988348.Spec : Prop :=
  ∀ n, P14542640218760988348.a n = A161411 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14542640218760988348.correct : P14542640218760988348.Spec := by
  sequence_tactic Tactics.window7_closers_references [A161411] [A161411.P14542640218760988348.a, A161411.P3251608708821509679.a] [A048883, A048883.P5685372570370684853.a, A160410, A160410.P2265682032129566440.f1, A160410.P2265682032129566440.a, A053644, A053644.P1707366427427647095.a]

end A161411

/-! ## A161411.P17592638066060574516

`A147582(A117973(n))`
-/

namespace A161411.P17592638066060574516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147582 (A117973 n).toNat

end

end A161411.P17592638066060574516

namespace A161411

/-- `A147582(A117973(n))` -/
def P17592638066060574516.Spec : Prop :=
  ∀ n, P17592638066060574516.a n = A161411 (n + 1)

end A161411

/-! ## A161411.P4126658078971999745

`A074939(A151787(n+1))`
-/

namespace A161411.P4126658078971999745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074939 (A151787 (n + 1)).toNat

end

end A161411.P4126658078971999745

namespace A161411

/-- `A074939(A151787(n+1))` -/
def P4126658078971999745.Spec : Prop :=
  ∀ n, P4126658078971999745.a n = A161411 (n + 1)

end A161411

/-!
# A161412: V-toothpick sequence starting at the corner of an infinite square from which protrudes a half toothpick with an angle = Pi/6.

The programs for A161412, there is no canonical definition to state claims against.
-/

/-! ## A161412.P6728690618260236800

`floor(A161420(n+1)/2)`
-/

namespace A161412.P6728690618260236800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A161420 (n + 1) : ℚ) / 2⌋

end

end A161412.P6728690618260236800

/-! ## A161412.P6417143037743511670

`(∑[A161421(n+1)]-1)/2`
-/

namespace A161412.P6417143037743511670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161421 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - 1 : ℤ) : ℚ) / 2

end

end A161412.P6417143037743511670

/-! ## A161412.P12460688045249756851

`∪[comp[2*(n+1)]², ∑[A161413(n+1)]]`
-/

namespace A161412.P12460688045249756851
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n ^ 2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161413 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A161412.P12460688045249756851

/-! ## A161412.P9316565921092623027

`A004524(A161420(n+1))`
-/

namespace A161412.P9316565921092623027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A161420 (n + 1)).toNat

end

end A161412.P9316565921092623027

/-! ## A161412.P7090721493728956475

`∑[A004526(Δ[A161420(n)])]`
-/

namespace A161412.P7090721493728956475
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161412.P7090721493728956475

/-!
# A161413: First differences of A161412.

The programs for A161413, there is no canonical definition to state claims against.
-/

/-! ## A161413.P8441791735981643648

`Δ[A161412(n)]`
-/

namespace A161413.P8441791735981643648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161412 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161413.P8441791735981643648

/-! ## A161413.P5364750048210042397

`A161421(n+2)/2`
-/

namespace A161413.P5364750048210042397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161421 (n + 2) : ℚ) / 2

end

end A161413.P5364750048210042397

/-! ## A161413.P1114248707988302775

`Δ[A161420(n+1)/2]`
-/

namespace A161413.P1114248707988302775
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161420 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161413.P1114248707988302775

/-! ## A161413.P7042250190316408400

`A001281(A161421(n+2))`
-/

namespace A161413.P7042250190316408400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A161421 (n + 2)).toNat

end

end A161413.P7042250190316408400

/-! ## A161413.P13470460476876372996

`Δ[A000463(A161420(n+1))]`
-/

namespace A161413.P13470460476876372996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A161420 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161413.P13470460476876372996

/-!
# A161415: First differences of A160414.

The programs for A161415, the canonical program `A161415.P7323052650352942249` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161415 has offset 1).

The definition of A161415 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161415.P9937028844798406651

`Δ[A160414(n)]`
-/

namespace A161415.P9937028844798406651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160414 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161415.P9937028844798406651

namespace A161415

/-- `Δ[A160414(n)]` -/
def P9937028844798406651.Spec : Prop :=
  ∀ n, P9937028844798406651.a n = A161415 (n + 1)

end A161415

/-! ## A161415.P16195161311279123597

`A160414(1+n)-A160414(n)`
-/

namespace A161415.P16195161311279123597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160414 (1 + n) - A160414 n

end

end A161415.P16195161311279123597

namespace A161415

/-- `A160414(1+n)-A160414(n)` -/
def P16195161311279123597.Spec : Prop :=
  ∀ n, P16195161311279123597.a n = A161415 (n + 1)

end A161415

/-! ## A161415.P7323052650352942249

`(2%(n+2))!*A151566(A071051(n))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A161415

/-- `(2%(n+2))!*A151566(A071051(n))` -/
def P7323052650352942249.Spec : Prop :=
  ∀ n, P7323052650352942249.a n = A161415 (n + 1)

theorem P7323052650352942249.correct : P7323052650352942249.Spec := by
  intro n
  simp only [A161415, Nat.add_sub_cancel]

end A161415

/-! ## A161415.P6653089465256409764

`A040000(n)*A151566(A071051(n))`
-/

namespace A161415.P6653089465256409764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A151566 (A071051 n).toNat

end

end A161415.P6653089465256409764

namespace A161415

/-- `A040000(n)*A151566(A071051(n))` -/
def P6653089465256409764.Spec : Prop :=
  ∀ n, P6653089465256409764.a n = A161415 (n + 1)

end A161415

/-! ## A161415.P5927140449680855839

`A020639(A004277(n))*A151566(A071051(n))`
-/

namespace A161415.P5927140449680855839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A004277 n).toNat * A151566 (A071051 n).toNat

end

end A161415.P5927140449680855839

namespace A161415

/-- `A020639(A004277(n))*A151566(A071051(n))` -/
def P5927140449680855839.Spec : Prop :=
  ∀ n, P5927140449680855839.a n = A161415 (n + 1)

end A161415

/-! ## A161415.P14082568220387782811

`Δ[A160412(2*n)/3-A003817(2*n)]`
-/

namespace A161415.P14082568220387782811
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A160412 (2 * n) : ℚ) / 3 - (A003817 (2 * n) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161415.P14082568220387782811

namespace A161415

/-- `Δ[A160412(2*n)/3-A003817(2*n)]` -/
def P14082568220387782811.Spec : Prop :=
  ∀ n, P14082568220387782811.a n = (A161415 (n + 1) : ℚ)

end A161415

/-! ## A161415.P10531701424734664700

`Δ[A173460(A004273(n)+n)/9]`
-/

namespace A161415.P10531701424734664700
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173460 (A004273 n + (n : ℤ)).toNat : ℚ) / 9

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161415.P10531701424734664700

namespace A161415

/-- `Δ[A173460(A004273(n)+n)/9]` -/
def P10531701424734664700.Spec : Prop :=
  ∀ n, P10531701424734664700.a n = (A161415 (n + 1) : ℚ)

end A161415

/-! ## A161415.P5226333805394801603

`A020639(2*a(n-1))*A151566(A071051(n))` with `a(0)=1`
-/

namespace A161415.P5226333805394801603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020639 (2 * a (n - 1)).toNat * A151566 (A071051 n).toNat

end

end A161415.P5226333805394801603

namespace A161415

/-- `A020639(2*a(n-1))*A151566(A071051(n))` -/
def P5226333805394801603.Spec : Prop :=
  ∀ n, P5226333805394801603.a n = A161415 (n + 1)

end A161415

/-! ## A161415.P14564859614152104306

`A000122(n²)*A151566(A071051(n))`
-/

namespace A161415.P14564859614152104306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (n ^ 2) * A151566 (A071051 n).toNat

end

end A161415.P14564859614152104306

namespace A161415

/-- `A000122(n²)*A151566(A071051(n))` -/
def P14564859614152104306.Spec : Prop :=
  ∀ n, P14564859614152104306.a n = A161415 (n + 1)

end A161415

/-! ## A161415.P17087634245596428302

`A161411(n+1)+A256531(n+1)-A261695(n+1)`
-/

namespace A161415.P17087634245596428302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161411 (n + 1) + (A256531 (n + 1) - A261695 (n + 1))

end

end A161415.P17087634245596428302

namespace A161415

/-- `A161411(n+1)+A256531(n+1)-A261695(n+1)` -/
def P17087634245596428302.Spec : Prop :=
  ∀ n, P17087634245596428302.a n = A161415 (n + 1)

end A161415

/-!
# A161416: Partial sums of A056737.

The programs for A161416, there is no canonical definition to state claims against.
-/

/-! ## A161416.P11460969198450509746

`A219730(n+1)-A219729(n+1)`
-/

namespace A161416.P11460969198450509746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219730 (n + 1) - A219729 (n + 1)

end

end A161416.P11460969198450509746

/-! ## A161416.P6962217882254992512

`∑[A056737(1+n)]`
-/

namespace A161416.P6962217882254992512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056737 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P6962217882254992512

/-! ## A161416.P15340668561094437200

`∑[1-A101322(1+n)+n]`
-/

namespace A161416.P15340668561094437200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A101322 (1 + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P15340668561094437200

/-! ## A161416.P16561488469294283749

`∑[n%(A033677(n+1)+1)]`
-/

namespace A161416.P16561488469294283749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A033677 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P16561488469294283749

/-! ## A161416.P1924781981812027695

`A056737(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A161416.P1924781981812027695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A056737 (n + 1) + a (n - 1)

end

end A161416.P1924781981812027695

/-! ## A161416.P10905236196499065481

`∑[sqrt(A323728(n+1)-2*(n+1))]`
-/

namespace A161416.P10905236196499065481
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A323728 (n + 1) - (2 * (n + 1) : ℤ) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P10905236196499065481

/-! ## A161416.P15683362348895070246

`∑[n%A020725(A033677(n+1))]`
-/

namespace A161416.P15683362348895070246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A020725 (A033677 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P15683362348895070246

/-! ## A161416.P16147484245240003029

`∑[A033677(n+1)-A033676(n+1)]`
-/

namespace A161416.P16147484245240003029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (n + 1) - A033676 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P16147484245240003029

/-! ## A161416.P1816616445202207816

`∑[A139717(n+1)/A033677(n+1)]`
-/

namespace A161416.P1816616445202207816
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139717 (n + 1) : ℚ) / (A033677 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P1816616445202207816

/-! ## A161416.P7822351168230330930

`∑[A139717(n+1)/A140271(n+1)]`
-/

namespace A161416.P7822351168230330930
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139717 (n + 1) : ℚ) / (A140271 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P7822351168230330930

/-! ## A161416.P6454173194153063864

`∑[∑[A163984(n+1)]-A163984(n+1)]`
-/

namespace A161416.P6454173194153063864
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163984 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A163984 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P6454173194153063864

/-! ## A161416.P4355388164030312877

`∑[2*A033677(n+1)-A063655(n+1)]`
-/

namespace A161416.P4355388164030312877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A033677 (n + 1) - A063655 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P4355388164030312877

/-! ## A161416.P13058273027012841220

`∑[A162348(2*(n+1))-A162348(2*n+1)]`
-/

namespace A161416.P13058273027012841220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162348 (2 * (n + 1)) - A162348 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P13058273027012841220

/-! ## A161416.P1188404147654774691

`∑[A000027(n+1)/A033676(n+1)-A033676(n+1)]`
-/

namespace A161416.P1188404147654774691
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (A033676 (n + 1) : ℚ) - (A033676 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P1188404147654774691

/-! ## A161416.P15219586892946780826

`∑[A063655(A033677(n+1)²)-A063655(n+1)]`
-/

namespace A161416.P15219586892946780826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063655 (A033677 (n + 1) ^ 2).toNat - A063655 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161416.P15219586892946780826

/-!
# A161420: V-toothpick sequence starting from a V-toothpick whose central point touch a straight line, as a V.

The programs for A161420, there is no canonical definition to state claims against.
-/

/-! ## A161420.P11914134820462661034

`∑[A161421(n)]`
-/

namespace A161420.P11914134820462661034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161421 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161420.P11914134820462661034

/-! ## A161420.P9394425844553140506

`A005408(A161412(n))-A161421(n+1)`
-/

namespace A161420.P9394425844553140506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A161412 n).toNat - A161421 (n + 1)

end

end A161420.P9394425844553140506

/-! ## A161420.P7198862601187585109

`A007590(n)-A330025(A250994(n+1))`
-/

namespace A161420.P7198862601187585109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007590 n - A330025 (A250994 (n + 1)).toNat

end

end A161420.P7198862601187585109

/-! ## A161420.P11035832088203568323

`eq[A319071(n), A368662(n+1)]`
-/

namespace A161420.P11035832088203568323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319071 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368662 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161420.P11035832088203568323

/-!
# A161421: First differences of A161420.

The programs for A161421, there is no canonical definition to state claims against.
-/

/-! ## A161421.P5602618656936850651

`Δ[A161420(floor(n²*acot(n)))]`
-/

namespace A161421.P5602618656936850651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 ⌊(n ^ 2 : ℝ) * SequenceMachineLib.acot (n : ℝ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161421.P5602618656936850651

/-! ## A161421.P16369888058508561766

`Δ[A161420(log2(ceil(2^(n-1))))]`
-/

namespace A161421.P16369888058508561766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 (SequenceMachineLib.roundAway (Real.logb 2 (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A161421.P16369888058508561766

/-!
# A161423: Primes in A161420.

The programs for A161423, there is no canonical definition to state claims against.
-/

/-! ## A161423.P2471180934752938477

`p?[A161420(n)]`
-/

namespace A161423.P2471180934752938477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161423.P2471180934752938477

/-! ## A161423.P13534081686828261461

`p?[∑[A161421(n)]]`
-/

namespace A161423.P13534081686828261461
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161421 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161423.P13534081686828261461

/-! ## A161423.P15021913651821400943

`∩[A000040(n+1), A161420(n)]`
-/

namespace A161423.P15021913651821400943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P15021913651821400943

/-! ## A161423.P12344319711028444249

`∩[A051948(n+1), A161420(n)]`
-/

namespace A161423.P12344319711028444249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P12344319711028444249

/-! ## A161423.P10471115558650906030

`∩[A053577(n+1), A161420(n)]`
-/

namespace A161423.P10471115558650906030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P10471115558650906030

/-! ## A161423.P4629096139977674131

`∩[A053813(n+1), A161420(n)]`
-/

namespace A161423.P4629096139977674131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P4629096139977674131

/-! ## A161423.P16523875107513064939

`∩[A065091(n+1), A161420(n)]`
-/

namespace A161423.P16523875107513064939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P16523875107513064939

/-! ## A161423.P4453771569323493732

`∩[A066191(n+1), A161420(n)]`
-/

namespace A161423.P4453771569323493732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P4453771569323493732

/-! ## A161423.P17115078175612138395

`∩[A066542(n+1), A161420(n)]`
-/

namespace A161423.P17115078175612138395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P17115078175612138395

/-! ## A161423.P2376581081805846318

`∩[A093515(n+1), A161420(n)]`
-/

namespace A161423.P2376581081805846318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P2376581081805846318

/-! ## A161423.P1898617122578541701

`∩[A116974(n+1), A161420(n)]`
-/

namespace A161423.P1898617122578541701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P1898617122578541701

/-! ## A161423.P2657100061559192677

`∩[A132630(n+1), A161420(n)]`
-/

namespace A161423.P2657100061559192677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132630 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P2657100061559192677

/-! ## A161423.P5170642218873705622

`∩[A140826(n+1), A161420(n)]`
-/

namespace A161423.P5170642218873705622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P5170642218873705622

/-! ## A161423.P8382355070505507226

`∩[A161346(n+1), A161420(n)]`
-/

namespace A161423.P8382355070505507226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161346 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P8382355070505507226

/-! ## A161423.P11307694007000345109

`∩[A161420(n), A166159(n+1)]`
-/

namespace A161423.P11307694007000345109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166159 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P11307694007000345109

/-! ## A161423.P12168354155891845553

`∩[A161420(n), A175787(n+1)]`
-/

namespace A161423.P12168354155891845553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P12168354155891845553

/-! ## A161423.P11419588985052322919

`∩[A161420(n), A186285(n+1)]`
-/

namespace A161423.P11419588985052322919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186285 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P11419588985052322919

/-! ## A161423.P64670117403178546

`∩[A161420(n), A189710(n+1)]`
-/

namespace A161423.P64670117403178546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P64670117403178546

/-! ## A161423.P6628232965579195534

`∩[A161420(n), A216887(n+1)]`
-/

namespace A161423.P6628232965579195534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216887 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P6628232965579195534

/-! ## A161423.P1124641550899454795

`∩[A161420(n), A230606(n+1)]`
-/

namespace A161423.P1124641550899454795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161420 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230606 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161423.P1124641550899454795

/-!
# A161424: Numbers k whose largest divisor <= sqrt(k) equals 4.

The programs for A161424, the canonical program `A161424.P8960263719242208516` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161424 has offset 1).

The definition of A161424 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161424.P14710547000669197851

`2*A161425(1+n)`
-/

namespace A161424.P14710547000669197851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A161425 (1 + n)

end

end A161424.P14710547000669197851

namespace A161424

/-- `2*A161425(1+n)` -/
def P14710547000669197851.Spec : Prop :=
  ∀ n, P14710547000669197851.a n = A161424 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14710547000669197851.correct : P14710547000669197851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161424] [A161424.P14710547000669197851.a, A161424.P8960263719242208516.a] [A161425, A161425.P4032644397541862453.a, A161428, A161428.P18072400539995113599.f1, A161428.P18072400539995113599.a, A073846, A073846.P6597412170005078554.a, A000035, A000035.P2023072528413494694.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A018252, A018252.P12209368398324920531.a, A059841, A059841.P7264174615531153985.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a]

end A161424

/-! ## A161424.P8960263719242208516

`4*A161428(1+n)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A161424

/-- `4*A161428(1+n)` -/
def P8960263719242208516.Spec : Prop :=
  ∀ n, P8960263719242208516.a n = A161424 (n + 1)

theorem P8960263719242208516.correct : P8960263719242208516.Spec := by
  intro n
  simp only [A161424, Nat.add_sub_cancel]

end A161424

/-! ## A161424.P11884948912974819313

`A161425(n+1)+A161425(n+1)`
-/

namespace A161424.P11884948912974819313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161425 (n + 1) + A161425 (n + 1)

end

end A161424.P11884948912974819313

namespace A161424

/-- `A161425(n+1)+A161425(n+1)` -/
def P11884948912974819313.Spec : Prop :=
  ∀ n, P11884948912974819313.a n = A161424 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11884948912974819313.correct : P11884948912974819313.Spec := by
  sequence_tactic Tactics.unfold_references [A161424] [A161424.P11884948912974819313.a, A161424.P8960263719242208516.a] [A161425, A161425.P4032644397541862453.a, A161428, A161428.P18072400539995113599.f1, A161428.P18072400539995113599.a, A073846, A073846.P6597412170005078554.a, A000035, A000035.P2023072528413494694.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A018252, A018252.P12209368398324920531.a, A059841, A059841.P7264174615531153985.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a] {features := []}

end A161424

/-! ## A161424.P8555705053814939271

`record[4*A255004(n+4)]`
-/

namespace A161424.P8555705053814939271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A255004 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161424.P8555705053814939271

namespace A161424

/-- `record[4*A255004(n+4)]` -/
def P8555705053814939271.Spec : Prop :=
  ∀ n, P8555705053814939271.a n = A161424 (n + 1)

end A161424

/-! ## A161424.P12963973943029359614

`2*record[A006530(7*(n+1))+or(1, n)]`
-/

namespace A161424.P12963973943029359614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (7 * (n + 1)) + (Nat.lor 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161424.P12963973943029359614

namespace A161424

/-- `2*record[A006530(7*(n+1))+or(1, n)]` -/
def P12963973943029359614.Spec : Prop :=
  ∀ n, P12963973943029359614.a n = A161424 (n + 1)

end A161424

/-! ## A161424.P13346547300060095946

`2*record[A006530(7*(2*n+1))+2*n+1]`
-/

namespace A161424.P13346547300060095946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (7 * (2 * n + 1)) + (2 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161424.P13346547300060095946

namespace A161424

/-- `2*record[A006530(7*(2*n+1))+2*n+1]` -/
def P13346547300060095946.Spec : Prop :=
  ∀ n, P13346547300060095946.a n = A161424 (n + 1)

end A161424

/-! ## A161424.P4361675987616985432

`record[4*A092487(n+2)]`
-/

namespace A161424.P4361675987616985432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A092487 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161424.P4361675987616985432

namespace A161424

/-- `record[4*A092487(n+2)]` -/
def P4361675987616985432.Spec : Prop :=
  ∀ n, P4361675987616985432.a n = A161424 (n + 1)

end A161424

/-! ## A161424.P17314329706130417434

`A008574(A161428(n+1))`
-/

namespace A161424.P17314329706130417434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A161428 (n + 1)).toNat

end

end A161424.P17314329706130417434

namespace A161424

/-- `A008574(A161428(n+1))` -/
def P17314329706130417434.Spec : Prop :=
  ∀ n, P17314329706130417434.a n = A161424 (n + 1)

end A161424

/-! ## A161424.P7935616090975771241

`A004277(A161425(n+1))`
-/

namespace A161424.P7935616090975771241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A161425 (n + 1)).toNat

end

end A161424.P7935616090975771241

namespace A161424

/-- `A004277(A161425(n+1))` -/
def P7935616090975771241.Spec : Prop :=
  ∀ n, P7935616090975771241.a n = A161424 (n + 1)

end A161424

/-! ## A161424.P8188002068988395204

`eq[4, A033676(n+1)]+1`
-/

namespace A161424.P8188002068988395204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033676 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A161424.P8188002068988395204

namespace A161424

/-- `eq[4, A033676(n+1)]+1` -/
def P8188002068988395204.Spec : Prop :=
  ∀ n, (P8188002068988395204.a n : ℤ) = A161424 (n + 1)

end A161424

/-! ## A161424.P6903341903549149616

`record[4*A033677(4*(n+2))]`
-/

namespace A161424.P6903341903549149616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A033677 (4 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161424.P6903341903549149616

namespace A161424

/-- `record[4*A033677(4*(n+2))]` -/
def P6903341903549149616.Spec : Prop :=
  ∀ n, P6903341903549149616.a n = A161424 (n + 1)

end A161424

/-!
# A161425: a(n) = A161424(n)/2.

The programs for A161425, the canonical program `A161425.P4032644397541862453` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161425 has offset 1).

The definition of A161425 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A161424, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A161425.P2042605411743118384

`A161424(n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A161425.P2042605411743118384
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161424 (n + 1) : ℚ) / 2

end

end A161425.P2042605411743118384

namespace A161425

/-- `A161424(n+1)/2` -/
def P2042605411743118384.Spec : Prop :=
  ∀ n, P2042605411743118384.a n = (A161425 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2042605411743118384.correct : P2042605411743118384.Spec := by
  sequence_tactic Tactics.unfold_references [A161425] [A161425.P2042605411743118384.a, A161425.P4032644397541862453.a] [A161424, A161424.P8960263719242208516.a, A161428, A161428.P18072400539995113599.f1, A161428.P18072400539995113599.a, A073846, A073846.P6597412170005078554.a, A000035, A000035.P2023072528413494694.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A018252, A018252.P12209368398324920531.a, A059841, A059841.P7264174615531153985.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a] {features := []}

end A161425

/-! ## A161425.P4032644397541862453

`2*A161428(1+n)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A161425

/-- `2*A161428(1+n)` -/
def P4032644397541862453.Spec : Prop :=
  ∀ n, P4032644397541862453.a n = A161425 (n + 1)

theorem P4032644397541862453.correct : P4032644397541862453.Spec := by
  intro n
  simp only [A161425, Nat.add_sub_cancel]

end A161425

/-! ## A161425.P16757538632747615081

`A161428(n+1)+A161428(n+1)`
-/

namespace A161425.P16757538632747615081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161428 (n + 1) + A161428 (n + 1)

end

end A161425.P16757538632747615081

namespace A161425

/-- `A161428(n+1)+A161428(n+1)` -/
def P16757538632747615081.Spec : Prop :=
  ∀ n, P16757538632747615081.a n = A161425 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16757538632747615081.correct : P16757538632747615081.Spec := by
  sequence_tactic Tactics.unfold_ring [A161425] [A161425.P16757538632747615081.a, A161425.P4032644397541862453.a] []

end A161425

/-! ## A161425.P12908466021610206698

`record[2*A255004(n+4)]`
-/

namespace A161425.P12908466021610206698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A255004 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161425.P12908466021610206698

namespace A161425

/-- `record[2*A255004(n+4)]` -/
def P12908466021610206698.Spec : Prop :=
  ∀ n, P12908466021610206698.a n = A161425 (n + 1)

end A161425

/-! ## A161425.P14261303224505884029

`record[A006530(7*(n+1))+or(1, n)]`
-/

namespace A161425.P14261303224505884029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (7 * (n + 1)) + (Nat.lor 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161425.P14261303224505884029

namespace A161425

/-- `record[A006530(7*(n+1))+or(1, n)]` -/
def P14261303224505884029.Spec : Prop :=
  ∀ n, P14261303224505884029.a n = A161425 (n + 1)

end A161425

/-! ## A161425.P2724618840433223508

`record[A006530(7*(2*n+1))+2*n+1]`
-/

namespace A161425.P2724618840433223508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (7 * (2 * n + 1)) + (2 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161425.P2724618840433223508

namespace A161425

/-- `record[A006530(7*(2*n+1))+2*n+1]` -/
def P2724618840433223508.Spec : Prop :=
  ∀ n, P2724618840433223508.a n = A161425 (n + 1)

end A161425

/-! ## A161425.P4644180484300458633

`record[2*A092487(n+2)]`
-/

namespace A161425.P4644180484300458633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A092487 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161425.P4644180484300458633

namespace A161425

/-- `record[2*A092487(n+2)]` -/
def P4644180484300458633.Spec : Prop :=
  ∀ n, P4644180484300458633.a n = A161425 (n + 1)

end A161425

/-! ## A161425.P10325599383449517037

`2*(lt[A066246(n+4), 4]+4)`
-/

namespace A161425.P10325599383449517037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066246 (n + 4)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 4)

end

end A161425.P10325599383449517037

namespace A161425

/-- `2*(lt[A066246(n+4), 4]+4)` -/
def P10325599383449517037.Spec : Prop :=
  ∀ n, (P10325599383449517037.a n : ℤ) = A161425 (n + 1)

end A161425

/-! ## A161425.P7914934918845772220

`A004277(A161428(n+1))`
-/

namespace A161425.P7914934918845772220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A161428 (n + 1)).toNat

end

end A161425.P7914934918845772220

namespace A161425

/-- `A004277(A161428(n+1))` -/
def P7914934918845772220.Spec : Prop :=
  ∀ n, P7914934918845772220.a n = A161425 (n + 1)

end A161425

/-! ## A161425.P15765194566998258901

`2*A161658(A161346(n+2))`
-/

namespace A161425.P15765194566998258901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A161658 (A161346 (n + 2)).toNat

end

end A161425.P15765194566998258901

namespace A161425

/-- `2*A161658(A161346(n+2))` -/
def P15765194566998258901.Spec : Prop :=
  ∀ n, P15765194566998258901.a n = A161425 (n + 1)

end A161425

/-! ## A161425.P12139882391620155175

`record[2*A033677(4*(n+2))]`
-/

namespace A161425.P12139882391620155175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A033677 (4 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161425.P12139882391620155175

namespace A161425

/-- `record[2*A033677(4*(n+2))]` -/
def P12139882391620155175.Spec : Prop :=
  ∀ n, P12139882391620155175.a n = A161425 (n + 1)

end A161425

/-! ## A161425.P7490212321349360284

`A001281(A161424(n+1))`
-/

namespace A161425.P7490212321349360284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A161424 (n + 1)).toNat

end

end A161425.P7490212321349360284

namespace A161425

/-- `A001281(A161424(n+1))` -/
def P7490212321349360284.Spec : Prop :=
  ∀ n, P7490212321349360284.a n = A161425 (n + 1)

end A161425

/-! ## A161425.P3893776533268941197

`A002265(2*A161424(n+1))`
-/

namespace A161425.P3893776533268941197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * A161424 (n + 1)).toNat

end

end A161425.P3893776533268941197

namespace A161425

/-- `A002265(2*A161424(n+1))` -/
def P3893776533268941197.Spec : Prop :=
  ∀ n, P3893776533268941197.a n = A161425 (n + 1)

end A161425

/-!
# A161426: Y-toothpick sequence starting at the outside corner of an infinite triangle-shaped polygon as the sieve of A160120 after 2^k rounds.

The programs for A161426, there is no canonical definition to state claims against.
-/

/-! ## A161426.P2780776638472620467

`∑[round(A160121(n+A000079(n))/3)]`
-/

namespace A161426.P2780776638472620467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A160121 ((n : ℤ) + A000079 n).toNat : ℚ) / 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A161426.P2780776638472620467

/-! ## A161426.P13090439324879676513

`A160730(n)-A006257(A007814(n+1))`
-/

namespace A161426.P13090439324879676513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160730 n - A006257 (A007814 (n + 1)).toNat

end

end A161426.P13090439324879676513

/-! ## A161426.P5721480401638764066

`A160730(n)-A144157(A038712(n+1))`
-/

namespace A161426.P5721480401638764066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160730 n - A144157 (A038712 (n + 1)).toNat

end

end A161426.P5721480401638764066

/-! ## A161426.P18111817441018626723

`A160730(n)-A393710(A059029(n+2))`
-/

namespace A161426.P18111817441018626723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160730 n - A393710 (A059029 (n + 2)).toNat

end

end A161426.P18111817441018626723

/-! ## A161426.P3262373763476800156

`A323646(n+1)-A027420(A007814(n+1))`
-/

namespace A161426.P3262373763476800156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323646 (n + 1) - A027420 (A007814 (n + 1)).toNat

end

end A161426.P3262373763476800156

/-!
# A161428: a(n) = A161424(n)/4.

The programs for A161428, the canonical program `A161428.P18072400539995113599` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161428 has offset 1).

The definition of A161428 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A161424, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A161428.P12778801694864424663

`A161424(n+1)/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A161428.P12778801694864424663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161424 (n + 1) : ℚ) / 4

end

end A161428.P12778801694864424663

namespace A161428

/-- `A161424(n+1)/4` -/
def P12778801694864424663.Spec : Prop :=
  ∀ n, P12778801694864424663.a n = (A161428 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12778801694864424663.correct : P12778801694864424663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161428] [A161428.P12778801694864424663.a, A161428.P18072400539995113599.f1, A161428.P18072400539995113599.a] [A073846, A073846.P6597412170005078554.a, A161424, A161424.P8960263719242208516.a, A000035, A000035.P2023072528413494694.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A018252, A018252.P12209368398324920531.a, A059841, A059841.P7264174615531153985.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a]

end A161428

/-! ## A161428.P15351725480075073330

`A161425(1+n)/2`
-/

namespace A161428.P15351725480075073330
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A161425 (1 + n) : ℚ) / 2

end

end A161428.P15351725480075073330

namespace A161428

/-- `A161425(1+n)/2` -/
def P15351725480075073330.Spec : Prop :=
  ∀ n, P15351725480075073330.a n = (A161428 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15351725480075073330.correct : P15351725480075073330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161428] [A161428.P15351725480075073330.a, A161428.P18072400539995113599.f1, A161428.P18072400539995113599.a] [A073846, A073846.P6597412170005078554.a, A161425, A161425.P4032644397541862453.a, A000035, A000035.P2023072528413494694.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A018252, A018252.P12209368398324920531.a, A059841, A059841.P7264174615531153985.a, A141468, A141468.P3389662916050695948.f1, A141468.P3389662916050695948.a]

end A161428

/-! ## A161428.P18072400539995113599

`record[A073846(4-(-1)^n+n)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A161428

/-- `record[A073846(4-(-1)^n+n)]` -/
def P18072400539995113599.Spec : Prop :=
  ∀ n, P18072400539995113599.a n = A161428 (n + 1)

theorem P18072400539995113599.correct : P18072400539995113599.Spec := by
  intro n
  simp only [A161428, Nat.add_sub_cancel]

end A161428

/-! ## A161428.P5285898207380451008

`record[A255004(n+4)]`
-/

namespace A161428.P5285898207380451008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255004 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161428.P5285898207380451008

namespace A161428

/-- `record[A255004(n+4)]` -/
def P5285898207380451008.Spec : Prop :=
  ∀ n, P5285898207380451008.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P16216152954397238124

`record[A092487(2+n)]`
-/

namespace A161428.P16216152954397238124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092487 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161428.P16216152954397238124

namespace A161428

/-- `record[A092487(2+n)]` -/
def P16216152954397238124.Spec : Prop :=
  ∀ n, P16216152954397238124.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P10839776271085116990

`record[A140255(n+4)-1]`
-/

namespace A161428.P10839776271085116990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140255 (n + 4) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161428.P10839776271085116990

namespace A161428

/-- `record[A140255(n+4)-1]` -/
def P10839776271085116990.Spec : Prop :=
  ∀ n, P10839776271085116990.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P2033249839700033388

`lt[A066246(n+4), 4]+4`
-/

namespace A161428.P2033249839700033388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066246 (n + 4)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 4

end

end A161428.P2033249839700033388

namespace A161428

/-- `lt[A066246(n+4), 4]+4` -/
def P2033249839700033388.Spec : Prop :=
  ∀ n, (P2033249839700033388.a n : ℤ) = A161428 (n + 1)

end A161428

/-! ## A161428.P14809876805035410117

`A161658(A161346(n+2))`
-/

namespace A161428.P14809876805035410117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161658 (A161346 (n + 2)).toNat

end

end A161428.P14809876805035410117

namespace A161428

/-- `A161658(A161346(n+2))` -/
def P14809876805035410117.Spec : Prop :=
  ∀ n, P14809876805035410117.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P2895026082376404863

`filter[A111688(n+1), A267155(#)]`
-/

namespace A161428.P2895026082376404863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111688 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A161428.P2895026082376404863

namespace A161428

/-- `filter[A111688(n+1), A267155(#)]` -/
def P2895026082376404863.Spec : Prop :=
  ∀ n, P2895026082376404863.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P12422006433151481577

`filter[A053577(n+3), A267155(#)]`
-/

namespace A161428.P12422006433151481577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053577 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A161428.P12422006433151481577

namespace A161428

/-- `filter[A053577(n+3), A267155(#)]` -/
def P12422006433151481577.Spec : Prop :=
  ∀ n, P12422006433151481577.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P3530062589099637304

`filter[A058363(n+3), A267155(#)]`
-/

namespace A161428.P3530062589099637304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058363 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A161428.P3530062589099637304

namespace A161428

/-- `filter[A058363(n+3), A267155(#)]` -/
def P3530062589099637304.Spec : Prop :=
  ∀ n, P3530062589099637304.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P6963693304594511507

`filter[A093515(n+3), A267155(#)]`
-/

namespace A161428.P6963693304594511507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A161428.P6963693304594511507

namespace A161428

/-- `filter[A093515(n+3), A267155(#)]` -/
def P6963693304594511507.Spec : Prop :=
  ∀ n, P6963693304594511507.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P2574853327379510669

`filter[A106092(n+3), A267155(#)]`
-/

namespace A161428.P2574853327379510669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106092 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267155 (f1 j).toNat = 1) n)

end

end A161428.P2574853327379510669

namespace A161428

/-- `filter[A106092(n+3), A267155(#)]` -/
def P2574853327379510669.Spec : Prop :=
  ∀ n, P2574853327379510669.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P17879791215712798384

`eq[A084360(n+1), A395097(n)]`
-/

namespace A161428.P17879791215712798384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084360 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395097 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161428.P17879791215712798384

namespace A161428

/-- `eq[A084360(n+1), A395097(n)]` -/
def P17879791215712798384.Spec : Prop :=
  ∀ n, (P17879791215712798384.a n : ℤ) = A161428 (n + 1)

end A161428

/-! ## A161428.P15962010368523979404

`record[A014681(A064920(n+2)+1)]`
-/

namespace A161428.P15962010368523979404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A064920 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161428.P15962010368523979404

namespace A161428

/-- `record[A014681(A064920(n+2)+1)]` -/
def P15962010368523979404.Spec : Prop :=
  ∀ n, P15962010368523979404.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P7233182775181614642

`A001281(A161425(n+1))`
-/

namespace A161428.P7233182775181614642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A161425 (n + 1)).toNat

end

end A161428.P7233182775181614642

namespace A161428

/-- `A001281(A161425(n+1))` -/
def P7233182775181614642.Spec : Prop :=
  ∀ n, P7233182775181614642.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P12679965561047219401

`record[A033677(4*(n+2))]`
-/

namespace A161428.P12679965561047219401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (4 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161428.P12679965561047219401

namespace A161428

/-- `record[A033677(4*(n+2))]` -/
def P12679965561047219401.Spec : Prop :=
  ∀ n, P12679965561047219401.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P15263017887113085655

`A002265(A161424(n+1))`
-/

namespace A161428.P15263017887113085655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A161424 (n + 1)).toNat

end

end A161428.P15263017887113085655

namespace A161428

/-- `A002265(A161424(n+1))` -/
def P15263017887113085655.Spec : Prop :=
  ∀ n, P15263017887113085655.a n = A161428 (n + 1)

end A161428

/-! ## A161428.P2151720821510580515

`eq[n, A033677(A008574(n))]`
-/

namespace A161428.P2151720821510580515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A161428.P2151720821510580515

namespace A161428

/-- `eq[n, A033677(A008574(n))]` -/
def P2151720821510580515.Spec : Prop :=
  ∀ n, (P2151720821510580515.a n : ℤ) = A161428 (n + 1)

end A161428

/-! ## A161428.P14333316290835567838

`A162348(2*A161424(n+1))`
-/

namespace A161428.P14333316290835567838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162348 (2 * A161424 (n + 1)).toNat

end

end A161428.P14333316290835567838

namespace A161428

/-- `A162348(2*A161424(n+1))` -/
def P14333316290835567838.Spec : Prop :=
  ∀ n, P14333316290835567838.a n = A161428 (n + 1)

end A161428

/-!
# A161430: Fractal triangle whose virtual skeleton is a polyedge as the Y-toothpick structure of A160120.

The programs for A161430, there is no canonical definition to state claims against.
-/

/-! ## A161430.P10441347226336671037

`3*A161429(n)`
-/

namespace A161430.P10441347226336671037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A161429 n

end

end A161430.P10441347226336671037

/-!
# A161434: Number of 6-compositions.

The programs for A161434, the canonical program `A161434.P13510125948012035342` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161434 has offset 0).

The definition of A161434 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161434.P13510125948012035342

`ogf((1-6x+15x^2-20x^3+15x^4-6x^5+x^6)/(1-12x+30x^2-40x^3+30x^4-12x^5+2x^6))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161434

/-- `ogf((1-6x+15x^2-20x^3+15x^4-6x^5+x^6)/(1-12x+30x^2-40x^3+30x^4-12x^5+2x^6))` -/
def P13510125948012035342.Spec : Prop :=
  ∀ n, P13510125948012035342.a n = A161434 n

theorem P13510125948012035342.correct : P13510125948012035342.Spec := by
  intro n
  simp only [A161434]

end A161434

/-! ## A161434.P9515916705713263414

`A261780(eq[6, A025581(n)])`
-/

namespace A161434.P9515916705713263414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261780 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A161434.P9515916705713263414

namespace A161434

/-- `A261780(eq[6, A025581(n)])` -/
def P9515916705713263414.Spec : Prop :=
  ∀ n, P9515916705713263414.a n = A161434 n

end A161434

/-!
# A161435: Number of reduced words of length n in the Weyl group A_3 (or D_3).

The programs for A161435, the canonical program `A161435.P5673972163751084582` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161435 has offset 0).

The definition of A161435 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161435.P5673972163751084582

`ceil(C(6, n)^γ)`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161435

/-- `ceil(C(6, n)^γ)` -/
def P5673972163751084582.Spec : Prop :=
  ∀ n, P5673972163751084582.a n = A161435 n

theorem P5673972163751084582.correct : P5673972163751084582.Spec := by
  intro n
  simp only [A161435]

end A161435

/-!
# A161436: Number of reduced words of length n in the Weyl group A_4.

The programs for A161436, the canonical program `A161436.P16118901161109358996` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161436 has offset 0).

The definition of A161436 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161436.P16118901161109358996

`floor(sqrt(2*C(10, n)))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161436

/-- `floor(sqrt(2*C(10, n)))` -/
def P16118901161109358996.Spec : Prop :=
  ∀ n, (P16118901161109358996.a n : ℤ) = A161436 n

theorem P16118901161109358996.correct : P16118901161109358996.Spec := by
  intro n
  simp only [A161436]

end A161436

/-!
# A161437: Number of reduced words of length n in the Weyl group A_5.

The programs for A161437, there is no canonical definition to state claims against.
-/

/-! ## A161437.P501308068313395099

`A177517(A166136(n+5)+1)`
-/

namespace A161437.P501308068313395099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A166136 (n + 5) + 1).toNat

end

end A161437.P501308068313395099

/-!
# A161438: Number of reduced words of length n in the Weyl group A_6.

The programs for A161438, there is no canonical definition to state claims against.
-/

/-! ## A161438.P16661875535106120507

`A177517(A000217(n+7)+8)`
-/

namespace A161438.P16661875535106120507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A000217 (n + 7) + 8).toNat

end

end A161438.P16661875535106120507

/-!
# A161439: Number of reduced words of length n in the Weyl group A_7.

The programs for A161439, there is no canonical definition to state claims against.
-/

/-! ## A161439.P8125541879190511785

`A177517(A000096(n+7)+10)`
-/

namespace A161439.P8125541879190511785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A000096 (n + 7) + 10).toNat

end

end A161439.P8125541879190511785

/-!
# A161440: Numbers m such that A160700(m) = 0.

The programs for A161440, there is no canonical definition to state claims against.
-/

/-! ## A161440.P10017848596786188700

`xor(1, A161441(1+n))`
-/

namespace A161440.P10017848596786188700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161441 (1 + n))

end

end A161440.P10017848596786188700

/-! ## A161440.P10475316093417749170

`xor(2, A161442(1+n))`
-/

namespace A161440.P10475316093417749170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161442 (1 + n))

end

end A161440.P10475316093417749170

/-! ## A161440.P11003581462002824870

`xor(3, A161443(1+n))`
-/

namespace A161440.P11003581462002824870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161443 (1 + n))

end

end A161440.P11003581462002824870

/-! ## A161440.P8677701863787993841

`xor(4, A161444(1+n))`
-/

namespace A161440.P8677701863787993841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161444 (1 + n))

end

end A161440.P8677701863787993841

/-! ## A161440.P14928707497080844439

`xor(5, A161445(1+n))`
-/

namespace A161440.P14928707497080844439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161445 (1 + n))

end

end A161440.P14928707497080844439

/-! ## A161440.P2102517340775981437

`xor(6, A161446(n+1))`
-/

namespace A161440.P2102517340775981437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161446 (n + 1))

end

end A161440.P2102517340775981437

/-! ## A161440.P16239842456090165836

`xor(7, A161447(n+1))`
-/

namespace A161440.P16239842456090165836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161447 (n + 1))

end

end A161440.P16239842456090165836

/-! ## A161440.P11525270180018030657

`xor(8, A161448(n+1))`
-/

namespace A161440.P11525270180018030657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161448 (n + 1))

end

end A161440.P11525270180018030657

/-! ## A161440.P5095558773299503091

`xor(9, A161449(n+1))`
-/

namespace A161440.P5095558773299503091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161449 (n + 1))

end

end A161440.P5095558773299503091

/-! ## A161440.P15061971043764317660

`xor(11, A161451(n+1))`
-/

namespace A161440.P15061971043764317660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161451 (n + 1))

end

end A161440.P15061971043764317660

/-! ## A161440.P9539338416215777169

`A160700(n)+A008598(n)`
-/

namespace A161440.P9539338416215777169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160700 n + A008598 n

end

end A161440.P9539338416215777169

/-! ## A161440.P6273067540759965847

`A158057(n)+A160700(n)-1`
-/

namespace A161440.P6273067540759965847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n + (A160700 n - 1)

end

end A161440.P6273067540759965847

/-! ## A161440.P3105885087622432507

`xor(A158057(n), A160700(xor(1, n)))`
-/

namespace A161440.P3105885087622432507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A158057 n) (A160700 (Nat.xor 1 n))

end

end A161440.P3105885087622432507

/-! ## A161440.P14138450064853102598

`A008599(n)+A160700(n)-n`
-/

namespace A161440.P14138450064853102598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008599 n + (A160700 n - (n : ℤ))

end

end A161440.P14138450064853102598

/-! ## A161440.P14007402178328650482

`A161441(n+1)+A161442(n+1)-A161443(n+1)`
-/

namespace A161440.P14007402178328650482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161442 (n + 1) - A161443 (n + 1))

end

end A161440.P14007402178328650482

/-! ## A161440.P18384283353605055123

`A161441(n+1)+A161444(n+1)-A161445(n+1)`
-/

namespace A161440.P18384283353605055123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161444 (n + 1) - A161445 (n + 1))

end

end A161440.P18384283353605055123

/-! ## A161440.P4079552422925481407

`A161442(n+1)+A161444(n+1)-A161446(n+1)`
-/

namespace A161440.P4079552422925481407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161444 (n + 1) - A161446 (n + 1))

end

end A161440.P4079552422925481407

/-! ## A161440.P4234208007138588674

`A161442(n+1)+A161445(n+1)-A161447(n+1)`
-/

namespace A161440.P4234208007138588674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161445 (n + 1) - A161447 (n + 1))

end

end A161440.P4234208007138588674

/-! ## A161440.P7458366406664619723

`A161444(n+1)+A161443(n+1)-A161447(n+1)`
-/

namespace A161440.P7458366406664619723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + A161443 (n + 1) - A161447 (n + 1)

end

end A161440.P7458366406664619723

/-! ## A161440.P9833434043564413663

`A161441(n+1)+A161448(n+1)-A161449(n+1)`
-/

namespace A161440.P9833434043564413663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161448 (n + 1) - A161449 (n + 1))

end

end A161440.P9833434043564413663

/-!
# A161441: Numbers n such that A160700(n) = 1.

The programs for A161441, there is no canonical definition to state claims against.
-/

/-! ## A161441.P5496475386398598555

`xor(1, A161440(1+n))`
-/

namespace A161441.P5496475386398598555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161440 (1 + n))

end

end A161441.P5496475386398598555

/-! ## A161441.P8291804809810087536

`xor(2, A161443(1+n))`
-/

namespace A161441.P8291804809810087536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161443 (1 + n))

end

end A161441.P8291804809810087536

/-! ## A161441.P8391431517477764749

`xor(3, A161442(1+n))`
-/

namespace A161441.P8391431517477764749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161442 (1 + n))

end

end A161441.P8391431517477764749

/-! ## A161441.P12019350471339731637

`xor(4, A161445(1+n))`
-/

namespace A161441.P12019350471339731637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161445 (1 + n))

end

end A161441.P12019350471339731637

/-! ## A161441.P10478165471469529713

`xor(5, A161444(n+1))`
-/

namespace A161441.P10478165471469529713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161444 (n + 1))

end

end A161441.P10478165471469529713

/-! ## A161441.P4529889420323779995

`xor(6, A161447(n+1))`
-/

namespace A161441.P4529889420323779995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161447 (n + 1))

end

end A161441.P4529889420323779995

/-! ## A161441.P200775075029620004

`xor(7, A161446(n+1))`
-/

namespace A161441.P200775075029620004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161446 (n + 1))

end

end A161441.P200775075029620004

/-! ## A161441.P9026476749836821474

`xor(8, A161449(n+1))`
-/

namespace A161441.P9026476749836821474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161449 (n + 1))

end

end A161441.P9026476749836821474

/-! ## A161441.P3578615131544245297

`xor(9, A161448(n+1))`
-/

namespace A161441.P3578615131544245297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161448 (n + 1))

end

end A161441.P3578615131544245297

/-! ## A161441.P1453586184873779665

`xor(11, A161450(n+1))`
-/

namespace A161441.P1453586184873779665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161450 (n + 1))

end

end A161441.P1453586184873779665

/-! ## A161441.P11859944411231901971

`xor(4*7/2, A161455(n+1))`
-/

namespace A161441.P11859944411231901971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway (4 * ((7 : ℚ) / 2))) (A161455 (n + 1))

end

end A161441.P11859944411231901971

/-! ## A161441.P7931583218329210544

`xor(A158057(n), A160700(n))`
-/

namespace A161441.P7931583218329210544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A158057 n) (A160700 n)

end

end A161441.P7931583218329210544

/-! ## A161441.P18429661988878722269

`A161440(n+1)+A161443(n+1)-A161442(n+1)`
-/

namespace A161441.P18429661988878722269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161443 (n + 1) - A161442 (n + 1))

end

end A161441.P18429661988878722269

/-! ## A161441.P2833996563537078730

`A161440(n+1)+A161445(n+1)-A161444(n+1)`
-/

namespace A161441.P2833996563537078730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161445 (n + 1) - A161444 (n + 1))

end

end A161441.P2833996563537078730

/-! ## A161441.P13067665541278819192

`A161442(n+1)+A161445(n+1)-A161446(n+1)`
-/

namespace A161441.P13067665541278819192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161445 (n + 1) - A161446 (n + 1))

end

end A161441.P13067665541278819192

/-! ## A161441.P13282700759462825023

`A161443(n+1)+A161444(n+1)-A161446(n+1)`
-/

namespace A161441.P13282700759462825023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161444 (n + 1) - A161446 (n + 1))

end

end A161441.P13282700759462825023

/-! ## A161441.P13180390532017448544

`A161443(n+1)+A161445(n+1)-A161447(n+1)`
-/

namespace A161441.P13180390532017448544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161445 (n + 1) - A161447 (n + 1))

end

end A161441.P13180390532017448544

/-! ## A161441.P6566208988138745343

`A161442(n+1)+A161449(n+1)-A161450(n+1)`
-/

namespace A161441.P6566208988138745343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161449 (n + 1) - A161450 (n + 1))

end

end A161441.P6566208988138745343

/-! ## A161441.P1016481421401775726

`A161444(n+1)+A161449(n+1)-A161452(n+1)`
-/

namespace A161441.P1016481421401775726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161449 (n + 1) - A161452 (n + 1))

end

end A161441.P1016481421401775726

/-! ## A161441.P1224765670508819569

`A161445(n+1)+A161448(n+1)-A161452(n+1)`
-/

namespace A161441.P1224765670508819569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161445 (n + 1) + (A161448 (n + 1) - A161452 (n + 1))

end

end A161441.P1224765670508819569

/-!
# A161442: Numbers n such that A160700(n) = 2.

The programs for A161442, there is no canonical definition to state claims against.
-/

/-! ## A161442.P2259349215871331109

`xor(1, A161443(1+n))`
-/

namespace A161442.P2259349215871331109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161443 (1 + n))

end

end A161442.P2259349215871331109

/-! ## A161442.P1831491194823110043

`xor(2, A161440(1+n))`
-/

namespace A161442.P1831491194823110043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161440 (1 + n))

end

end A161442.P1831491194823110043

/-! ## A161442.P6144537253084455816

`xor(3, A161441(1+n))`
-/

namespace A161442.P6144537253084455816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161441 (1 + n))

end

end A161442.P6144537253084455816

/-! ## A161442.P164828191274675340

`xor(4, A161446(1+n))`
-/

namespace A161442.P164828191274675340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161446 (1 + n))

end

end A161442.P164828191274675340

/-! ## A161442.P14371718011630730219

`xor(5, A161447(1+n))`
-/

namespace A161442.P14371718011630730219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161447 (1 + n))

end

end A161442.P14371718011630730219

/-! ## A161442.P11905150966039391000

`xor(6, A161444(n+1))`
-/

namespace A161442.P11905150966039391000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161444 (n + 1))

end

end A161442.P11905150966039391000

/-! ## A161442.P10225845684583748588

`xor(7, A161445(n+1))`
-/

namespace A161442.P10225845684583748588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161445 (n + 1))

end

end A161442.P10225845684583748588

/-! ## A161442.P703893091764962444

`xor(8, A161450(n+1))`
-/

namespace A161442.P703893091764962444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161450 (n + 1))

end

end A161442.P703893091764962444

/-! ## A161442.P7625154544260205016

`xor(9, A161451(n+1))`
-/

namespace A161442.P7625154544260205016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161451 (n + 1))

end

end A161442.P7625154544260205016

/-! ## A161442.P6308998708842493037

`xor(10, A161448(n+1))`
-/

namespace A161442.P6308998708842493037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 10 (A161448 (n + 1))

end

end A161442.P6308998708842493037

/-! ## A161442.P6193791821372670160

`xor(11, A161449(n+1))`
-/

namespace A161442.P6193791821372670160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161449 (n + 1))

end

end A161442.P6193791821372670160

/-! ## A161442.P2750049335397700145

`xor(4*7/2, A161452(n+1))`
-/

namespace A161442.P2750049335397700145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.roundAway (4 * ((7 : ℚ) / 2))) (A161452 (n + 1))

end

end A161442.P2750049335397700145

/-! ## A161442.P12957529670925685418

`xor(A158057(n)+1, A160700(n))`
-/

namespace A161442.P12957529670925685418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A158057 n + 1) (A160700 n)

end

end A161442.P12957529670925685418

/-! ## A161442.P15169961362494151394

`xor(A119413(n+1)-2, A160700(n))`
-/

namespace A161442.P15169961362494151394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A119413 (n + 1) - 2) (A160700 n)

end

end A161442.P15169961362494151394

/-! ## A161442.P11217790721657231950

`A161440(n+1)+A161443(n+1)-A161441(n+1)`
-/

namespace A161442.P11217790721657231950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161443 (n + 1) - A161441 (n + 1))

end

end A161442.P11217790721657231950

/-! ## A161442.P2659780939733457370

`A161440(n+1)+A161446(n+1)-A161444(n+1)`
-/

namespace A161442.P2659780939733457370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161446 (n + 1) - A161444 (n + 1))

end

end A161442.P2659780939733457370

/-! ## A161442.P5546329435383860613

`A161440(n+1)+A161447(n+1)-A161445(n+1)`
-/

namespace A161442.P5546329435383860613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161447 (n + 1) - A161445 (n + 1))

end

end A161442.P5546329435383860613

/-! ## A161442.P17934188685120096889

`A161441(n+1)+A161446(n+1)-A161445(n+1)`
-/

namespace A161442.P17934188685120096889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161446 (n + 1) - A161445 (n + 1))

end

end A161442.P17934188685120096889

/-! ## A161442.P497607864599182646

`A161443(n+1)+A161444(n+1)-A161445(n+1)`
-/

namespace A161442.P497607864599182646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161444 (n + 1) - A161445 (n + 1))

end

end A161442.P497607864599182646

/-! ## A161442.P18112559420799177337

`A161441(n+1)+A161450(n+1)-A161449(n+1)`
-/

namespace A161442.P18112559420799177337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161450 (n + 1) - A161449 (n + 1))

end

end A161442.P18112559420799177337

/-!
# A161443: Numbers m such that A160700(m) = 3.

The programs for A161443, there is no canonical definition to state claims against.
-/

/-! ## A161443.P1124815887542467685

`xor(1, A161442(1+n))`
-/

namespace A161443.P1124815887542467685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161442 (1 + n))

end

end A161443.P1124815887542467685

/-! ## A161443.P11602852862238512619

`xor(2, A161441(1+n))`
-/

namespace A161443.P11602852862238512619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161441 (1 + n))

end

end A161443.P11602852862238512619

/-! ## A161443.P10115541324507717520

`xor(3, A161440(1+n))`
-/

namespace A161443.P10115541324507717520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161440 (1 + n))

end

end A161443.P10115541324507717520

/-! ## A161443.P10280909995624406562

`xor(4, A161447(1+n))`
-/

namespace A161443.P10280909995624406562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161447 (1 + n))

end

end A161443.P10280909995624406562

/-! ## A161443.P10406051800954467011

`xor(5, A161446(n+1))`
-/

namespace A161443.P10406051800954467011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161446 (n + 1))

end

end A161443.P10406051800954467011

/-! ## A161443.P12179727005996949768

`xor(6, A161445(n+1))`
-/

namespace A161443.P12179727005996949768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161445 (n + 1))

end

end A161443.P12179727005996949768

/-! ## A161443.P11088402889465047442

`xor(7, A161444(n+1))`
-/

namespace A161443.P11088402889465047442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161444 (n + 1))

end

end A161443.P11088402889465047442

/-! ## A161443.P16265524883663133262

`xor(8, A161451(n+1))`
-/

namespace A161443.P16265524883663133262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161451 (n + 1))

end

end A161443.P16265524883663133262

/-! ## A161443.P8140804673897835903

`xor(9, A161450(n+1))`
-/

namespace A161443.P8140804673897835903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161450 (n + 1))

end

end A161443.P8140804673897835903

/-! ## A161443.P5774689171187807040

`xor(11, A161448(n+1))`
-/

namespace A161443.P5774689171187807040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161448 (n + 1))

end

end A161443.P5774689171187807040

/-! ## A161443.P1862175633465588421

`xor(A158057(n)+2, A160700(n))`
-/

namespace A161443.P1862175633465588421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A158057 n + 2) (A160700 n)

end

end A161443.P1862175633465588421

/-! ## A161443.P1368732298497636701

`xor(A158057(n), A160700(xor(2, n)))`
-/

namespace A161443.P1368732298497636701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A158057 n) (A160700 (Nat.xor 2 n))

end

end A161443.P1368732298497636701

/-! ## A161443.P2638434707450304448

`xor(A119413(n+1)-1, A160700(n))`
-/

namespace A161443.P2638434707450304448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A119413 (n + 1) - 1) (A160700 n)

end

end A161443.P2638434707450304448

/-! ## A161443.P15249410016229210447

`A161441(n+1)+A161442(n+1)-A161440(n+1)`
-/

namespace A161443.P15249410016229210447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161442 (n + 1) - A161440 (n + 1))

end

end A161443.P15249410016229210447

/-! ## A161443.P15217593396962813736

`A161440(n+1)+A161447(n+1)-A161444(n+1)`
-/

namespace A161443.P15217593396962813736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161447 (n + 1) - A161444 (n + 1))

end

end A161443.P15217593396962813736

/-! ## A161443.P16327812800342239464

`A161441(n+1)+A161446(n+1)-A161444(n+1)`
-/

namespace A161443.P16327812800342239464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161446 (n + 1) - A161444 (n + 1))

end

end A161443.P16327812800342239464

/-! ## A161443.P588715813989737422

`A161442(n+1)+A161445(n+1)-A161444(n+1)`
-/

namespace A161443.P588715813989737422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161445 (n + 1) - A161444 (n + 1))

end

end A161443.P588715813989737422

/-! ## A161443.P14124427418758169798

`A161441(n+1)+A161447(n+1)-A161445(n+1)`
-/

namespace A161443.P14124427418758169798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161447 (n + 1) - A161445 (n + 1))

end

end A161443.P14124427418758169798

/-! ## A161443.P9287036725330467952

`A161441(n+1)+A161450(n+1)-A161448(n+1)`
-/

namespace A161443.P9287036725330467952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161450 (n + 1) - A161448 (n + 1))

end

end A161443.P9287036725330467952

/-! ## A161443.P7563480017028020573

`A161449(n+1)+A161442(n+1)-A161448(n+1)`
-/

namespace A161443.P7563480017028020573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161449 (n + 1) + A161442 (n + 1) - A161448 (n + 1)

end

end A161443.P7563480017028020573

/-!
# A161444: Numbers n such that A160700(n) = 4.

The programs for A161444, there is no canonical definition to state claims against.
-/

/-! ## A161444.P11824755919549197075

`xor(1, A161445(1+n))`
-/

namespace A161444.P11824755919549197075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161445 (1 + n))

end

end A161444.P11824755919549197075

/-! ## A161444.P8243221809862469103

`xor(2, A161446(1+n))`
-/

namespace A161444.P8243221809862469103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161446 (1 + n))

end

end A161444.P8243221809862469103

/-! ## A161444.P9447673199688312833

`xor(3, A161447(1+n))`
-/

namespace A161444.P9447673199688312833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161447 (1 + n))

end

end A161444.P9447673199688312833

/-! ## A161444.P7637003575889995469

`xor(4, A161440(1+n))`
-/

namespace A161444.P7637003575889995469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161440 (1 + n))

end

end A161444.P7637003575889995469

/-! ## A161444.P4500734423845604908

`xor(5, A161441(n+1))`
-/

namespace A161444.P4500734423845604908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161441 (n + 1))

end

end A161444.P4500734423845604908

/-! ## A161444.P4778279644482391220

`xor(6, A161442(n+1))`
-/

namespace A161444.P4778279644482391220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161442 (n + 1))

end

end A161444.P4778279644482391220

/-! ## A161444.P15301565617228089755

`xor(7, A161443(n+1))`
-/

namespace A161444.P15301565617228089755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161443 (n + 1))

end

end A161444.P15301565617228089755

/-! ## A161444.P12403739216443288969

`xor(8, A161452(n+1))`
-/

namespace A161444.P12403739216443288969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161452 (n + 1))

end

end A161444.P12403739216443288969

/-! ## A161444.P775935203933868214

`xor(9, A161453(n+1))`
-/

namespace A161444.P775935203933868214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161453 (n + 1))

end

end A161444.P775935203933868214

/-! ## A161444.P18294198479473150057

`xor(10, A161454(n+1))`
-/

namespace A161444.P18294198479473150057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 10 (A161454 (n + 1))

end

end A161444.P18294198479473150057

/-! ## A161444.P8526437629170766444

`xor(11, A161455(n+1))`
-/

namespace A161444.P8526437629170766444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161455 (n + 1))

end

end A161444.P8526437629170766444

/-! ## A161444.P14294835868778388072

`xor(A119413(n+1), A160700(n))`
-/

namespace A161444.P14294835868778388072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A119413 (n + 1)) (A160700 n)

end

end A161444.P14294835868778388072

/-! ## A161444.P9525505761308956770

`A161440(n+1)+A161445(n+1)-A161441(n+1)`
-/

namespace A161444.P9525505761308956770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161445 (n + 1) - A161441 (n + 1))

end

end A161444.P9525505761308956770

/-! ## A161444.P15120914695276317188

`A161440(n+1)+A161446(n+1)-A161442(n+1)`
-/

namespace A161444.P15120914695276317188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161446 (n + 1) - A161442 (n + 1))

end

end A161444.P15120914695276317188

/-! ## A161444.P13469268978066528356

`A161440(n+1)+A161447(n+1)-A161443(n+1)`
-/

namespace A161444.P13469268978066528356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161447 (n + 1) - A161443 (n + 1))

end

end A161444.P13469268978066528356

/-! ## A161444.P14720244805564467196

`A161441(n+1)+A161446(n+1)-A161443(n+1)`
-/

namespace A161444.P14720244805564467196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161446 (n + 1) - A161443 (n + 1))

end

end A161444.P14720244805564467196

/-! ## A161444.P153782113350313496

`A161442(n+1)+A161445(n+1)-A161443(n+1)`
-/

namespace A161444.P153782113350313496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161445 (n + 1) - A161443 (n + 1))

end

end A161444.P153782113350313496

/-! ## A161444.P2856281952235479100

`A161441(n+1)+A161452(n+1)-A161449(n+1)`
-/

namespace A161444.P2856281952235479100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161452 (n + 1) - A161449 (n + 1))

end

end A161444.P2856281952235479100

/-! ## A161444.P8366588551380197663

`A161445(n+1)+A161448(n+1)-A161449(n+1)`
-/

namespace A161444.P8366588551380197663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161445 (n + 1) + (A161448 (n + 1) - A161449 (n + 1))

end

end A161444.P8366588551380197663

/-! ## A161444.P9953707722526161102

`A004443(A161446(n+1))`
-/

namespace A161444.P9953707722526161102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004443 (A161446 (n + 1)).toNat

end

end A161444.P9953707722526161102

/-!
# A161445: Numbers n such that A160700(n) = 5.

The programs for A161445, there is no canonical definition to state claims against.
-/

/-! ## A161445.P11342151690826801734

`xor(1, A161444(1+n))`
-/

namespace A161445.P11342151690826801734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161444 (1 + n))

end

end A161445.P11342151690826801734

/-! ## A161445.P11179294256914811971

`xor(2, A161447(1+n))`
-/

namespace A161445.P11179294256914811971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161447 (1 + n))

end

end A161445.P11179294256914811971

/-! ## A161445.P12697051311940574425

`xor(3, A161446(1+n))`
-/

namespace A161445.P12697051311940574425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161446 (1 + n))

end

end A161445.P12697051311940574425

/-! ## A161445.P13756356379246149653

`xor(4, A161441(1+n))`
-/

namespace A161445.P13756356379246149653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161441 (1 + n))

end

end A161445.P13756356379246149653

/-! ## A161445.P7748652957782672700

`xor(5, A161440(1+n))`
-/

namespace A161445.P7748652957782672700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161440 (1 + n))

end

end A161445.P7748652957782672700

/-! ## A161445.P16273171832444655109

`xor(6, A161443(n+1))`
-/

namespace A161445.P16273171832444655109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161443 (n + 1))

end

end A161445.P16273171832444655109

/-! ## A161445.P9133240127294492791

`xor(7, A161442(n+1))`
-/

namespace A161445.P9133240127294492791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161442 (n + 1))

end

end A161445.P9133240127294492791

/-! ## A161445.P3941599550105330647

`xor(8, A161453(n+1))`
-/

namespace A161445.P3941599550105330647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161453 (n + 1))

end

end A161445.P3941599550105330647

/-! ## A161445.P17588658767198230091

`xor(9, A161452(n+1))`
-/

namespace A161445.P17588658767198230091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161452 (n + 1))

end

end A161445.P17588658767198230091

/-! ## A161445.P6568197065888531233

`xor(11, A161454(n+1))`
-/

namespace A161445.P6568197065888531233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161454 (n + 1))

end

end A161445.P6568197065888531233

/-! ## A161445.P4587597633249207612

`xor(A119413(n+1)+1, A160700(n))`
-/

namespace A161445.P4587597633249207612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A119413 (n + 1) + 1) (A160700 n)

end

end A161445.P4587597633249207612

/-! ## A161445.P17923817077952208394

`A161441(n+1)+A161444(n+1)-A161440(n+1)`
-/

namespace A161445.P17923817077952208394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161444 (n + 1) - A161440 (n + 1))

end

end A161445.P17923817077952208394

/-! ## A161445.P1780748293309170450

`A161440(n+1)+A161447(n+1)-A161442(n+1)`
-/

namespace A161445.P1780748293309170450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161447 (n + 1) - A161442 (n + 1))

end

end A161445.P1780748293309170450

/-! ## A161445.P12470981890465768986

`A161441(n+1)+A161446(n+1)-A161442(n+1)`
-/

namespace A161445.P12470981890465768986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161446 (n + 1) - A161442 (n + 1))

end

end A161445.P12470981890465768986

/-! ## A161445.P8379660741859913040

`A161443(n+1)+A161444(n+1)-A161442(n+1)`
-/

namespace A161445.P8379660741859913040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161444 (n + 1) - A161442 (n + 1))

end

end A161445.P8379660741859913040

/-! ## A161445.P5549986350640942956

`A161441(n+1)+A161447(n+1)-A161443(n+1)`
-/

namespace A161445.P5549986350640942956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161447 (n + 1) - A161443 (n + 1))

end

end A161445.P5549986350640942956

/-! ## A161445.P108388791826827903

`A161441(n+1)+A161452(n+1)-A161448(n+1)`
-/

namespace A161445.P108388791826827903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161452 (n + 1) - A161448 (n + 1))

end

end A161445.P108388791826827903

/-! ## A161445.P8670870985911062904

`A161444(n+1)+A161449(n+1)-A161448(n+1)`
-/

namespace A161445.P8670870985911062904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161449 (n + 1) - A161448 (n + 1))

end

end A161445.P8670870985911062904

/-! ## A161445.P6030938891723166647

`A161441(n+1)+A161453(n+1)-A161449(n+1)`
-/

namespace A161445.P6030938891723166647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161453 (n + 1) - A161449 (n + 1))

end

end A161445.P6030938891723166647

/-! ## A161445.P4133980889475267102

`A161446(n+1)+A161449(n+1)-A161450(n+1)`
-/

namespace A161445.P4133980889475267102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161446 (n + 1) + (A161449 (n + 1) - A161450 (n + 1))

end

end A161445.P4133980889475267102

/-!
# A161446: Numbers n such that A160700(n) = 6.

The programs for A161446, there is no canonical definition to state claims against.
-/

/-! ## A161446.P7437419098514628938

`xor(1, A161447(1+n))`
-/

namespace A161446.P7437419098514628938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161447 (1 + n))

end

end A161446.P7437419098514628938

/-! ## A161446.P2551871297055993139

`xor(2, A161444(1+n))`
-/

namespace A161446.P2551871297055993139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161444 (1 + n))

end

end A161446.P2551871297055993139

/-! ## A161446.P13595019082057515117

`xor(3, A161445(1+n))`
-/

namespace A161446.P13595019082057515117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161445 (1 + n))

end

end A161446.P13595019082057515117

/-! ## A161446.P7161186394212858130

`xor(4, A161442(n+1))`
-/

namespace A161446.P7161186394212858130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161442 (n + 1))

end

end A161446.P7161186394212858130

/-! ## A161446.P3041014545835490710

`xor(5, A161443(n+1))`
-/

namespace A161446.P3041014545835490710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161443 (n + 1))

end

end A161446.P3041014545835490710

/-! ## A161446.P11849120086060240781

`xor(6, A161440(n+1))`
-/

namespace A161446.P11849120086060240781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161440 (n + 1))

end

end A161446.P11849120086060240781

/-! ## A161446.P5762195203364426921

`xor(7, A161441(n+1))`
-/

namespace A161446.P5762195203364426921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161441 (n + 1))

end

end A161446.P5762195203364426921

/-! ## A161446.P17282787928556681257

`xor(8, A161454(n+1))`
-/

namespace A161446.P17282787928556681257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161454 (n + 1))

end

end A161446.P17282787928556681257

/-! ## A161446.P6487459567849121925

`xor(9, A161455(n+1))`
-/

namespace A161446.P6487459567849121925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161455 (n + 1))

end

end A161446.P6487459567849121925

/-! ## A161446.P14984189023505970519

`xor(11, A161453(n+1))`
-/

namespace A161446.P14984189023505970519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161453 (n + 1))

end

end A161446.P14984189023505970519

/-! ## A161446.P319856730963925577

`xor(A051062(n)-2, A160700(n))`
-/

namespace A161446.P319856730963925577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A051062 n - 2) (A160700 n)

end

end A161446.P319856730963925577

/-! ## A161446.P8024493522577874827

`xor(A119413(n+1)+2, A160700(n))`
-/

namespace A161446.P8024493522577874827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A119413 (n + 1) + 2) (A160700 n)

end

end A161446.P8024493522577874827

/-! ## A161446.P10786774090854120561

`A161442(n+1)+A161444(n+1)-A161440(n+1)`
-/

namespace A161446.P10786774090854120561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161444 (n + 1) - A161440 (n + 1))

end

end A161446.P10786774090854120561

/-! ## A161446.P16600943251994216326

`A161440(n+1)+A161447(n+1)-A161441(n+1)`
-/

namespace A161446.P16600943251994216326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161447 (n + 1) - A161441 (n + 1))

end

end A161446.P16600943251994216326

/-! ## A161446.P17816895828801141236

`A161442(n+1)+A161445(n+1)-A161441(n+1)`
-/

namespace A161446.P17816895828801141236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161445 (n + 1) - A161441 (n + 1))

end

end A161446.P17816895828801141236

/-! ## A161446.P17670459771288310215

`A161443(n+1)+A161444(n+1)-A161441(n+1)`
-/

namespace A161446.P17670459771288310215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161444 (n + 1) - A161441 (n + 1))

end

end A161446.P17670459771288310215

/-! ## A161446.P17350332283001154165

`A161442(n+1)+A161447(n+1)-A161443(n+1)`
-/

namespace A161446.P17350332283001154165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161447 (n + 1) - A161443 (n + 1))

end

end A161446.P17350332283001154165

/-! ## A161446.P11468314810924639583

`A161447(n+1)+A161444(n+1)-A161445(n+1)`
-/

namespace A161446.P11468314810924639583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161447 (n + 1) + A161444 (n + 1) - A161445 (n + 1)

end

end A161446.P11468314810924639583

/-! ## A161446.P4135893039055768519

`A161440(n+1)+A161454(n+1)-A161448(n+1)`
-/

namespace A161446.P4135893039055768519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161454 (n + 1) - A161448 (n + 1))

end

end A161446.P4135893039055768519

/-! ## A161446.P16890426829292310564

`A161442(n+1)+A161452(n+1)-A161448(n+1)`
-/

namespace A161446.P16890426829292310564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161452 (n + 1) - A161448 (n + 1))

end

end A161446.P16890426829292310564

/-!
# A161447: Numbers n such that A160700(n) = 7.

The programs for A161447, there is no canonical definition to state claims against.
-/

/-! ## A161447.P14669287051821226150

`xor(1, A161446(1+n))`
-/

namespace A161447.P14669287051821226150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161446 (1 + n))

end

end A161447.P14669287051821226150

/-! ## A161447.P18347284359107407837

`xor(2, A161445(1+n))`
-/

namespace A161447.P18347284359107407837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161445 (1 + n))

end

end A161447.P18347284359107407837

/-! ## A161447.P13212738753394087214

`xor(3, A161444(1+n))`
-/

namespace A161447.P13212738753394087214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161444 (1 + n))

end

end A161447.P13212738753394087214

/-! ## A161447.P12741637912279287757

`xor(4, A161443(1+n))`
-/

namespace A161447.P12741637912279287757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161443 (1 + n))

end

end A161447.P12741637912279287757

/-! ## A161447.P8730952021642877192

`xor(5, A161442(1+n))`
-/

namespace A161447.P8730952021642877192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161442 (1 + n))

end

end A161447.P8730952021642877192

/-! ## A161447.P14671173912819388962

`xor(6, A161441(n+1))`
-/

namespace A161447.P14671173912819388962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161441 (n + 1))

end

end A161447.P14671173912819388962

/-! ## A161447.P15059065758353417405

`xor(7, A161440(n+1))`
-/

namespace A161447.P15059065758353417405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161440 (n + 1))

end

end A161447.P15059065758353417405

/-! ## A161447.P6605163640740816857

`xor(8, A161455(n+1))`
-/

namespace A161447.P6605163640740816857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161455 (n + 1))

end

end A161447.P6605163640740816857

/-! ## A161447.P6235785430596353264

`xor(9, A161454(n+1))`
-/

namespace A161447.P6235785430596353264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161454 (n + 1))

end

end A161447.P6235785430596353264

/-! ## A161447.P9791176002386736328

`xor(11, A161452(n+1))`
-/

namespace A161447.P9791176002386736328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161452 (n + 1))

end

end A161447.P9791176002386736328

/-! ## A161447.P3990474378162844980

`xor(A051062(n)-1, A160700(n))`
-/

namespace A161447.P3990474378162844980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A051062 n - 1) (A160700 n)

end

end A161447.P3990474378162844980

/-! ## A161447.P11815652153841133763

`A161441(n+1)+A161446(n+1)-A161440(n+1)`
-/

namespace A161447.P11815652153841133763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161446 (n + 1) - A161440 (n + 1))

end

end A161447.P11815652153841133763

/-! ## A161447.P16619511423244457482

`A161442(n+1)+A161445(n+1)-A161440(n+1)`
-/

namespace A161447.P16619511423244457482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161445 (n + 1) - A161440 (n + 1))

end

end A161447.P16619511423244457482

/-! ## A161447.P17500416701646245382

`A161443(n+1)+A161444(n+1)-A161440(n+1)`
-/

namespace A161447.P17500416701646245382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161444 (n + 1) - A161440 (n + 1))

end

end A161447.P17500416701646245382

/-! ## A161447.P8081328794289715062

`A161443(n+1)+A161445(n+1)-A161441(n+1)`
-/

namespace A161447.P8081328794289715062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161445 (n + 1) - A161441 (n + 1))

end

end A161447.P8081328794289715062

/-! ## A161447.P268111515030852139

`A161443(n+1)+A161446(n+1)-A161442(n+1)`
-/

namespace A161447.P268111515030852139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161446 (n + 1) - A161442 (n + 1))

end

end A161447.P268111515030852139

/-! ## A161447.P1442784234320940394

`A161445(n+1)+A161446(n+1)-A161444(n+1)`
-/

namespace A161447.P1442784234320940394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161445 (n + 1) + (A161446 (n + 1) - A161444 (n + 1))

end

end A161447.P1442784234320940394

/-! ## A161447.P15198245861728024275

`A161441(n+1)+A161454(n+1)-A161448(n+1)`
-/

namespace A161447.P15198245861728024275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161454 (n + 1) - A161448 (n + 1))

end

end A161447.P15198245861728024275

/-! ## A161447.P11731261152995238853

`A161442(n+1)+A161453(n+1)-A161448(n+1)`
-/

namespace A161447.P11731261152995238853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161453 (n + 1) - A161448 (n + 1))

end

end A161447.P11731261152995238853

/-! ## A161447.P10397982604485360446

`A161450(n+1)+A161445(n+1)-A161448(n+1)`
-/

namespace A161447.P10397982604485360446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161450 (n + 1) + A161445 (n + 1) - A161448 (n + 1)

end

end A161447.P10397982604485360446

/-!
# A161448: Numbers n such that A160700(n) = 8.

The programs for A161448, there is no canonical definition to state claims against.
-/

/-! ## A161448.P12938217154071866767

`xor(1, A161449(1+n))`
-/

namespace A161448.P12938217154071866767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161449 (1 + n))

end

end A161448.P12938217154071866767

/-! ## A161448.P13049864264121584190

`xor(2, A161450(1+n))`
-/

namespace A161448.P13049864264121584190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161450 (1 + n))

end

end A161448.P13049864264121584190

/-! ## A161448.P11249682261403733692

`xor(3, A161451(n+1))`
-/

namespace A161448.P11249682261403733692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161451 (n + 1))

end

end A161448.P11249682261403733692

/-! ## A161448.P14064847223126738898

`xor(4, A161452(1+n))`
-/

namespace A161448.P14064847223126738898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161452 (1 + n))

end

end A161448.P14064847223126738898

/-! ## A161448.P189761718064586424

`xor(5, A161453(1+n))`
-/

namespace A161448.P189761718064586424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161453 (1 + n))

end

end A161448.P189761718064586424

/-! ## A161448.P16021079881793689498

`xor(6, A161454(n+1))`
-/

namespace A161448.P16021079881793689498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161454 (n + 1))

end

end A161448.P16021079881793689498

/-! ## A161448.P4045937984850361635

`xor(7, A161455(n+1))`
-/

namespace A161448.P4045937984850361635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161455 (n + 1))

end

end A161448.P4045937984850361635

/-! ## A161448.P15289483507894332616

`xor(8, A161440(n+1))`
-/

namespace A161448.P15289483507894332616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161440 (n + 1))

end

end A161448.P15289483507894332616

/-! ## A161448.P4350822734731576861

`xor(9, A161441(n+1))`
-/

namespace A161448.P4350822734731576861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161441 (n + 1))

end

end A161448.P4350822734731576861

/-! ## A161448.P9090566006665276469

`xor(11, A161443(n+1))`
-/

namespace A161448.P9090566006665276469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161443 (n + 1))

end

end A161448.P9090566006665276469

/-! ## A161448.P1068726500634864111

`xor(A051062(n), A160700(n))`
-/

namespace A161448.P1068726500634864111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A051062 n) (A160700 n)

end

end A161448.P1068726500634864111

/-! ## A161448.P3702773049045613485

`A161440(n+1)+A161449(n+1)-A161441(n+1)`
-/

namespace A161448.P3702773049045613485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161449 (n + 1) - A161441 (n + 1))

end

end A161448.P3702773049045613485

/-! ## A161448.P18176365665023149116

`A161440(n+1)+A161450(n+1)-A161442(n+1)`
-/

namespace A161448.P18176365665023149116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161450 (n + 1) - A161442 (n + 1))

end

end A161448.P18176365665023149116

/-! ## A161448.P12134621899498592743

`A161440(n+1)+A161451(n+1)-A161443(n+1)`
-/

namespace A161448.P12134621899498592743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161451 (n + 1) - A161443 (n + 1))

end

end A161448.P12134621899498592743

/-! ## A161448.P2739850946958247657

`A161441(n+1)+A161450(n+1)-A161443(n+1)`
-/

namespace A161448.P2739850946958247657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161450 (n + 1) - A161443 (n + 1))

end

end A161448.P2739850946958247657

/-! ## A161448.P4200717099486987888

`A161442(n+1)+A161449(n+1)-A161443(n+1)`
-/

namespace A161448.P4200717099486987888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161449 (n + 1) - A161443 (n + 1))

end

end A161448.P4200717099486987888

/-! ## A161448.P6212265956221493168

`A161440(n+1)+A161452(n+1)-A161444(n+1)`
-/

namespace A161448.P6212265956221493168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161452 (n + 1) - A161444 (n + 1))

end

end A161448.P6212265956221493168

/-! ## A161448.P1218988979119375059

`A161441(n+1)+A161452(n+1)-A161445(n+1)`
-/

namespace A161448.P1218988979119375059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161452 (n + 1) - A161445 (n + 1))

end

end A161448.P1218988979119375059

/-! ## A161448.P6091179768015968829

`A161444(n+1)+A161449(n+1)-A161445(n+1)`
-/

namespace A161448.P6091179768015968829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161449 (n + 1) - A161445 (n + 1))

end

end A161448.P6091179768015968829

/-! ## A161448.P13842230781227652104

`A161444(n+1)+A161450(n+1)-A161446(n+1)`
-/

namespace A161448.P13842230781227652104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161450 (n + 1) - A161446 (n + 1))

end

end A161448.P13842230781227652104

/-!
# A161449: Numbers n such that A160700(n) = 9.

The programs for A161449, there is no canonical definition to state claims against.
-/

/-! ## A161449.P1061305810303679875

`xor(1, A161448(1+n))`
-/

namespace A161449.P1061305810303679875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161448 (1 + n))

end

end A161449.P1061305810303679875

/-! ## A161449.P7171619549862210244

`xor(2, A161451(1+n))`
-/

namespace A161449.P7171619549862210244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161451 (1 + n))

end

end A161449.P7171619549862210244

/-! ## A161449.P17857030669450398435

`xor(3, A161450(1+n))`
-/

namespace A161449.P17857030669450398435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161450 (1 + n))

end

end A161449.P17857030669450398435

/-! ## A161449.P17538767124084939571

`xor(4, A161453(1+n))`
-/

namespace A161449.P17538767124084939571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161453 (1 + n))

end

end A161449.P17538767124084939571

/-! ## A161449.P2549522088745114474

`xor(5, A161452(n+1))`
-/

namespace A161449.P2549522088745114474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161452 (n + 1))

end

end A161449.P2549522088745114474

/-! ## A161449.P3244970835400695312

`xor(6, A161455(n+1))`
-/

namespace A161449.P3244970835400695312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161455 (n + 1))

end

end A161449.P3244970835400695312

/-! ## A161449.P6258866586956382815

`xor(7, A161454(n+1))`
-/

namespace A161449.P6258866586956382815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161454 (n + 1))

end

end A161449.P6258866586956382815

/-! ## A161449.P2465322306457352642

`xor(8, A161441(n+1))`
-/

namespace A161449.P2465322306457352642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161441 (n + 1))

end

end A161449.P2465322306457352642

/-! ## A161449.P6096827253278608985

`xor(9, A161440(n+1))`
-/

namespace A161449.P6096827253278608985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161440 (n + 1))

end

end A161449.P6096827253278608985

/-! ## A161449.P9877190396675693507

`xor(11, A161442(n+1))`
-/

namespace A161449.P9877190396675693507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161442 (n + 1))

end

end A161449.P9877190396675693507

/-! ## A161449.P8796817895595571041

`xor(A051062(n)+1, A160700(n))`
-/

namespace A161449.P8796817895595571041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A051062 n + 1) (A160700 n)

end

end A161449.P8796817895595571041

/-! ## A161449.P17098983729282089348

`xor(A106839(n)-2, A160700(n))`
-/

namespace A161449.P17098983729282089348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A106839 n - 2) (A160700 n)

end

end A161449.P17098983729282089348

/-! ## A161449.P15342326093685429047

`xor(A051062(n), A160700(xor(1, n)))`
-/

namespace A161449.P15342326093685429047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A051062 n) (A160700 (Nat.xor 1 n))

end

end A161449.P15342326093685429047

/-! ## A161449.P15932650703308286109

`xor(A106839(n), A160700(xor(2, n)))`
-/

namespace A161449.P15932650703308286109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A106839 n) (A160700 (Nat.xor 2 n))

end

end A161449.P15932650703308286109

/-! ## A161449.P12888435357152262621

`A161441(n+1)+A161448(n+1)-A161440(n+1)`
-/

namespace A161449.P12888435357152262621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161448 (n + 1) - A161440 (n + 1))

end

end A161449.P12888435357152262621

/-! ## A161449.P17613681580414516191

`A161440(n+1)+A161451(n+1)-A161442(n+1)`
-/

namespace A161449.P17613681580414516191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161451 (n + 1) - A161442 (n + 1))

end

end A161449.P17613681580414516191

/-! ## A161449.P16743314612518207880

`A161441(n+1)+A161450(n+1)-A161442(n+1)`
-/

namespace A161449.P16743314612518207880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161450 (n + 1) - A161442 (n + 1))

end

end A161449.P16743314612518207880

/-! ## A161449.P10433496418387666408

`A161441(n+1)+A161451(n+1)-A161443(n+1)`
-/

namespace A161449.P10433496418387666408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161451 (n + 1) - A161443 (n + 1))

end

end A161449.P10433496418387666408

/-! ## A161449.P9062727226846588981

`A161440(n+1)+A161453(n+1)-A161444(n+1)`
-/

namespace A161449.P9062727226846588981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161453 (n + 1) - A161444 (n + 1))

end

end A161449.P9062727226846588981

/-! ## A161449.P17944959304177897913

`A161441(n+1)+A161452(n+1)-A161444(n+1)`
-/

namespace A161449.P17944959304177897913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161452 (n + 1) - A161444 (n + 1))

end

end A161449.P17944959304177897913

/-!
# A161450: Numbers n such that A160700(n) = 10.

The programs for A161450, there is no canonical definition to state claims against.
-/

/-! ## A161450.P9351753530448886074

`xor(1, A161451(1+n))`
-/

namespace A161450.P9351753530448886074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161451 (1 + n))

end

end A161450.P9351753530448886074

/-! ## A161450.P10707056921538890110

`xor(2, A161448(1+n))`
-/

namespace A161450.P10707056921538890110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161448 (1 + n))

end

end A161450.P10707056921538890110

/-! ## A161450.P12220029995632911278

`xor(3, A161449(n+1))`
-/

namespace A161450.P12220029995632911278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161449 (n + 1))

end

end A161450.P12220029995632911278

/-! ## A161450.P9731980608453222264

`xor(4, A161454(1+n))`
-/

namespace A161450.P9731980608453222264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161454 (1 + n))

end

end A161450.P9731980608453222264

/-! ## A161450.P16781377020785385015

`xor(5, A161455(n+1))`
-/

namespace A161450.P16781377020785385015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161455 (n + 1))

end

end A161450.P16781377020785385015

/-! ## A161450.P9324695983617597053

`xor(6, A161452(n+1))`
-/

namespace A161450.P9324695983617597053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161452 (n + 1))

end

end A161450.P9324695983617597053

/-! ## A161450.P1336526248311938677

`xor(7, A161453(n+1))`
-/

namespace A161450.P1336526248311938677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161453 (n + 1))

end

end A161450.P1336526248311938677

/-! ## A161450.P9575909192583023179

`xor(8, A161442(n+1))`
-/

namespace A161450.P9575909192583023179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161442 (n + 1))

end

end A161450.P9575909192583023179

/-! ## A161450.P873199448266816556

`xor(9, A161443(n+1))`
-/

namespace A161450.P873199448266816556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161443 (n + 1))

end

end A161450.P873199448266816556

/-! ## A161450.P5295548507550413965

`xor(A051062(n)+2, A160700(n))`
-/

namespace A161450.P5295548507550413965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A051062 n + 2) (A160700 n)

end

end A161450.P5295548507550413965

/-! ## A161450.P7096012324533808309

`xor(A106839(n)-1, A160700(n))`
-/

namespace A161450.P7096012324533808309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A106839 n - 1) (A160700 n)

end

end A161450.P7096012324533808309

/-! ## A161450.P664166194476085659

`xor(A106839(n), A160700(xor(1, n)))`
-/

namespace A161450.P664166194476085659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A106839 n) (A160700 (Nat.xor 1 n))

end

end A161450.P664166194476085659

/-! ## A161450.P14253070228970389391

`xor(A051062(n), A160700(xor(2, n)))`
-/

namespace A161450.P14253070228970389391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A051062 n) (A160700 (Nat.xor 2 n))

end

end A161450.P14253070228970389391

/-! ## A161450.P6260189190265971703

`xor(A098502(n+1)-2, A160700(n))`
-/

namespace A161450.P6260189190265971703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A098502 (n + 1) - 2) (A160700 n)

end

end A161450.P6260189190265971703

/-! ## A161450.P12578676259640138548

`A161442(n+1)+A161448(n+1)-A161440(n+1)`
-/

namespace A161450.P12578676259640138548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161448 (n + 1) - A161440 (n + 1))

end

end A161450.P12578676259640138548

/-! ## A161450.P5358601838634300035

`A161440(n+1)+A161451(n+1)-A161441(n+1)`
-/

namespace A161450.P5358601838634300035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161451 (n + 1) - A161441 (n + 1))

end

end A161450.P5358601838634300035

/-! ## A161450.P7620408312046358700

`A161442(n+1)+A161449(n+1)-A161441(n+1)`
-/

namespace A161450.P7620408312046358700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161449 (n + 1) - A161441 (n + 1))

end

end A161450.P7620408312046358700

/-! ## A161450.P16332491073046799072

`A161442(n+1)+A161451(n+1)-A161443(n+1)`
-/

namespace A161450.P16332491073046799072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161451 (n + 1) - A161443 (n + 1))

end

end A161450.P16332491073046799072

/-! ## A161450.P18351004438482778086

`A161440(n+1)+A161454(n+1)-A161444(n+1)`
-/

namespace A161450.P18351004438482778086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161454 (n + 1) - A161444 (n + 1))

end

end A161450.P18351004438482778086

/-! ## A161450.P9903387433092837436

`A161452(n+1)+A161442(n+1)-A161444(n+1)`
-/

namespace A161450.P9903387433092837436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161452 (n + 1) + A161442 (n + 1) - A161444 (n + 1)

end

end A161450.P9903387433092837436

/-!
# A161451: Numbers n such that A160700(n) = 11.

The programs for A161451, there is no canonical definition to state claims against.
-/

/-! ## A161451.P14303606923228269991

`xor(1, A161450(1+n))`
-/

namespace A161451.P14303606923228269991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161450 (1 + n))

end

end A161451.P14303606923228269991

/-! ## A161451.P17042921695420547534

`xor(2, A161449(1+n))`
-/

namespace A161451.P17042921695420547534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161449 (1 + n))

end

end A161451.P17042921695420547534

/-! ## A161451.P17778389568464772941

`xor(3, A161448(1+n))`
-/

namespace A161451.P17778389568464772941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161448 (1 + n))

end

end A161451.P17778389568464772941

/-! ## A161451.P15313487270943495706

`xor(4, A161455(1+n))`
-/

namespace A161451.P15313487270943495706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161455 (1 + n))

end

end A161451.P15313487270943495706

/-! ## A161451.P417157636353038272

`xor(5, A161454(1+n))`
-/

namespace A161451.P417157636353038272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161454 (1 + n))

end

end A161451.P417157636353038272

/-! ## A161451.P14846673822659571330

`xor(6, A161453(n+1))`
-/

namespace A161451.P14846673822659571330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161453 (n + 1))

end

end A161451.P14846673822659571330

/-! ## A161451.P3352218586367060501

`xor(7, A161452(n+1))`
-/

namespace A161451.P3352218586367060501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161452 (n + 1))

end

end A161451.P3352218586367060501

/-! ## A161451.P6321899132318045132

`xor(8, A161443(n+1))`
-/

namespace A161451.P6321899132318045132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161443 (n + 1))

end

end A161451.P6321899132318045132

/-! ## A161451.P3541978008408543264

`xor(9, A161442(n+1))`
-/

namespace A161451.P3541978008408543264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161442 (n + 1))

end

end A161451.P3541978008408543264

/-! ## A161451.P9055360815729686486

`xor(11, A161440(n+1))`
-/

namespace A161451.P9055360815729686486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161440 (n + 1))

end

end A161451.P9055360815729686486

/-! ## A161451.P6210197474445500766

`xor(A106839(n), A160700(n))`
-/

namespace A161451.P6210197474445500766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A106839 n) (A160700 n)

end

end A161451.P6210197474445500766

/-! ## A161451.P10577672349914327879

`xor(A082285(n)-2, A160700(n))`
-/

namespace A161451.P10577672349914327879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A082285 n - 2) (A160700 n)

end

end A161451.P10577672349914327879

/-! ## A161451.P4529264573210314674

`xor(A098502(n+1)-1, A160700(n))`
-/

namespace A161451.P4529264573210314674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A098502 (n + 1) - 1) (A160700 n)

end

end A161451.P4529264573210314674

/-! ## A161451.P14755962361121634802

`A161441(n+1)+A161450(n+1)-A161440(n+1)`
-/

namespace A161451.P14755962361121634802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161450 (n + 1) - A161440 (n + 1))

end

end A161451.P14755962361121634802

/-! ## A161451.P3500891306196013025

`A161442(n+1)+A161449(n+1)-A161440(n+1)`
-/

namespace A161451.P3500891306196013025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161449 (n + 1) - A161440 (n + 1))

end

end A161451.P3500891306196013025

/-! ## A161451.P7537481663003445771

`A161443(n+1)+A161448(n+1)-A161440(n+1)`
-/

namespace A161451.P7537481663003445771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161448 (n + 1) - A161440 (n + 1))

end

end A161451.P7537481663003445771

/-! ## A161451.P4726495406900944888

`A161449(n+1)+A161443(n+1)-A161441(n+1)`
-/

namespace A161451.P4726495406900944888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161449 (n + 1) + A161443 (n + 1) - A161441 (n + 1)

end

end A161451.P4726495406900944888

/-! ## A161451.P12169283206417806437

`A161450(n+1)+A161443(n+1)-A161442(n+1)`
-/

namespace A161451.P12169283206417806437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161450 (n + 1) + A161443 (n + 1) - A161442 (n + 1)

end

end A161451.P12169283206417806437

/-! ## A161451.P16208236249998787187

`A161440(n+1)+A161455(n+1)-A161444(n+1)`
-/

namespace A161451.P16208236249998787187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161455 (n + 1) - A161444 (n + 1))

end

end A161451.P16208236249998787187

/-! ## A161451.P17320556973922247627

`A161441(n+1)+A161454(n+1)-A161444(n+1)`
-/

namespace A161451.P17320556973922247627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161454 (n + 1) - A161444 (n + 1))

end

end A161451.P17320556973922247627

/-!
# A161452: Numbers m such that A160700(m) = 12.

The programs for A161452, there is no canonical definition to state claims against.
-/

/-! ## A161452.P3566624003200082897

`xor(1, A161453(1+n))`
-/

namespace A161452.P3566624003200082897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161453 (1 + n))

end

end A161452.P3566624003200082897

/-! ## A161452.P9770084696975657347

`xor(2, A161454(1+n))`
-/

namespace A161452.P9770084696975657347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161454 (1 + n))

end

end A161452.P9770084696975657347

/-! ## A161452.P3628387704463270987

`xor(3, A161455(1+n))`
-/

namespace A161452.P3628387704463270987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161455 (1 + n))

end

end A161452.P3628387704463270987

/-! ## A161452.P5544062318953301869

`xor(4, A161448(1+n))`
-/

namespace A161452.P5544062318953301869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161448 (1 + n))

end

end A161452.P5544062318953301869

/-! ## A161452.P12370263111998845730

`xor(5, A161449(1+n))`
-/

namespace A161452.P12370263111998845730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161449 (1 + n))

end

end A161452.P12370263111998845730

/-! ## A161452.P13182372803297364513

`xor(6, A161450(n+1))`
-/

namespace A161452.P13182372803297364513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161450 (n + 1))

end

end A161452.P13182372803297364513

/-! ## A161452.P8815857945113547057

`xor(7, A161451(n+1))`
-/

namespace A161452.P8815857945113547057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161451 (n + 1))

end

end A161452.P8815857945113547057

/-! ## A161452.P6592665661835120655

`xor(8, A161444(n+1))`
-/

namespace A161452.P6592665661835120655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161444 (n + 1))

end

end A161452.P6592665661835120655

/-! ## A161452.P2146997727246234285

`xor(9, A161445(n+1))`
-/

namespace A161452.P2146997727246234285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161445 (n + 1))

end

end A161452.P2146997727246234285

/-! ## A161452.P634289779904072967

`xor(11, A161447(n+1))`
-/

namespace A161452.P634289779904072967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161447 (n + 1))

end

end A161452.P634289779904072967

/-! ## A161452.P4286771199044027029

`xor(A098502(n+1), A160700(n))`
-/

namespace A161452.P4286771199044027029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A098502 (n + 1)) (A160700 n)

end

end A161452.P4286771199044027029

/-! ## A161452.P4947047651101424192

`xor(A106839(n)+1, A160700(n))`
-/

namespace A161452.P4947047651101424192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A106839 n + 1) (A160700 n)

end

end A161452.P4947047651101424192

/-! ## A161452.P10528119536404763087

`xor(A082285(n)-1, A160700(n))`
-/

namespace A161452.P10528119536404763087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A082285 n - 1) (A160700 n)

end

end A161452.P10528119536404763087

/-! ## A161452.P3166889016668135594

`xor(A082285(n), A160700(xor(1, n)))`
-/

namespace A161452.P3166889016668135594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A082285 n) (A160700 (Nat.xor 1 n))

end

end A161452.P3166889016668135594

/-! ## A161452.P14896041390232410317

`A161444(n+1)+A161448(n+1)-A161440(n+1)`
-/

namespace A161452.P14896041390232410317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161448 (n + 1) - A161440 (n + 1))

end

end A161452.P14896041390232410317

/-! ## A161452.P7806360445100903547

`A161440(n+1)+A161453(n+1)-A161441(n+1)`
-/

namespace A161452.P7806360445100903547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161453 (n + 1) - A161441 (n + 1))

end

end A161452.P7806360445100903547

/-! ## A161452.P12295138316350409723

`A161444(n+1)+A161449(n+1)-A161441(n+1)`
-/

namespace A161452.P12295138316350409723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161449 (n + 1) - A161441 (n + 1))

end

end A161452.P12295138316350409723

/-! ## A161452.P653526570615872321

`A161448(n+1)+A161445(n+1)-A161441(n+1)`
-/

namespace A161452.P653526570615872321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161448 (n + 1) + A161445 (n + 1) - A161441 (n + 1)

end

end A161452.P653526570615872321

/-! ## A161452.P10609514135660603630

`A161440(n+1)+A161454(n+1)-A161442(n+1)`
-/

namespace A161452.P10609514135660603630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161454 (n + 1) - A161442 (n + 1))

end

end A161452.P10609514135660603630

/-! ## A161452.P4492055912980425403

`A161444(n+1)+A161450(n+1)-A161442(n+1)`
-/

namespace A161452.P4492055912980425403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161450 (n + 1) - A161442 (n + 1))

end

end A161452.P4492055912980425403

/-!
# A161453: Numbers n such that A160700(n) = 13.

The programs for A161453, there is no canonical definition to state claims against.
-/

/-! ## A161453.P1059443891621517641

`xor(1, A161452(1+n))`
-/

namespace A161453.P1059443891621517641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161452 (1 + n))

end

end A161453.P1059443891621517641

/-! ## A161453.P11533306850795841284

`xor(2, A161455(1+n))`
-/

namespace A161453.P11533306850795841284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161455 (1 + n))

end

end A161453.P11533306850795841284

/-! ## A161453.P11963609408833286802

`xor(3, A161454(1+n))`
-/

namespace A161453.P11963609408833286802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161454 (1 + n))

end

end A161453.P11963609408833286802

/-! ## A161453.P13758704764316691306

`xor(4, A161449(n+1))`
-/

namespace A161453.P13758704764316691306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161449 (n + 1))

end

end A161453.P13758704764316691306

/-! ## A161453.P796716365162268739

`xor(5, A161448(1+n))`
-/

namespace A161453.P796716365162268739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161448 (1 + n))

end

end A161453.P796716365162268739

/-! ## A161453.P15726258525946088652

`xor(6, A161451(n+1))`
-/

namespace A161453.P15726258525946088652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161451 (n + 1))

end

end A161453.P15726258525946088652

/-! ## A161453.P5505900724501593509

`xor(7, A161450(n+1))`
-/

namespace A161453.P5505900724501593509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161450 (n + 1))

end

end A161453.P5505900724501593509

/-! ## A161453.P18008293352881218454

`xor(8, A161445(n+1))`
-/

namespace A161453.P18008293352881218454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161445 (n + 1))

end

end A161453.P18008293352881218454

/-! ## A161453.P5081110899283022568

`xor(9, A161444(n+1))`
-/

namespace A161453.P5081110899283022568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161444 (n + 1))

end

end A161453.P5081110899283022568

/-! ## A161453.P9411683375480508740

`xor(11, A161446(n+1))`
-/

namespace A161453.P9411683375480508740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161446 (n + 1))

end

end A161453.P9411683375480508740

/-! ## A161453.P16178001812511005248

`xor(12, A161441(n+1))`
-/

namespace A161453.P16178001812511005248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 12 (A161441 (n + 1))

end

end A161453.P16178001812511005248

/-! ## A161453.P3033270606383833243

`xor(A082285(n), A160700(n))`
-/

namespace A161453.P3033270606383833243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A082285 n) (A160700 n)

end

end A161453.P3033270606383833243

/-! ## A161453.P11256629371616536007

`xor(A106839(n)+2, A160700(n))`
-/

namespace A161453.P11256629371616536007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A106839 n + 2) (A160700 n)

end

end A161453.P11256629371616536007

/-! ## A161453.P11777228417359935933

`xor(A098502(n+1)+1, A160700(n))`
-/

namespace A161453.P11777228417359935933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A098502 (n + 1) + 1) (A160700 n)

end

end A161453.P11777228417359935933

/-! ## A161453.P13336708850769404364

`A161441(n+1)+A161452(n+1)-A161440(n+1)`
-/

namespace A161453.P13336708850769404364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161452 (n + 1) - A161440 (n + 1))

end

end A161453.P13336708850769404364

/-! ## A161453.P2530019789383287472

`A161444(n+1)+A161449(n+1)-A161440(n+1)`
-/

namespace A161453.P2530019789383287472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161449 (n + 1) - A161440 (n + 1))

end

end A161453.P2530019789383287472

/-! ## A161453.P11877129807555357400

`A161448(n+1)+A161445(n+1)-A161440(n+1)`
-/

namespace A161453.P11877129807555357400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161448 (n + 1) + A161445 (n + 1) - A161440 (n + 1)

end

end A161453.P11877129807555357400

/-! ## A161453.P11903635647264420567

`A161449(n+1)+A161445(n+1)-A161441(n+1)`
-/

namespace A161453.P11903635647264420567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161449 (n + 1) + A161445 (n + 1) - A161441 (n + 1)

end

end A161453.P11903635647264420567

/-! ## A161453.P11240666354321334855

`A161440(n+1)+A161455(n+1)-A161442(n+1)`
-/

namespace A161453.P11240666354321334855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161455 (n + 1) - A161442 (n + 1))

end

end A161453.P11240666354321334855

/-! ## A161453.P16814015399820070138

`A161441(n+1)+A161454(n+1)-A161442(n+1)`
-/

namespace A161453.P16814015399820070138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161454 (n + 1) - A161442 (n + 1))

end

end A161453.P16814015399820070138

/-!
# A161454: Numbers n such that A160700(n) = 14.

The programs for A161454, there is no canonical definition to state claims against.
-/

/-! ## A161454.P5010327468372270217

`xor(1, A161455(1+n))`
-/

namespace A161454.P5010327468372270217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161455 (1 + n))

end

end A161454.P5010327468372270217

/-! ## A161454.P7569083036707843198

`xor(2, A161452(1+n))`
-/

namespace A161454.P7569083036707843198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161452 (1 + n))

end

end A161454.P7569083036707843198

/-! ## A161454.P16144093713510231267

`xor(3, A161453(1+n))`
-/

namespace A161454.P16144093713510231267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161453 (1 + n))

end

end A161454.P16144093713510231267

/-! ## A161454.P17416301738664465596

`xor(4, A161450(1+n))`
-/

namespace A161454.P17416301738664465596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161450 (1 + n))

end

end A161454.P17416301738664465596

/-! ## A161454.P14987280735647873154

`xor(5, A161451(1+n))`
-/

namespace A161454.P14987280735647873154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161451 (1 + n))

end

end A161454.P14987280735647873154

/-! ## A161454.P2192887060699747306

`xor(6, A161448(n+1))`
-/

namespace A161454.P2192887060699747306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161448 (n + 1))

end

end A161454.P2192887060699747306

/-! ## A161454.P12460108157608090650

`xor(7, A161449(n+1))`
-/

namespace A161454.P12460108157608090650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161449 (n + 1))

end

end A161454.P12460108157608090650

/-! ## A161454.P6011187189519697726

`xor(8, A161446(n+1))`
-/

namespace A161454.P6011187189519697726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161446 (n + 1))

end

end A161454.P6011187189519697726

/-! ## A161454.P13659434934484468913

`xor(9, A161447(n+1))`
-/

namespace A161454.P13659434934484468913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161447 (n + 1))

end

end A161454.P13659434934484468913

/-! ## A161454.P13499341408971078208

`xor(11, A161445(n+1))`
-/

namespace A161454.P13499341408971078208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 11 (A161445 (n + 1))

end

end A161454.P13499341408971078208

/-! ## A161454.P1222764424004047833

`xor(A082285(n)+1, A160700(n))`
-/

namespace A161454.P1222764424004047833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A082285 n + 1) (A160700 n)

end

end A161454.P1222764424004047833

/-! ## A161454.P6731687898407706899

`xor(A098502(n+1)+2, A160700(n))`
-/

namespace A161454.P6731687898407706899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A098502 (n + 1) + 2) (A160700 n)

end

end A161454.P6731687898407706899

/-! ## A161454.P8254568464438219403

`A161442(n+1)+A161452(n+1)-A161440(n+1)`
-/

namespace A161454.P8254568464438219403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161452 (n + 1) - A161440 (n + 1))

end

end A161454.P8254568464438219403

/-! ## A161454.P10114183237222097379

`A161444(n+1)+A161450(n+1)-A161440(n+1)`
-/

namespace A161454.P10114183237222097379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161450 (n + 1) - A161440 (n + 1))

end

end A161454.P10114183237222097379

/-! ## A161454.P15592642519282797587

`A161440(n+1)+A161455(n+1)-A161441(n+1)`
-/

namespace A161454.P15592642519282797587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161440 (n + 1) + (A161455 (n + 1) - A161441 (n + 1))

end

end A161454.P15592642519282797587

/-! ## A161454.P71194744665196058

`A161442(n+1)+A161453(n+1)-A161441(n+1)`
-/

namespace A161454.P71194744665196058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161453 (n + 1) - A161441 (n + 1))

end

end A161454.P71194744665196058

/-! ## A161454.P4042767940666559873

`A161443(n+1)+A161452(n+1)-A161441(n+1)`
-/

namespace A161454.P4042767940666559873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161452 (n + 1) - A161441 (n + 1))

end

end A161454.P4042767940666559873

/-! ## A161454.P1936672879978437975

`A161444(n+1)+A161451(n+1)-A161441(n+1)`
-/

namespace A161454.P1936672879978437975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161451 (n + 1) - A161441 (n + 1))

end

end A161454.P1936672879978437975

/-! ## A161454.P18435914594101806127

`A161445(n+1)+A161450(n+1)-A161441(n+1)`
-/

namespace A161454.P18435914594101806127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161445 (n + 1) + (A161450 (n + 1) - A161441 (n + 1))

end

end A161454.P18435914594101806127

/-! ## A161454.P14368079615785793917

`A161449(n+1)+A161446(n+1)-A161441(n+1)`
-/

namespace A161454.P14368079615785793917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161449 (n + 1) + A161446 (n + 1) - A161441 (n + 1)

end

end A161454.P14368079615785793917

/-!
# A161455: Numbers n such that A160700(n) = 15.

The programs for A161455, there is no canonical definition to state claims against.
-/

/-! ## A161455.P10640667677658136712

`xor(1, A161454(1+n))`
-/

namespace A161455.P10640667677658136712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A161454 (1 + n))

end

end A161455.P10640667677658136712

/-! ## A161455.P16067960622889842591

`xor(2, A161453(1+n))`
-/

namespace A161455.P16067960622889842591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A161453 (1 + n))

end

end A161455.P16067960622889842591

/-! ## A161455.P16158831002396544778

`xor(3, A161452(1+n))`
-/

namespace A161455.P16158831002396544778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A161452 (1 + n))

end

end A161455.P16158831002396544778

/-! ## A161455.P3712377458986073602

`xor(4, A161451(n+1))`
-/

namespace A161455.P3712377458986073602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (A161451 (n + 1))

end

end A161455.P3712377458986073602

/-! ## A161455.P18431247360693648840

`xor(5, A161450(1+n))`
-/

namespace A161455.P18431247360693648840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A161450 (1 + n))

end

end A161455.P18431247360693648840

/-! ## A161455.P16189483577908963160

`xor(6, A161449(n+1))`
-/

namespace A161455.P16189483577908963160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (A161449 (n + 1))

end

end A161455.P16189483577908963160

/-! ## A161455.P9303462925473493718

`xor(7, A161448(n+1))`
-/

namespace A161455.P9303462925473493718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 7 (A161448 (n + 1))

end

end A161455.P9303462925473493718

/-! ## A161455.P2314090565768720583

`xor(8, A161447(n+1))`
-/

namespace A161455.P2314090565768720583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A161447 (n + 1))

end

end A161455.P2314090565768720583

/-! ## A161455.P16495969965218873886

`xor(9, A161446(n+1))`
-/

namespace A161455.P16495969965218873886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 9 (A161446 (n + 1))

end

end A161455.P16495969965218873886

/-! ## A161455.P5773874831500188313

`A125169(n)-A160700(n)`
-/

namespace A161455.P5773874831500188313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125169 n - A160700 n

end

end A161455.P5773874831500188313

/-! ## A161455.P11638706710826869283

`A082285(n)+2-A160700(n)`
-/

namespace A161455.P11638706710826869283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082285 n + (2 - A160700 n)

end

end A161455.P11638706710826869283

/-! ## A161455.P4952245534777449749

`xor(A082285(n), A160700(xor(2, n)))`
-/

namespace A161455.P4952245534777449749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A082285 n) (A160700 (Nat.xor 2 n))

end

end A161455.P4952245534777449749

/-! ## A161455.P2447735723762983720

`A161441(n+1)+A161454(n+1)-A161440(n+1)`
-/

namespace A161455.P2447735723762983720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161441 (n + 1) + (A161454 (n + 1) - A161440 (n + 1))

end

end A161455.P2447735723762983720

/-! ## A161455.P12641326911807882689

`A161442(n+1)+A161453(n+1)-A161440(n+1)`
-/

namespace A161455.P12641326911807882689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161442 (n + 1) + (A161453 (n + 1) - A161440 (n + 1))

end

end A161455.P12641326911807882689

/-! ## A161455.P12997973633669797382

`A161443(n+1)+A161452(n+1)-A161440(n+1)`
-/

namespace A161455.P12997973633669797382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161452 (n + 1) - A161440 (n + 1))

end

end A161455.P12997973633669797382

/-! ## A161455.P8116739547006450795

`A161444(n+1)+A161451(n+1)-A161440(n+1)`
-/

namespace A161455.P8116739547006450795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161444 (n + 1) + (A161451 (n + 1) - A161440 (n + 1))

end

end A161455.P8116739547006450795

/-! ## A161455.P16557351870046342244

`A161445(n+1)+A161450(n+1)-A161440(n+1)`
-/

namespace A161455.P16557351870046342244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161445 (n + 1) + (A161450 (n + 1) - A161440 (n + 1))

end

end A161455.P16557351870046342244

/-! ## A161455.P2741795629262683442

`A161448(n+1)+A161447(n+1)-A161440(n+1)`
-/

namespace A161455.P2741795629262683442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161448 (n + 1) + A161447 (n + 1) - A161440 (n + 1)

end

end A161455.P2741795629262683442

/-! ## A161455.P10189073392616614455

`A161449(n+1)+A161446(n+1)-A161440(n+1)`
-/

namespace A161455.P10189073392616614455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161449 (n + 1) + A161446 (n + 1) - A161440 (n + 1)

end

end A161455.P10189073392616614455

/-! ## A161455.P15410117549185630338

`A161443(n+1)+A161453(n+1)-A161441(n+1)`
-/

namespace A161455.P15410117549185630338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161443 (n + 1) + (A161453 (n + 1) - A161441 (n + 1))

end

end A161455.P15410117549185630338

/-!
# A161456: Number of reduced words of length n in the Weyl group A_8.

The programs for A161456, there is no canonical definition to state claims against.
-/

/-! ## A161456.P10015105304353893601

`A177517(A000217(n+9)+10)`
-/

namespace A161456.P10015105304353893601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A000217 (n + 9) + 10).toNat

end

end A161456.P10015105304353893601

/-!
# A161457: Number of reduced words of length n in the Weyl group A_9.

The programs for A161457, there is no canonical definition to state claims against.
-/

/-! ## A161457.P3916655510608380116

`A177517(A000217(n+10)+11)`
-/

namespace A161457.P3916655510608380116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A000217 (n + 10) + 11).toNat

end

end A161457.P3916655510608380116

/-!
# A161458: Number of reduced words of length n in the Weyl group A_10.

The programs for A161458, there is no canonical definition to state claims against.
-/

/-! ## A161458.P4985784431180161624

`A177517(A000217(n+11)+12)`
-/

namespace A161458.P4985784431180161624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A000217 (n + 11) + 12).toNat

end

end A161458.P4985784431180161624

/-!
# A161459: Number of reduced words of length n in the Weyl group A_11.

The programs for A161459, there is no canonical definition to state claims against.
-/

/-! ## A161459.P12725710050420036034

`A177517(A000217(n+12)+13)`
-/

namespace A161459.P12725710050420036034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A000217 (n + 12) + 13).toNat

end

end A161459.P12725710050420036034

/-!
# A161460: Positive integers k such that there is no m different from k where both d(k) = d(m) and d(k+1) = d(m+1), where d(k) is the number of positive divisors of k.

The programs for A161460, there is no canonical definition to state claims against.
-/

/-! ## A161460.P15920789201398253712

`eq[abs(A323186(n)), A191411(n+1)]`
-/

namespace A161460.P15920789201398253712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A323186 n|

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191411 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161460.P15920789201398253712

/-! ## A161460.P12408942531853224924

`∩[A227762(n+1), A368448(n+1)]`
-/

namespace A161460.P12408942531853224924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227762 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368448 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A161460.P12408942531853224924

/-! ## A161460.P150533379733565928

`eq[A001221(A034867(n)), A266178(n)]`
-/

namespace A161460.P150533379733565928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A034867 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266178 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161460.P150533379733565928

/-! ## A161460.P5557529368624290154

`lt[A309981(n+1), 2]+1`
-/

namespace A161460.P5557529368624290154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309981 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A161460.P5557529368624290154

/-! ## A161460.P2972098990247385143

`eq[A166486(n), A309981(n+1)]+1`
-/

namespace A161460.P2972098990247385143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309981 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A161460.P2972098990247385143

/-!
# A161461: Number of reduced words of length n in the Weyl group A_12.

The programs for A161461, there is no canonical definition to state claims against.
-/

/-! ## A161461.P14113672940191924727

`A177517(A000217(n+14)-n)`
-/

namespace A161461.P14113672940191924727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A000217 (n + 14) - (n : ℤ)).toNat

end

end A161461.P14113672940191924727

/-!
# A161462: Final digit of the sum of all the integers from n to 2*n-1.

The programs for A161462, the canonical program `A161462.P5528806830031042890` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161462 has offset 1).

The definition of A161462 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161462.P5528806830031042890

`((n+1)*(3*(n+1)-1)/2)%10`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161462

/-- `((n+1)*(3*(n+1)-1)/2)%10` -/
def P5528806830031042890.Spec : Prop :=
  ∀ n, P5528806830031042890.a n = A161462 (n + 1)

theorem P5528806830031042890.correct : P5528806830031042890.Spec := by
  intro n
  simp only [A161462, Nat.add_sub_cancel]

end A161462

/-!
# A161463: Sum of all primes from n-th prime to (2*n-1)-th prime.

The programs for A161463, the canonical program `A161463.P3939391229577481426` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161463 has offset 1).

The definition of A161463 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161463.P9867858354264695794

`record[Δ[A007504(lcm(2, n)/2)]]`
-/

namespace A161463.P9867858354264695794
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161463.P9867858354264695794

namespace A161463

/-- `record[Δ[A007504(lcm(2, n)/2)]]` -/
def P9867858354264695794.Spec : Prop :=
  ∀ n, P9867858354264695794.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P2420523270753057305

`∑{#}[n, A000040(n+1+#)]`
-/

namespace A161463.P2420523270753057305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000040 (n + 1 + k)

end

end A161463.P2420523270753057305

namespace A161463

/-- `∑{#}[n, A000040(n+1+#)]` -/
def P2420523270753057305.Spec : Prop :=
  ∀ n, P2420523270753057305.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P11591641769224841536

`A109723(n)-A007504(n)`
-/

namespace A161463.P11591641769224841536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109723 n - A007504 n

end

end A161463.P11591641769224841536

namespace A161463

/-- `A109723(n)-A007504(n)` -/
def P11591641769224841536.Spec : Prop :=
  ∀ n, P11591641769224841536.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P10089743271570902430

`2*A321178(n)-A007504(n)`
-/

namespace A161463.P10089743271570902430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A321178 n - A007504 n

end

end A161463.P10089743271570902430

namespace A161463

/-- `2*A321178(n)-A007504(n)` -/
def P10089743271570902430.Spec : Prop :=
  ∀ n, P10089743271570902430.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P8368890331820546415

`A007504(Δ[n²])-A007504(n)`
-/

namespace A161463.P8368890331820546415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A007504 n

end

end A161463.P8368890331820546415

namespace A161463

/-- `A007504(Δ[n²])-A007504(n)` -/
def P8368890331820546415.Spec : Prop :=
  ∀ n, P8368890331820546415.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P6751027475716498453

`A105720(n+1)-A031215(n+1)`
-/

namespace A161463.P6751027475716498453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105720 (n + 1) - A031215 (n + 1)

end

end A161463.P6751027475716498453

namespace A161463

/-- `A105720(n+1)-A031215(n+1)` -/
def P6751027475716498453.Spec : Prop :=
  ∀ n, P6751027475716498453.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P4902663643816391795

`A131740(n+1)-A072473(n+1)`
-/

namespace A161463.P4902663643816391795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131740 (n + 1) - A072473 (n + 1)

end

end A161463.P4902663643816391795

namespace A161463

/-- `A131740(n+1)-A072473(n+1)` -/
def P4902663643816391795.Spec : Prop :=
  ∀ n, P4902663643816391795.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P17393290260568390374

`A014284(2*(n+1))-A014284(n+1)`
-/

namespace A161463.P17393290260568390374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014284 (2 * (n + 1)) - A014284 (n + 1)

end

end A161463.P17393290260568390374

namespace A161463

/-- `A014284(2*(n+1))-A014284(n+1)` -/
def P17393290260568390374.Spec : Prop :=
  ∀ n, P17393290260568390374.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P3939391229577481426

`A036439(2*(n+1))-A036439(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A161463

/-- `A036439(2*(n+1))-A036439(n+1)` -/
def P3939391229577481426.Spec : Prop :=
  ∀ n, P3939391229577481426.a n = A161463 (n + 1)

theorem P3939391229577481426.correct : P3939391229577481426.Spec := by
  intro n
  simp only [A161463, Nat.add_sub_cancel]

end A161463

/-! ## A161463.P4848490943186144577

`A105720(n+1)-A000040(2*(n+1))`
-/

namespace A161463.P4848490943186144577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105720 (n + 1) - A000040 (2 * (n + 1))

end

end A161463.P4848490943186144577

namespace A161463

/-- `A105720(n+1)-A000040(2*(n+1))` -/
def P4848490943186144577.Spec : Prop :=
  ∀ n, P4848490943186144577.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P10090670669936792111

`A105720(n+1)-A065091(2*n+1)`
-/

namespace A161463.P10090670669936792111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105720 (n + 1) - A065091 (2 * n + 1)

end

end A161463.P10090670669936792111

namespace A161463

/-- `A105720(n+1)-A065091(2*n+1)` -/
def P10090670669936792111.Spec : Prop :=
  ∀ n, P10090670669936792111.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P9083069027009037493

`A227547(2*(n+1))-A227547(n+1)`
-/

namespace A161463.P9083069027009037493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227547 (2 * (n + 1)) - A227547 (n + 1)

end

end A161463.P9083069027009037493

namespace A161463

/-- `A227547(2*(n+1))-A227547(n+1)` -/
def P9083069027009037493.Spec : Prop :=
  ∀ n, P9083069027009037493.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P16878131420816412216

`A175965(2*n+3)-A175965(n+2)`
-/

namespace A161463.P16878131420816412216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175965 (2 * n + 3) - A175965 (n + 2)

end

end A161463.P16878131420816412216

namespace A161463

/-- `A175965(2*n+3)-A175965(n+2)` -/
def P16878131420816412216.Spec : Prop :=
  ∀ n, P16878131420816412216.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P12740429839051352832

`A024369(2*(n+1))+A024328(2*n+1)`
-/

namespace A161463.P12740429839051352832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024369 (2 * (n + 1)) + A024328 (2 * n + 1)

end

end A161463.P12740429839051352832

namespace A161463

/-- `A024369(2*(n+1))+A024328(2*n+1)` -/
def P12740429839051352832.Spec : Prop :=
  ∀ n, P12740429839051352832.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P5736333921273385491

`A024377(2*n+1)+A024328(2*n+1)`
-/

namespace A161463.P5736333921273385491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024377 (2 * n + 1) + A024328 (2 * n + 1)

end

end A161463.P5736333921273385491

namespace A161463

/-- `A024377(2*n+1)+A024328(2*n+1)` -/
def P5736333921273385491.Spec : Prop :=
  ∀ n, P5736333921273385491.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P2938468766545768150

`A109723(n)-A066911(A000040(n+1))`
-/

namespace A161463.P2938468766545768150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109723 n - A066911 (A000040 (n + 1)).toNat

end

end A161463.P2938468766545768150

namespace A161463

/-- `A109723(n)-A066911(A000040(n+1))` -/
def P2938468766545768150.Spec : Prop :=
  ∀ n, P2938468766545768150.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P14304646003542885934

`A109723(n)-∪[A109722(n), A109723(n)]`
-/

namespace A161463.P14304646003542885934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109722 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109723 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109723 n - (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ)

end

end A161463.P14304646003542885934

namespace A161463

/-- `A109723(n)-∪[A109722(n), A109723(n)]` -/
def P14304646003542885934.Spec : Prop :=
  ∀ n, P14304646003542885934.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P16082840083861406469

`A105720(n+1)-(A072473(n+1)+A000040(n+1))`
-/

namespace A161463.P16082840083861406469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105720 (n + 1) - (A072473 (n + 1) + A000040 (n + 1))

end

end A161463.P16082840083861406469

namespace A161463

/-- `A105720(n+1)-(A072473(n+1)+A000040(n+1))` -/
def P16082840083861406469.Spec : Prop :=
  ∀ n, P16082840083861406469.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P14773869112475187323

`A105720(n+1)-(A100484(n+1)+A066066(n+1))`
-/

namespace A161463.P14773869112475187323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105720 (n + 1) - (A100484 (n + 1) + A066066 (n + 1))

end

end A161463.P14773869112475187323

namespace A161463

/-- `A105720(n+1)-(A100484(n+1)+A066066(n+1))` -/
def P14773869112475187323.Spec : Prop :=
  ∀ n, P14773869112475187323.a n = A161463 (n + 1)

end A161463

/-! ## A161463.P1345941312456451002

`A097505(∑[n+1])`
-/

namespace A161463.P1345941312456451002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097505 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A161463.P1345941312456451002

namespace A161463

/-- `A097505(∑[n+1])` -/
def P1345941312456451002.Spec : Prop :=
  ∀ n, P1345941312456451002.a n = A161463 (n + 1)

end A161463

/-!
# A161464: Sum of all digits of primes from n-th prime to (2*n-1)-th prime.

The programs for A161464, the canonical program `A161464.P870720688420773945` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161464 has offset 1).

The definition of A161464 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161464.P870720688420773945

`A051351(Δ[n²])-A051351(n)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A161464

/-- `A051351(Δ[n²])-A051351(n)` -/
def P870720688420773945.Spec : Prop :=
  ∀ n, P870720688420773945.a n = A161464 (n + 1)

theorem P870720688420773945.correct : P870720688420773945.Spec := by
  intro n
  simp only [A161464, Nat.add_sub_cancel]

end A161464

/-!
# A161465: Number of reduced words of length n in the Weyl group A_13.

The programs for A161465, there is no canonical definition to state claims against.
-/

/-! ## A161465.P14207437727789531182

`A177517(A000217(n+15)-n)`
-/

namespace A161465.P14207437727789531182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A000217 (n + 15) - (n : ℤ)).toNat

end

end A161465.P14207437727789531182

/-!
# A161466: Divisors of 10!.

The programs for A161466, there is no canonical definition to state claims against.
-/

/-! ## A161466.P16246902343989492050

`A079210(378+n)`
-/

namespace A161466.P16246902343989492050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079210 (378 + n)

end

end A161466.P16246902343989492050

/-! ## A161466.P179411639603222323

`lt[A057108(n+1)+A006530(n+1), 11]+1`
-/

namespace A161466.P179411639603222323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057108 (n + 1) + A006530 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A161466.P179411639603222323

/-! ## A161466.P8546149553181369060

`lt[A002034(n+1), 11]+1`
-/

namespace A161466.P8546149553181369060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A161466.P8546149553181369060

/-! ## A161466.P9835074606671664862

`lt[A061243(n+1)-(n+1), 11]+1`
-/

namespace A161466.P9835074606671664862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061243 (n + 1) - (n + 1 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A161466.P9835074606671664862

/-! ## A161466.P2357154759868052863

`eq[A002034(n+1), A004883(A002034(n+1)+1)]+1`
-/

namespace A161466.P2357154759868052863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004883 (A002034 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A161466.P2357154759868052863

/-! ## A161466.P10445723700474730355

`record[A346089(11*(n+1))]`
-/

namespace A161466.P10445723700474730355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346089 (11 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161466.P10445723700474730355

/-! ## A161466.P9608624906811686869

`record[A048841(n)/A002034(A048841(n))]`
-/

namespace A161466.P9608624906811686869
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048841 n : ℚ) / (A002034 (A048841 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161466.P9608624906811686869

/-!
# A161467: Digital sum of n^3 is 3*(digital sum of n).

The programs for A161467, the canonical program `A161467.P387203686350384064` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161467 has offset 1).

The definition of A161467 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 654 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A161467.P387203686350384064

`eq[A004164(n), A008486(A007953(n))]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A161467

/-- `eq[A004164(n), A008486(A007953(n))]` -/
def P387203686350384064.Spec : Prop :=
  ∀ n, (P387203686350384064.a n : ℤ) = A161467 (n + 1)

theorem P387203686350384064.correct : P387203686350384064.Spec := by
  intro n
  simp only [A161467, Nat.add_sub_cancel]

end A161467

/-! ## A161467.P1164958982319137366

`eq[A004164(n), A008486(A169805(n)/2)]`
-/

namespace A161467.P1164958982319137366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004164 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (SequenceMachineLib.roundAway ((A169805 n : ℚ) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A161467.P1164958982319137366

namespace A161467

/-- `eq[A004164(n), A008486(A169805(n)/2)]` -/
def P1164958982319137366.Spec : Prop :=
  ∀ n, (P1164958982319137366.a n : ℤ) = A161467 (n + 1)

end A161467

/-!
# A161468: Fibonacci numbers that are more abundant than any smaller Fibonacci number.

The programs for A161468, there is no canonical definition to state claims against.
-/

/-! ## A161468.P16611881473946172299

`A127217(A051756(n+2))`
-/

namespace A161468.P16611881473946172299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127217 (A051756 (n + 2)).toNat

end

end A161468.P16611881473946172299

/-! ## A161468.P8047359787691969926

`A000045(A055642(A000032(n))+n+1)`
-/

namespace A161468.P8047359787691969926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A055642 (A000032 n).toNat + (n + 1 : ℤ)).toNat

end

end A161468.P8047359787691969926

/-! ## A161468.P3648607599596154663

`A256654(A374747(n+1))`
-/

namespace A161468.P3648607599596154663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256654 (A374747 (n + 1)).toNat

end

end A161468.P3648607599596154663

/-! ## A161468.P10538846380494536546

`filter[A298919(n+2), A010056(#)]`
-/

namespace A161468.P10538846380494536546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298919 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010056 (f1 j).toNat = 1) n)

end

end A161468.P10538846380494536546

/-! ## A161468.P8532088830471581270

`A082524(A303666(n))`
-/

namespace A161468.P8532088830471581270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082524 (A303666 n).toNat

end

end A161468.P8532088830471581270

/-!
# A161471: Primes of the form k^k + k + 1.

The programs for A161471, there is no canonical definition to state claims against.
-/

/-! ## A161471.P1953539405675412747

`record[n+1+gcd(n, n%3)^n]`
-/

namespace A161471.P1953539405675412747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1 + Nat.gcd n (n % 3) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161471.P1953539405675412747

/-!
# A161474: Triple factorials n!!!: a(n) = n*a(n-3).

The programs for A161474, the canonical program `A161474.P11554990974451577541` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161474 has offset 0).

The definition of A161474 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*a(n-3)` (program `A161474.P11554990974451577541`, by `A161474.P11554990974451577541.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161474.P11554990974451577541

`n*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161474

/-- `n*a(n-3)` -/
def P11554990974451577541.Spec : Prop :=
  ∀ n, (P11554990974451577541.a n : ℤ) = A161474 n

theorem P11554990974451577541.correct : P11554990974451577541.Spec := by
  intro n
  simp only [A161474]

end A161474

/-! ## A161474.P15310022155512343438

`a(n-3)/n^(-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A161474.P15310022155512343438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 3) / (n : ℚ) ^ (-1 : ℤ)

end

end A161474.P15310022155512343438

namespace A161474

/-- `a(n-3)/n^(-1)` -/
def P15310022155512343438.Spec : Prop :=
  ∀ n, P15310022155512343438.a n = (A161474 n : ℚ)

end A161474

/-! ## A161474.P15494610229598216224

`abs(a(n-3))/tan(acot(n))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3`
-/

namespace A161474.P15494610229598216224
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 1, 1, 3] fun n a =>
  |a (n - 3)| / Real.tan (SequenceMachineLib.acot (n : ℝ))

end

end A161474.P15494610229598216224

namespace A161474

/-- `abs(a(n-3))/tan(acot(n))` -/
def P15494610229598216224.Spec : Prop :=
  ∀ n, P15494610229598216224.a n = (A161474 n : ℝ)

end A161474

/-! ## A161474.P10072577668882011325

`A007661(n)/(n%3)!`
-/

namespace A161474.P10072577668882011325
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007661 n : ℚ) / (Nat.factorial (n % 3) : ℚ)

end

end A161474.P10072577668882011325

namespace A161474

/-- `A007661(n)/(n%3)!` -/
def P10072577668882011325.Spec : Prop :=
  ∀ n, P10072577668882011325.a n = (A161474 n : ℚ)

end A161474

/-! ## A161474.P11222824789577588560

`A007661(n)/A177702(n)`
-/

namespace A161474.P11222824789577588560
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007661 n : ℚ) / (A177702 n : ℚ)

end

end A161474.P11222824789577588560

namespace A161474

/-- `A007661(n)/A177702(n)` -/
def P11222824789577588560.Spec : Prop :=
  ∀ n, P11222824789577588560.a n = (A161474 n : ℚ)

end A161474

/-! ## A161474.P18212814900922545518

`abs(A007661(n)/A061347(n+1))`
-/

namespace A161474.P18212814900922545518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A007661 n : ℚ) / (A061347 (n + 1) : ℚ)|

end

end A161474.P18212814900922545518

namespace A161474

/-- `abs(A007661(n)/A061347(n+1))` -/
def P18212814900922545518.Spec : Prop :=
  ∀ n, P18212814900922545518.a n = (A161474 n : ℚ)

end A161474

/-! ## A161474.P1985569740124413923

`A007661(n)/A051194(A055998(n+2))`
-/

namespace A161474.P1985569740124413923
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007661 n : ℚ) / (A051194 (A055998 (n + 2)).toNat : ℚ)

end

end A161474.P1985569740124413923

namespace A161474

/-- `A007661(n)/A051194(A055998(n+2))` -/
def P1985569740124413923.Spec : Prop :=
  ∀ n, P1985569740124413923.a n = (A161474 n : ℚ)

end A161474

/-! ## A161474.P5505027902230382800

`A129116(A034856(n+1))/A254046(C(n+3, 2)-2)`
-/

namespace A161474.P5505027902230382800
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129116 (A034856 (n + 1)).toNat : ℚ) / (A254046 (Nat.choose (n + 3) 2 - 2) : ℚ)

end

end A161474.P5505027902230382800

namespace A161474

/-- `A129116(A034856(n+1))/A254046(C(n+3, 2)-2)` -/
def P5505027902230382800.Spec : Prop :=
  ∀ n, P5505027902230382800.a n = (A161474 n : ℚ)

end A161474

/-! ## A161474.P12593167409745991707

`A129116(A034856(n+1))/A254046(A034856(n+1))`
-/

namespace A161474.P12593167409745991707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129116 (A034856 (n + 1)).toNat : ℚ) / (A254046 (A034856 (n + 1)).toNat : ℚ)

end

end A161474.P12593167409745991707

namespace A161474

/-- `A129116(A034856(n+1))/A254046(A034856(n+1))` -/
def P12593167409745991707.Spec : Prop :=
  ∀ n, P12593167409745991707.a n = (A161474 n : ℚ)

end A161474

/-!
# A161476: Number of reduced words of length n in the Weyl group A_15.

The programs for A161476, there is no canonical definition to state claims against.
-/

/-! ## A161476.P11074079137416241426

`A162321(n)-A033103(A386455(n))`
-/

namespace A161476.P11074079137416241426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162321 n - A033103 (A386455 n).toNat

end

end A161476.P11074079137416241426

/-!
# A161477: Number of reduced words of length n in the Weyl group A_16.

The programs for A161477, there is no canonical definition to state claims against.
-/

/-! ## A161477.P12010845783916239517

`A177517(A000217(18+n)-n)`
-/

namespace A161477.P12010845783916239517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A000217 (18 + n) - (n : ℤ)).toNat

end

end A161477.P12010845783916239517

/-!
# A161478: Nonnegative values x of solutions (x, y) to the Diophantine equation x^2+(x+113)^2 = y^2.

The programs for A161478, the canonical program `A161478.P6928363965254800371` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161478 has offset 1).

The definition of A161478 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161478.P6928363965254800371

`ogf((52x+123x^2+164x^3-36x^4-41x^5-36x^6)/(1-x-6x^3+6x^4+x^6-x^7))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161478

/-- `ogf((52x+123x^2+164x^3-36x^4-41x^5-36x^6)/(1-x-6x^3+6x^4+x^6-x^7))` -/
def P6928363965254800371.Spec : Prop :=
  ∀ n, P6928363965254800371.a n = A161478 (n + 1)

theorem P6928363965254800371.correct : P6928363965254800371.Spec := by
  intro n
  simp only [A161478, Nat.add_sub_cancel]

end A161478

/-!
# A161479: Positive numbers y such that y^2 is of the form x^2+(x+113)^2 with integer x.

The programs for A161479, the canonical program `A161479.P14004829531680940817` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161479 has offset 1).

The definition of A161479 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161479.P14004829531680940817

`6*a(n-3)-a(n-6)` with `a(0)=85, a(1)=113, a(2)=173, a(3)=337, a(4)=565, a(5)=953`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161479

/-- `6*a(n-3)-a(n-6)` -/
def P14004829531680940817.Spec : Prop :=
  ∀ n, P14004829531680940817.a n = A161479 (n + 1)

theorem P14004829531680940817.correct : P14004829531680940817.Spec := by
  intro n
  simp only [A161479, Nat.add_sub_cancel]

end A161479

/-! ## A161479.P7004364612636956861

`ogf((85+113x+173x^2-173x^3-113x^4-85x^5)/(1-6x^3+x^6))`
-/

namespace A161479.P7004364612636956861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [85, 113, 173, -173, -113, -85] [1, 0, 0, -6, 0, 0, 1] n

end

end A161479.P7004364612636956861

namespace A161479

/-- `ogf((85+113x+173x^2-173x^3-113x^4-85x^5)/(1-6x^3+x^6))` -/
def P7004364612636956861.Spec : Prop :=
  ∀ n, P7004364612636956861.a n = A161479 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7004364612636956861.correct : P7004364612636956861.Spec := by
  sequence_tactic Tactics.generating_function [A161479] [A161479.P7004364612636956861.a, A161479.P14004829531680940817.a] [] {numerator := [85, 113, 173, -173, -113, -85], denominator := [1, 0, 0, -6, 0, 0, 1], expansion := "program", seeds := 6, shifts := [3, 6], features := []}

end A161479

/-!
# A161482: Nonnegative values x of solutions (x, y) to the Diophantine equation x^2+(x+151)^2 = y^2.

The programs for A161482, the canonical program `A161482.P1510732806040124600` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161482 has offset 1).

The definition of A161482 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161482.P1510732806040124600

`ogf((96x+93x^2+264x^3-60x^4-31x^5-60x^6)/(1-x-6x^3+6x^4+x^6-x^7))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161482

/-- `ogf((96x+93x^2+264x^3-60x^4-31x^5-60x^6)/(1-x-6x^3+6x^4+x^6-x^7))` -/
def P1510732806040124600.Spec : Prop :=
  ∀ n, P1510732806040124600.a n = A161482 (n + 1)

theorem P1510732806040124600.correct : P1510732806040124600.Spec := by
  intro n
  simp only [A161482, Nat.add_sub_cancel]

end A161482

/-!
# A161483: Positive numbers y such that y^2 is of the form x^2+(x+151)^2 with integer x.

The programs for A161483, the canonical program `A161483.P11794171778722942720` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161483 has offset 1).

The definition of A161483 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161483.P11794171778722942720

`ogf((109+151x+265x^2-265x^3-151x^4-109x^5)/(1-6x^3+x^6))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161483

/-- `ogf((109+151x+265x^2-265x^3-151x^4-109x^5)/(1-6x^3+x^6))` -/
def P11794171778722942720.Spec : Prop :=
  ∀ n, P11794171778722942720.a n = A161483 (n + 1)

theorem P11794171778722942720.correct : P11794171778722942720.Spec := by
  intro n
  simp only [A161483, Nat.add_sub_cancel]

end A161483

/-!
# A161486: Nonnegative values x of solutions (x, y) to the Diophantine equation x^2+(x+191)^2 = y^2.

The programs for A161486, the canonical program `A161486.P12353150304539004811` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161486 has offset 1).

The definition of A161486 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161486.P12353150304539004811

`ogf((69x+267x^2+237x^3-51x^4-89x^5-51x^6)/(1-x-6x^3+6x^4+x^6-x^7))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161486

/-- `ogf((69x+267x^2+237x^3-51x^4-89x^5-51x^6)/(1-x-6x^3+6x^4+x^6-x^7))` -/
def P12353150304539004811.Spec : Prop :=
  ∀ n, P12353150304539004811.a n = A161486 (n + 1)

theorem P12353150304539004811.correct : P12353150304539004811.Spec := by
  intro n
  simp only [A161486, Nat.add_sub_cancel]

end A161486

/-! ## A161486.P9523546411486042435

`A129641(n+1)+A204765(n+1)-A129642(n+1)`
-/

namespace A161486.P9523546411486042435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129641 (n + 1) + (A204765 (n + 1) - A129642 (n + 1))

end

end A161486.P9523546411486042435

namespace A161486

/-- `A129641(n+1)+A204765(n+1)-A129642(n+1)` -/
def P9523546411486042435.Spec : Prop :=
  ∀ n, P9523546411486042435.a n = A161486 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P9523546411486042435.correct : P9523546411486042435.Spec := by
  sequence_tactic Tactics.common_recurrence [A161486] [A161486.P9523546411486042435.a, A161486.P12353150304539004811.a] [A129641, A129641.P4408831091127430198.a, A129642, A129642.P7415334072135131915.a, A204765, A204765.P9608614213048943667.a] {expansion := "canonical", numerator := [0, 69, 267, 237, -51, -89, -51], denominator := [1, -1, 0, -6, 6, 0, 1, -1], common := [1, -1, 0, -6, 6, 0, 1, -1], part := [1, -1, 0, -6, 6, 0, 1, -1], cofactor := [1], base := 7, partial_sum := 0, terms := [[[0, 200, 411, 616, -136, -137, -136], [1, -1, 0, -6, 6, 0, 1, -1], [1], 1, 1, []], [[0, 348, 147, 876, -204, -49, -204], [1, -1, 0, -6, 6, 0, 1, -1], [1], 1, 1, []], [[0, 217, 3, 497, -119, -1, -119], [1, -1, 0, -6, 6, 0, 1, -1], [1], 1, 1, []]]}

end A161486

/-!
# A161487: Positive numbers y such that y^2 is of the form x^2+(x+191)^2 with integer x.

The programs for A161487, the canonical program `A161487.P12159004510278327200` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161487 has offset 1).

The definition of A161487 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A161487.P12159004510278327200

`ogf((149+191x+269x^2-269x^3-191x^4-149x^5)/(1-6x^3+x^6))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161487

/-- `ogf((149+191x+269x^2-269x^3-191x^4-149x^5)/(1-6x^3+x^6))` -/
def P12159004510278327200.Spec : Prop :=
  ∀ n, P12159004510278327200.a n = A161487 (n + 1)

theorem P12159004510278327200.correct : P12159004510278327200.Spec := by
  intro n
  simp only [A161487, Nat.add_sub_cancel]

end A161487

/-!
# A161490: a(n) = smallest prime of the form k*n+s(n) where s(n) is the sum of the first n primes, or a(n) = 0 if no such prime exists.

The programs for A161490, there is no canonical definition to state claims against.
-/

/-! ## A161490.P10083965653830001365

`A356903(A045604(n+2))`
-/

namespace A161490.P10083965653830001365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356903 (A045604 (n + 2)).toNat

end

end A161490.P10083965653830001365

/-! ## A161490.P11805489983879175948

`p?[record[A281680(A049345(n))]]`
-/

namespace A161490.P11805489983879175948
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281680 (A049345 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A161490.P11805489983879175948

/-! ## A161490.P2959599092054050070

`record[A281680(A049345(n+2))]`
-/

namespace A161490.P2959599092054050070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281680 (A049345 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161490.P2959599092054050070

/-! ## A161490.P6126831893787200526

`A000040(record[A273135(n+1)+A273102(n+1)])`
-/

namespace A161490.P6126831893787200526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273135 (n + 1) + A273102 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A161490.P6126831893787200526

/-!
# A161491: a(n) = number of primes p less than A000040(n) (the n-th prime) such that (p + 1)*(A000040(n) - 1) is a square.

The programs for A161491, there is no canonical definition to state claims against.
-/

/-! ## A161491.P5374716963057689092

`A191217(n+1)%A088570(A089259(n))`
-/

namespace A161491.P5374716963057689092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A191217 (n + 1)) (A088570 (A089259 n).toNat)

end

end A161491.P5374716963057689092

/-! ## A161491.P15421942963279633692

`A257000(n)+A112765(A054538(n+1))`
-/

namespace A161491.P15421942963279633692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257000 n + A112765 (A054538 (n + 1)).toNat

end

end A161491.P15421942963279633692

/-! ## A161491.P9794746774174301091

`A112765(A054538(n+1))+char[A007918(n)]`
-/

namespace A161491.P9794746774174301091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112765 (A054538 (n + 1)).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A161491.P9794746774174301091

/-! ## A161491.P2094360075901357343

`A112765(A054538(n+1))+char[A000040(n+1)]`
-/

namespace A161491.P2094360075901357343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112765 (A054538 (n + 1)).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A161491.P2094360075901357343

/-! ## A161491.P14364478318265460180

`A112765(A054538(n+1))+char[A020639(n+2)]`
-/

namespace A161491.P14364478318265460180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112765 (A054538 (n + 1)).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A161491.P14364478318265460180

/-!
# A161492: Triangle T(n,m) read by rows: the number of skew Ferrers diagrams with area n and m columns.

The programs for A161492, there is no canonical definition to state claims against.
-/

/-! ## A161492.P10377486680151520444

`A101107(A060098(n))-4`
-/

namespace A161492.P10377486680151520444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101107 (A060098 n).toNat - 4

end

end A161492.P10377486680151520444

/-! ## A161492.P13860797958972350872

`A072966(A331461(n))+A007318(n)`
-/

namespace A161492.P13860797958972350872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072966 (A331461 n).toNat + A007318 n

end

end A161492.P13860797958972350872

/-! ## A161492.P15141627584247430453

`A034781(n+2)-A011738(A255411(C(n, 15)))`
-/

namespace A161492.P15141627584247430453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034781 (n + 2) - A011738 (A255411 (Nat.choose n 15)).toNat

end

end A161492.P15141627584247430453

/-! ## A161492.P12988065745782957308

`A068063(A103997(n))`
-/

namespace A161492.P12988065745782957308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068063 (A103997 n).toNat

end

end A161492.P12988065745782957308

/-! ## A161492.P13472044280853761766

`A067693(A154372(n))`
-/

namespace A161492.P13472044280853761766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067693 (A154372 n).toNat

end

end A161492.P13472044280853761766

/-!
# A161493: Positive integers, k, for which k mod d(k) and k have opposite (odd/even) parity, where d(k) is the number of divisors of k.

The programs for A161493, there is no canonical definition to state claims against.
-/

/-! ## A161493.P13510026737732696990

`A161494(1+n)²`
-/

namespace A161493.P13510026737732696990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161494 (1 + n) ^ 2

end

end A161493.P13510026737732696990

/-! ## A161493.P9732636977967960042

`A161494(n+1)^2`
-/

namespace A161493.P9732636977967960042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161494 (n + 1) ^ 2

end

end A161493.P9732636977967960042

/-! ## A161493.P12661152345580963280

`A161494(n+1)%A000040(n+1)*A161494(n+1)`
-/

namespace A161493.P12661152345580963280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A161494 (n + 1)) (A000040 (n + 1)) * A161494 (n + 1)

end

end A161493.P12661152345580963280

/-! ## A161493.P14211417851593975583

`A161494(n+1)*A161494((n+1)%A003626(n+1))`
-/

namespace A161493.P14211417851593975583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161494 (n + 1) * A161494 (Int.tmod (n + 1 : ℤ) (A003626 (n + 1))).toNat

end

end A161493.P14211417851593975583

/-! ## A161493.P16205902353547742298

`A000290(A161494(n+1))`
-/

namespace A161493.P16205902353547742298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A161494 (n + 1)).toNat

end

end A161493.P16205902353547742298

/-! ## A161493.P6647825960555430586

`A067998(A161494(n+1)+1)+1`
-/

namespace A161493.P6647825960555430586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067998 (A161494 (n + 1) + 1).toNat + 1

end

end A161493.P6647825960555430586

/-! ## A161493.P2650575221394751075

`A161494(n+1)*A161494(A002260(∑[n+4]+3))`
-/

namespace A161493.P2650575221394751075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161494 (n + 1) * A161494 (A002260 (∑ j ∈ Finset.range (n + 1), f1 j + 3)).toNat

end

end A161493.P2650575221394751075

/-! ## A161493.P4135228002515395038

`record[A161494(A004736(n+1))]*A161494(n+1)`
-/

namespace A161493.P4135228002515395038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161494 (A004736 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A161494 (n + 1)

end

end A161493.P4135228002515395038

/-!
# A161494: The square roots of the terms of A161493.

The programs for A161494, there is no canonical definition to state claims against.
-/

/-! ## A161494.P6714553590998017677

`A000196(A161493(n+1))`
-/

namespace A161494.P6714553590998017677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A161493 (n + 1)).toNat

end

end A161494.P6714553590998017677

/-! ## A161494.P11650528910071751805

`sqrt(A161493(n+1))`
-/

namespace A161494.P11650528910071751805
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A161493 (n + 1) : ℝ)

end

end A161494.P11650528910071751805

/-! ## A161494.P4380675076445350420

`root(A161493(n+1), A040000(n))`
-/

namespace A161494.P4380675076445350420
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A161493 (n + 1) : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A161494.P4380675076445350420

/-! ## A161494.P17860095173986104276

`root(A161493(n+1)%A030690(n+1), 2)`
-/

namespace A161494.P17860095173986104276
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A161493 (n + 1)) (A030690 (n + 1)) : ℝ) ^ (1 / (2 : ℝ))

end

end A161494.P17860095173986104276

/-! ## A161494.P18033961436381945646

`A262689(A161493(n+1)+char[1])`
-/

namespace A161494.P18033961436381945646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (A161493 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A161494.P18033961436381945646

/-!
# A161495: Expansion of x*(3*x-1)*(x-3)/(1-15*x+32*x^2-15*x^3+x^4).

The programs for A161495, the canonical program `A161495.P623509698095674895` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161495 has offset 1).

The definition of A161495 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3-10x+3x^2)/(1-15x+32x^2-15x^3+x^4))` (program `A161495.P623509698095674895`, by `A161495.P623509698095674895.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161495.P623509698095674895

`ogf((3-10x+3x^2)/(1-15x+32x^2-15x^3+x^4))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161495

/-- `ogf((3-10x+3x^2)/(1-15x+32x^2-15x^3+x^4))` -/
def P623509698095674895.Spec : Prop :=
  ∀ n, P623509698095674895.a n = A161495 (n + 1)

theorem P623509698095674895.correct : P623509698095674895.Spec := by
  intro n
  simp only [A161495, Nat.add_sub_cancel]

end A161495

/-! ## A161495.P14571112169621143730

`A398679(2*(1+n))`
-/

namespace A161495.P14571112169621143730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398679 (2 * (1 + n))

end

end A161495.P14571112169621143730

namespace A161495

/-- `A398679(2*(1+n))` -/
def P14571112169621143730.Spec : Prop :=
  ∀ n, P14571112169621143730.a n = A161495 (n + 1)

end A161495

/-! ## A161495.P6945109398523170946

`record[A398679(n+2)^(-1)^n]`
-/

namespace A161495.P6945109398523170946
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A398679 (n + 2) : ℚ) ^ ((-1) ^ n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161495.P6945109398523170946

namespace A161495

/-- `record[A398679(n+2)^(-1)^n]` -/
def P6945109398523170946.Spec : Prop :=
  ∀ n, P6945109398523170946.a n = (A161495 (n + 1) : ℚ)

end A161495

/-! ## A161495.P12861313022281140366

`Δ[A002878(n)]*A004254(n+1)`
-/

namespace A161495.P12861313022281140366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A004254 (n + 1)

end

end A161495.P12861313022281140366

namespace A161495

/-- `Δ[A002878(n)]*A004254(n+1)` -/
def P12861313022281140366.Spec : Prop :=
  ∀ n, P12861313022281140366.a n = A161495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12861313022281140366.correct : P12861313022281140366.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161495] [A161495.P12861313022281140366.f1, A161495.P12861313022281140366.a, A161495.P623509698095674895.a] [A002878, A002878.P5799880328717481799.a, A004254, A004254.P3368397127393006179.a]

end A161495

/-! ## A161495.P13306174298086411150

`A004254(n+1)*A005248(n+1)`
-/

namespace A161495.P13306174298086411150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004254 (n + 1) * A005248 (n + 1)

end

end A161495.P13306174298086411150

namespace A161495

/-- `A004254(n+1)*A005248(n+1)` -/
def P13306174298086411150.Spec : Prop :=
  ∀ n, P13306174298086411150.a n = A161495 (n + 1)

end A161495

/-! ## A161495.P12439573017837187093

`∑[A004253(n+1)]*Δ[A002878(n)]`
-/

namespace A161495.P12439573017837187093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004253 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n)

end

end A161495.P12439573017837187093

namespace A161495

/-- `∑[A004253(n+1)]*Δ[A002878(n)]` -/
def P12439573017837187093.Spec : Prop :=
  ∀ n, P12439573017837187093.a n = A161495 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12439573017837187093.correct : P12439573017837187093.Spec := by
  sequence_tactic Tactics.window7_closers_references [A161495] [A161495.P12439573017837187093.f1, A161495.P12439573017837187093.f2, A161495.P12439573017837187093.a, A161495.P623509698095674895.a] [A002878, A002878.P5799880328717481799.a, A004253, A004253.P4041301978586479119.a]

end A161495

/-! ## A161495.P14929003505358998425

`Δ[A002878(n)]*A136211(2*n+1)`
-/

namespace A161495.P14929003505358998425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A136211 (2 * n + 1)

end

end A161495.P14929003505358998425

namespace A161495

/-- `Δ[A002878(n)]*A136211(2*n+1)` -/
def P14929003505358998425.Spec : Prop :=
  ∀ n, P14929003505358998425.a n = A161495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14929003505358998425.correct : P14929003505358998425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161495] [A161495.P14929003505358998425.f1, A161495.P14929003505358998425.a, A161495.P623509698095674895.a] [A002878, A002878.P5799880328717481799.a, A136211, A136211.P9325075474336261787.a]

end A161495

/-! ## A161495.P2439064573859232042

`A000032(2*(n+1))*A004254(n+1)`
-/

namespace A161495.P2439064573859232042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 * (n + 1)) * A004254 (n + 1)

end

end A161495.P2439064573859232042

namespace A161495

/-- `A000032(2*(n+1))*A004254(n+1)` -/
def P2439064573859232042.Spec : Prop :=
  ∀ n, P2439064573859232042.a n = A161495 (n + 1)

end A161495

/-! ## A161495.P1254581981913390872

`A000204(2*(n+1))*A004254(n+1)`
-/

namespace A161495.P1254581981913390872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (2 * (n + 1)) * A004254 (n + 1)

end

end A161495.P1254581981913390872

namespace A161495

/-- `A000204(2*(n+1))*A004254(n+1)` -/
def P1254581981913390872.Spec : Prop :=
  ∀ n, P1254581981913390872.a n = A161495 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1254581981913390872.correct : P1254581981913390872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161495] [A161495.P1254581981913390872.a, A161495.P623509698095674895.a] [A000204, A000204.P16665566879852712575.a, A004254, A004254.P3368397127393006179.a]

end A161495

/-! ## A161495.P16314793317886502891

`A000032(2*(n+1))*A136211(2*n+1)`
-/

namespace A161495.P16314793317886502891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 * (n + 1)) * A136211 (2 * n + 1)

end

end A161495.P16314793317886502891

namespace A161495

/-- `A000032(2*(n+1))*A136211(2*n+1)` -/
def P16314793317886502891.Spec : Prop :=
  ∀ n, P16314793317886502891.a n = A161495 (n + 1)

end A161495

/-!
# A161496: Number of zeros in n-th even perfect number written in base 16.

The programs for A161496, there is no canonical definition to state claims against.
-/

/-! ## A161496.P15344626131828820978

`floor((A000043(n+1)-1)/4)`
-/

namespace A161496.P15344626131828820978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000043 (n + 1) - 1 : ℚ) / 4⌋

end

end A161496.P15344626131828820978

/-! ## A161496.P9421691307596080495

`floor(A000043(1+n)/4)`
-/

namespace A161496.P9421691307596080495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000043 (1 + n) : ℚ) / 4⌋

end

end A161496.P9421691307596080495

/-! ## A161496.P17542580445060852374

`floor(A090748(1+n)/4)`
-/

namespace A161496.P17542580445060852374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A090748 (1 + n) : ℚ) / 4⌋

end

end A161496.P17542580445060852374

/-! ## A161496.P10502104223626926223

`round(A153798(n+1)/4)`
-/

namespace A161496.P10502104223626926223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A153798 (n + 1) : ℚ) / 4)

end

end A161496.P10502104223626926223

/-! ## A161496.P10383469314285101455

`floor(A061645(n+1)/8)`
-/

namespace A161496.P10383469314285101455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A061645 (n + 1) : ℚ) / 8⌋

end

end A161496.P10383469314285101455

/-!
# A161497: Number of reduced words of length n in the Weyl group A_17.

The programs for A161497, there is no canonical definition to state claims against.
-/

/-! ## A161497.P7241058488387371109

`A177517(A000217(n+19)-n)`
-/

namespace A161497.P7241058488387371109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177517 (A000217 (n + 19) - (n : ℤ)).toNat

end

end A161497.P7241058488387371109

/-!
# A161498: Expansion of x*(1-x)*(1+x)/(1-13*x+36*x^2-13*x^3+x^4).

The programs for A161498, the canonical program `A161498.P3624922113948713274` is in `Seq.B000.C028`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A161498 has offset 1).

The definition of A161498 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-13x+36x^2-13x^3+x^4))` (program `A161498.P3624922113948713274`, by `A161498.P3624922113948713274.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A161498.P3624922113948713274

`ogf((1-x^2)/(1-13x+36x^2-13x^3+x^4))`

The canonical program, it is in `Seq.B000.C028`.
-/

namespace A161498

/-- `ogf((1-x^2)/(1-13x+36x^2-13x^3+x^4))` -/
def P3624922113948713274.Spec : Prop :=
  ∀ n, P3624922113948713274.a n = A161498 (n + 1)

theorem P3624922113948713274.correct : P3624922113948713274.Spec := by
  intro n
  simp only [A161498, Nat.add_sub_cancel]

end A161498

/-! ## A161498.P10553929480067663805

`A139400(n+1)/(A001906(n+1)*A001353(n+1)*A004254(n+1))`
-/

namespace A161498.P10553929480067663805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139400 (n + 1) : ℚ) / (A001906 (n + 1) * A001353 (n + 1) * A004254 (n + 1) : ℚ)

end

end A161498.P10553929480067663805

namespace A161498

/-- `A139400(n+1)/(A001906(n+1)*A001353(n+1)*A004254(n+1))` -/
def P10553929480067663805.Spec : Prop :=
  ∀ n, P10553929480067663805.a n = (A161498 (n + 1) : ℚ)

end A161498

/-! ## A161498.P16234496397367295587

`A003757(2*(n+1))`
-/

namespace A161498.P16234496397367295587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003757 (2 * (n + 1))

end

end A161498.P16234496397367295587

namespace A161498

/-- `A003757(2*(n+1))` -/
def P16234496397367295587.Spec : Prop :=
  ∀ n, P16234496397367295587.a n = A161498 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16234496397367295587.correct : P16234496397367295587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A161498] [A161498.P16234496397367295587.a, A161498.P3624922113948713274.a] [A003757, A003757.P17535095117924034578.a]

end A161498

/-! ## A161498.P5214818786732187008

`record[A003757(∑[A186422(n)])]`
-/

namespace A161498.P5214818786732187008
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186422 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003757 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161498.P5214818786732187008

namespace A161498

/-- `record[A003757(∑[A186422(n)])]` -/
def P5214818786732187008.Spec : Prop :=
  ∀ n, P5214818786732187008.a n = A161498 (n + 1)

end A161498

/-! ## A161498.P9294576940064593795

`record[A003757(Δ[A186423(n)])]`
-/

namespace A161498.P9294576940064593795
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186423 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003757 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161498.P9294576940064593795

namespace A161498

/-- `record[A003757(Δ[A186423(n)])]` -/
def P9294576940064593795.Spec : Prop :=
  ∀ n, P9294576940064593795.a n = A161498 (n + 1)

end A161498

/-! ## A161498.P3882862578395655876

`record[A003757(A003417(n+1))]`
-/

namespace A161498.P3882862578395655876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003757 (A003417 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161498.P3882862578395655876

namespace A161498

/-- `record[A003757(A003417(n+1))]` -/
def P3882862578395655876.Spec : Prop :=
  ∀ n, P3882862578395655876.a n = A161498 (n + 1)

end A161498

/-! ## A161498.P5650939252908116402

`record[A003757(A186421(n+1))]`
-/

namespace A161498.P5650939252908116402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003757 (A186421 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A161498.P5650939252908116402

namespace A161498

/-- `record[A003757(A186421(n+1))]` -/
def P5650939252908116402.Spec : Prop :=
  ∀ n, P5650939252908116402.a n = A161498 (n + 1)

end A161498

