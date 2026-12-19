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
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C048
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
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
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B008.C000
import Seq.B009.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A094401: Composite n such that n divides both Fibonacci(n-1) and Fibonacci(n) - 1.

The programs for A094401, there is no canonical definition to state claims against.
-/

/-! ## A094401.P781719455334940807

`∩[A005845(n+1), A069106(n+1)]`
-/

namespace A094401.P781719455334940807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005845 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069106 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094401.P781719455334940807

/-! ## A094401.P13064552737659147940

`∩[A069106(n+1), A279072(n+1)]`
-/

namespace A094401.P13064552737659147940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069106 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279072 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094401.P13064552737659147940

/-! ## A094401.P8111683959826925708

`∩[A069106(n+1), A335670(n+1)]`
-/

namespace A094401.P8111683959826925708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069106 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094401.P8111683959826925708

/-! ## A094401.P13754247476012801797

`∩[A069106(n+1), A337625(n+1)]`
-/

namespace A094401.P13754247476012801797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069106 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094401.P13754247476012801797

/-! ## A094401.P14969523146941863680

`∩[A069106(n+1), A337627(n+1)]`
-/

namespace A094401.P14969523146941863680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069106 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094401.P14969523146941863680

/-! ## A094401.P6625006179121123823

`∩[A005845(n+1), A094394(n+1)]`
-/

namespace A094401.P6625006179121123823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005845 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094401.P6625006179121123823

/-! ## A094401.P238712564184057866

`∩[A069106(n+1), A094394(n+1)]`
-/

namespace A094401.P238712564184057866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069106 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094401.P238712564184057866

/-! ## A094401.P6416783856323800360

`∩[A094394(n+1), A335670(n+1)]`
-/

namespace A094401.P6416783856323800360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094394 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094401.P6416783856323800360

/-! ## A094401.P4429742129726663650

`∩[A094394(n+1), A337625(n+1)]`
-/

namespace A094401.P4429742129726663650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094394 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094401.P4429742129726663650

/-! ## A094401.P6100404971957588224

`∩[A094394(n+1), A337627(n+1)]`
-/

namespace A094401.P6100404971957588224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094394 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094401.P6100404971957588224

/-!
# A094402: Numbers k that divide both Fibonacci(k+1) and Lucas(k) + 1.

The programs for A094402, there is no canonical definition to state claims against.
-/

/-! ## A094402.P15367583453742830731

`∩[A094398(n+1), A124456(n+1)]`
-/

namespace A094402.P15367583453742830731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094398 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124456 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094402.P15367583453742830731

/-! ## A094402.P17045114672824113313

`∩[A094398(n+1), A111035(n+1)]`
-/

namespace A094402.P17045114672824113313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094398 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111035 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094402.P17045114672824113313

/-!
# A094403: a(1) = 1; a(n) = (sum of previous terms)^n mod n.

The programs for A094403, there is no canonical definition to state claims against.
-/

/-! ## A094403.P1455375945806241819

`and(A006218(2*n+1), A095048(A002995(n+2)))`
-/

namespace A094403.P1455375945806241819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006218 (2 * n + 1)) (A095048 (A002995 (n + 2)).toNat)

end

end A094403.P1455375945806241819

/-!
# A094404: Numerators of low-water marks of mu(n)/n, where mu(n) is A002034.

The programs for A094404, the canonical program `A094404.P9489888441643309865` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094404 has offset 1).

The definition of A094404 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094404.P9489888441643309865

`gcd(2*(n+1)-∏{e}[n+1, #+1], ∏{p}[n+1, gcd(n+1, #²)]-n)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094404

/-- `gcd(2*(n+1)-∏{e}[n+1, #+1], ∏{p}[n+1, gcd(n+1, #²)]-n)` -/
def P9489888441643309865.Spec : Prop :=
  ∀ n, (P9489888441643309865.a n : ℤ) = A094404 (n + 1)

theorem P9489888441643309865.correct : P9489888441643309865.Spec := by
  intro n
  simp only [A094404, Nat.add_sub_cancel]

end A094404

/-! ## A094404.P9115100184735544777

`A039599(and((n+1)*∏{p}[n+1, #-1/#], ∏{e}[n+1, #+1]))`
-/

namespace A094404.P9115100184735544777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039599 (Int.land (SequenceMachineLib.roundAway ((n + 1 : ℚ) * (∏ p ∈ Nat.primeFactors (f1 n), ((p : ℚ) - 1 / (p : ℚ))))) ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ)).toNat

end

end A094404.P9115100184735544777

namespace A094404

/-- `A039599(and((n+1)*∏{p}[n+1, #-1/#], ∏{e}[n+1, #+1]))` -/
def P9115100184735544777.Spec : Prop :=
  ∀ n, P9115100184735544777.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P17358845257435299053

`or(1, A083935(A083951(n)))`
-/

namespace A094404.P17358845257435299053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A083935 (A083951 n).toNat)

end

end A094404.P17358845257435299053

namespace A094404

/-- `or(1, A083935(A083951(n)))` -/
def P17358845257435299053.Spec : Prop :=
  ∀ n, P17358845257435299053.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P16010943482171092463

`A027023(gcd(n, A067581(n)))`
-/

namespace A094404.P16010943482171092463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027023 (Int.gcd (n : ℤ) (A067581 n))

end

end A094404.P16010943482171092463

namespace A094404

/-- `A027023(gcd(n, A067581(n)))` -/
def P16010943482171092463.Spec : Prop :=
  ∀ n, P16010943482171092463.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P12264998437597897665

`A049559(Δ[A092101(n+1)])`
-/

namespace A094404.P12264998437597897665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092101 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049559 (f1 (n + 1) - f1 n).toNat

end

end A094404.P12264998437597897665

namespace A094404

/-- `A049559(Δ[A092101(n+1)])` -/
def P12264998437597897665.Spec : Prop :=
  ∀ n, P12264998437597897665.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P11256141388249085570

`A109543(Δ[A330991(n+1)])`
-/

namespace A094404.P11256141388249085570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109543 (f1 (n + 1) - f1 n).toNat

end

end A094404.P11256141388249085570

namespace A094404

/-- `A109543(Δ[A330991(n+1)])` -/
def P11256141388249085570.Spec : Prop :=
  ∀ n, P11256141388249085570.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P2914470003359339249

`A028234(A045814(n+3)-1)`
-/

namespace A094404.P2914470003359339249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (A045814 (n + 3) - 1).toNat

end

end A094404.P2914470003359339249

namespace A094404

/-- `A028234(A045814(n+3)-1)` -/
def P2914470003359339249.Spec : Prop :=
  ∀ n, P2914470003359339249.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P8991131559249058463

`A052409(or(3, A263652(n+1)))`
-/

namespace A094404.P8991131559249058463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (Int.lor 3 (A263652 (n + 1))).toNat

end

end A094404.P8991131559249058463

namespace A094404

/-- `A052409(or(3, A263652(n+1)))` -/
def P8991131559249058463.Spec : Prop :=
  ∀ n, P8991131559249058463.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P244558653315911429

`A274658(or(2, A134744(n+5)))`
-/

namespace A094404.P244558653315911429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274658 (Int.lor 2 (A134744 (n + 5))).toNat

end

end A094404.P244558653315911429

namespace A094404

/-- `A274658(or(2, A134744(n+5)))` -/
def P244558653315911429.Spec : Prop :=
  ∀ n, P244558653315911429.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P11698792106939336490

`gcd(A056206(n), A067399(n+7))`
-/

namespace A094404.P11698792106939336490
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056206 n) (A067399 (n + 7))

end

end A094404.P11698792106939336490

namespace A094404

/-- `gcd(A056206(n), A067399(n+7))` -/
def P11698792106939336490.Spec : Prop :=
  ∀ n, (P11698792106939336490.a n : ℤ) = A094404 (n + 1)

end A094404

/-! ## A094404.P227890131719597967

`A175432(A132733(n*and(1, n)))`
-/

namespace A094404.P227890131719597967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175432 (A132733 (n * Nat.land 1 n)).toNat

end

end A094404.P227890131719597967

namespace A094404

/-- `A175432(A132733(n*and(1, n)))` -/
def P227890131719597967.Spec : Prop :=
  ∀ n, P227890131719597967.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P16251686626895652008

`A076844(runs[A076821(2*n+3)])`
-/

namespace A094404.P16251686626895652008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076821 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076844 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A094404.P16251686626895652008

namespace A094404

/-- `A076844(runs[A076821(2*n+3)])` -/
def P16251686626895652008.Spec : Prop :=
  ∀ n, P16251686626895652008.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P2629491425734112659

`A275056(runs[A082910(2*n+5)])`
-/

namespace A094404.P2629491425734112659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082910 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275056 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A094404.P2629491425734112659

namespace A094404

/-- `A275056(runs[A082910(2*n+5)])` -/
def P2629491425734112659.Spec : Prop :=
  ∀ n, P2629491425734112659.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P13927217304814528578

`dr(gcd(A007088(n), A348947(n+1)))`
-/

namespace A094404.P13927217304814528578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Int.gcd (A007088 n) (A348947 (n + 1)) : ℤ)

end

end A094404.P13927217304814528578

namespace A094404

/-- `dr(gcd(A007088(n), A348947(n+1)))` -/
def P13927217304814528578.Spec : Prop :=
  ∀ n, (P13927217304814528578.a n : ℤ) = A094404 (n + 1)

end A094404

/-! ## A094404.P1939887417698565174

`A066743(gcd(n-1, A000961(n+1)))`
-/

namespace A094404.P1939887417698565174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066743 (Int.gcd ((n : ℤ) - 1) (A000961 (n + 1)))

end

end A094404.P1939887417698565174

namespace A094404

/-- `A066743(gcd(n-1, A000961(n+1)))` -/
def P1939887417698565174.Spec : Prop :=
  ∀ n, P1939887417698565174.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P17759960935870487731

`runs[and(A020639(n+1), A284694(3*n+1))]`
-/

namespace A094404.P17759960935870487731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020639 (n + 1)) (A284694 (3 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A094404.P17759960935870487731

namespace A094404

/-- `runs[and(A020639(n+1), A284694(3*n+1))]` -/
def P17759960935870487731.Spec : Prop :=
  ∀ n, (P17759960935870487731.a n : ℤ) = A094404 (n + 1)

end A094404

/-! ## A094404.P16848332640672235436

`A340084(p?[A000005(A001952(n+1))])`
-/

namespace A094404.P16848332640672235436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A001952 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340084 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A094404.P16848332640672235436

namespace A094404

/-- `A340084(p?[A000005(A001952(n+1))])` -/
def P16848332640672235436.Spec : Prop :=
  ∀ n, P16848332640672235436.a n = A094404 (n + 1)

end A094404

/-! ## A094404.P10645700024631399518

`gcd(A027023(n), A057431(A071178(n+1)))`
-/

namespace A094404.P10645700024631399518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A027023 n) (A057431 (A071178 (n + 1)).toNat)

end

end A094404.P10645700024631399518

namespace A094404

/-- `gcd(A027023(n), A057431(A071178(n+1)))` -/
def P10645700024631399518.Spec : Prop :=
  ∀ n, (P10645700024631399518.a n : ℤ) = A094404 (n + 1)

end A094404

/-! ## A094404.P9750164458897897579

`gcd(A000961(A017233(n)), A232100(n+1))`
-/

namespace A094404.P9750164458897897579
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000961 (A017233 n).toNat) (A232100 (n + 1))

end

end A094404.P9750164458897897579

namespace A094404

/-- `gcd(A000961(A017233(n)), A232100(n+1))` -/
def P9750164458897897579.Spec : Prop :=
  ∀ n, (P9750164458897897579.a n : ℤ) = A094404 (n + 1)

end A094404

/-!
# A094405: a(1) = 1; a(n) = (sum of previous terms) mod n.

The programs for A094405, the canonical program `A094405.P3151932794600885057` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094405 has offset 1).

The definition of A094405 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094405.P3151932794600885057

`floor(A066910(n+2)+acot(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A094405

/-- `floor(A066910(n+2)+acot(n))` -/
def P3151932794600885057.Spec : Prop :=
  ∀ n, P3151932794600885057.a n = A094405 (n + 1)

theorem P3151932794600885057.correct : P3151932794600885057.Spec := by
  intro n
  simp only [A094405, Nat.add_sub_cancel]

end A094405

/-!
# A094406: Smallest unhappy number that takes n steps to reach any of the unhappy cycle (4, 16, 37, 58, 89, 145, 42, 20) under iteration of sum of squares of digits map.

The programs for A094406, there is no canonical definition to state claims against.
-/

/-! ## A094406.P13716397963046265561

`A176762(n+7)`
-/

namespace A094406.P13716397963046265561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176762 (n + 7)

end

end A094406.P13716397963046265561

/-!
# A094407: Primes of the form 16n+1.

The programs for A094407, the canonical program `A094407.P7772671639782416397` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094407 has offset 1).

The definition of A094407 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A094407.anchor (n : ℕ) (hn : 1 ≤ n) : A094407 n = (Nat.nth (fun p => p.Prime ∧ p % 16 = 1) (n - 1) : ℤ)` in `Proof.A094.A094407`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094407.P6597776692923145003

`16*A155942(n+1)+1`
-/

namespace A094407.P6597776692923145003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A155942 (n + 1) + 1

end

end A094407.P6597776692923145003

namespace A094407

/-- `16*A155942(n+1)+1` -/
def P6597776692923145003.Spec : Prop :=
  ∀ n, P6597776692923145003.a n = A094407 (n + 1)

end A094407

/-! ## A094407.P7772671639782416397

`p?[16*n+1]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094407

/-- `p?[16*n+1]` -/
def P7772671639782416397.Spec : Prop :=
  ∀ n, (P7772671639782416397.a n : ℤ) = A094407 (n + 1)

theorem P7772671639782416397.correct : P7772671639782416397.Spec := by
  intro n
  simp only [A094407, Nat.add_sub_cancel]

end A094407

/-! ## A094407.P14498448589619721322

`filter[A001132(n+1), and(15, #)]`
-/

namespace A094407.P14498448589619721322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001132 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.land 15 (f1 j) = 1) n)

end

end A094407.P14498448589619721322

namespace A094407

/-- `filter[A001132(n+1), and(15, #)]` -/
def P14498448589619721322.Spec : Prop :=
  ∀ n, P14498448589619721322.a n = A094407 (n + 1)

end A094407

/-! ## A094407.P10494676711121202130

`∩[A214588(n+1), A004625(n+1)]`
-/

namespace A094407.P10494676711121202130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P10494676711121202130

namespace A094407

/-- `∩[A214588(n+1), A004625(n+1)]` -/
def P10494676711121202130.Spec : Prop :=
  ∀ n, (P10494676711121202130.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P988915458194418749

`∩[A007519(n+1), A214588(n+1)]`
-/

namespace A094407.P988915458194418749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P988915458194418749

namespace A094407

/-- `∩[A007519(n+1), A214588(n+1)]` -/
def P988915458194418749.Spec : Prop :=
  ∀ n, (P988915458194418749.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P8987915573112847380

`∩[A214588(n+1), A242663(n+1)]`
-/

namespace A094407.P8987915573112847380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242663 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P8987915573112847380

namespace A094407

/-- `∩[A214588(n+1), A242663(n+1)]` -/
def P8987915573112847380.Spec : Prop :=
  ∀ n, (P8987915573112847380.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P9267054641383594139

`∩[A214588(n+1), A263011(n+1)]`
-/

namespace A094407.P9267054641383594139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263011 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P9267054641383594139

namespace A094407

/-- `∩[A214588(n+1), A263011(n+1)]` -/
def P9267054641383594139.Spec : Prop :=
  ∀ n, (P9267054641383594139.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P14677947644801770714

`∩[A214588(n+1), A332226(n+1)]`
-/

namespace A094407.P14677947644801770714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332226 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P14677947644801770714

namespace A094407

/-- `∩[A214588(n+1), A332226(n+1)]` -/
def P14677947644801770714.Spec : Prop :=
  ∀ n, (P14677947644801770714.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P11042457948042029340

`∩[A332227(n+1), A214588(n+1)]`
-/

namespace A094407.P11042457948042029340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P11042457948042029340

namespace A094407

/-- `∩[A332227(n+1), A214588(n+1)]` -/
def P11042457948042029340.Spec : Prop :=
  ∀ n, (P11042457948042029340.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P10101017539427671121

`A158057(A155942(n+1))`
-/

namespace A094407.P10101017539427671121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 (A155942 (n + 1)).toNat

end

end A094407.P10101017539427671121

namespace A094407

/-- `A158057(A155942(n+1))` -/
def P10101017539427671121.Spec : Prop :=
  ∀ n, P10101017539427671121.a n = A094407 (n + 1)

end A094407

/-! ## A094407.P8771027641173983734

`∩[A001132(n+1), A158057(n)]`
-/

namespace A094407.P8771027641173983734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P8771027641173983734

namespace A094407

/-- `∩[A001132(n+1), A158057(n)]` -/
def P8771027641173983734.Spec : Prop :=
  ∀ n, (P8771027641173983734.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P5983744474315152876

`∩[A002144(n+1), A158057(n)]`
-/

namespace A094407.P5983744474315152876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P5983744474315152876

namespace A094407

/-- `∩[A002144(n+1), A158057(n)]` -/
def P5983744474315152876.Spec : Prop :=
  ∀ n, (P5983744474315152876.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P1284836529324309740

`∩[A002313(n+1), A158057(n)]`
-/

namespace A094407.P1284836529324309740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P1284836529324309740

namespace A094407

/-- `∩[A002313(n+1), A158057(n)]` -/
def P1284836529324309740.Spec : Prop :=
  ∀ n, (P1284836529324309740.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P15143738187808316900

`∩[A007519(n+1), A158057(n)]`
-/

namespace A094407.P15143738187808316900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007519 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P15143738187808316900

namespace A094407

/-- `∩[A007519(n+1), A158057(n)]` -/
def P15143738187808316900.Spec : Prop :=
  ∀ n, (P15143738187808316900.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P12946934988685189556

`∩[A033200(n+1), A158057(n)]`
-/

namespace A094407.P12946934988685189556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033200 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P12946934988685189556

namespace A094407

/-- `∩[A033200(n+1), A158057(n)]` -/
def P12946934988685189556.Spec : Prop :=
  ∀ n, (P12946934988685189556.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P3538844920333234766

`∩[A033203(n+1), A158057(n)]`
-/

namespace A094407.P3538844920333234766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P3538844920333234766

namespace A094407

/-- `∩[A033203(n+1), A158057(n)]` -/
def P3538844920333234766.Spec : Prop :=
  ∀ n, (P3538844920333234766.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P9565490080375930384

`∩[A038873(n+1), A158057(n)]`
-/

namespace A094407.P9565490080375930384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038873 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P9565490080375930384

namespace A094407

/-- `∩[A038873(n+1), A158057(n)]` -/
def P9565490080375930384.Spec : Prop :=
  ∀ n, (P9565490080375930384.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P7151540573325874205

`∩[A045390(n+1), A158057(n)]`
-/

namespace A094407.P7151540573325874205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P7151540573325874205

namespace A094407

/-- `∩[A045390(n+1), A158057(n)]` -/
def P7151540573325874205.Spec : Prop :=
  ∀ n, (P7151540573325874205.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P2940184481306496277

`∩[A049092(n+1), A158057(n)]`
-/

namespace A094407.P2940184481306496277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049092 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P2940184481306496277

namespace A094407

/-- `∩[A049092(n+1), A158057(n)]` -/
def P2940184481306496277.Spec : Prop :=
  ∀ n, (P2940184481306496277.a n : ℤ) = A094407 (n + 1)

end A094407

/-! ## A094407.P13649336222141299615

`∩[A055673(n+1), A158057(n)]`
-/

namespace A094407.P13649336222141299615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055673 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158057 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094407.P13649336222141299615

namespace A094407

/-- `∩[A055673(n+1), A158057(n)]` -/
def P13649336222141299615.Spec : Prop :=
  ∀ n, (P13649336222141299615.a n : ℤ) = A094407 (n + 1)

end A094407

/-!
# A094408: a(n) = Sum_{k = 0..n} 3^k*A085707(n,k).

The programs for A094408, there is no canonical definition to state claims against.
-/

/-! ## A094408.P17356032833573241100

`∑{#}[n, 3^#*A085707(C(n+1, 2)+#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A094408.P17356032833573241100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 ^ k : ℤ) * A085707 (Nat.choose (n + 1) 2 + k)

end

end A094408.P17356032833573241100

/-! ## A094408.P4888232481396440735

`A322335(A000108(n))+A177385(n)`
-/

namespace A094408.P4888232481396440735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322335 (A000108 n).toNat + A177385 n

end

end A094408.P4888232481396440735

/-!
# A094409: Odd numbers k that divide Fibonacci(k) - 1 but not Fibonacci(k-1).

The programs for A094409, there is no canonical definition to state claims against.
-/

/-! ## A094409.P7367759344299232840

`∪[A094400(1+n), A094402(n+3)]`
-/

namespace A094409.P7367759344299232840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094400 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094402 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A094409.P7367759344299232840

/-!
# A094411: Composite numbers k that divide both Fibonacci(k+1) and Fibonacci(k) + 1.

The programs for A094411, there is no canonical definition to state claims against.
-/

/-! ## A094411.P15661991281528550485

`∩[A005845(n+1), A094395(n+1)]`
-/

namespace A094411.P15661991281528550485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005845 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P15661991281528550485

/-! ## A094411.P17014981779113014695

`∩[A094395(n+1), A182554(n+1)]`
-/

namespace A094411.P17014981779113014695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182554 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P17014981779113014695

/-! ## A094411.P4032233654757603013

`∩[A094395(n+1), A337625(n+1)]`
-/

namespace A094411.P4032233654757603013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P4032233654757603013

/-! ## A094411.P18015149067406905893

`∩[A094395(n+1), A337627(n+1)]`
-/

namespace A094411.P18015149067406905893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P18015149067406905893

/-! ## A094411.P9645512022882637125

`∩[A094395(n+1), A335670(n+1)]`
-/

namespace A094411.P9645512022882637125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P9645512022882637125

/-! ## A094411.P9657483144024009776

`∩[A005845(n+1), A069107(n+1)]`
-/

namespace A094411.P9657483144024009776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005845 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069107 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P9657483144024009776

/-! ## A094411.P4670298430915936279

`∩[A069107(n+1), A094395(n+1)]`
-/

namespace A094411.P4670298430915936279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069107 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P4670298430915936279

/-! ## A094411.P5790962976200356350

`∩[A069107(n+1), A335670(n+1)]`
-/

namespace A094411.P5790962976200356350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069107 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P5790962976200356350

/-! ## A094411.P5766699063897154702

`∩[A069107(n+1), A337625(n+1)]`
-/

namespace A094411.P5766699063897154702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069107 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P5766699063897154702

/-! ## A094411.P7532412972082675336

`∩[A069107(n+1), A337627(n+1)]`
-/

namespace A094411.P7532412972082675336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069107 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P7532412972082675336

/-! ## A094411.P13683248149405393830

`∩[A005845(n+1), A182504(n+1)]`
-/

namespace A094411.P13683248149405393830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005845 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P13683248149405393830

/-! ## A094411.P17509664400231674902

`∩[A094395(n+1), A182504(n+1)]`
-/

namespace A094411.P17509664400231674902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P17509664400231674902

/-! ## A094411.P4779984102603757847

`∩[A182504(n+1), A335670(n+1)]`
-/

namespace A094411.P4779984102603757847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P4779984102603757847

/-! ## A094411.P2210949558254017500

`∩[A182504(n+1), A337625(n+1)]`
-/

namespace A094411.P2210949558254017500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337625 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P2210949558254017500

/-! ## A094411.P12929594087470987752

`∩[A182504(n+1), A337627(n+1)]`
-/

namespace A094411.P12929594087470987752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094411.P12929594087470987752

/-!
# A094412: Numbers k that divide Fibonacci(k+1) but do not divide Fibonacci(k) + 1.

The programs for A094412, there is no canonical definition to state claims against.
-/

/-! ## A094412.P9754304393761020540

`A069107(∑[A014963(A131121(n+1))])`
-/

namespace A094412.P9754304393761020540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A131121 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069107 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A094412.P9754304393761020540

/-!
# A094414: Triangle T read by rows: dot product <1,2,...,r> * <s+1,s+2,...,r,1,2,...,s>.

The programs for A094414, the canonical program `A094414.P7016914219302130088` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094414 has offset 0).

The definition of A094414 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5050 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094414.P7016914219302130088

`A006002(row(n)+1)-A094415(n)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094414

/-- `A006002(row(n)+1)-A094415(n)` -/
def P7016914219302130088.Spec : Prop :=
  ∀ n, P7016914219302130088.a n = A094414 n

theorem P7016914219302130088.correct : P7016914219302130088.Spec := by
  intro n
  simp only [A094414]

end A094414

/-! ## A094414.P9883975052968216421

`A006002(round(sqrt(2*(n+1))))-A094415(n)`
-/

namespace A094414.P9883975052968216421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))).toNat - A094415 n

end

end A094414.P9883975052968216421

namespace A094414

/-- `A006002(round(sqrt(2*(n+1))))-A094415(n)` -/
def P9883975052968216421.Spec : Prop :=
  ∀ n, P9883975052968216421.a n = A094414 n

end A094414

/-! ## A094414.P171459187621908935

`A156207(A001292(n+1))`
-/

namespace A094414.P171459187621908935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156207 (A001292 (n + 1)).toNat

end

end A094414.P171459187621908935

namespace A094414

/-- `A156207(A001292(n+1))` -/
def P171459187621908935.Spec : Prop :=
  ∀ n, P171459187621908935.a n = A094414 n

end A094414

/-!
# A094415: Triangle T read by rows: dot product <r,r-1,...,1> * <s+1,s+2,...,r,1,2,...,s>.

The programs for A094415, the canonical program `A094415.P7823403024979514745` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094415 has offset 0).

The definition of A094415 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094415.P7823403024979514745

`(row(n)+1)*((row(n)+2)*(row(n)+3)+3*col(n)*(row(n)-col(n)+1))/6`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094415

/-- `(row(n)+1)*((row(n)+2)*(row(n)+3)+3*col(n)*(row(n)-col(n)+1))/6` -/
def P7823403024979514745.Spec : Prop :=
  ∀ n, P7823403024979514745.a n = (A094415 n : ℚ)

end A094415

/-! ## A094415.P9431020805068946968

`A006002(A002024(1+n))-A094414(n)`
-/

namespace A094415.P9431020805068946968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 (A002024 (1 + n)).toNat - A094414 n

end

end A094415.P9431020805068946968

namespace A094415

/-- `A006002(A002024(1+n))-A094414(n)` -/
def P9431020805068946968.Spec : Prop :=
  ∀ n, P9431020805068946968.a n = A094415 n

end A094415

/-! ## A094415.P15410111508221951799

`A006002(A003056(n)+1)-A094414(n)`
-/

namespace A094415.P15410111508221951799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 (A003056 n + 1).toNat - A094414 n

end

end A094415.P15410111508221951799

namespace A094415

/-- `A006002(A003056(n)+1)-A094414(n)` -/
def P15410111508221951799.Spec : Prop :=
  ∀ n, P15410111508221951799.a n = A094415 n

end A094415

/-! ## A094415.P17330055823832889720

`A384125(n+1)+A212013(n+1)`
-/

namespace A094415.P17330055823832889720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384125 (n + 1) + A212013 (n + 1)

end

end A094415.P17330055823832889720

namespace A094415

/-- `A384125(n+1)+A212013(n+1)` -/
def P17330055823832889720.Spec : Prop :=
  ∀ n, P17330055823832889720.a n = A094415 n

end A094415

/-! ## A094415.P8719166374016313755

`A384125(n+1)+∑[A004736(n+1)]`
-/

namespace A094415.P8719166374016313755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384125 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094415.P8719166374016313755

namespace A094415

/-- `A384125(n+1)+∑[A004736(n+1)]` -/
def P8719166374016313755.Spec : Prop :=
  ∀ n, P8719166374016313755.a n = A094415 n

end A094415

/-!
# A094416: Array read by antidiagonals: generalized ordered Bell numbers Bo(r,n).

The programs for A094416, there is no canonical definition to state claims against.
-/

/-! ## A094416.P15412050460219600090

`A344499(A140978(n+1)-n)`
-/

namespace A094416.P15412050460219600090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344499 (A140978 (n + 1) - (n : ℤ)).toNat

end

end A094416.P15412050460219600090

/-!
# A094417: Generalized ordered Bell numbers Bo(4,n).

The programs for A094417, the canonical program `A094417.P14890540924971004672` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094417 has offset 0).

The definition of A094417 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094417.P14890540924971004672

`∑{#}[n, A131689(C(n+1, 2)+#)*4^#]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A094417

/-- `∑{#}[n, A131689(C(n+1, 2)+#)*4^#]` -/
def P14890540924971004672.Spec : Prop :=
  ∀ n, P14890540924971004672.a n = A094417 n

theorem P14890540924971004672.correct : P14890540924971004672.Spec := by
  intro n
  simp only [A094417]

end A094417

/-! ## A094417.P5400254746892974385

`(4^n)%6*A050353(n)`
-/

namespace A094417.P5400254746892974385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 ^ n % 6 : ℕ) : ℤ) * A050353 n

end

end A094417.P5400254746892974385

namespace A094417

/-- `(4^n)%6*A050353(n)` -/
def P5400254746892974385.Spec : Prop :=
  ∀ n, P5400254746892974385.a n = A094417 n

end A094417

/-! ## A094417.P12351973210630250617

`A040000(n)²*A050353(n)`
-/

namespace A094417.P12351973210630250617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n ^ 2 * A050353 n

end

end A094417.P12351973210630250617

namespace A094417

/-- `A040000(n)²*A050353(n)` -/
def P12351973210630250617.Spec : Prop :=
  ∀ n, P12351973210630250617.a n = A094417 n

end A094417

/-! ## A094417.P12629192152273229855

`A036453(n+1)²*A050353(n)`
-/

namespace A094417.P12629192152273229855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) ^ 2 * A050353 n

end

end A094417.P12629192152273229855

namespace A094417

/-- `A036453(n+1)²*A050353(n)` -/
def P12629192152273229855.Spec : Prop :=
  ∀ n, P12629192152273229855.a n = A094417 n

end A094417

/-! ## A094417.P17308488312992981419

`(A057427(n)+1)²*A050353(n)`
-/

namespace A094417.P17308488312992981419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 n + 1) ^ 2 * A050353 n

end

end A094417.P17308488312992981419

namespace A094417

/-- `(A057427(n)+1)²*A050353(n)` -/
def P17308488312992981419.Spec : Prop :=
  ∀ n, P17308488312992981419.a n = A094417 n

end A094417

/-! ## A094417.P15401855383515123605

`(A178334(n)+1)²*A050353(n)`
-/

namespace A094417.P15401855383515123605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A178334 n + 1) ^ 2 * A050353 n

end

end A094417.P15401855383515123605

namespace A094417

/-- `(A178334(n)+1)²*A050353(n)` -/
def P15401855383515123605.Spec : Prop :=
  ∀ n, P15401855383515123605.a n = A094417 n

end A094417

/-! ## A094417.P13544065014995303270

`(2-A000007(n))²*A050353(n)`
-/

namespace A094417.P13544065014995303270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) ^ 2 * A050353 n

end

end A094417.P13544065014995303270

namespace A094417

/-- `(2-A000007(n))²*A050353(n)` -/
def P13544065014995303270.Spec : Prop :=
  ∀ n, P13544065014995303270.a n = A094417 n

end A094417

/-! ## A094417.P16657037738650620716

`A040000(n)²*ceil(A201365(n)/5)`
-/

namespace A094417.P16657037738650620716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n ^ 2 * ⌈(A201365 n : ℚ) / 5⌉

end

end A094417.P16657037738650620716

namespace A094417

/-- `A040000(n)²*ceil(A201365(n)/5)` -/
def P16657037738650620716.Spec : Prop :=
  ∀ n, P16657037738650620716.a n = A094417 n

end A094417

/-! ## A094417.P13764304296167544479

`A036453(n+1)²*ceil(A201365(n)/5)`
-/

namespace A094417.P13764304296167544479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) ^ 2 * ⌈(A201365 n : ℚ) / 5⌉

end

end A094417.P13764304296167544479

namespace A094417

/-- `A036453(n+1)²*ceil(A201365(n)/5)` -/
def P13764304296167544479.Spec : Prop :=
  ∀ n, P13764304296167544479.a n = A094417 n

end A094417

/-! ## A094417.P11326437422607154391

`A008579(A178334(n))*A050353(n)`
-/

namespace A094417.P11326437422607154391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008579 (A178334 n).toNat * A050353 n

end

end A094417.P11326437422607154391

namespace A094417

/-- `A008579(A178334(n))*A050353(n)` -/
def P11326437422607154391.Spec : Prop :=
  ∀ n, P11326437422607154391.a n = A094417 n

end A094417

/-!
# A094418: Generalized ordered Bell numbers Bo(5,n).

The programs for A094418, the canonical program `A094418.P1811746857204215141` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094418 has offset 0).

The definition of A094418 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094418.P1811746857204215141

`∑{#}[n, A131689(C(n+1, 2)+#)*5^#]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A094418

/-- `∑{#}[n, A131689(C(n+1, 2)+#)*5^#]` -/
def P1811746857204215141.Spec : Prop :=
  ∀ n, P1811746857204215141.a n = A094418 n

theorem P1811746857204215141.correct : P1811746857204215141.Spec := by
  intro n
  simp only [A094418]

end A094418

/-! ## A094418.P442489940585070948

`A344499(A167499(n+4))`
-/

namespace A094418.P442489940585070948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344499 (A167499 (n + 4)).toNat

end

end A094418.P442489940585070948

namespace A094418

/-- `A344499(A167499(n+4))` -/
def P442489940585070948.Spec : Prop :=
  ∀ n, P442489940585070948.a n = A094418 n

end A094418

/-!
# A094419: Generalized ordered Bell numbers Bo(6,n).

The programs for A094419, the canonical program `A094419.P15130308446203843258` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094419 has offset 0).

The definition of A094419 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094419.P15130308446203843258

`∑{#}[n, A131689(C(n+1, 2)+#)*6^#]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A094419

/-- `∑{#}[n, A131689(C(n+1, 2)+#)*6^#]` -/
def P15130308446203843258.Spec : Prop :=
  ∀ n, P15130308446203843258.a n = A094419 n

theorem P15130308446203843258.correct : P15130308446203843258.Spec := by
  intro n
  simp only [A094419]

end A094419

/-! ## A094419.P17762394729538120723

`A094416(A052905(n+2)%A052268(n+1))`
-/

namespace A094419.P17762394729538120723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094416 (Int.tmod (A052905 (n + 2)) (A052268 (n + 1))).toNat

end

end A094419.P17762394729538120723

namespace A094419

/-- `A094416(A052905(n+2)%A052268(n+1))` -/
def P17762394729538120723.Spec : Prop :=
  ∀ n, P17762394729538120723.a n = A094419 n

end A094419

/-! ## A094419.P4605581957917907659

`A094416(A052905(n+2))%A004123(2*(n+1))`
-/

namespace A094419.P4605581957917907659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094416 (A052905 (n + 2)).toNat) (A004123 (2 * (n + 1)))

end

end A094419.P4605581957917907659

namespace A094419

/-- `A094416(A052905(n+2))%A004123(2*(n+1))` -/
def P4605581957917907659.Spec : Prop :=
  ∀ n, P4605581957917907659.a n = A094419 n

end A094419

/-!
# A094420: Generalized ordered Bell numbers Bo(n,n).

The programs for A094420, there is no canonical definition to state claims against.
-/

/-! ## A094420.P14031283520255109432

`A028310(n)*A321189(n)`
-/

namespace A094420.P14031283520255109432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A321189 n

end

end A094420.P14031283520255109432

/-! ## A094420.P17730312600282218234

`A000007(n)+n*A321189(n)`
-/

namespace A094420.P17730312600282218234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (n : ℤ) * A321189 n

end

end A094420.P17730312600282218234

/-! ## A094420.P13157345067788532827

`(A004277(n)-n)*A321189(n)`
-/

namespace A094420.P13157345067788532827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004277 n - (n : ℤ)) * A321189 n

end

end A094420.P13157345067788532827

/-! ## A094420.P3346659986074408771

`(1-A057427(n)+n)*A321189(n)`
-/

namespace A094420.P3346659986074408771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A057427 n + (n : ℤ)) * A321189 n

end

end A094420.P3346659986074408771

/-! ## A094420.P17859557837464623239

`A372312(n)/(n+1)*A028310(n)`
-/

namespace A094420.P17859557837464623239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A372312 n : ℚ) / (n + 1 : ℚ) * (A028310 n : ℚ)

end

end A094420.P17859557837464623239

/-!
# A094421: a(n) = n * (6*n^2 + 6*n + 1).

The programs for A094421, the canonical program `A094421.P7734776028087042325` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094421 has offset 1).

The definition of A094421 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(6*(n+1)²+6*(n+1)+1)` (program `A094421.P7734776028087042325`, by `A094421.P7734776028087042325.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094421.P14258728151362104924

`ogf((13+22x+x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A094421.P14258728151362104924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [13, 22, 1] [1, -4, 6, -4, 1] n

end

end A094421.P14258728151362104924

namespace A094421

/-- `ogf((13+22x+x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P14258728151362104924.Spec : Prop :=
  ∀ n, P14258728151362104924.a n = A094421 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14258728151362104924.correct : P14258728151362104924.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094421, Nat.add_sub_cancel, A094421.P14258728151362104924.a, A094421.P7734776028087042325.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A094421

/-! ## A094421.P7734776028087042325

`(n+1)*(6*(n+1)²+6*(n+1)+1)`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094421

/-- `(n+1)*(6*(n+1)²+6*(n+1)+1)` -/
def P7734776028087042325.Spec : Prop :=
  ∀ n, (P7734776028087042325.a n : ℤ) = A094421 (n + 1)

theorem P7734776028087042325.correct : P7734776028087042325.Spec := by
  intro n
  simp only [A094421, Nat.add_sub_cancel]

end A094421

/-! ## A094421.P12299656529544732401

`∑[4*C(3*(n+1), 2)+1]`
-/

namespace A094421.P12299656529544732401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose (3 * (n + 1)) 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094421.P12299656529544732401

namespace A094421

/-- `∑[4*C(3*(n+1), 2)+1]` -/
def P12299656529544732401.Spec : Prop :=
  ∀ n, (P12299656529544732401.a n : ℤ) = A094421 (n + 1)

end A094421

/-! ## A094421.P7550189754796825169

`(n+1)*Δ[Δ[C(n²+n, 2)]]`
-/

namespace A094421.P7550189754796825169
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n ^ 2 + n) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A094421.P7550189754796825169

namespace A094421

/-- `(n+1)*Δ[Δ[C(n²+n, 2)]]` -/
def P7550189754796825169.Spec : Prop :=
  ∀ n, P7550189754796825169.a n = A094421 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7550189754796825169.correct : P7550189754796825169.Spec := by
  intro n
  simp only [A094421, Nat.add_sub_cancel, A094421.P7550189754796825169.f2, A094421.P7550189754796825169.f1, A094421.P7550189754796825169.a, A094421.P7734776028087042325.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094421

/-! ## A094421.P4221782274644837109

`(12*C(n+2, 2)+1)*(n+1)`
-/

namespace A094421.P4221782274644837109
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (12 * Nat.choose (n + 2) 2 + 1) * (n + 1)

end

end A094421.P4221782274644837109

namespace A094421

/-- `(12*C(n+2, 2)+1)*(n+1)` -/
def P4221782274644837109.Spec : Prop :=
  ∀ n, (P4221782274644837109.a n : ℤ) = A094421 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4221782274644837109.correct : P4221782274644837109.Spec := by
  intro n
  simp only [A094421, Nat.add_sub_cancel, A094421.P4221782274644837109.a, A094421.P7734776028087042325.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094421

/-! ## A094421.P2198697737162482563

`∑[2*∑[18+a(n-1)]+1]` with `a(0)=6`
-/

namespace A094421.P2198697737162482563
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f2 =>
  18 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094421.P2198697737162482563

namespace A094421

/-- `∑[2*∑[18+a(n-1)]+1]` -/
def P2198697737162482563.Spec : Prop :=
  ∀ n, (P2198697737162482563.a n : ℤ) = A094421 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2198697737162482563.correct : P2198697737162482563.Spec := by
  sequence_tactic Tactics.offset_window_closers [A094421] [A094421.P2198697737162482563.f2, A094421.P2198697737162482563.f1, A094421.P2198697737162482563.a, A094421.P7734776028087042325.a] []

end A094421

/-! ## A094421.P744608951671305260

`∑[ceil(A016970(n)/2)]`
-/

namespace A094421.P744608951671305260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A016970 n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094421.P744608951671305260

namespace A094421

/-- `∑[ceil(A016970(n)/2)]` -/
def P744608951671305260.Spec : Prop :=
  ∀ n, P744608951671305260.a n = A094421 (n + 1)

end A094421

/-! ## A094421.P3444752631697404990

`∑[A298037(2*n+1)]`
-/

namespace A094421.P3444752631697404990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298037 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094421.P3444752631697404990

namespace A094421

/-- `∑[A298037(2*n+1)]` -/
def P3444752631697404990.Spec : Prop :=
  ∀ n, P3444752631697404990.a n = A094421 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P3444752631697404990.correct : P3444752631697404990.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A094421] [A094421.P3444752631697404990.f1, A094421.P3444752631697404990.a, A094421.P7734776028087042325.a] [A298037, A298037.P14775450017104398403.a]

end A094421

/-! ## A094421.P4665351403119201015

`∑[ceil(A016969(n)²/2)]`
-/

namespace A094421.P4665351403119201015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A016969 n ^ 2 : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094421.P4665351403119201015

namespace A094421

/-- `∑[ceil(A016969(n)²/2)]` -/
def P4665351403119201015.Spec : Prop :=
  ∀ n, P4665351403119201015.a n = A094421 (n + 1)

end A094421

/-! ## A094421.P1906283548266869565

`∑[2*A304163(n+1)-1]`
-/

namespace A094421.P1906283548266869565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A304163 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094421.P1906283548266869565

namespace A094421

/-- `∑[2*A304163(n+1)-1]` -/
def P1906283548266869565.Spec : Prop :=
  ∀ n, P1906283548266869565.a n = A094421 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1906283548266869565.correct : P1906283548266869565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094421] [A094421.P1906283548266869565.f1, A094421.P1906283548266869565.a, A094421.P7734776028087042325.a] [A304163, A304163.P8672911586747893723.a]

end A094421

/-! ## A094421.P15060506199651099482

`4*A085789(n+1)+n+1`
-/

namespace A094421.P15060506199651099482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A085789 (n + 1) + (n + 1 : ℤ)

end

end A094421.P15060506199651099482

namespace A094421

/-- `4*A085789(n+1)+n+1` -/
def P15060506199651099482.Spec : Prop :=
  ∀ n, P15060506199651099482.a n = A094421 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15060506199651099482.correct : P15060506199651099482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094421] [A094421.P15060506199651099482.a, A094421.P7734776028087042325.a] [A085789, A085789.P2650559542774038708.a]

end A094421

/-! ## A094421.P14933209650559667102

`∑[3*(n+1)*A016957(n)+1]`
-/

namespace A094421.P14933209650559667102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (n + 1) : ℤ) * A016957 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094421.P14933209650559667102

namespace A094421

/-- `∑[3*(n+1)*A016957(n)+1]` -/
def P14933209650559667102.Spec : Prop :=
  ∀ n, P14933209650559667102.a n = A094421 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14933209650559667102.correct : P14933209650559667102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094421] [A094421.P14933209650559667102.f1, A094421.P14933209650559667102.a, A094421.P7734776028087042325.a] [A016957, A016957.P9941618694539595759.a]

end A094421

/-! ## A094421.P1204233834403551683

`(n+2)*A033581(n+1)+n+1`
-/

namespace A094421.P1204233834403551683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A033581 (n + 1) + (n + 1 : ℤ)

end

end A094421.P1204233834403551683

namespace A094421

/-- `(n+2)*A033581(n+1)+n+1` -/
def P1204233834403551683.Spec : Prop :=
  ∀ n, P1204233834403551683.a n = A094421 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1204233834403551683.correct : P1204233834403551683.Spec := by
  intro n
  simp only [A094421, Nat.add_sub_cancel, A094421.P1204233834403551683.a, A094421.P7734776028087042325.a, A033581, A033581.P13583599227635646969.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A094421

/-! ## A094421.P9861267763803481861

`A228888(n+1)+A085789(n+1)`
-/

namespace A094421.P9861267763803481861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228888 (n + 1) + A085789 (n + 1)

end

end A094421.P9861267763803481861

namespace A094421

/-- `A228888(n+1)+A085789(n+1)` -/
def P9861267763803481861.Spec : Prop :=
  ∀ n, P9861267763803481861.a n = A094421 (n + 1)

end A094421

/-! ## A094421.P3336260542163376135

`∑[A081589(1+n)]`
-/

namespace A094421.P3336260542163376135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081589 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094421.P3336260542163376135

namespace A094421

/-- `∑[A081589(1+n)]` -/
def P3336260542163376135.Spec : Prop :=
  ∀ n, P3336260542163376135.a n = A094421 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3336260542163376135.correct : P3336260542163376135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094421] [A094421.P3336260542163376135.f1, A094421.P3336260542163376135.a, A094421.P7734776028087042325.a] [A081589, A081589.P14858353134158145363.a]

end A094421

/-! ## A094421.P2090148010708459561

`∑[A153792(n+1)+1]`
-/

namespace A094421.P2090148010708459561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153792 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094421.P2090148010708459561

namespace A094421

/-- `∑[A153792(n+1)+1]` -/
def P2090148010708459561.Spec : Prop :=
  ∀ n, P2090148010708459561.a n = A094421 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2090148010708459561.correct : P2090148010708459561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094421] [A094421.P2090148010708459561.f1, A094421.P2090148010708459561.a, A094421.P7734776028087042325.a] [A153792, A153792.P13758873412561183293.a]

end A094421

/-! ## A094421.P15768863502859205654

`2*A249354(n+1)-(n+1)`
-/

namespace A094421.P15768863502859205654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A249354 (n + 1) - (n + 1 : ℤ)

end

end A094421.P15768863502859205654

namespace A094421

/-- `2*A249354(n+1)-(n+1)` -/
def P15768863502859205654.Spec : Prop :=
  ∀ n, P15768863502859205654.a n = A094421 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15768863502859205654.correct : P15768863502859205654.Spec := by
  intro n
  simp only [A094421, Nat.add_sub_cancel, A094421.P15768863502859205654.a, A094421.P7734776028087042325.a, A249354, A249354.P14794765986060037338.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A094421

/-! ## A094421.P2650686842453515126

`3*A181617(n+2)+n+1`
-/

namespace A094421.P2650686842453515126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A181617 (n + 2) + (n + 1 : ℤ)

end

end A094421.P2650686842453515126

namespace A094421

/-- `3*A181617(n+2)+n+1` -/
def P2650686842453515126.Spec : Prop :=
  ∀ n, P2650686842453515126.a n = A094421 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2650686842453515126.correct : P2650686842453515126.Spec := by
  intro n
  simp only [A094421, Nat.add_sub_cancel, A094421.P2650686842453515126.a, A094421.P7734776028087042325.a, A181617, A181617.P16189160245016811923.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A094421

/-! ## A094421.P14254476387952652982

`n+1+12*A002411(n+1)`
-/

namespace A094421.P14254476387952652982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + 12 * A002411 (n + 1)

end

end A094421.P14254476387952652982

namespace A094421

/-- `n+1+12*A002411(n+1)` -/
def P14254476387952652982.Spec : Prop :=
  ∀ n, P14254476387952652982.a n = A094421 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14254476387952652982.correct : P14254476387952652982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094421] [A094421.P14254476387952652982.a, A094421.P7734776028087042325.a] [A002411, A002411.P3000284336972342338.a]

end A094421

/-! ## A094421.P2611557116230766337

`A049453(n+1)+2*A117642(n+1)`
-/

namespace A094421.P2611557116230766337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049453 (n + 1) + 2 * A117642 (n + 1)

end

end A094421.P2611557116230766337

namespace A094421

/-- `A049453(n+1)+2*A117642(n+1)` -/
def P2611557116230766337.Spec : Prop :=
  ∀ n, P2611557116230766337.a n = A094421 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2611557116230766337.correct : P2611557116230766337.Spec := by
  intro n
  simp only [A094421, Nat.add_sub_cancel, A094421.P2611557116230766337.a, A094421.P7734776028087042325.a, A049453, A049453.P17699736680454431626.a, A117642, A117642.P2206942344561243653.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A094421

/-!
# A094422: Antidiagonal sums of array A094416.

The programs for A094422, there is no canonical definition to state claims against.
-/

/-! ## A094422.P5039429413129058898

`A372346(2+n)-1`
-/

namespace A094422.P5039429413129058898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372346 (2 + n) - 1

end

end A094422.P5039429413129058898

/-! ## A094422.P18256668929096068167

`∑[abs(Δ[A372346(1+n)])]`
-/

namespace A094422.P18256668929096068167
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372346 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094422.P18256668929096068167

/-! ## A094422.P5744724811842074047

`record[Δ[A372346(A067815(2*(n+1)))]]`
-/

namespace A094422.P5744724811842074047
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372346 (A067815 (2 * (n + 1))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094422.P5744724811842074047

/-!
# A094423: a(n) = A045873(n)^2.

The programs for A094423, the canonical program `A094423.P2012346371814557566` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094423 has offset 1).

The definition of A094423 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094423.P2012346371814557566

`A045873(n+1)²`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094423

/-- `A045873(n+1)²` -/
def P2012346371814557566.Spec : Prop :=
  ∀ n, P2012346371814557566.a n = A094423 (n + 1)

theorem P2012346371814557566.correct : P2012346371814557566.Spec := by
  intro n
  simp only [A094423, Nat.add_sub_cancel]

end A094423

/-! ## A094423.P15818605267450712853

`ogf((1+5x)/(1+x-5x^2-125x^3))`
-/

namespace A094423.P15818605267450712853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5] [1, 1, -5, -125] n

end

end A094423.P15818605267450712853

namespace A094423

/-- `ogf((1+5x)/(1+x-5x^2-125x^3))` -/
def P15818605267450712853.Spec : Prop :=
  ∀ n, P15818605267450712853.a n = A094423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15818605267450712853.correct : P15818605267450712853.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094423] [A094423.P15818605267450712853.a, A094423.P2012346371814557566.a] [A045873, A045873.P812321455748672236.a]

end A094423

/-! ## A094423.P12599720976236860056

`A250102(n+1)/16`
-/

namespace A094423.P12599720976236860056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250102 (n + 1) : ℚ) / 16

end

end A094423.P12599720976236860056

namespace A094423

/-- `A250102(n+1)/16` -/
def P12599720976236860056.Spec : Prop :=
  ∀ n, P12599720976236860056.a n = (A094423 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12599720976236860056.correct : P12599720976236860056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094423] [A094423.P12599720976236860056.a, A094423.P2012346371814557566.a] [A045873, A045873.P812321455748672236.a, A250102, A250102.P16092251471862716541.a]

end A094423

/-! ## A094423.P1287554644692741860

`1/8*(5^(n+1)-(-1)^(n+1)*A066771(n+1))`
-/

namespace A094423.P1287554644692741860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 8 * ((5 ^ (n + 1) : ℤ) - (-1) ^ (n + 1) * A066771 (n + 1) : ℚ)

end

end A094423.P1287554644692741860

namespace A094423

/-- `1/8*(5^(n+1)-(-1)^(n+1)*A066771(n+1))` -/
def P1287554644692741860.Spec : Prop :=
  ∀ n, P1287554644692741860.a n = (A094423 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1287554644692741860.correct : P1287554644692741860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094423] [A094423.P1287554644692741860.a, A094423.P2012346371814557566.a] [A045873, A045873.P812321455748672236.a, A066771, A066771.P3131167813611666749.a]

end A094423

/-! ## A094423.P16769189703927711579

`∏[2-5/a(n-1)]²` with `a(0)=1, a(1)=2`
-/

namespace A094423.P16769189703927711579
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  2 - 5 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A094423.P16769189703927711579

namespace A094423

/-- `∏[2-5/a(n-1)]²` -/
def P16769189703927711579.Spec : Prop :=
  ∀ n, P16769189703927711579.a n = (A094423 (n + 1) : ℚ)

end A094423

/-! ## A094423.P11233443411292513625

`∑[A006495(n)]²`
-/

namespace A094423.P11233443411292513625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A094423.P11233443411292513625

namespace A094423

/-- `∑[A006495(n)]²` -/
def P11233443411292513625.Spec : Prop :=
  ∀ n, P11233443411292513625.a n = A094423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11233443411292513625.correct : P11233443411292513625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094423] [A094423.P11233443411292513625.f1, A094423.P11233443411292513625.a, A094423.P2012346371814557566.a] [A006495, A006495.P9239761419215004560.a, A045873, A045873.P812321455748672236.a]

end A094423

/-! ## A094423.P16322481274585687760

`∑[-Δ[A045873(n)]]²`
-/

namespace A094423.P16322481274585687760
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045873 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A094423.P16322481274585687760

namespace A094423

/-- `∑[-Δ[A045873(n)]]²` -/
def P16322481274585687760.Spec : Prop :=
  ∀ n, P16322481274585687760.a n = A094423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16322481274585687760.correct : P16322481274585687760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094423] [A094423.P16322481274585687760.f2, A094423.P16322481274585687760.f1, A094423.P16322481274585687760.a, A094423.P2012346371814557566.a] [A045873, A045873.P812321455748672236.a]

end A094423

/-! ## A094423.P5189044972379647884

`(A006496(n+1)/2)²`
-/

namespace A094423.P5189044972379647884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A006496 (n + 1) : ℚ) / 2) ^ 2

end

end A094423.P5189044972379647884

namespace A094423

/-- `(A006496(n+1)/2)²` -/
def P5189044972379647884.Spec : Prop :=
  ∀ n, P5189044972379647884.a n = (A094423 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5189044972379647884.correct : P5189044972379647884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094423] [A094423.P5189044972379647884.a, A094423.P2012346371814557566.a] [A006496, A006496.P2429979591989079942.a, A045873, A045873.P812321455748672236.a]

end A094423

/-! ## A094423.P11494791435268651800

`(A045873(n)-A116483(n))²`
-/

namespace A094423.P11494791435268651800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A045873 n - A116483 n) ^ 2

end

end A094423.P11494791435268651800

namespace A094423

/-- `(A045873(n)-A116483(n))²` -/
def P11494791435268651800.Spec : Prop :=
  ∀ n, P11494791435268651800.a n = A094423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11494791435268651800.correct : P11494791435268651800.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094423] [A094423.P11494791435268651800.a, A094423.P2012346371814557566.a] [A045873, A045873.P812321455748672236.a, A116483, A116483.P15497455804418228602.a]

end A094423

/-! ## A094423.P16270474221058225493

`((A116483(n)+A006495(n))/2)²`
-/

namespace A094423.P16270474221058225493
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A116483 n + A006495 n : ℚ) / 2) ^ 2

end

end A094423.P16270474221058225493

namespace A094423

/-- `((A116483(n)+A006495(n))/2)²` -/
def P16270474221058225493.Spec : Prop :=
  ∀ n, P16270474221058225493.a n = (A094423 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16270474221058225493.correct : P16270474221058225493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094423] [A094423.P16270474221058225493.a, A094423.P2012346371814557566.a] [A006495, A006495.P9239761419215004560.a, A045873, A045873.P812321455748672236.a, A116483, A116483.P15497455804418228602.a]

end A094423

/-! ## A094423.P17709805608443267375

`(A006496(n)/2-A116483(n))²`
-/

namespace A094423.P17709805608443267375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A006496 n : ℚ) / 2 - (A116483 n : ℚ)) ^ 2

end

end A094423.P17709805608443267375

namespace A094423

/-- `(A006496(n)/2-A116483(n))²` -/
def P17709805608443267375.Spec : Prop :=
  ∀ n, P17709805608443267375.a n = (A094423 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17709805608443267375.correct : P17709805608443267375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094423] [A094423.P17709805608443267375.a, A094423.P2012346371814557566.a] [A006496, A006496.P2429979591989079942.a, A045873, A045873.P812321455748672236.a, A116483, A116483.P15497455804418228602.a]

end A094423

/-! ## A094423.P1698980018088541114

`∑[A006495(n)]*A045873(n+1)`
-/

namespace A094423.P1698980018088541114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A045873 (n + 1)

end

end A094423.P1698980018088541114

namespace A094423

/-- `∑[A006495(n)]*A045873(n+1)` -/
def P1698980018088541114.Spec : Prop :=
  ∀ n, P1698980018088541114.a n = A094423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1698980018088541114.correct : P1698980018088541114.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094423] [A094423.P1698980018088541114.f1, A094423.P1698980018088541114.a, A094423.P2012346371814557566.a] [A006495, A006495.P9239761419215004560.a, A045873, A045873.P812321455748672236.a]

end A094423

/-! ## A094423.P6757417101017114977

`∑[A006495(n)]^(A007051(n)%3)`
-/

namespace A094423.P6757417101017114977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006495 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (Int.tmod (A007051 n) 3 : ℤ)

end

end A094423.P6757417101017114977

namespace A094423

/-- `∑[A006495(n)]^(A007051(n)%3)` -/
def P6757417101017114977.Spec : Prop :=
  ∀ n, P6757417101017114977.a n = (A094423 (n + 1) : ℚ)

end A094423

/-! ## A094423.P4659806757094299898

`∑[A006495(n)]^A020639(A001223(n+1))`
-/

namespace A094423.P4659806757094299898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006495 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (A020639 (A001223 (n + 1)).toNat : ℤ)

end

end A094423.P4659806757094299898

namespace A094423

/-- `∑[A006495(n)]^A020639(A001223(n+1))` -/
def P4659806757094299898.Spec : Prop :=
  ∀ n, P4659806757094299898.a n = (A094423 (n + 1) : ℚ)

end A094423

/-! ## A094423.P6944725115440275515

`∑[A006495(n)]^A020639(A000010(n+2))`
-/

namespace A094423.P6944725115440275515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006495 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (A020639 (A000010 (n + 2)).toNat : ℤ)

end

end A094423.P6944725115440275515

namespace A094423

/-- `∑[A006495(n)]^A020639(A000010(n+2))` -/
def P6944725115440275515.Spec : Prop :=
  ∀ n, P6944725115440275515.a n = (A094423 (n + 1) : ℚ)

end A094423

/-!
# A094424: Array read by antidiagonals: Solutions to Schmidt's Problem.

The programs for A094424, there is no canonical definition to state claims against.
-/

/-! ## A094424.P4035460771781409175

`A265241(A238794(n)+A004885(n+1))`
-/

namespace A094424.P4035460771781409175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265241 (A238794 n + A004885 (n + 1)).toNat

end

end A094424.P4035460771781409175

/-! ## A094424.P5832433456877282671

`and(A062545(A290132(n+1)), A265241(n+1))`
-/

namespace A094424.P5832433456877282671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A062545 (A290132 (n + 1)).toNat) (A265241 (n + 1))

end

end A094424.P5832433456877282671

/-!
# A094426: Terms of A094302 without repetition.

The programs for A094426, there is no canonical definition to state claims against.
-/

/-! ## A094426.P10540696144083840063

`A094302(lt[A094299(n), (2*n)²])`
-/

namespace A094426.P10540696144083840063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094299 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094302 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A094426.P10540696144083840063

/-! ## A094426.P17745991051045992410

`A355143(A057602(n+1))`
-/

namespace A094426.P17745991051045992410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355143 (A057602 (n + 1)).toNat

end

end A094426.P17745991051045992410

/-! ## A094426.P6447012615207683942

`A094302(eq[0, A263395(n)])`
-/

namespace A094426.P6447012615207683942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263395 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094302 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A094426.P6447012615207683942

/-! ## A094426.P3988773647052454667

`filter[A251753(n+1), A123927(#)]`
-/

namespace A094426.P3988773647052454667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251753 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A123927 (f1 j).toNat = 1) n)

end

end A094426.P3988773647052454667

/-! ## A094426.P8880413369484988717

`filter[A251753(n+1), A137794(#)]`
-/

namespace A094426.P8880413369484988717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251753 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137794 (f1 j).toNat = 1) n)

end

end A094426.P8880413369484988717

/-!
# A094429: Given the 3 X 3 matrix M = [0 1 0 / 0 0 1 / 7 -14 7], a(n) = (-) rightmost term of M^n * [1 1 1].

The programs for A094429, the canonical program `A094429.P17963008024076301721` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094429 has offset 1).

The definition of A094429 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094429.P5824908684578364945

`ogf((7x-7x^2)/(1-7x+14x^2-7x^3))`
-/

namespace A094429.P5824908684578364945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, -7] [1, -7, 14, -7] n

end

end A094429.P5824908684578364945

namespace A094429

/-- `ogf((7x-7x^2)/(1-7x+14x^2-7x^3))` -/
def P5824908684578364945.Spec : Prop :=
  ∀ n, P5824908684578364945.a n = A094429 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5824908684578364945.correct : P5824908684578364945.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094429, Nat.add_sub_cancel, A094429.P5824908684578364945.a, A094429.P17963008024076301721.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A094429

/-! ## A094429.P17963008024076301721

`7*a(n-1)-14*a(n-2)+7*a(n-3)` with `a(0)=0, a(1)=7, a(2)=42`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094429

/-- `7*a(n-1)-14*a(n-2)+7*a(n-3)` -/
def P17963008024076301721.Spec : Prop :=
  ∀ n, P17963008024076301721.a n = A094429 (n + 1)

theorem P17963008024076301721.correct : P17963008024076301721.Spec := by
  intro n
  simp only [A094429, Nat.add_sub_cancel]

end A094429

/-! ## A094429.P10525360211838494986

`∑[A217274(1+n)]-1`
-/

namespace A094429.P10525360211838494986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217274 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A094429.P10525360211838494986

namespace A094429

/-- `∑[A217274(1+n)]-1` -/
def P10525360211838494986.Spec : Prop :=
  ∀ n, P10525360211838494986.a n = A094429 (n + 1)

end A094429

/-! ## A094429.P2839521649261057329

`∑[record[A217274(A359384(n+1))]]`
-/

namespace A094429.P2839521649261057329
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217274 (A359384 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094429.P2839521649261057329

namespace A094429

/-- `∑[record[A217274(A359384(n+1))]]` -/
def P2839521649261057329.Spec : Prop :=
  ∀ n, P2839521649261057329.a n = A094429 (n + 1)

end A094429

/-! ## A094429.P13828344109811944504

`A217274(n+1)+A217274(n+1)-A215143(n+1)`
-/

namespace A094429.P13828344109811944504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217274 (n + 1) + (A217274 (n + 1) - A215143 (n + 1))

end

end A094429.P13828344109811944504

namespace A094429

/-- `A217274(n+1)+A217274(n+1)-A215143(n+1)` -/
def P13828344109811944504.Spec : Prop :=
  ∀ n, P13828344109811944504.a n = A094429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13828344109811944504.correct : P13828344109811944504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094429] [A094429.P13828344109811944504.a, A094429.P17963008024076301721.a] [A215143, A215143.P6465041324424134257.a, A217274, A217274.P7064990857302689228.a]

end A094429

/-! ## A094429.P8845645883316617568

`Δ[A215510(n)]-A215494(n+1)`
-/

namespace A094429.P8845645883316617568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215510 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A215494 (n + 1)

end

end A094429.P8845645883316617568

namespace A094429

/-- `Δ[A215510(n)]-A215494(n+1)` -/
def P8845645883316617568.Spec : Prop :=
  ∀ n, P8845645883316617568.a n = A094429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8845645883316617568.correct : P8845645883316617568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094429] [A094429.P8845645883316617568.f1, A094429.P8845645883316617568.a, A094429.P17963008024076301721.a] [A215494, A215494.P1120447005150079983.a, A215510, A215510.P4649209126719248686.a]

end A094429

/-! ## A094429.P14356769866169102276

`A215143(n+2)-A215494(n+1)`
-/

namespace A094429.P14356769866169102276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215143 (n + 2) - A215494 (n + 1)

end

end A094429.P14356769866169102276

namespace A094429

/-- `A215143(n+2)-A215494(n+1)` -/
def P14356769866169102276.Spec : Prop :=
  ∀ n, P14356769866169102276.a n = A094429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14356769866169102276.correct : P14356769866169102276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094429] [A094429.P14356769866169102276.a, A094429.P17963008024076301721.a] [A215143, A215143.P6465041324424134257.a, A215494, A215494.P1120447005150079983.a]

end A094429

/-! ## A094429.P17637899559825644905

`A217274(n+2)-A215143(n+2)`
-/

namespace A094429.P17637899559825644905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217274 (n + 2) - A215143 (n + 2)

end

end A094429.P17637899559825644905

namespace A094429

/-- `A217274(n+2)-A215143(n+2)` -/
def P17637899559825644905.Spec : Prop :=
  ∀ n, P17637899559825644905.a n = A094429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17637899559825644905.correct : P17637899559825644905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094429] [A094429.P17637899559825644905.a, A094429.P17963008024076301721.a] [A215143, A215143.P6465041324424134257.a, A217274, A217274.P7064990857302689228.a]

end A094429

/-! ## A094429.P9747934289269835997

`A215510(n+1)-(A215510(n)+A215494(n+1))`
-/

namespace A094429.P9747934289269835997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215510 (n + 1) - (A215510 n + A215494 (n + 1))

end

end A094429.P9747934289269835997

namespace A094429

/-- `A215510(n+1)-(A215510(n)+A215494(n+1))` -/
def P9747934289269835997.Spec : Prop :=
  ∀ n, P9747934289269835997.a n = A094429 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9747934289269835997.correct : P9747934289269835997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094429] [A094429.P9747934289269835997.a, A094429.P17963008024076301721.a] [A215494, A215494.P1120447005150079983.a, A215510, A215510.P4649209126719248686.a]

end A094429

/-! ## A094429.P3146230688880165343

`∑[A217274(n+1)%A217321(n+9)]`
-/

namespace A094429.P3146230688880165343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A217274 (n + 1)) (A217321 (n + 9))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094429.P3146230688880165343

namespace A094429

/-- `∑[A217274(n+1)%A217321(n+9)]` -/
def P3146230688880165343.Spec : Prop :=
  ∀ n, P3146230688880165343.a n = A094429 (n + 1)

end A094429

/-! ## A094429.P1392447610365358025

`∑[A217274(n+1)%A217322(n)]`
-/

namespace A094429.P1392447610365358025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A217274 (n + 1)) (A217322 (n + 10))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094429.P1392447610365358025

namespace A094429

/-- `∑[A217274(n+1)%A217322(n)]` -/
def P1392447610365358025.Spec : Prop :=
  ∀ n, P1392447610365358025.a n = A094429 (n + 1)

end A094429

/-!
# A094430: a(n) is the rightmost term of M^n * [1 0 0], where M is the 3 X 3 matrix [0 1 0 / 0 0 1 / 7 -14 7].

The programs for A094430, the canonical program `A094430.P13102228262642934732` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094430 has offset 1).

The definition of A094430 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094430.P14186715723090954421

`ogf(7/(1-7x+14x^2-7x^3))`
-/

namespace A094430.P14186715723090954421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7] [1, -7, 14, -7] n

end

end A094430.P14186715723090954421

namespace A094430

/-- `ogf(7/(1-7x+14x^2-7x^3))` -/
def P14186715723090954421.Spec : Prop :=
  ∀ n, P14186715723090954421.a n = A094430 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14186715723090954421.correct : P14186715723090954421.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094430, Nat.add_sub_cancel, A094430.P14186715723090954421.a, A094430.P13102228262642934732.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A094430

/-! ## A094430.P13102228262642934732

`7*a(n-1)-14*a(n-2)+7*a(n-3)` with `a(0)=7, a(1)=49, a(2)=245`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094430

/-- `7*a(n-1)-14*a(n-2)+7*a(n-3)` -/
def P13102228262642934732.Spec : Prop :=
  ∀ n, P13102228262642934732.a n = A094430 (n + 1)

theorem P13102228262642934732.correct : P13102228262642934732.Spec := by
  intro n
  simp only [A094430, Nat.add_sub_cancel]

end A094430

/-! ## A094430.P8347646759635333760

`∑[A094429(2+n)]`
-/

namespace A094430.P8347646759635333760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094429 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094430.P8347646759635333760

namespace A094430

/-- `∑[A094429(2+n)]` -/
def P8347646759635333760.Spec : Prop :=
  ∀ n, P8347646759635333760.a n = A094430 (n + 1)

end A094430

/-! ## A094430.P7910959429378340551

`7*A217274(n+1)`
-/

namespace A094430.P7910959429378340551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A217274 (n + 1)

end

end A094430.P7910959429378340551

namespace A094430

/-- `7*A217274(n+1)` -/
def P7910959429378340551.Spec : Prop :=
  ∀ n, P7910959429378340551.a n = A094430 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7910959429378340551.correct : P7910959429378340551.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094430] [A094430.P7910959429378340551.a, A094430.P13102228262642934732.a] [A217274, A217274.P7064990857302689228.a]

end A094430

/-! ## A094430.P7155037356010351695

`∑[∑[A217274(2+n)]]`
-/

namespace A094430.P7155037356010351695
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217274 (2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094430.P7155037356010351695

namespace A094430

/-- `∑[∑[A217274(2+n)]]` -/
def P7155037356010351695.Spec : Prop :=
  ∀ n, P7155037356010351695.a n = A094430 (n + 1)

end A094430

/-! ## A094430.P7175698373830533003

`∑[7*Δ[A217274(n)]]`
-/

namespace A094430.P7175698373830533003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217274 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094430.P7175698373830533003

namespace A094430

/-- `∑[7*Δ[A217274(n)]]` -/
def P7175698373830533003.Spec : Prop :=
  ∀ n, P7175698373830533003.a n = A094430 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7175698373830533003.correct : P7175698373830533003.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094430] [A094430.P7175698373830533003.f2, A094430.P7175698373830533003.f1, A094430.P7175698373830533003.a, A094430.P13102228262642934732.a] [A217274, A217274.P7064990857302689228.a]

end A094430

/-! ## A094430.P4320460343917278769

`A094429(n+2)+A094429(n+2)-A215510(n+1)`
-/

namespace A094430.P4320460343917278769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094429 (n + 2) + (A094429 (n + 2) - A215510 (n + 1))

end

end A094430.P4320460343917278769

namespace A094430

/-- `A094429(n+2)+A094429(n+2)-A215510(n+1)` -/
def P4320460343917278769.Spec : Prop :=
  ∀ n, P4320460343917278769.a n = A094430 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4320460343917278769.correct : P4320460343917278769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094430] [A094430.P4320460343917278769.a, A094430.P13102228262642934732.a] [A094429, A094429.P17963008024076301721.a, A215510, A215510.P4649209126719248686.a]

end A094430

/-! ## A094430.P4342816124786074672

`A094429(n+3)-A215510(n+2)`
-/

namespace A094430.P4342816124786074672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094429 (n + 3) - A215510 (n + 2)

end

end A094430.P4342816124786074672

namespace A094430

/-- `A094429(n+3)-A215510(n+2)` -/
def P4342816124786074672.Spec : Prop :=
  ∀ n, P4342816124786074672.a n = A094430 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4342816124786074672.correct : P4342816124786074672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094430] [A094430.P4342816124786074672.a, A094430.P13102228262642934732.a] [A094429, A094429.P17963008024076301721.a, A215510, A215510.P4649209126719248686.a]

end A094430

/-!
# A094431: a(n) = left term in M^n * [1 0 0], where M = the 3 X 3 matrix [1 -1 0 / -1 4 -3 / 0 -3 3].

The programs for A094431, the canonical program `A094431.P7411796327442222615` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094431 has offset 0).

The definition of A094431 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094431.P5943132218632995495

`ogf((1-7x+3x^2)/(1-8x+9x^2))`
-/

namespace A094431.P5943132218632995495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, 3] [1, -8, 9] n

end

end A094431.P5943132218632995495

namespace A094431

/-- `ogf((1-7x+3x^2)/(1-8x+9x^2))` -/
def P5943132218632995495.Spec : Prop :=
  ∀ n, P5943132218632995495.a n = A094431 n

/-- Found by the tactic `generating_function`. -/
theorem P5943132218632995495.correct : P5943132218632995495.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094431, Nat.add_sub_cancel, A094431.P5943132218632995495.a, A094431.P7411796327442222615.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094431

/-! ## A094431.P7411796327442222615

`8*a(n-1)-9*a(n-2)` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094431

/-- `8*a(n-1)-9*a(n-2)` -/
def P7411796327442222615.Spec : Prop :=
  ∀ n, P7411796327442222615.a n = A094431 n

theorem P7411796327442222615.correct : P7411796327442222615.Spec := by
  intro n
  simp only [A094431]

end A094431

/-!
# A094432: a(n) = rightmost term in M^n * [1 0 0]. M = the 3 X 3 stiffness matrix [1 -1 0 / -1 4 -3 / 0 -3 3].

The programs for A094432, the canonical program `A094432.P2918747130707203707` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094432 has offset 1).

The definition of A094432 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094432.P2918747130707203707

`ogf(3x/(1-8x+9x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094432

/-- `ogf(3x/(1-8x+9x^2))` -/
def P2918747130707203707.Spec : Prop :=
  ∀ n, P2918747130707203707.a n = A094432 (n + 1)

theorem P2918747130707203707.correct : P2918747130707203707.Spec := by
  intro n
  simp only [A094432, Nat.add_sub_cancel]

end A094432

/-! ## A094432.P12057431850274159319

`8*a(n-1)-9*a(n-2)` with `a(0)=0, a(1)=3`
-/

namespace A094432.P12057431850274159319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  8 * a (n - 1) - 9 * a (n - 2)

end

end A094432.P12057431850274159319

namespace A094432

/-- `8*a(n-1)-9*a(n-2)` -/
def P12057431850274159319.Spec : Prop :=
  ∀ n, P12057431850274159319.a n = A094432 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12057431850274159319.correct : P12057431850274159319.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094432, Nat.add_sub_cancel, A094432.P12057431850274159319.a, A094432.P2918747130707203707.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A094432

/-! ## A094432.P8755041784368117808

`∑[A297189(2*n)]`
-/

namespace A094432.P8755041784368117808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297189 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094432.P8755041784368117808

namespace A094432

/-- `∑[A297189(2*n)]` -/
def P8755041784368117808.Spec : Prop :=
  ∀ n, P8755041784368117808.a n = A094432 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8755041784368117808.correct : P8755041784368117808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094432] [A094432.P8755041784368117808.f1, A094432.P8755041784368117808.a, A094432.P2918747130707203707.a] [A297189, A297189.P2272892042758644701.a]

end A094432

/-! ## A094432.P8478938995623578263

`3*A002536(2*n)`
-/

namespace A094432.P8478938995623578263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002536 (2 * n)

end

end A094432.P8478938995623578263

namespace A094432

/-- `3*A002536(2*n)` -/
def P8478938995623578263.Spec : Prop :=
  ∀ n, P8478938995623578263.a n = A094432 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8478938995623578263.correct : P8478938995623578263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094432] [A094432.P8478938995623578263.a, A094432.P2918747130707203707.a] [A002536, A002536.P14462022384145919229.a]

end A094432

/-! ## A094432.P8404839593691720503

`A297189(n+n)+a(n-1)` with `a(0)=0`
-/

namespace A094432.P8404839593691720503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A297189 (n + n) + a (n - 1)

end

end A094432.P8404839593691720503

namespace A094432

/-- `A297189(n+n)+a(n-1)` -/
def P8404839593691720503.Spec : Prop :=
  ∀ n, P8404839593691720503.a n = A094432 (n + 1)

end A094432

/-! ## A094432.P5922278268569381770

`lcm(3, A002536(A005843(n)))`
-/

namespace A094432.P5922278268569381770
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (A002536 (A005843 n).toNat)

end

end A094432.P5922278268569381770

namespace A094432

/-- `lcm(3, A002536(A005843(n)))` -/
def P5922278268569381770.Spec : Prop :=
  ∀ n, (P5922278268569381770.a n : ℤ) = A094432 (n + 1)

end A094432

/-! ## A094432.P9249328501170901563

`∑[record[A297189(A014681(n))]]`
-/

namespace A094432.P9249328501170901563
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297189 (A014681 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094432.P9249328501170901563

namespace A094432

/-- `∑[record[A297189(A014681(n))]]` -/
def P9249328501170901563.Spec : Prop :=
  ∀ n, P9249328501170901563.a n = A094432 (n + 1)

end A094432

/-! ## A094432.P9432701509008216634

`3*((4+sqrt(7))^n-(4-sqrt(7))^n)/(2*sqrt(7))`
-/

namespace A094432.P9432701509008216634
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  3 * ((4 + Real.sqrt (7 : ℝ)) ^ n - (4 - Real.sqrt (7 : ℝ)) ^ n) / (2 * Real.sqrt (7 : ℝ))

end

end A094432.P9432701509008216634

namespace A094432

/-- `3*((4+sqrt(7))^n-(4-sqrt(7))^n)/(2*sqrt(7))` -/
def P9432701509008216634.Spec : Prop :=
  ∀ n, P9432701509008216634.a n = (A094432 (n + 1) : ℝ)

end A094432

/-!
# A094433: a(n) is the left term in M^n * [1 0 0], M = the 3 X 3 matrix [1 -1 0 / -1 3 -2 / 0 -2 2].

The programs for A094433, the canonical program `A094433.P2116513725100723882` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094433 has offset 0).

The definition of A094433 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094433.P2116513725100723882

`ogf((1-5x+2x^2)/(1-6x+6x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094433

/-- `ogf((1-5x+2x^2)/(1-6x+6x^2))` -/
def P2116513725100723882.Spec : Prop :=
  ∀ n, P2116513725100723882.a n = A094433 n

theorem P2116513725100723882.correct : P2116513725100723882.Spec := by
  intro n
  simp only [A094433]

end A094433

/-! ## A094433.P1130071707216133329

`6*(a(n-1)-a(n-2))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A094433.P1130071707216133329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  6 * (a (n - 1) - a (n - 2))

end

end A094433.P1130071707216133329

namespace A094433

/-- `6*(a(n-1)-a(n-2))` -/
def P1130071707216133329.Spec : Prop :=
  ∀ n, P1130071707216133329.a n = A094433 n

/-- Found by the tactic `generating_function`. -/
theorem P1130071707216133329.correct : P1130071707216133329.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094433, Nat.add_sub_cancel, A094433.P1130071707216133329.a, A094433.P2116513725100723882.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A094433

/-! ## A094433.P186371700245936662

`A080876(n)*A182522(n)`
-/

namespace A094433.P186371700245936662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080876 n * A182522 n

end

end A094433.P186371700245936662

namespace A094433

/-- `A080876(n)*A182522(n)` -/
def P186371700245936662.Spec : Prop :=
  ∀ n, P186371700245936662.a n = A094433 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P186371700245936662.correct : P186371700245936662.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094433] [A094433.P186371700245936662.a, A094433.P2116513725100723882.a] [A080876, A080876.P14458215917925527806.a, A182522, A182522.P14682687547002529594.a]

end A094433

/-! ## A094433.P10645116244706793988

`ceil(A068911(n)/2*A080876(n))`
-/

namespace A094433.P10645116244706793988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A068911 n : ℚ) / 2 * (A080876 n : ℚ)⌉

end

end A094433.P10645116244706793988

namespace A094433

/-- `ceil(A068911(n)/2*A080876(n))` -/
def P10645116244706793988.Spec : Prop :=
  ∀ n, P10645116244706793988.a n = A094433 n

end A094433

/-! ## A094433.P11797985309641008457

`(A068911(n)*A080876(n)/2)^A000217((n+2)%(n+1))`
-/

namespace A094433.P11797985309641008457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A068911 n * A080876 n : ℚ) / 2) ^ (A000217 ((n + 2) % (n + 1)) : ℤ)

end

end A094433.P11797985309641008457

namespace A094433

/-- `(A068911(n)*A080876(n)/2)^A000217((n+2)%(n+1))` -/
def P11797985309641008457.Spec : Prop :=
  ∀ n, P11797985309641008457.a n = (A094433 n : ℚ)

end A094433

/-! ## A094433.P4073463290438349767

`A068911(n)*A080876(n)/A001222(2*A006530(n+1))`
-/

namespace A094433.P4073463290438349767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068911 n * A080876 n : ℚ) / (A001222 (2 * A006530 (n + 1)).toNat : ℚ)

end

end A094433.P4073463290438349767

namespace A094433

/-- `A068911(n)*A080876(n)/A001222(2*A006530(n+1))` -/
def P4073463290438349767.Spec : Prop :=
  ∀ n, P4073463290438349767.a n = (A094433 n : ℚ)

end A094433

/-! ## A094433.P3696309346316034064

`A094434(A028310(n))+A083881(n)-A094434(n+1)`
-/

namespace A094433.P3696309346316034064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094434 (A028310 n).toNat + (A083881 n - A094434 (n + 1))

end

end A094433.P3696309346316034064

namespace A094433

/-- `A094434(A028310(n))+A083881(n)-A094434(n+1)` -/
def P3696309346316034064.Spec : Prop :=
  ∀ n, P3696309346316034064.a n = A094433 n

end A094433

/-! ## A094433.P5428966409076726486

`A068911(n)*A080876(n)/2*A000034(A025487(n+1))`
-/

namespace A094433.P5428966409076726486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068911 n * A080876 n : ℚ) / 2 * (A000034 (A025487 (n + 1)).toNat : ℚ)

end

end A094433.P5428966409076726486

namespace A094433

/-- `A068911(n)*A080876(n)/2*A000034(A025487(n+1))` -/
def P5428966409076726486.Spec : Prop :=
  ∀ n, P5428966409076726486.a n = (A094433 n : ℚ)

end A094433

/-! ## A094433.P3697655952462397518

`A068911(n)*A080876(n)/2*A042974(A172976(n+1))`
-/

namespace A094433.P3697655952462397518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068911 n * A080876 n : ℚ) / 2 * (A042974 (A172976 (n + 1)).toNat : ℚ)

end

end A094433.P3697655952462397518

namespace A094433

/-- `A068911(n)*A080876(n)/2*A042974(A172976(n+1))` -/
def P3697655952462397518.Spec : Prop :=
  ∀ n, P3697655952462397518.a n = (A094433 n : ℚ)

end A094433

/-! ## A094433.P16292355505993470544

`A068911(n)/A020639(A181821(n+1))*A080876(n)`
-/

namespace A094433.P16292355505993470544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068911 n : ℚ) / (A020639 (A181821 (n + 1)).toNat : ℚ) * (A080876 n : ℚ)

end

end A094433.P16292355505993470544

namespace A094433

/-- `A068911(n)/A020639(A181821(n+1))*A080876(n)` -/
def P16292355505993470544.Spec : Prop :=
  ∀ n, P16292355505993470544.a n = (A094433 n : ℚ)

end A094433

/-!
# A094434: a(n) = rightmost term of M^n * [1 0 0], with M = the 3 X 3 matrix [1 -1 0 / -1 3 -2 / 0 -2 2].

The programs for A094434, the canonical program `A094434.P16660625150671131354` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094434 has offset 1).

The definition of A094434 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094434.P8648058351920675248

`ogf(2x/(1-6x+6x^2))`
-/

namespace A094434.P8648058351920675248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -6, 6] n

end

end A094434.P8648058351920675248

namespace A094434

/-- `ogf(2x/(1-6x+6x^2))` -/
def P8648058351920675248.Spec : Prop :=
  ∀ n, P8648058351920675248.a n = A094434 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8648058351920675248.correct : P8648058351920675248.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A094434, Nat.add_sub_cancel, A094434.P8648058351920675248.a, A094434.P16660625150671131354.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A094434

/-! ## A094434.P16660625150671131354

`6*a(n-1)-6*a(n-2)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094434

/-- `6*a(n-1)-6*a(n-2)` -/
def P16660625150671131354.Spec : Prop :=
  ∀ n, P16660625150671131354.a n = A094434 (n + 1)

theorem P16660625150671131354.correct : P16660625150671131354.Spec := by
  intro n
  simp only [A094434, Nat.add_sub_cancel]

end A094434

/-! ## A094434.P1124843934609632855

`6*(a(n-1)-a(n-2))` with `a(0)=0, a(1)=2`
-/

namespace A094434.P1124843934609632855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  6 * (a (n - 1) - a (n - 2))

end

end A094434.P1124843934609632855

namespace A094434

/-- `6*(a(n-1)-a(n-2))` -/
def P1124843934609632855.Spec : Prop :=
  ∀ n, P1124843934609632855.a n = A094434 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P1124843934609632855.correct : P1124843934609632855.Spec := by
  intro n
  simp only [A094434, Nat.add_sub_cancel, A094434.P1124843934609632855.a, A094434.P16660625150671131354.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A094434

/-! ## A094434.P9931017215579873251

`∑{#}[n, C(n, #)*A052530(#)]`
-/

namespace A094434.P9931017215579873251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A052530 k

end

end A094434.P9931017215579873251

namespace A094434

/-- `∑{#}[n, C(n, #)*A052530(#)]` -/
def P9931017215579873251.Spec : Prop :=
  ∀ n, P9931017215579873251.a n = A094434 (n + 1)

end A094434

/-! ## A094434.P4130546595137600211

`∑[A083881(n)-A094433(n)]`
-/

namespace A094434.P4130546595137600211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083881 n - A094433 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094434.P4130546595137600211

namespace A094434

/-- `∑[A083881(n)-A094433(n)]` -/
def P4130546595137600211.Spec : Prop :=
  ∀ n, P4130546595137600211.a n = A094434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4130546595137600211.correct : P4130546595137600211.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094434] [A094434.P4130546595137600211.f1, A094434.P4130546595137600211.a, A094434.P16660625150671131354.a] [A083881, A083881.P13077104676451508525.a, A094433, A094433.P2116513725100723882.a]

end A094434

/-! ## A094434.P9437423413922725799

`A086405(n)-A094433(n+1)`
-/

namespace A094434.P9437423413922725799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086405 n - A094433 (n + 1)

end

end A094434.P9437423413922725799

namespace A094434

/-- `A086405(n)-A094433(n+1)` -/
def P9437423413922725799.Spec : Prop :=
  ∀ n, P9437423413922725799.a n = A094434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9437423413922725799.correct : P9437423413922725799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094434] [A094434.P9437423413922725799.a, A094434.P16660625150671131354.a] [A086405, A086405.P4485142873803144911.a, A094433, A094433.P2116513725100723882.a]

end A094434

/-! ## A094434.P17933634711081868653

`2*(A086405(n)-A083881(n))`
-/

namespace A094434.P17933634711081868653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A086405 n - A083881 n)

end

end A094434.P17933634711081868653

namespace A094434

/-- `2*(A086405(n)-A083881(n))` -/
def P17933634711081868653.Spec : Prop :=
  ∀ n, P17933634711081868653.a n = A094434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17933634711081868653.correct : P17933634711081868653.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094434] [A094434.P17933634711081868653.a, A094434.P16660625150671131354.a] [A083881, A083881.P13077104676451508525.a, A086405, A086405.P4485142873803144911.a]

end A094434

/-! ## A094434.P10194479608504227139

`∑[A083881(n)-A080876(n)*A182522(n)]`
-/

namespace A094434.P10194479608504227139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083881 n - A080876 n * A182522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094434.P10194479608504227139

namespace A094434

/-- `∑[A083881(n)-A080876(n)*A182522(n)]` -/
def P10194479608504227139.Spec : Prop :=
  ∀ n, P10194479608504227139.a n = A094434 (n + 1)

end A094434

/-! ## A094434.P12540470836215369076

`∑[floor(A030192(n)/3)]`
-/

namespace A094434.P12540470836215369076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A030192 n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094434.P12540470836215369076

namespace A094434

/-- `∑[floor(A030192(n)/3)]` -/
def P12540470836215369076.Spec : Prop :=
  ∀ n, P12540470836215369076.a n = A094434 (n + 1)

end A094434

/-! ## A094434.P13572202277274487998

`A030192(n)-A086405(n)`
-/

namespace A094434.P13572202277274487998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030192 n - A086405 n

end

end A094434.P13572202277274487998

namespace A094434

/-- `A030192(n)-A086405(n)` -/
def P13572202277274487998.Spec : Prop :=
  ∀ n, P13572202277274487998.a n = A094434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13572202277274487998.correct : P13572202277274487998.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094434] [A094434.P13572202277274487998.a, A094434.P16660625150671131354.a] [A030192, A030192.P3795032560165659216.a, A086405, A086405.P4485142873803144911.a]

end A094434

/-! ## A094434.P5525167947770576455

`A086405(n+1)%A086405(n)`
-/

namespace A094434.P5525167947770576455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086405 (n + 1)) (A086405 n)

end

end A094434.P5525167947770576455

namespace A094434

/-- `A086405(n+1)%A086405(n)` -/
def P5525167947770576455.Spec : Prop :=
  ∀ n, P5525167947770576455.a n = A094434 (n + 1)

end A094434

/-! ## A094434.P13528718974877469198

`A030192(n)-Δ[A094433(n+1)]`
-/

namespace A094434.P13528718974877469198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030192 n - (f1 (n + 1) - f1 n)

end

end A094434.P13528718974877469198

namespace A094434

/-- `A030192(n)-Δ[A094433(n+1)]` -/
def P13528718974877469198.Spec : Prop :=
  ∀ n, P13528718974877469198.a n = A094434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13528718974877469198.correct : P13528718974877469198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094434] [A094434.P13528718974877469198.f1, A094434.P13528718974877469198.a, A094434.P16660625150671131354.a] [A030192, A030192.P3795032560165659216.a, A094433, A094433.P2116513725100723882.a]

end A094434

/-! ## A094434.P11226050582955841852

`Δ[A086405(n)]-A083881(n+1)`
-/

namespace A094434.P11226050582955841852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086405 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A083881 (n + 1)

end

end A094434.P11226050582955841852

namespace A094434

/-- `Δ[A086405(n)]-A083881(n+1)` -/
def P11226050582955841852.Spec : Prop :=
  ∀ n, P11226050582955841852.a n = A094434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11226050582955841852.correct : P11226050582955841852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094434] [A094434.P11226050582955841852.f1, A094434.P11226050582955841852.a, A094434.P16660625150671131354.a] [A083881, A083881.P13077104676451508525.a, A086405, A086405.P4485142873803144911.a]

end A094434

/-! ## A094434.P15436999369448991458

`2*(∑[A140766(n+1)]-A140766(n+1))`
-/

namespace A094434.P15436999369448991458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140766 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - A140766 (n + 1))

end

end A094434.P15436999369448991458

namespace A094434

/-- `2*(∑[A140766(n+1)]-A140766(n+1))` -/
def P15436999369448991458.Spec : Prop :=
  ∀ n, P15436999369448991458.a n = A094434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15436999369448991458.correct : P15436999369448991458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094434] [A094434.P15436999369448991458.f1, A094434.P15436999369448991458.a, A094434.P16660625150671131354.a] [A140766, A140766.P13979768639081427445.a]

end A094434

/-!
# A094435: Triangular array read by rows: T(n,k) = Fibonacci(k)*C(n,k), k = 1...n; n>=1.

The programs for A094435, the canonical program `A094435.P4600416409431168246` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094435 has offset 1).

The definition of A094435 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(col(n)+1)*C(row(n)+1, col(n)+1)` (program `A094435.P4600416409431168246`, by `A094435.P4600416409431168246.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094435.P4600416409431168246

`A000045(col(n)+1)*C(row(n)+1, col(n)+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094435

/-- `A000045(col(n)+1)*C(row(n)+1, col(n)+1)` -/
def P4600416409431168246.Spec : Prop :=
  ∀ n, P4600416409431168246.a n = A094435 (n + 1)

theorem P4600416409431168246.correct : P4600416409431168246.Spec := by
  intro n
  simp only [A094435, Nat.add_sub_cancel]

end A094435

/-! ## A094435.P3198774198565285363

`2*T(n-1,k)+T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1`
-/

namespace A094435.P3198774198565285363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A094435.P3198774198565285363

namespace A094435

/-- `2*T(n-1,k)+T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P3198774198565285363.Spec : Prop :=
  ∀ n, P3198774198565285363.a n = A094435 (n + 1)

end A094435

/-! ## A094435.P1058613809960415218

`A094436(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A094435.P1058613809960415218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A094436 n + SequenceMachineLib.triUp a n

end

end A094435.P1058613809960415218

namespace A094435

/-- `A094436(n)+T(n-1,k)` -/
def P1058613809960415218.Spec : Prop :=
  ∀ n, P1058613809960415218.a n = A094435 (n + 1)

end A094435

/-! ## A094435.P5413767355936775477

`A208519(n+1)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A094435.P5413767355936775477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A208519 (n + 1) - SequenceMachineLib.triUpLeft a n

end

end A094435.P5413767355936775477

namespace A094435

/-- `A208519(n+1)-T(n-1,k-1)` -/
def P5413767355936775477.Spec : Prop :=
  ∀ n, P5413767355936775477.a n = A094435 (n + 1)

end A094435

/-! ## A094435.P10597788015938991741

`A094437(n)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1`
-/

namespace A094435.P10597788015938991741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A094437 n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A094435.P10597788015938991741

namespace A094435

/-- `A094437(n)-(T(n-1,k-1)-T(n-1,k))` -/
def P10597788015938991741.Spec : Prop :=
  ∀ n, P10597788015938991741.a n = A094435 (n + 1)

end A094435

/-! ## A094435.P12238310605234837591

`A104763(n+1)*A135278(n)`
-/

namespace A094435.P12238310605234837591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104763 (n + 1) * A135278 n

end

end A094435.P12238310605234837591

namespace A094435

/-- `A104763(n+1)*A135278(n)` -/
def P12238310605234837591.Spec : Prop :=
  ∀ n, P12238310605234837591.a n = A094435 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12238310605234837591.correct : P12238310605234837591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094435] [A094435.P12238310605234837591.a, A094435.P4600416409431168246.a] [A000045, A000045.P11838749114346432762.a, A104763, A104763.P8153138766110593277.a, A135278, A135278.P15294612270063548765.a]

end A094435

/-! ## A094435.P5485803587513593441

`A000045(A002260(n+1))*A074909(n+1)`
-/

namespace A094435.P5485803587513593441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A002260 (n + 1)).toNat * A074909 (n + 1)

end

end A094435.P5485803587513593441

namespace A094435

/-- `A000045(A002260(n+1))*A074909(n+1)` -/
def P5485803587513593441.Spec : Prop :=
  ∀ n, P5485803587513593441.a n = A094435 (n + 1)

end A094435

/-! ## A094435.P17816852305611251485

`A094436(n)+abs(A113020(n+1))`
-/

namespace A094435.P17816852305611251485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094436 n + |A113020 (n + 1)|

end

end A094435.P17816852305611251485

namespace A094435

/-- `A094436(n)+abs(A113020(n+1))` -/
def P17816852305611251485.Spec : Prop :=
  ∀ n, P17816852305611251485.a n = A094435 (n + 1)

end A094435

/-! ## A094435.P13869297777550306530

`A094437(n+1)+A094436(n)-A094436(n+1)`
-/

namespace A094435.P13869297777550306530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094437 (n + 1) + (A094436 n - A094436 (n + 1))

end

end A094435.P13869297777550306530

namespace A094435

/-- `A094437(n+1)+A094436(n)-A094436(n+1)` -/
def P13869297777550306530.Spec : Prop :=
  ∀ n, P13869297777550306530.a n = A094435 (n + 1)

end A094435

/-! ## A094435.P1331033276679103785

`A094440(row(n)*(row(n)+3)/2-col(n)+1)`
-/

namespace A094435.P1331033276679103785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094440 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ) + 1)).toNat

end

end A094435.P1331033276679103785

namespace A094435

/-- `A094440(row(n)*(row(n)+3)/2-col(n)+1)` -/
def P1331033276679103785.Spec : Prop :=
  ∀ n, P1331033276679103785.a n = A094435 (n + 1)

end A094435

/-!
# A094436: Triangular array T(n,k) = Fibonacci(k+1)*binomial(n,k) for k = 0..n; n >= 0.

The programs for A094436, the canonical program `A094436.P13866294605559680859` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094436 has offset 0).

The definition of A094436 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(col(n)+1)*C(row(n), col(n))` (program `A094436.P13866294605559680859`, by `A094436.P13866294605559680859.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094436.P9558317816269549339

`2*T(n-1,k)+T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1`
-/

namespace A094436.P9558317816269549339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A094436.P9558317816269549339

namespace A094436

/-- `2*T(n-1,k)+T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P9558317816269549339.Spec : Prop :=
  ∀ n, P9558317816269549339.a n = A094436 n

end A094436

/-! ## A094436.P13866294605559680859

`A000045(col(n)+1)*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094436

/-- `A000045(col(n)+1)*C(row(n), col(n))` -/
def P13866294605559680859.Spec : Prop :=
  ∀ n, P13866294605559680859.a n = A094436 n

theorem P13866294605559680859.correct : P13866294605559680859.Spec := by
  intro n
  simp only [A094436]

end A094436

/-! ## A094436.P6074015286014527412

`A094438(n)-A094437(n)`
-/

namespace A094436.P6074015286014527412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094438 n - A094437 n

end

end A094436.P6074015286014527412

namespace A094436

/-- `A094438(n)-A094437(n)` -/
def P6074015286014527412.Spec : Prop :=
  ∀ n, P6074015286014527412.a n = A094436 n

end A094436

/-! ## A094436.P2279347397712187840

`A125100(n)-A216973(n)`
-/

namespace A094436.P2279347397712187840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125100 n - A216973 n

end

end A094436.P2279347397712187840

namespace A094436

/-- `A125100(n)-A216973(n)` -/
def P2279347397712187840.Spec : Prop :=
  ∀ n, P2279347397712187840.a n = A094436 n

/-- Found by the tactic `unfold_references`. -/
theorem P2279347397712187840.correct : P2279347397712187840.Spec := by
  intro n
  simp only [A094436, Nat.add_sub_cancel, A094436.P2279347397712187840.a, A094436.P13866294605559680859.a, A000045, A000045.P11838749114346432762.a, A125100, A125100.P15740062212136949616.a, A216973, A216973.P15863105142889415858.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094436

/-! ## A094436.P7881674701604932164

`A007318(n)*A104763(n+1)`
-/

namespace A094436.P7881674701604932164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A104763 (n + 1)

end

end A094436.P7881674701604932164

namespace A094436

/-- `A007318(n)*A104763(n+1)` -/
def P7881674701604932164.Spec : Prop :=
  ∀ n, P7881674701604932164.a n = A094436 n

/-- Found by the tactic `unfold_references`. -/
theorem P7881674701604932164.correct : P7881674701604932164.Spec := by
  intro n
  simp only [A094436, Nat.add_sub_cancel, A094436.P7881674701604932164.a, A094436.P13866294605559680859.a, A000045, A000045.P11838749114346432762.a, A007318, A007318.P11755526479805562006.a, A104763, A104763.P8153138766110593277.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094436

/-! ## A094436.P12473031089750634088

`A109906(n)/A104762(n+1)`
-/

namespace A094436.P12473031089750634088
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109906 n : ℚ) / (A104762 (n + 1) : ℚ)

end

end A094436.P12473031089750634088

namespace A094436

/-- `A109906(n)/A104762(n+1)` -/
def P12473031089750634088.Spec : Prop :=
  ∀ n, P12473031089750634088.a n = (A094436 n : ℚ)

end A094436

/-! ## A094436.P14741313955269664231

`A094439(n)-2*A094437(n)`
-/

namespace A094436.P14741313955269664231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094439 n - 2 * A094437 n

end

end A094436.P14741313955269664231

namespace A094436

/-- `A094439(n)-2*A094437(n)` -/
def P14741313955269664231.Spec : Prop :=
  ∀ n, P14741313955269664231.a n = A094436 n

end A094436

/-! ## A094436.P15405624321606319426

`2*A094438(n)-A094439(n)`
-/

namespace A094436.P15405624321606319426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094438 n - A094439 n

end

end A094436.P15405624321606319426

namespace A094436

/-- `2*A094438(n)-A094439(n)` -/
def P15405624321606319426.Spec : Prop :=
  ∀ n, P15405624321606319426.a n = A094436 n

end A094436

/-! ## A094436.P166060808600026531

`A000045(A002260(n+1))*A007318(n)`
-/

namespace A094436.P166060808600026531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A002260 (n + 1)).toNat * A007318 n

end

end A094436.P166060808600026531

namespace A094436

/-- `A000045(A002260(n+1))*A007318(n)` -/
def P166060808600026531.Spec : Prop :=
  ∀ n, P166060808600026531.a n = A094436 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P166060808600026531.correct : P166060808600026531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094436] [A094436.P166060808600026531.a, A094436.P13866294605559680859.a] [A000045, A000045.P11838749114346432762.a, A002260, A002260.P9170571874073898642.a, A007318, A007318.P11755526479805562006.a]

end A094436

/-! ## A094436.P4201687320418228610

`A000045(A002262(n)+1)*A007318(n)`
-/

namespace A094436.P4201687320418228610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A002262 n + 1).toNat * A007318 n

end

end A094436.P4201687320418228610

namespace A094436

/-- `A000045(A002262(n)+1)*A007318(n)` -/
def P4201687320418228610.Spec : Prop :=
  ∀ n, P4201687320418228610.a n = A094436 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4201687320418228610.correct : P4201687320418228610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094436] [A094436.P4201687320418228610.a, A094436.P13866294605559680859.a] [A000045, A000045.P11838749114346432762.a, A002262, A002262.P17823619022233514403.a, A007318, A007318.P11755526479805562006.a]

end A094436

/-! ## A094436.P18115530854053935775

`A000045(A134868(n+1))*A007318(n)`
-/

namespace A094436.P18115530854053935775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A134868 (n + 1)).toNat * A007318 n

end

end A094436.P18115530854053935775

namespace A094436

/-- `A000045(A134868(n+1))*A007318(n)` -/
def P18115530854053935775.Spec : Prop :=
  ∀ n, P18115530854053935775.a n = A094436 n

end A094436

/-! ## A094436.P8797777058567641429

`(A014473(n)+1)*A000045(A002260(n+1))`
-/

namespace A094436.P8797777058567641429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A000045 (A002260 (n + 1)).toNat

end

end A094436.P8797777058567641429

namespace A094436

/-- `(A014473(n)+1)*A000045(A002260(n+1))` -/
def P8797777058567641429.Spec : Prop :=
  ∀ n, P8797777058567641429.a n = A094436 n

end A094436

/-! ## A094436.P4797697707993093946

`A000045(A144328(n+1)+1)*A007318(n)`
-/

namespace A094436.P4797697707993093946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A144328 (n + 1) + 1).toNat * A007318 n

end

end A094436.P4797697707993093946

namespace A094436

/-- `A000045(A144328(n+1)+1)*A007318(n)` -/
def P4797697707993093946.Spec : Prop :=
  ∀ n, P4797697707993093946.a n = A094436 n

end A094436

/-! ## A094436.P7780572706817053782

`A104763(n+1)/A058071(n)*A109906(n)`
-/

namespace A094436.P7780572706817053782
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104763 (n + 1) : ℚ) / (A058071 n : ℚ) * (A109906 n : ℚ)

end

end A094436.P7780572706817053782

namespace A094436

/-- `A104763(n+1)/A058071(n)*A109906(n)` -/
def P7780572706817053782.Spec : Prop :=
  ∀ n, P7780572706817053782.a n = (A094436 n : ℚ)

end A094436

/-! ## A094436.P16003078384785824558

`ceil(A134059(n)/3)*A000045(A002260(n+1))`
-/

namespace A094436.P16003078384785824558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉ * A000045 (A002260 (n + 1)).toNat

end

end A094436.P16003078384785824558

namespace A094436

/-- `ceil(A134059(n)/3)*A000045(A002260(n+1))` -/
def P16003078384785824558.Spec : Prop :=
  ∀ n, P16003078384785824558.a n = A094436 n

end A094436

/-! ## A094436.P5978694277775731464

`ceil(A135087(n)/4)*A000045(A002260(n+1))`
-/

namespace A094436.P5978694277775731464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135087 n : ℚ) / 4⌉ * A000045 (A002260 (n + 1)).toNat

end

end A094436.P5978694277775731464

namespace A094436

/-- `ceil(A135087(n)/4)*A000045(A002260(n+1))` -/
def P5978694277775731464.Spec : Prop :=
  ∀ n, P5978694277775731464.a n = A094436 n

end A094436

/-! ## A094436.P8714889846761598454

`ceil(A135089(n)/5)*A000045(A002260(n+1))`
-/

namespace A094436.P8714889846761598454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135089 n : ℚ) / 5⌉ * A000045 (A002260 (n + 1)).toNat

end

end A094436.P8714889846761598454

namespace A094436

/-- `ceil(A135089(n)/5)*A000045(A002260(n+1))` -/
def P8714889846761598454.Spec : Prop :=
  ∀ n, P8714889846761598454.a n = A094436 n

end A094436

/-! ## A094436.P16047090171579278771

`A000045(A103406(n)/A007318(n))*A007318(n)`
-/

namespace A094436.P16047090171579278771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway ((A103406 n : ℚ) / (A007318 n : ℚ))).toNat * A007318 n

end

end A094436.P16047090171579278771

namespace A094436

/-- `A000045(A103406(n)/A007318(n))*A007318(n)` -/
def P16047090171579278771.Spec : Prop :=
  ∀ n, P16047090171579278771.a n = A094436 n

end A094436

/-! ## A094436.P14602558904766377937

`A134059(A028310(n))/3*A000045(A002260(n+1))`
-/

namespace A094436.P14602558904766377937
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134059 (A028310 n).toNat : ℚ) / 3 * (A000045 (A002260 (n + 1)).toNat : ℚ)

end

end A094436.P14602558904766377937

namespace A094436

/-- `A134059(A028310(n))/3*A000045(A002260(n+1))` -/
def P14602558904766377937.Spec : Prop :=
  ∀ n, P14602558904766377937.a n = (A094436 n : ℚ)

end A094436

/-! ## A094436.P578912413858398200

`(A285118(n)+A285116(n))*A000045(A002260(n+1))`
-/

namespace A094436.P578912413858398200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A285118 n + A285116 n) * A000045 (A002260 (n + 1)).toNat

end

end A094436.P578912413858398200

namespace A094436

/-- `(A285118(n)+A285116(n))*A000045(A002260(n+1))` -/
def P578912413858398200.Spec : Prop :=
  ∀ n, P578912413858398200.a n = A094436 n

end A094436

/-!
# A094437: Triangular array T(n,k) = Fibonacci(k+2)*C(n,k), k=0..n, n>=0.

The programs for A094437, the canonical program `A094437.P104189290801805881` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094437 has offset 0).

The definition of A094437 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(col(n)+2)*C(row(n), col(n))` (program `A094437.P104189290801805881`, by `A094437.P104189290801805881.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094437.P80164453989829850

`2*T(n-1,k)+T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)+T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A094437.P80164453989829850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  2 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A094437.P80164453989829850

namespace A094437

/-- `2*T(n-1,k)+T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)+T(row(n)-2, col(n)-2)` -/
def P80164453989829850.Spec : Prop :=
  ∀ n, P80164453989829850.a n = A094437 n

end A094437

/-! ## A094437.P104189290801805881

`A000045(col(n)+2)*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094437

/-- `A000045(col(n)+2)*C(row(n), col(n))` -/
def P104189290801805881.Spec : Prop :=
  ∀ n, P104189290801805881.a n = A094437 n

theorem P104189290801805881.correct : P104189290801805881.Spec := by
  intro n
  simp only [A094437]

end A094437

/-! ## A094437.P17370047357798252987

`A094438(n)-A094436(n)`
-/

namespace A094437.P17370047357798252987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094438 n - A094436 n

end

end A094437.P17370047357798252987

namespace A094437

/-- `A094438(n)-A094436(n)` -/
def P17370047357798252987.Spec : Prop :=
  ∀ n, P17370047357798252987.a n = A094437 n

end A094437

/-! ## A094437.P16121018857949161416

`A094439(n)-A094438(n)`
-/

namespace A094437.P16121018857949161416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094439 n - A094438 n

end

end A094437.P16121018857949161416

namespace A094437

/-- `A094439(n)-A094438(n)` -/
def P16121018857949161416.Spec : Prop :=
  ∀ n, P16121018857949161416.a n = A094437 n

end A094437

/-! ## A094437.P2545889634383283461

`A007318(n)*A193588(n)`
-/

namespace A094437.P2545889634383283461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A193588 n

end

end A094437.P2545889634383283461

namespace A094437

/-- `A007318(n)*A193588(n)` -/
def P2545889634383283461.Spec : Prop :=
  ∀ n, P2545889634383283461.a n = A094437 n

/-- Found by the tactic `unfold_references`. -/
theorem P2545889634383283461.correct : P2545889634383283461.Spec := by
  intro n
  simp only [A094437, Nat.add_sub_cancel, A094437.P2545889634383283461.a, A094437.P104189290801805881.a, A000045, A000045.P11838749114346432762.a, A007318, A007318.P11755526479805562006.a, A193588, A193588.P16499876712851784761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094437

/-! ## A094437.P2222336284816761689

`A094436(n)+abs(A113020(n))`
-/

namespace A094437.P2222336284816761689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094436 n + |A113020 n|

end

end A094437.P2222336284816761689

namespace A094437

/-- `A094436(n)+abs(A113020(n))` -/
def P2222336284816761689.Spec : Prop :=
  ∀ n, P2222336284816761689.a n = A094437 n

end A094437

/-! ## A094437.P220296059275507211

`ceil(A134059(n)/3)*A193588(n)`
-/

namespace A094437.P220296059275507211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉ * A193588 n

end

end A094437.P220296059275507211

namespace A094437

/-- `ceil(A134059(n)/3)*A193588(n)` -/
def P220296059275507211.Spec : Prop :=
  ∀ n, P220296059275507211.a n = A094437 n

end A094437

/-! ## A094437.P16325586999971056518

`ceil(A135087(n)/4)*A193588(n)`
-/

namespace A094437.P16325586999971056518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135087 n : ℚ) / 4⌉ * A193588 n

end

end A094437.P16325586999971056518

namespace A094437

/-- `ceil(A135087(n)/4)*A193588(n)` -/
def P16325586999971056518.Spec : Prop :=
  ∀ n, P16325586999971056518.a n = A094437 n

end A094437

/-! ## A094437.P8497588983575301171

`ceil(A135089(n)/5)*A193588(n)`
-/

namespace A094437.P8497588983575301171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135089 n : ℚ) / 5⌉ * A193588 n

end

end A094437.P8497588983575301171

namespace A094437

/-- `ceil(A135089(n)/5)*A193588(n)` -/
def P8497588983575301171.Spec : Prop :=
  ∀ n, P8497588983575301171.a n = A094437 n

end A094437

/-! ## A094437.P8573206348302591145

`A000045(A002262(n)+2)*A007318(n)`
-/

namespace A094437.P8573206348302591145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A002262 n + 2).toNat * A007318 n

end

end A094437.P8573206348302591145

namespace A094437

/-- `A000045(A002262(n)+2)*A007318(n)` -/
def P8573206348302591145.Spec : Prop :=
  ∀ n, P8573206348302591145.a n = A094437 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8573206348302591145.correct : P8573206348302591145.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094437] [A094437.P8573206348302591145.a, A094437.P104189290801805881.a] [A000045, A000045.P11838749114346432762.a, A002262, A002262.P17823619022233514403.a, A007318, A007318.P11755526479805562006.a]

end A094437

/-! ## A094437.P11477653051129561499

`A134059(A028310(n))/3*A193588(n)`
-/

namespace A094437.P11477653051129561499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134059 (A028310 n).toNat : ℚ) / 3 * (A193588 n : ℚ)

end

end A094437.P11477653051129561499

namespace A094437

/-- `A134059(A028310(n))/3*A193588(n)` -/
def P11477653051129561499.Spec : Prop :=
  ∀ n, P11477653051129561499.a n = (A094437 n : ℚ)

end A094437

/-! ## A094437.P2882138254752063991

`(A285118(n)+A285116(n))*A193588(n)`
-/

namespace A094437.P2882138254752063991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A285118 n + A285116 n) * A193588 n

end

end A094437.P2882138254752063991

namespace A094437

/-- `(A285118(n)+A285116(n))*A193588(n)` -/
def P2882138254752063991.Spec : Prop :=
  ∀ n, P2882138254752063991.a n = A094437 n

end A094437

/-! ## A094437.P15581312426733777447

`gcd(A124927(n), A124928(n))*A193588(n)`
-/

namespace A094437.P15581312426733777447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A124927 n) (A124928 n) : ℤ) * A193588 n

end

end A094437.P15581312426733777447

namespace A094437

/-- `gcd(A124927(n), A124928(n))*A193588(n)` -/
def P15581312426733777447.Spec : Prop :=
  ∀ n, P15581312426733777447.a n = A094437 n

end A094437

/-! ## A094437.P5387652904196861487

`A000045(A002260(n+1)+1)*A007318(n)`
-/

namespace A094437.P5387652904196861487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A002260 (n + 1) + 1).toNat * A007318 n

end

end A094437.P5387652904196861487

namespace A094437

/-- `A000045(A002260(n+1)+1)*A007318(n)` -/
def P5387652904196861487.Spec : Prop :=
  ∀ n, P5387652904196861487.a n = A094437 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5387652904196861487.correct : P5387652904196861487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094437] [A094437.P5387652904196861487.a, A094437.P104189290801805881.a] [A000045, A000045.P11838749114346432762.a, A002260, A002260.P9170571874073898642.a, A007318, A007318.P11755526479805562006.a]

end A094437

/-! ## A094437.P18199510391310851725

`A189675(n+1)/A171567(n)*A007318(n)`
-/

namespace A094437.P18199510391310851725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189675 (n + 1) : ℚ) / (A171567 n : ℚ) * (A007318 n : ℚ)

end

end A094437.P18199510391310851725

namespace A094437

/-- `A189675(n+1)/A171567(n)*A007318(n)` -/
def P18199510391310851725.Spec : Prop :=
  ∀ n, P18199510391310851725.a n = (A094437 n : ℚ)

end A094437

/-! ## A094437.P14163023494951926581

`C(A002024(n+1)-1, A002262(n))*A193588(n)`
-/

namespace A094437.P14163023494951926581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A002024 (n + 1) - 1).toNat (A002262 n).toNat : ℤ) * A193588 n

end

end A094437.P14163023494951926581

namespace A094437

/-- `C(A002024(n+1)-1, A002262(n))*A193588(n)` -/
def P14163023494951926581.Spec : Prop :=
  ∀ n, P14163023494951926581.a n = A094437 n

end A094437

/-! ## A094437.P10369583687581285072

`C(A003056(n), A002260(n+1)-1)*A193588(n)`
-/

namespace A094437.P10369583687581285072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A003056 n).toNat (A002260 (n + 1) - 1).toNat : ℤ) * A193588 n

end

end A094437.P10369583687581285072

namespace A094437

/-- `C(A003056(n), A002260(n+1)-1)*A193588(n)` -/
def P10369583687581285072.Spec : Prop :=
  ∀ n, P10369583687581285072.a n = A094437 n

end A094437

/-! ## A094437.P16384420967051661114

`C(A003056(n), A004736(n+1)-1)*A193588(n)`
-/

namespace A094437.P16384420967051661114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A003056 n).toNat (A004736 (n + 1) - 1).toNat : ℤ) * A193588 n

end

end A094437.P16384420967051661114

namespace A094437

/-- `C(A003056(n), A004736(n+1)-1)*A193588(n)` -/
def P16384420967051661114.Spec : Prop :=
  ∀ n, P16384420967051661114.a n = A094437 n

end A094437

/-! ## A094437.P16650829118734783065

`A094442(row(n)*(row(n)+3)/2-col(n))`
-/

namespace A094437.P16650829118734783065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094442 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat

end

end A094437.P16650829118734783065

namespace A094437

/-- `A094442(row(n)*(row(n)+3)/2-col(n))` -/
def P16650829118734783065.Spec : Prop :=
  ∀ n, P16650829118734783065.a n = A094437 n

end A094437

/-!
# A094438: Triangular array T(n,k) = Fibonacci(k+3)*C(n,k), k=0..n, n>=0.

The programs for A094438, the canonical program `A094438.P11768252073675048284` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094438 has offset 0).

The definition of A094438 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(col(n)+3)*C(row(n), col(n))` (program `A094438.P11768252073675048284`, by `A094438.P11768252073675048284.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094438.P11768252073675048284

`A000045(col(n)+3)*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094438

/-- `A000045(col(n)+3)*C(row(n), col(n))` -/
def P11768252073675048284.Spec : Prop :=
  ∀ n, P11768252073675048284.a n = A094438 n

theorem P11768252073675048284.correct : P11768252073675048284.Spec := by
  intro n
  simp only [A094438]

end A094438

/-! ## A094438.P6192063394348362589

`A094437(n)+A094436(n)`
-/

namespace A094438.P6192063394348362589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094437 n + A094436 n

end

end A094438.P6192063394348362589

namespace A094438

/-- `A094437(n)+A094436(n)` -/
def P6192063394348362589.Spec : Prop :=
  ∀ n, P6192063394348362589.a n = A094438 n

end A094438

/-! ## A094438.P11634141848713804724

`A094439(n)-A094437(n)`
-/

namespace A094438.P11634141848713804724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094439 n - A094437 n

end

end A094438.P11634141848713804724

namespace A094438

/-- `A094439(n)-A094437(n)` -/
def P11634141848713804724.Spec : Prop :=
  ∀ n, P11634141848713804724.a n = A094438 n

end A094438

/-! ## A094438.P10607831450242882003

`abs(A113020(n))+2*A094436(n)`
-/

namespace A094438.P10607831450242882003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A113020 n| + 2 * A094436 n

end

end A094438.P10607831450242882003

namespace A094438

/-- `abs(A113020(n))+2*A094436(n)` -/
def P10607831450242882003.Spec : Prop :=
  ∀ n, P10607831450242882003.a n = A094438 n

end A094438

/-! ## A094438.P5245455363083417419

`A000045(A002260(n+1)+2)*A007318(n)`
-/

namespace A094438.P5245455363083417419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A002260 (n + 1) + 2).toNat * A007318 n

end

end A094438.P5245455363083417419

namespace A094438

/-- `A000045(A002260(n+1)+2)*A007318(n)` -/
def P5245455363083417419.Spec : Prop :=
  ∀ n, P5245455363083417419.a n = A094438 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5245455363083417419.correct : P5245455363083417419.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094438] [A094438.P5245455363083417419.a, A094438.P11768252073675048284.a] [A000045, A000045.P11838749114346432762.a, A002260, A002260.P9170571874073898642.a, A007318, A007318.P11755526479805562006.a]

end A094438

/-! ## A094438.P2252765294416605891

`A094443(A061579(n))`
-/

namespace A094438.P2252765294416605891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094443 (A061579 n).toNat

end

end A094438.P2252765294416605891

namespace A094438

/-- `A094443(A061579(n))` -/
def P2252765294416605891.Spec : Prop :=
  ∀ n, P2252765294416605891.a n = A094438 n

end A094438

/-! ## A094438.P13443514547901033279

`A007318(n)*A193588(lt[1, A007318(n)])`
-/

namespace A094438.P13443514547901033279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A193588 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A094438.P13443514547901033279

namespace A094438

/-- `A007318(n)*A193588(lt[1, A007318(n)])` -/
def P13443514547901033279.Spec : Prop :=
  ∀ n, P13443514547901033279.a n = A094438 n

end A094438

/-! ## A094438.P12013105604303004758

`A176348(n)/A176346(n)*A000045(A002260(n+1)+2)`
-/

namespace A094438.P12013105604303004758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A176348 n : ℚ) / (A176346 n : ℚ) * (A000045 (A002260 (n + 1) + 2).toNat : ℚ)

end

end A094438.P12013105604303004758

namespace A094438

/-- `A176348(n)/A176346(n)*A000045(A002260(n+1)+2)` -/
def P12013105604303004758.Spec : Prop :=
  ∀ n, P12013105604303004758.a n = (A094438 n : ℚ)

end A094438

/-! ## A094438.P13315689775463569579

`A007318(n)*A022290(2*A059268(n))`
-/

namespace A094438.P13315689775463569579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A022290 (2 * A059268 n).toNat

end

end A094438.P13315689775463569579

namespace A094438

/-- `A007318(n)*A022290(2*A059268(n))` -/
def P13315689775463569579.Spec : Prop :=
  ∀ n, P13315689775463569579.a n = A094438 n

end A094438

/-!
# A094439: Triangular array T(n,k) = Fibonacci(k+4)*C(n,k), k=0..n, n>=0.

The programs for A094439, the canonical program `A094439.P9995358854851091980` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094439 has offset 0).

The definition of A094439 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(col(n)+4)*C(row(n), col(n))` (program `A094439.P9995358854851091980`, by `A094439.P9995358854851091980.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094439.P9995358854851091980

`A000045(col(n)+4)*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094439

/-- `A000045(col(n)+4)*C(row(n), col(n))` -/
def P9995358854851091980.Spec : Prop :=
  ∀ n, P9995358854851091980.a n = A094439 n

theorem P9995358854851091980.correct : P9995358854851091980.Spec := by
  intro n
  simp only [A094439]

end A094439

/-! ## A094439.P8547368482496176600

`A094438(n)+A094437(n)`
-/

namespace A094439.P8547368482496176600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094438 n + A094437 n

end

end A094439.P8547368482496176600

namespace A094439

/-- `A094438(n)+A094437(n)` -/
def P8547368482496176600.Spec : Prop :=
  ∀ n, P8547368482496176600.a n = A094439 n

end A094439

/-! ## A094439.P14022295772091923883

`A094436(n)+2*A094437(n)`
-/

namespace A094439.P14022295772091923883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094436 n + 2 * A094437 n

end

end A094439.P14022295772091923883

namespace A094439

/-- `A094436(n)+2*A094437(n)` -/
def P14022295772091923883.Spec : Prop :=
  ∀ n, P14022295772091923883.a n = A094439 n

end A094439

/-! ## A094439.P12867941222093563666

`2*A094438(n)-A094436(n)`
-/

namespace A094439.P12867941222093563666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094438 n - A094436 n

end

end A094439.P12867941222093563666

namespace A094439

/-- `2*A094438(n)-A094436(n)` -/
def P12867941222093563666.Spec : Prop :=
  ∀ n, P12867941222093563666.a n = A094439 n

end A094439

/-! ## A094439.P7619280006440591991

`A000045(A002260(n+1)+3)*A007318(n)`
-/

namespace A094439.P7619280006440591991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A002260 (n + 1) + 3).toNat * A007318 n

end

end A094439.P7619280006440591991

namespace A094439

/-- `A000045(A002260(n+1)+3)*A007318(n)` -/
def P7619280006440591991.Spec : Prop :=
  ∀ n, P7619280006440591991.a n = A094439 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7619280006440591991.correct : P7619280006440591991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094439] [A094439.P7619280006440591991.a, A094439.P9995358854851091980.a] [A000045, A000045.P11838749114346432762.a, A002260, A002260.P9170571874073898642.a, A007318, A007318.P11755526479805562006.a]

end A094439

/-! ## A094439.P12801063814976772690

`A094444(∑[char[∑[n]]]²-(n+1))`
-/

namespace A094439.P12801063814976772690
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094444 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A094439.P12801063814976772690

namespace A094439

/-- `A094444(∑[char[∑[n]]]²-(n+1))` -/
def P12801063814976772690.Spec : Prop :=
  ∀ n, P12801063814976772690.a n = A094439 n

end A094439

/-! ## A094439.P12598087514113726261

`A007318(n)*A193588(lt[2, A193588(n)])`
-/

namespace A094439.P12598087514113726261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A193588 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A094439.P12598087514113726261

namespace A094439

/-- `A007318(n)*A193588(lt[2, A193588(n)])` -/
def P12598087514113726261.Spec : Prop :=
  ∀ n, P12598087514113726261.a n = A094439 n

end A094439

/-!
# A094440: Triangular array read by rows: T(n,k) = Fibonacci(n+1-k)*C(n,k-1), k = 1..n; n >= 1.

The programs for A094440, the canonical program `A094440.P17826696103556237059` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094440 has offset 1).

The definition of A094440 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(row(n)+2-(col(n)+1))*C(row(n)+1, col(n))` (program `A094440.P17826696103556237059`, by `A094440.P17826696103556237059.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094440.P18279046871320660040

`C(row(n)+1, col(n))*A000045(row(n)+1-col(n))`
-/

namespace A094440.P18279046871320660040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n + 1) (SequenceMachineLib.triCol n) : ℤ) * A000045 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n)

end

end A094440.P18279046871320660040

namespace A094440

/-- `C(row(n)+1, col(n))*A000045(row(n)+1-col(n))` -/
def P18279046871320660040.Spec : Prop :=
  ∀ n, P18279046871320660040.a n = A094440 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P18279046871320660040.correct : P18279046871320660040.Spec := by
  intro n
  simp only [A094440, Nat.add_sub_cancel, A094440.P18279046871320660040.a, A094440.P17826696103556237059.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A094440

/-! ## A094440.P17826696103556237059

`A000045(row(n)+2-(col(n)+1))*C(row(n)+1, col(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094440

/-- `A000045(row(n)+2-(col(n)+1))*C(row(n)+1, col(n))` -/
def P17826696103556237059.Spec : Prop :=
  ∀ n, P17826696103556237059.a n = A094440 (n + 1)

theorem P17826696103556237059.correct : P17826696103556237059.Spec := by
  intro n
  simp only [A094440, Nat.add_sub_cancel]

end A094440

/-! ## A094440.P16521661750044564651

`T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1`
-/

namespace A094440.P16521661750044564651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A094440.P16521661750044564651

namespace A094440

/-- `T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P16521661750044564651.Spec : Prop :=
  ∀ n, P16521661750044564651.a n = A094440 (n + 1)

end A094440

/-! ## A094440.P17984493523576684347

`A094441(n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A094440.P17984493523576684347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A094441 n + SequenceMachineLib.triUpLeft a n

end

end A094440.P17984493523576684347

namespace A094440

/-- `A094441(n)+T(n-1,k-1)` -/
def P17984493523576684347.Spec : Prop :=
  ∀ n, P17984493523576684347.a n = A094440 (n + 1)

end A094440

/-! ## A094440.P12954207077141448865

`A074909(n)*A104762(n+1)`
-/

namespace A094440.P12954207077141448865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n * A104762 (n + 1)

end

end A094440.P12954207077141448865

namespace A094440

/-- `A074909(n)*A104762(n+1)` -/
def P12954207077141448865.Spec : Prop :=
  ∀ n, P12954207077141448865.a n = A094440 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12954207077141448865.correct : P12954207077141448865.Spec := by
  intro n
  simp only [A094440, Nat.add_sub_cancel, A094440.P12954207077141448865.a, A094440.P17826696103556237059.a, A000045, A000045.P11838749114346432762.a, A074909, A074909.P6402560185863182536.a, A104762, A104762.P3269042206724362753.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094440

/-! ## A094440.P13667524023593120163

`A000045(A004736(n+1))*A074909(n)`
-/

namespace A094440.P13667524023593120163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A004736 (n + 1)).toNat * A074909 n

end

end A094440.P13667524023593120163

namespace A094440

/-- `A000045(A004736(n+1))*A074909(n)` -/
def P13667524023593120163.Spec : Prop :=
  ∀ n, P13667524023593120163.a n = A094440 (n + 1)

end A094440

/-! ## A094440.P26890566755576018

`A000045(A004736(n+1))*A007318(A007401(n+1))`
-/

namespace A094440.P26890566755576018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A004736 (n + 1)).toNat * A007318 (A007401 (n + 1)).toNat

end

end A094440.P26890566755576018

namespace A094440

/-- `A000045(A004736(n+1))*A007318(A007401(n+1))` -/
def P26890566755576018.Spec : Prop :=
  ∀ n, P26890566755576018.a n = A094440 (n + 1)

end A094440

/-! ## A094440.P3229460708804189984

`A094435(A038722(n+1))`
-/

namespace A094440.P3229460708804189984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094435 (A038722 (n + 1)).toNat

end

end A094440.P3229460708804189984

namespace A094440

/-- `A094435(A038722(n+1))` -/
def P3229460708804189984.Spec : Prop :=
  ∀ n, P3229460708804189984.a n = A094440 (n + 1)

end A094440

/-! ## A094440.P17109163137684732746

`A171731(n+row(n)+1)`
-/

namespace A094440.P17109163137684732746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171731 (n + SequenceMachineLib.triRow n + 1)

end

end A094440.P17109163137684732746

namespace A094440

/-- `A171731(n+row(n)+1)` -/
def P17109163137684732746.Spec : Prop :=
  ∀ n, P17109163137684732746.a n = A094440 (n + 1)

end A094440

/-!
# A094441: Triangular array T(n,k) = Fibonacci(n+1-k)*C(n,k), 0 <= k <= n.

The programs for A094441, the canonical program `A094441.P9029945833128706087` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094441 has offset 0).

The definition of A094441 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(row(n)+1-col(n))*C(row(n), col(n))` (program `A094441.P9029945833128706087`, by `A094441.P9029945833128706087.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094441.P6939752396443297513

`T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A094441.P6939752396443297513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A094441.P6939752396443297513

namespace A094441

/-- `T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P6939752396443297513.Spec : Prop :=
  ∀ n, P6939752396443297513.a n = A094441 n

end A094441

/-! ## A094441.P9029945833128706087

`A000045(row(n)+1-col(n))*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094441

/-- `A000045(row(n)+1-col(n))*C(row(n), col(n))` -/
def P9029945833128706087.Spec : Prop :=
  ∀ n, P9029945833128706087.a n = A094441 n

theorem P9029945833128706087.correct : P9029945833128706087.Spec := by
  intro n
  simp only [A094441]

end A094441

/-! ## A094441.P8297136002327258844

`A094443(n)-A094442(n)`
-/

namespace A094441.P8297136002327258844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094443 n - A094442 n

end

end A094441.P8297136002327258844

namespace A094441

/-- `A094443(n)-A094442(n)` -/
def P8297136002327258844.Spec : Prop :=
  ∀ n, P8297136002327258844.a n = A094441 n

end A094441

/-! ## A094441.P15017180895887210944

`A094442(n)-A171731(n)`
-/

namespace A094441.P15017180895887210944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094442 n - A171731 n

end

end A094441.P15017180895887210944

namespace A094441

/-- `A094442(n)-A171731(n)` -/
def P15017180895887210944.Spec : Prop :=
  ∀ n, P15017180895887210944.a n = A094441 n

end A094441

/-! ## A094441.P3669008604322146488

`A007318(n)*A104762(n+1)`
-/

namespace A094441.P3669008604322146488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A104762 (n + 1)

end

end A094441.P3669008604322146488

namespace A094441

/-- `A007318(n)*A104762(n+1)` -/
def P3669008604322146488.Spec : Prop :=
  ∀ n, P3669008604322146488.a n = A094441 n

/-- Found by the tactic `unfold_references`. -/
theorem P3669008604322146488.correct : P3669008604322146488.Spec := by
  intro n
  simp only [A094441, Nat.add_sub_cancel, A094441.P3669008604322146488.a, A094441.P9029945833128706087.a, A000045, A000045.P11838749114346432762.a, A007318, A007318.P11755526479805562006.a, A104762, A104762.P3269042206724362753.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094441

/-! ## A094441.P13623413766191819921

`A109906(n)/A104763(n+1)`
-/

namespace A094441.P13623413766191819921
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109906 n : ℚ) / (A104763 (n + 1) : ℚ)

end

end A094441.P13623413766191819921

namespace A094441

/-- `A109906(n)/A104763(n+1)` -/
def P13623413766191819921.Spec : Prop :=
  ∀ n, P13623413766191819921.a n = (A094441 n : ℚ)

end A094441

/-! ## A094441.P12100058037148398536

`A094444(n)-2*A094442(n)`
-/

namespace A094441.P12100058037148398536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094444 n - 2 * A094442 n

end

end A094441.P12100058037148398536

namespace A094441

/-- `A094444(n)-2*A094442(n)` -/
def P12100058037148398536.Spec : Prop :=
  ∀ n, P12100058037148398536.a n = A094441 n

end A094441

/-! ## A094441.P13442110601846250313

`2*A094443(n)-A094444(n)`
-/

namespace A094441.P13442110601846250313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094443 n - A094444 n

end

end A094441.P13442110601846250313

namespace A094441

/-- `2*A094443(n)-A094444(n)` -/
def P13442110601846250313.Spec : Prop :=
  ∀ n, P13442110601846250313.a n = A094441 n

end A094441

/-! ## A094441.P5349095836316179687

`A000045(A004736(n+1))*A007318(n)`
-/

namespace A094441.P5349095836316179687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A004736 (n + 1)).toNat * A007318 n

end

end A094441.P5349095836316179687

namespace A094441

/-- `A000045(A004736(n+1))*A007318(n)` -/
def P5349095836316179687.Spec : Prop :=
  ∀ n, P5349095836316179687.a n = A094441 n

end A094441

/-! ## A094441.P8848723227608430675

`A007318(n)*A000045(A025581(n)+1)`
-/

namespace A094441.P8848723227608430675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A000045 (A025581 n + 1).toNat

end

end A094441.P8848723227608430675

namespace A094441

/-- `A007318(n)*A000045(A025581(n)+1)` -/
def P8848723227608430675.Spec : Prop :=
  ∀ n, P8848723227608430675.a n = A094441 n

end A094441

/-! ## A094441.P17238267488785899613

`A007318(n)*A103609(A099375(n)+1)`
-/

namespace A094441.P17238267488785899613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A103609 (A099375 n + 1).toNat

end

end A094441.P17238267488785899613

namespace A094441

/-- `A007318(n)*A103609(A099375(n)+1)` -/
def P17238267488785899613.Spec : Prop :=
  ∀ n, P17238267488785899613.a n = A094441 n

end A094441

/-! ## A094441.P9107344421074505907

`A007318(n)*A302126(A099375(n)+1)`
-/

namespace A094441.P9107344421074505907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A302126 (A099375 n + 1).toNat

end

end A094441.P9107344421074505907

namespace A094441

/-- `A007318(n)*A302126(A099375(n)+1)` -/
def P9107344421074505907.Spec : Prop :=
  ∀ n, P9107344421074505907.a n = A094441 n

end A094441

/-! ## A094441.P4153940089876323316

`ceil(A134059(n)/3)*A000045(A004736(n+1))`
-/

namespace A094441.P4153940089876323316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉ * A000045 (A004736 (n + 1)).toNat

end

end A094441.P4153940089876323316

namespace A094441

/-- `ceil(A134059(n)/3)*A000045(A004736(n+1))` -/
def P4153940089876323316.Spec : Prop :=
  ∀ n, P4153940089876323316.a n = A094441 n

end A094441

/-! ## A094441.P17427344875632199347

`ceil(A135087(n)/4)*A000045(A004736(n+1))`
-/

namespace A094441.P17427344875632199347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135087 n : ℚ) / 4⌉ * A000045 (A004736 (n + 1)).toNat

end

end A094441.P17427344875632199347

namespace A094441

/-- `ceil(A135087(n)/4)*A000045(A004736(n+1))` -/
def P17427344875632199347.Spec : Prop :=
  ∀ n, P17427344875632199347.a n = A094441 n

end A094441

/-! ## A094441.P4132207677636795635

`ceil(A135089(n)/5)*A000045(A004736(n+1))`
-/

namespace A094441.P4132207677636795635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135089 n : ℚ) / 5⌉ * A000045 (A004736 (n + 1)).toNat

end

end A094441.P4132207677636795635

namespace A094441

/-- `ceil(A135089(n)/5)*A000045(A004736(n+1))` -/
def P4132207677636795635.Spec : Prop :=
  ∀ n, P4132207677636795635.a n = A094441 n

end A094441

/-! ## A094441.P3036103650479566149

`A134059(A028310(n))/3*A000045(A004736(n+1))`
-/

namespace A094441.P3036103650479566149
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134059 (A028310 n).toNat : ℚ) / 3 * (A000045 (A004736 (n + 1)).toNat : ℚ)

end

end A094441.P3036103650479566149

namespace A094441

/-- `A134059(A028310(n))/3*A000045(A004736(n+1))` -/
def P3036103650479566149.Spec : Prop :=
  ∀ n, P3036103650479566149.a n = (A094441 n : ℚ)

end A094441

/-! ## A094441.P8073632079048069444

`(A285118(n)+A285116(n))*A000045(A004736(n+1))`
-/

namespace A094441.P8073632079048069444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A285118 n + A285116 n) * A000045 (A004736 (n + 1)).toNat

end

end A094441.P8073632079048069444

namespace A094441

/-- `(A285118(n)+A285116(n))*A000045(A004736(n+1))` -/
def P8073632079048069444.Spec : Prop :=
  ∀ n, P8073632079048069444.a n = A094441 n

end A094441

/-! ## A094441.P12308548433889802482

`A094436(row(n)*(row(n)+3)/2-col(n))`
-/

namespace A094441.P12308548433889802482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094436 (SequenceMachineLib.roundAway ((SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ))).toNat

end

end A094441.P12308548433889802482

namespace A094441

/-- `A094436(row(n)*(row(n)+3)/2-col(n))` -/
def P12308548433889802482.Spec : Prop :=
  ∀ n, P12308548433889802482.a n = A094441 n

end A094441

/-! ## A094441.P14068247661090629103

`A039948(n)/A119502(n)`
-/

namespace A094441.P14068247661090629103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A039948 n : ℚ) / (A119502 n : ℚ)

end

end A094441.P14068247661090629103

namespace A094441

/-- `A039948(n)/A119502(n)` -/
def P14068247661090629103.Spec : Prop :=
  ∀ n, P14068247661090629103.a n = (A094441 n : ℚ)

end A094441

/-!
# A094442: Triangular array T(n,k) = Fibonacci(n+2-k)*C(n,k), 0 <= k <= n.

The programs for A094442, the canonical program `A094442.P17028242751529884763` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094442 has offset 0).

The definition of A094442 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(row(n)+2-col(n))*C(row(n), col(n))` (program `A094442.P17028242751529884763`, by `A094442.P17028242751529884763.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094442.P100209584603536389

`T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A094442.P100209584603536389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A094442.P100209584603536389

namespace A094442

/-- `T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P100209584603536389.Spec : Prop :=
  ∀ n, P100209584603536389.a n = A094442 n

end A094442

/-! ## A094442.P17028242751529884763

`A000045(row(n)+2-col(n))*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094442

/-- `A000045(row(n)+2-col(n))*C(row(n), col(n))` -/
def P17028242751529884763.Spec : Prop :=
  ∀ n, P17028242751529884763.a n = A094442 n

theorem P17028242751529884763.correct : P17028242751529884763.Spec := by
  intro n
  simp only [A094442]

end A094442

/-! ## A094442.P2609999105334813517

`A171731(n)+A094441(n)`
-/

namespace A094442.P2609999105334813517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171731 n + A094441 n

end

end A094442.P2609999105334813517

namespace A094442

/-- `A171731(n)+A094441(n)` -/
def P2609999105334813517.Spec : Prop :=
  ∀ n, P2609999105334813517.a n = A094442 n

end A094442

/-! ## A094442.P1728820620342927160

`A094443(n)-A094441(n)`
-/

namespace A094442.P1728820620342927160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094443 n - A094441 n

end

end A094442.P1728820620342927160

namespace A094442

/-- `A094443(n)-A094441(n)` -/
def P1728820620342927160.Spec : Prop :=
  ∀ n, P1728820620342927160.a n = A094442 n

end A094442

/-! ## A094442.P13108281876409998543

`A094444(n)-A094443(n)`
-/

namespace A094442.P13108281876409998543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094444 n - A094443 n

end

end A094442.P13108281876409998543

namespace A094442

/-- `A094444(n)-A094443(n)` -/
def P13108281876409998543.Spec : Prop :=
  ∀ n, P13108281876409998543.a n = A094442 n

end A094442

/-! ## A094442.P2673208053571215716

`A007318(n)*A000045(A025581(n)+2)`
-/

namespace A094442.P2673208053571215716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A000045 (A025581 n + 2).toNat

end

end A094442.P2673208053571215716

namespace A094442

/-- `A007318(n)*A000045(A025581(n)+2)` -/
def P2673208053571215716.Spec : Prop :=
  ∀ n, P2673208053571215716.a n = A094442 n

end A094442

/-! ## A094442.P11503215185544193405

`A000045(A004736(n+1)+1)*A007318(n)`
-/

namespace A094442.P11503215185544193405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A004736 (n + 1) + 1).toNat * A007318 n

end

end A094442.P11503215185544193405

namespace A094442

/-- `A000045(A004736(n+1)+1)*A007318(n)` -/
def P11503215185544193405.Spec : Prop :=
  ∀ n, P11503215185544193405.a n = A094442 n

end A094442

/-! ## A094442.P17841779270863136954

`A094440(n+2)+A094441(n)-A094441(n+1)`
-/

namespace A094442.P17841779270863136954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094440 (n + 2) + (A094441 n - A094441 (n + 1))

end

end A094442.P17841779270863136954

namespace A094442

/-- `A094440(n+2)+A094441(n)-A094441(n+1)` -/
def P17841779270863136954.Spec : Prop :=
  ∀ n, P17841779270863136954.a n = A094442 n

end A094442

/-! ## A094442.P9264290802580666629

`A094437(∑[char[∑[n]]]²-(n+1))`
-/

namespace A094442.P9264290802580666629
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094437 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A094442.P9264290802580666629

namespace A094442

/-- `A094437(∑[char[∑[n]]]²-(n+1))` -/
def P9264290802580666629.Spec : Prop :=
  ∀ n, P9264290802580666629.a n = A094442 n

end A094442

/-!
# A094443: Triangular array T(n,k) = Fibonacci(n+3-k)*C(n,k), k=0..n, n>=0.

The programs for A094443, the canonical program `A094443.P10022208363337351771` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094443 has offset 0).

The definition of A094443 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(row(n)+3-col(n))*C(row(n), col(n))` (program `A094443.P10022208363337351771`, by `A094443.P10022208363337351771.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094443.P10022208363337351771

`A000045(row(n)+3-col(n))*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094443

/-- `A000045(row(n)+3-col(n))*C(row(n), col(n))` -/
def P10022208363337351771.Spec : Prop :=
  ∀ n, P10022208363337351771.a n = A094443 n

theorem P10022208363337351771.correct : P10022208363337351771.Spec := by
  intro n
  simp only [A094443]

end A094443

/-! ## A094443.P1456585922719326982

`T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=2, a(1)=3, a(2)=2`
-/

namespace A094443.P1456585922719326982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 2] fun n a =>
  SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A094443.P1456585922719326982

namespace A094443

/-- `T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P1456585922719326982.Spec : Prop :=
  ∀ n, P1456585922719326982.a n = A094443 n

end A094443

/-! ## A094443.P15865139998827493558

`A094442(n)+A094441(n)`
-/

namespace A094443.P15865139998827493558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094442 n + A094441 n

end

end A094443.P15865139998827493558

namespace A094443

/-- `A094442(n)+A094441(n)` -/
def P15865139998827493558.Spec : Prop :=
  ∀ n, P15865139998827493558.a n = A094443 n

end A094443

/-! ## A094443.P7267596894174490344

`A094444(n)-A094442(n)`
-/

namespace A094443.P7267596894174490344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094444 n - A094442 n

end

end A094443.P7267596894174490344

namespace A094443

/-- `A094444(n)-A094442(n)` -/
def P7267596894174490344.Spec : Prop :=
  ∀ n, P7267596894174490344.a n = A094443 n

end A094443

/-! ## A094443.P17344040399699558550

`A171731(n)+2*A094441(n)`
-/

namespace A094443.P17344040399699558550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171731 n + 2 * A094441 n

end

end A094443.P17344040399699558550

namespace A094443

/-- `A171731(n)+2*A094441(n)` -/
def P17344040399699558550.Spec : Prop :=
  ∀ n, P17344040399699558550.a n = A094443 n

end A094443

/-! ## A094443.P12150470632392702689

`2*A094442(n)-A171731(n)`
-/

namespace A094443.P12150470632392702689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094442 n - A171731 n

end

end A094443.P12150470632392702689

namespace A094443

/-- `2*A094442(n)-A171731(n)` -/
def P12150470632392702689.Spec : Prop :=
  ∀ n, P12150470632392702689.a n = A094443 n

end A094443

/-! ## A094443.P11552663980933653577

`(A104582(n+1)+1)*A007318(n)`
-/

namespace A094443.P11552663980933653577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A104582 (n + 1) + 1) * A007318 n

end

end A094443.P11552663980933653577

namespace A094443

/-- `(A104582(n+1)+1)*A007318(n)` -/
def P11552663980933653577.Spec : Prop :=
  ∀ n, P11552663980933653577.a n = A094443 n

end A094443

/-! ## A094443.P12032557432588965511

`A000045(A004736(n+1)+2)*A007318(n)`
-/

namespace A094443.P12032557432588965511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A004736 (n + 1) + 2).toNat * A007318 n

end

end A094443.P12032557432588965511

namespace A094443

/-- `A000045(A004736(n+1)+2)*A007318(n)` -/
def P12032557432588965511.Spec : Prop :=
  ∀ n, P12032557432588965511.a n = A094443 n

end A094443

/-! ## A094443.P9118098043095216201

`A094438(A061579(n))`
-/

namespace A094443.P9118098043095216201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094438 (A061579 n).toNat

end

end A094443.P9118098043095216201

namespace A094443

/-- `A094438(A061579(n))` -/
def P9118098043095216201.Spec : Prop :=
  ∀ n, P9118098043095216201.a n = A094443 n

end A094443

/-!
# A094444: Triangular array T(n,k) = Fibonacci(n+4-k)*C(n,k), k=0..n, n>=0.

The programs for A094444, the canonical program `A094444.P4995616977419835843` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094444 has offset 0).

The definition of A094444 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(row(n)+4-col(n))*C(row(n), col(n))` (program `A094444.P4995616977419835843`, by `A094444.P4995616977419835843.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094444.P4995616977419835843

`A000045(row(n)+4-col(n))*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094444

/-- `A000045(row(n)+4-col(n))*C(row(n), col(n))` -/
def P4995616977419835843.Spec : Prop :=
  ∀ n, P4995616977419835843.a n = A094444 n

theorem P4995616977419835843.correct : P4995616977419835843.Spec := by
  intro n
  simp only [A094444]

end A094444

/-! ## A094444.P6271440464307563565

`T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=3, a(1)=5, a(2)=3`
-/

namespace A094444.P6271440464307563565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 5, 3] fun n a =>
  SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A094444.P6271440464307563565

namespace A094444

/-- `T(n-1,k)+2*T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P6271440464307563565.Spec : Prop :=
  ∀ n, P6271440464307563565.a n = A094444 n

end A094444

/-! ## A094444.P11066417991049071357

`A094443(n)+A094442(n)`
-/

namespace A094444.P11066417991049071357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094443 n + A094442 n

end

end A094444.P11066417991049071357

namespace A094444

/-- `A094443(n)+A094442(n)` -/
def P11066417991049071357.Spec : Prop :=
  ∀ n, P11066417991049071357.a n = A094444 n

end A094444

/-! ## A094444.P10687287883277474841

`A094441(n)+2*A094442(n)`
-/

namespace A094444.P10687287883277474841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094441 n + 2 * A094442 n

end

end A094444.P10687287883277474841

namespace A094444

/-- `A094441(n)+2*A094442(n)` -/
def P10687287883277474841.Spec : Prop :=
  ∀ n, P10687287883277474841.a n = A094444 n

end A094444

/-! ## A094444.P13138038284801180988

`2*A094443(n)-A094441(n)`
-/

namespace A094444.P13138038284801180988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094443 n - A094441 n

end

end A094444.P13138038284801180988

namespace A094444

/-- `2*A094443(n)-A094441(n)` -/
def P13138038284801180988.Spec : Prop :=
  ∀ n, P13138038284801180988.a n = A094444 n

end A094444

/-! ## A094444.P5423918317805970215

`A007318(n)*A000045(A025581(n)+4)`
-/

namespace A094444.P5423918317805970215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A000045 (A025581 n + 4).toNat

end

end A094444.P5423918317805970215

namespace A094444

/-- `A007318(n)*A000045(A025581(n)+4)` -/
def P5423918317805970215.Spec : Prop :=
  ∀ n, P5423918317805970215.a n = A094444 n

end A094444

/-! ## A094444.P11697936118769550005

`A094439((row(n)+1)²-(n+1))`
-/

namespace A094444.P11697936118769550005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094439 ((SequenceMachineLib.triRow n + 1) ^ 2 - (n + 1))

end

end A094444.P11697936118769550005

namespace A094444

/-- `A094439((row(n)+1)²-(n+1))` -/
def P11697936118769550005.Spec : Prop :=
  ∀ n, P11697936118769550005.a n = A094444 n

end A094444

/-!
# A094447: Numbers which are the sum of two positive cubes and divisible by 13.

The programs for A094447, there is no canonical definition to state claims against.
-/

/-! ## A094447.P58276907924680061

`∩[13*n, A003325(n+1)]`
-/

namespace A094447.P58276907924680061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003325 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094447.P58276907924680061

/-! ## A094447.P2130535252830200883

`∩[A003325(n+1), A008595(n)]`
-/

namespace A094447.P2130535252830200883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003325 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008595 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094447.P2130535252830200883

/-! ## A094447.P11948253485697392105

`∩[A117358(A339993(n+1)), A008595(n)]`
-/

namespace A094447.P11948253485697392105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117358 (A339993 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008595 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094447.P11948253485697392105

/-! ## A094447.P211976136226191958

`∩[A008595(n), A307417(n+1)]`
-/

namespace A094447.P211976136226191958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008595 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307417 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094447.P211976136226191958

/-!
# A094448: Number of indecomposable groups of order 2^n.

The programs for A094448, there is no canonical definition to state claims against.
-/

/-! ## A094448.P1735917000090613092

`A090751(2^n)`
-/

namespace A094448.P1735917000090613092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090751 (2 ^ n)

end

end A094448.P1735917000090613092

/-! ## A094448.P12753281439921164460

`A094913(A121953(n+1))`
-/

namespace A094448.P12753281439921164460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094913 (A121953 (n + 1)).toNat

end

end A094448.P12753281439921164460

/-!
# A094449: Triangle read by rows: T(n,k) is the number of Dyck paths of semilength n and having sum of pyramid heights equal to k.

The programs for A094449, there is no canonical definition to state claims against.
-/

/-! ## A094449.P13461980571947430049

`A192396(n+2)^A300820(A000079(n))`
-/

namespace A094449.P13461980571947430049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192396 (n + 2) : ℚ) ^ (A300820 (A000079 n).toNat : ℤ)

end

end A094449.P13461980571947430049

/-! ## A094449.P6769721189377190068

`A192396(n+2)^A300820(A007088(2*n+1))`
-/

namespace A094449.P6769721189377190068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192396 (n + 2) : ℚ) ^ (A300820 (A007088 (2 * n + 1)).toNat : ℤ)

end

end A094449.P6769721189377190068

/-! ## A094449.P12901574414365667996

`A121465(A055646(n))+char[11]`
-/

namespace A094449.P12901574414365667996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121465 (A055646 n).toNat + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A094449.P12901574414365667996

/-! ## A094449.P8099110857139173707

`A001222(A085058(n)^A121465(n))`
-/

namespace A094449.P8099110857139173707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A085058 n : ℚ) ^ (A121465 n : ℤ))).toNat

end

end A094449.P8099110857139173707

/-! ## A094449.P3786585086853544761

`A225901(A011782(n))%A200082(n+3)`
-/

namespace A094449.P3786585086853544761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A225901 (A011782 n).toNat) (A200082 (n + 3))

end

end A094449.P3786585086853544761

/-!
# A094451: a(n) = A033485(n) modulo 3.

The programs for A094451, the canonical program `A094451.P11549358343079505487` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094451 has offset 1).

The definition of A094451 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094451.P11549358343079505487

`(a(floor((n-1)/2))+a(n-1))%3` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A094451

/-- `(a(floor((n-1)/2))+a(n-1))%3` -/
def P11549358343079505487.Spec : Prop :=
  ∀ n, (P11549358343079505487.a n : ℤ) = A094451 (n + 1)

theorem P11549358343079505487.correct : P11549358343079505487.Spec := by
  intro n
  simp only [A094451, Nat.add_sub_cancel]

end A094451

/-! ## A094451.P1969057927562957205

`A033485(1+n)%3`
-/

namespace A094451.P1969057927562957205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033485 (1 + n)) 3

end

end A094451.P1969057927562957205

namespace A094451

/-- `A033485(1+n)%3` -/
def P1969057927562957205.Spec : Prop :=
  ∀ n, P1969057927562957205.a n = A094451 (n + 1)

end A094451

/-! ## A094451.P5243672275879563745

`row(A000123(n+1)%6)`
-/

namespace A094451.P5243672275879563745
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Int.tmod (A000123 (n + 1)) 6).toNat

end

end A094451.P5243672275879563745

namespace A094451

/-- `row(A000123(n+1)%6)` -/
def P5243672275879563745.Spec : Prop :=
  ∀ n, (P5243672275879563745.a n : ℤ) = A094451 (n + 1)

end A094451

/-! ## A094451.P11850059294560620286

`(A102379(n+1)+1)%3`
-/

namespace A094451.P11850059294560620286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102379 (n + 1) + 1) 3

end

end A094451.P11850059294560620286

namespace A094451

/-- `(A102379(n+1)+1)%3` -/
def P11850059294560620286.Spec : Prop :=
  ∀ n, P11850059294560620286.a n = A094451 (n + 1)

end A094451

/-! ## A094451.P4084077486365747769

`(2*A000123(1+n))%3`
-/

namespace A094451.P4084077486365747769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * A000123 (1 + n)) 3

end

end A094451.P4084077486365747769

namespace A094451

/-- `(2*A000123(1+n))%3` -/
def P4084077486365747769.Spec : Prop :=
  ∀ n, P4084077486365747769.a n = A094451 (n + 1)

end A094451

/-! ## A094451.P4512263619085348298

`Δ[A022905(n+1)/3]%3`
-/

namespace A094451.P4512263619085348298
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022905 (n + 1) : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)) 3

end

end A094451.P4512263619085348298

namespace A094451

/-- `Δ[A022905(n+1)/3]%3` -/
def P4512263619085348298.Spec : Prop :=
  ∀ n, P4512263619085348298.a n = A094451 (n + 1)

end A094451

/-! ## A094451.P8435081821669134531

`A040039(2*n)%3`
-/

namespace A094451.P8435081821669134531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A040039 (2 * n)) 3

end

end A094451.P8435081821669134531

namespace A094451

/-- `A040039(2*n)%3` -/
def P8435081821669134531.Spec : Prop :=
  ∀ n, P8435081821669134531.a n = A094451 (n + 1)

end A094451

/-! ## A094451.P9328174005494304198

`Δ[A018819(4*n+2)]%3`
-/

namespace A094451.P9328174005494304198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018819 (4 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 3

end

end A094451.P9328174005494304198

namespace A094451

/-- `Δ[A018819(4*n+2)]%3` -/
def P9328174005494304198.Spec : Prop :=
  ∀ n, P9328174005494304198.a n = A094451 (n + 1)

end A094451

/-! ## A094451.P11009808382315289058

`abs(A000123(n+1)-(A001339(n)+2)-n)%3`
-/

namespace A094451.P11009808382315289058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod |A000123 (n + 1) - (A001339 n + 2) - (n : ℤ)| 3

end

end A094451.P11009808382315289058

namespace A094451

/-- `abs(A000123(n+1)-(A001339(n)+2)-n)%3` -/
def P11009808382315289058.Spec : Prop :=
  ∀ n, P11009808382315289058.a n = A094451 (n + 1)

end A094451

/-! ## A094451.P15945232221143991133

`A010872(A033485(n+1))`
-/

namespace A094451.P15945232221143991133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A033485 (n + 1)).toNat

end

end A094451.P15945232221143991133

namespace A094451

/-- `A010872(A033485(n+1))` -/
def P15945232221143991133.Spec : Prop :=
  ∀ n, P15945232221143991133.a n = A094451 (n + 1)

end A094451

/-!
# A094453: Numbers k such that binomial(2*k, k)/(k+2) is not an integer.

The programs for A094453, there is no canonical definition to state claims against.
-/

/-! ## A094453.P2598432678214763363

`A019469(2+n)-2`
-/

namespace A094453.P2598432678214763363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019469 (2 + n) - 2

end

end A094453.P2598432678214763363

/-! ## A094453.P9109923487414365775

`∑[abs(Δ[A019469(1+n)])]`
-/

namespace A094453.P9109923487414365775
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019469 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094453.P9109923487414365775

/-! ## A094453.P2669852666561691966

`∑[A000027(Δ[A019469(n+1)])]`
-/

namespace A094453.P2669852666561691966
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019469 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094453.P2669852666561691966

/-! ## A094453.P13841975015557760690

`lt[acot(n), A067770(n)]`
-/

namespace A094453.P13841975015557760690
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067770 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A094453.P13841975015557760690

/-! ## A094453.P9178536856431209935

`record[(n+1)%(A065344(n+1)+1)]`
-/

namespace A094453.P9178536856431209935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A065344 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094453.P9178536856431209935

/-! ## A094453.P6745122004732648063

`A023444(A019469(n+2))`
-/

namespace A094453.P6745122004732648063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A019469 (n + 2)).toNat

end

end A094453.P6745122004732648063

/-! ## A094453.P1680886510695792559

`lt[A000045(C(2, n+2)), A067770(n)]`
-/

namespace A094453.P1680886510695792559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.choose 2 (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067770 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A094453.P1680886510695792559

/-! ## A094453.P11343593610438290133

`eq[char[A019470(n+1)-2], A000007(n)]`
-/

namespace A094453.P11343593610438290133
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019470 (n + 1) - 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A094453.P11343593610438290133

/-! ## A094453.P8190199116595948274

`eq[A000007(n), A000007(A067770(n))]`
-/

namespace A094453.P8190199116595948274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A067770 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A094453.P8190199116595948274

/-! ## A094453.P13503004665437087114

`eq[A040000(n), A040000(A067770(n))]`
-/

namespace A094453.P13503004665437087114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A067770 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A094453.P13503004665437087114

/-! ## A094453.P11288833553005565635

`lt[A347697(n), n*A067770(n)]`
-/

namespace A094453.P11288833553005565635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347697 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A067770 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A094453.P11288833553005565635

/-! ## A094453.P17549345525136899388

`lt[A067770(2*n+1), A067770(n)²]`
-/

namespace A094453.P17549345525136899388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067770 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067770 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A094453.P17549345525136899388

/-!
# A094456: Triangle T(n,k), 0<=k<=n, read by rows; given by [0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, ...] DELTA [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, ...] where DELTA is the operator defined in A084938.

The programs for A094456, there is no canonical definition to state claims against.
-/

/-! ## A094456.P886008250938892280

`A100910(A038227(n))+A086810(n)`
-/

namespace A094456.P886008250938892280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100910 (A038227 n).toNat + A086810 n

end

end A094456.P886008250938892280

/-! ## A094456.P17804910658927108575

`A124764(A326474(n))+A086810(n)`
-/

namespace A094456.P17804910658927108575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124764 (A326474 n).toNat + A086810 n

end

end A094456.P17804910658927108575

/-! ## A094456.P17998798912267159432

`A166698(A259180(n+1))+A086810(n)`
-/

namespace A094456.P17998798912267159432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166698 (A259180 (n + 1)).toNat + A086810 n

end

end A094456.P17998798912267159432

/-! ## A094456.P508963073804217046

`A354031(A143573(n))+A086810(n)`
-/

namespace A094456.P508963073804217046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354031 (A143573 n).toNat + A086810 n

end

end A094456.P508963073804217046

/-! ## A094456.P8840735688489650491

`A086810(n)+A060838(A143573(n))`
-/

namespace A094456.P8840735688489650491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086810 n + A060838 (A143573 n).toNat

end

end A094456.P8840735688489650491

/-!
# A094460: a(n) is the third term in Euclid-Mullin (EM) prime sequence initiated with n-th prime.

The programs for A094460, there is no canonical definition to state claims against.
-/

/-! ## A094460.P4725448998828814281

`A023592(ceil(acot(n)+n))`
-/

namespace A094460.P4725448998828814281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023592 ⌈SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌉.toNat

end

end A094460.P4725448998828814281

/-! ## A094460.P1951801473511715965

`A020639(or(3, 2*p?[xor(1, n)]))`
-/

namespace A094460.P1951801473511715965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Nat.lor 3 (2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)))

end

end A094460.P1951801473511715965

/-! ## A094460.P7732349465629640495

`A125255(A130291(n+1))`
-/

namespace A094460.P7732349465629640495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125255 (A130291 (n + 1)).toNat

end

end A094460.P7732349465629640495

/-! ## A094460.P4934153545781958836

`A090368(A175216(n+1))`
-/

namespace A094460.P4934153545781958836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090368 (A175216 (n + 1)).toNat

end

end A094460.P4934153545781958836

/-! ## A094460.P8922921981555416184

`A023592(n+1)+A000038(n)`
-/

namespace A094460.P8922921981555416184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023592 (n + 1) + A000038 n

end

end A094460.P8922921981555416184

/-!
# A094463: a(n) is the 7th term in Euclid-Mullin (EM) prime sequence initiated with n-th prime.

The programs for A094463, there is no canonical definition to state claims against.
-/

/-! ## A094463.P6178871587686696678

`A061303(C((n+7)*n+11, col(n)))`
-/

namespace A094463.P6178871587686696678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061303 (Nat.choose ((n + 7) * n + 11) (SequenceMachineLib.triCol n))

end

end A094463.P6178871587686696678

/-!
# A094464: Least initial value for a Euclid/Mullin sequence whose 3rd term (= least prime divisor of 1+2p) equals the n-th prime. prime(1)=2 is never a third term, so offset=2.

The programs for A094464, there is no canonical definition to state claims against.
-/

/-! ## A094464.P7276751179697688678

`p?[A333884(A276599(n+1))]`
-/

namespace A094464.P7276751179697688678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333884 (A276599 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094464.P7276751179697688678

/-!
# A094469: Numbers k such that sum of 11th powers of divisors of k is divisible by the square of Euler-phi of k.

The programs for A094469, there is no canonical definition to state claims against.
-/

/-! ## A094469.P14850336712435574031

`A019565(n)*A255405(A084954(n+1))`
-/

namespace A094469.P14850336712435574031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 n * A255405 (A084954 (n + 1)).toNat

end

end A094469.P14850336712435574031

/-! ## A094469.P13240121277120519125

`lcm(A053438(n), A146466(A053437(n+1)))`
-/

namespace A094469.P13240121277120519125
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A053438 n) (A146466 (A053437 (n + 1)).toNat)

end

end A094469.P13240121277120519125

/-!
# A094470: Numbers k such that phi(k) | sigma_18(k).

The programs for A094470, there is no canonical definition to state claims against.
-/

/-! ## A094470.P3392762650331297329

`row(∑{#}[A015764(n+1), #])`
-/

namespace A094470.P3392762650331297329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015764 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ k ∈ Finset.range (f1 n + 1).toNat, k)

end

end A094470.P3392762650331297329

/-! ## A094470.P12830665433003925935

`A015764(A043315(n+1))`
-/

namespace A094470.P12830665433003925935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015764 (A043315 (n + 1)).toNat

end

end A094470.P12830665433003925935

/-!
# A094471: a(n) = Sum_{(n - k)|n, 0 <= k <= n} k.

The programs for A094471, the canonical program `A094471.P10880822235094612413` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094471 has offset 1).

The definition of A094471 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094471.P16405911528596782570

`∑{d}[n+1, n+1-#]`
-/

namespace A094471.P16405911528596782570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((n + 1 : ℤ) - (d : ℤ))

end

end A094471.P16405911528596782570

namespace A094471

/-- `∑{d}[n+1, n+1-#]` -/
def P16405911528596782570.Spec : Prop :=
  ∀ n, P16405911528596782570.a n = A094471 (n + 1)

end A094471

/-! ## A094471.P10880822235094612413

`A038040(n+1)-A000203(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A094471

/-- `A038040(n+1)-A000203(n+1)` -/
def P10880822235094612413.Spec : Prop :=
  ∀ n, P10880822235094612413.a n = A094471 (n + 1)

theorem P10880822235094612413.correct : P10880822235094612413.Spec := by
  intro n
  simp only [A094471, Nat.add_sub_cancel]

end A094471

/-! ## A094471.P6599368859436369399

`(n+1)*A000005(n+1)-A000203(n+1)`
-/

namespace A094471.P6599368859436369399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000005 (n + 1) - A000203 (n + 1)

end

end A094471.P6599368859436369399

namespace A094471

/-- `(n+1)*A000005(n+1)-A000203(n+1)` -/
def P6599368859436369399.Spec : Prop :=
  ∀ n, P6599368859436369399.a n = A094471 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6599368859436369399.correct : P6599368859436369399.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094471] [A094471.P6599368859436369399.a, A094471.P10880822235094612413.a] [A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A094471

/-! ## A094471.P4440910477081496956

`∑[-Δ[-∑{d}[n, n-#]]]`
-/

namespace A094471.P4440910477081496956
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ d ∈ Nat.divisors (f3 n), ((n : ℤ) - (d : ℤ)))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A094471.P4440910477081496956

namespace A094471

/-- `∑[-Δ[-∑{d}[n, n-#]]]` -/
def P4440910477081496956.Spec : Prop :=
  ∀ n, P4440910477081496956.a n = A094471 (n + 1)

end A094471

/-! ## A094471.P14093674282935096303

`∑[n]-A362625(n+1)`
-/

namespace A094471.P14093674282935096303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A362625 (n + 1)

end

end A094471.P14093674282935096303

namespace A094471

/-- `∑[n]-A362625(n+1)` -/
def P14093674282935096303.Spec : Prop :=
  ∀ n, P14093674282935096303.a n = A094471 (n + 1)

end A094471

/-! ## A094471.P9505716555696976742

`(n+1)²-A344483(n+1)`
-/

namespace A094471.P9505716555696976742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A344483 (n + 1)

end

end A094471.P9505716555696976742

namespace A094471

/-- `(n+1)²-A344483(n+1)` -/
def P9505716555696976742.Spec : Prop :=
  ∀ n, P9505716555696976742.a n = A094471 (n + 1)

end A094471

/-! ## A094471.P13285273118926446604

`∑[n+1]-A367368(n+1)`
-/

namespace A094471.P13285273118926446604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A367368 (n + 1)

end

end A094471.P13285273118926446604

namespace A094471

/-- `∑[n+1]-A367368(n+1)` -/
def P13285273118926446604.Spec : Prop :=
  ∀ n, P13285273118926446604.a n = A094471 (n + 1)

end A094471

/-! ## A094471.P5841248569610204501

`(n+1)*∏{e}[n+1, #+1]-(A001065(n+1)+1+n)`
-/

namespace A094471.P5841248569610204501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) : ℕ) : ℤ) - (A001065 (n + 1) + 1 + (n : ℤ))

end

end A094471.P5841248569610204501

namespace A094471

/-- `(n+1)*∏{e}[n+1, #+1]-(A001065(n+1)+1+n)` -/
def P5841248569610204501.Spec : Prop :=
  ∀ n, P5841248569610204501.a n = A094471 (n + 1)

end A094471

/-! ## A094471.P4877755189320484172

`(n+1)*∏{e}[n+1, #+1]-(A155085(n+1)-(n+1))`
-/

namespace A094471.P4877755189320484172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) : ℕ) : ℤ) - (A155085 (n + 1) - (n + 1 : ℤ))

end

end A094471.P4877755189320484172

namespace A094471

/-- `(n+1)*∏{e}[n+1, #+1]-(A155085(n+1)-(n+1))` -/
def P4877755189320484172.Spec : Prop :=
  ∀ n, P4877755189320484172.a n = A094471 (n + 1)

end A094471

/-! ## A094471.P608279748801097461

`(n+1)*∏{e}[n+1, #+1]-A064987(n+1)/(n+1)`
-/

namespace A094471.P608279748801097461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) : ℕ) : ℚ) - (A064987 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A094471.P608279748801097461

namespace A094471

/-- `(n+1)*∏{e}[n+1, #+1]-A064987(n+1)/(n+1)` -/
def P608279748801097461.Spec : Prop :=
  ∀ n, P608279748801097461.a n = (A094471 (n + 1) : ℚ)

end A094471

/-! ## A094471.P1925167448429307662

`A001318(n)-A297053(n+1)`
-/

namespace A094471.P1925167448429307662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n - A297053 (n + 1)

end

end A094471.P1925167448429307662

namespace A094471

/-- `A001318(n)-A297053(n+1)` -/
def P1925167448429307662.Spec : Prop :=
  ∀ n, P1925167448429307662.a n = A094471 (n + 1)

end A094471

/-! ## A094471.P18134103081411605388

`A024920(n+1)-A355947(n)`
-/

namespace A094471.P18134103081411605388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024920 (n + 1) - A355947 n

end

end A094471.P18134103081411605388

namespace A094471

/-- `A024920(n+1)-A355947(n)` -/
def P18134103081411605388.Spec : Prop :=
  ∀ n, P18134103081411605388.a n = A094471 (n + 1)

end A094471

/-! ## A094471.P16935109948043633874

`A094472(n+1)+A000010(n+1)`
-/

namespace A094471.P16935109948043633874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094472 (n + 1) + A000010 (n + 1)

end

end A094471.P16935109948043633874

namespace A094471

/-- `A094472(n+1)+A000010(n+1)` -/
def P16935109948043633874.Spec : Prop :=
  ∀ n, P16935109948043633874.a n = A094471 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16935109948043633874.correct : P16935109948043633874.Spec := by
  intro n
  simp only [A094471, Nat.add_sub_cancel, A094471.P16935109948043633874.a, A094471.P10880822235094612413.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A094472, A094472.P13859718929151834946.a, A000005, A000005.P16091521709108585461.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094471

/-! ## A094471.P18365543177129577698

`A374969(n+1)+A065608(n+1)`
-/

namespace A094471.P18365543177129577698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374969 (n + 1) + A065608 (n + 1)

end

end A094471.P18365543177129577698

namespace A094471

/-- `A374969(n+1)+A065608(n+1)` -/
def P18365543177129577698.Spec : Prop :=
  ∀ n, P18365543177129577698.a n = A094471 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18365543177129577698.correct : P18365543177129577698.Spec := by
  intro n
  simp only [A094471, Nat.add_sub_cancel, A094471.P18365543177129577698.a, A094471.P10880822235094612413.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A065608, A065608.P12445239359989980431.a, A374969, A374969.P4381911814034986725.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094471

/-! ## A094471.P13860516152357604014

`A081307(n+1)-A000005(n+1)`
-/

namespace A094471.P13860516152357604014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081307 (n + 1) - A000005 (n + 1)

end

end A094471.P13860516152357604014

namespace A094471

/-- `A081307(n+1)-A000005(n+1)` -/
def P13860516152357604014.Spec : Prop :=
  ∀ n, P13860516152357604014.a n = A094471 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13860516152357604014.correct : P13860516152357604014.Spec := by
  intro n
  simp only [A094471, Nat.add_sub_cancel, A094471.P13860516152357604014.a, A094471.P10880822235094612413.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A081307, A081307.P10355889230247830920.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094471

/-! ## A094471.P15064225524883520371

`A083271(n+1)-A088580(n+1)`
-/

namespace A094471.P15064225524883520371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083271 (n + 1) - A088580 (n + 1)

end

end A094471.P15064225524883520371

namespace A094471

/-- `A083271(n+1)-A088580(n+1)` -/
def P15064225524883520371.Spec : Prop :=
  ∀ n, P15064225524883520371.a n = A094471 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15064225524883520371.correct : P15064225524883520371.Spec := by
  intro n
  simp only [A094471, Nat.add_sub_cancel, A094471.P15064225524883520371.a, A094471.P10880822235094612413.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A083271, A083271.P13992173363591196257.a, A088580, A088580.P3089093194242277422.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094471

/-! ## A094471.P9439881989562274454

`A152211(n+1)-A074400(n+1)`
-/

namespace A094471.P9439881989562274454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152211 (n + 1) - A074400 (n + 1)

end

end A094471.P9439881989562274454

namespace A094471

/-- `A152211(n+1)-A074400(n+1)` -/
def P9439881989562274454.Spec : Prop :=
  ∀ n, P9439881989562274454.a n = A094471 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9439881989562274454.correct : P9439881989562274454.Spec := by
  intro n
  simp only [A094471, Nat.add_sub_cancel, A094471.P9439881989562274454.a, A094471.P10880822235094612413.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A074400, A074400.P16312391460013478761.a, A152211, A152211.P8934016512484736310.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094471

/-! ## A094471.P44620263529090278

`A086666(n+1)-A189835(n+1)`
-/

namespace A094471.P44620263529090278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086666 (n + 1) - A189835 (n + 1)

end

end A094471.P44620263529090278

namespace A094471

/-- `A086666(n+1)-A189835(n+1)` -/
def P44620263529090278.Spec : Prop :=
  ∀ n, P44620263529090278.a n = A094471 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P44620263529090278.correct : P44620263529090278.Spec := by
  intro n
  simp only [A094471, Nat.add_sub_cancel, A094471.P44620263529090278.a, A094471.P10880822235094612413.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A086666, A086666.P3609160851876626108.a, A189835, A189835.P10100538785749668856.a, A000005, A000005.P16091521709108585461.a, A001157, A001157.P17878717581134609993.f1, A001157.P17878717581134609993.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094471

/-! ## A094471.P7177175805317932951

`A349680(n+1)-A049820(n+1)`
-/

namespace A094471.P7177175805317932951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349680 (n + 1) - A049820 (n + 1)

end

end A094471.P7177175805317932951

namespace A094471

/-- `A349680(n+1)-A049820(n+1)` -/
def P7177175805317932951.Spec : Prop :=
  ∀ n, P7177175805317932951.a n = A094471 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7177175805317932951.correct : P7177175805317932951.Spec := by
  intro n
  simp only [A094471, Nat.add_sub_cancel, A094471.P7177175805317932951.a, A094471.P10880822235094612413.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A049820, A049820.P9428372222244335888.a, A349680, A349680.P840987634916672054.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094471

/-! ## A094471.P5623272704285455403

`A345741(n+1)-A137319(n+1)`
-/

namespace A094471.P5623272704285455403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345741 (n + 1) - A137319 (n + 1)

end

end A094471.P5623272704285455403

namespace A094471

/-- `A345741(n+1)-A137319(n+1)` -/
def P5623272704285455403.Spec : Prop :=
  ∀ n, P5623272704285455403.a n = A094471 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5623272704285455403.correct : P5623272704285455403.Spec := by
  intro n
  simp only [A094471, Nat.add_sub_cancel, A094471.P5623272704285455403.a, A094471.P10880822235094612413.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A137319, A137319.P10681023325901659618.a, A345741, A345741.P11174214497306695299.a, A000005, A000005.P16091521709108585461.a, A065608, A065608.P12445239359989980431.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094471

/-!
# A094472: a(n) = n*tau(n) - sigma(n) - phi(n), where tau(n) is the number of divisors of n.

The programs for A094472, the canonical program `A094472.P13859718929151834946` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094472 has offset 1).

The definition of A094472 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*A000005(n+1)-A000203(n+1)-A000010(n+1)` (program `A094472.P13859718929151834946`, by `A094472.P13859718929151834946.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A094472.P13859718929151834946

`(n+1)*A000005(n+1)-A000203(n+1)-A000010(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A094472

/-- `(n+1)*A000005(n+1)-A000203(n+1)-A000010(n+1)` -/
def P13859718929151834946.Spec : Prop :=
  ∀ n, P13859718929151834946.a n = A094472 (n + 1)

theorem P13859718929151834946.correct : P13859718929151834946.Spec := by
  intro n
  simp only [A094472, Nat.add_sub_cancel]

end A094472

/-! ## A094472.P8900352594812924820

`∑{d}[n+1, n+1-#]-A000010(n+1)`
-/

namespace A094472.P8900352594812924820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((n + 1 : ℤ) - (d : ℤ)) - A000010 (n + 1)

end

end A094472.P8900352594812924820

namespace A094472

/-- `∑{d}[n+1, n+1-#]-A000010(n+1)` -/
def P8900352594812924820.Spec : Prop :=
  ∀ n, P8900352594812924820.a n = A094472 (n + 1)

end A094472

/-! ## A094472.P4804070138378648877

`∑{d}[n+1, lcm(#, n+1)]-A065387(n+1)`
-/

namespace A094472.P4804070138378648877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), Nat.lcm d (n + 1) : ℕ) : ℤ) - A065387 (n + 1)

end

end A094472.P4804070138378648877

namespace A094472

/-- `∑{d}[n+1, lcm(#, n+1)]-A065387(n+1)` -/
def P4804070138378648877.Spec : Prop :=
  ∀ n, P4804070138378648877.a n = A094472 (n + 1)

end A094472

/-! ## A094472.P10895422135540130027

`A374969(n+1)+A046520(n+1)`
-/

namespace A094472.P10895422135540130027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374969 (n + 1) + A046520 (n + 1)

end

end A094472.P10895422135540130027

namespace A094472

/-- `A374969(n+1)+A046520(n+1)` -/
def P10895422135540130027.Spec : Prop :=
  ∀ n, P10895422135540130027.a n = A094472 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10895422135540130027.correct : P10895422135540130027.Spec := by
  intro n
  simp only [A094472, Nat.add_sub_cancel, A094472.P10895422135540130027.a, A094472.P13859718929151834946.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A046520, A046520.P408125302691526791.a, A374969, A374969.P4381911814034986725.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094472

/-! ## A094472.P13168855910446636340

`A094471(n+1)-A000010(n+1)`
-/

namespace A094472.P13168855910446636340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094471 (n + 1) - A000010 (n + 1)

end

end A094472.P13168855910446636340

namespace A094472

/-- `A094471(n+1)-A000010(n+1)` -/
def P13168855910446636340.Spec : Prop :=
  ∀ n, P13168855910446636340.a n = A094472 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13168855910446636340.correct : P13168855910446636340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094472] [A094472.P13168855910446636340.a, A094472.P13859718929151834946.a] [A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A094471, A094471.P10880822235094612413.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A038040, A038040.P16512896840577774730.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A094472

/-! ## A094472.P15950184583244624711

`A038040(n+1)-A065387(n+1)`
-/

namespace A094472.P15950184583244624711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038040 (n + 1) - A065387 (n + 1)

end

end A094472.P15950184583244624711

namespace A094472

/-- `A038040(n+1)-A065387(n+1)` -/
def P15950184583244624711.Spec : Prop :=
  ∀ n, P15950184583244624711.a n = A094472 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15950184583244624711.correct : P15950184583244624711.Spec := by
  intro n
  simp only [A094472, Nat.add_sub_cancel, A094472.P15950184583244624711.a, A094472.P13859718929151834946.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A065387, A065387.P11284875715279330998.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094472

/-! ## A094472.P5330188970798968953

`A081307(n+1)-A061468(n+1)`
-/

namespace A094472.P5330188970798968953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081307 (n + 1) - A061468 (n + 1)

end

end A094472.P5330188970798968953

namespace A094472

/-- `A081307(n+1)-A061468(n+1)` -/
def P5330188970798968953.Spec : Prop :=
  ∀ n, P5330188970798968953.a n = A094472 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5330188970798968953.correct : P5330188970798968953.Spec := by
  intro n
  simp only [A094472, Nat.add_sub_cancel, A094472.P5330188970798968953.a, A094472.P13859718929151834946.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A061468, A061468.P5735709615131522244.a, A081307, A081307.P10355889230247830920.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094472

/-! ## A094472.P4958810522071065769

`A258434(n+1)-A344483(n+1)`
-/

namespace A094472.P4958810522071065769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258434 (n + 1) - A344483 (n + 1)

end

end A094472.P4958810522071065769

namespace A094472

/-- `A258434(n+1)-A344483(n+1)` -/
def P4958810522071065769.Spec : Prop :=
  ∀ n, P4958810522071065769.a n = A094472 (n + 1)

end A094472

/-! ## A094472.P11692983946694950073

`n*A000005(n+1)-A255385(n+1)`
-/

namespace A094472.P11692983946694950073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000005 (n + 1) - A255385 (n + 1)

end

end A094472.P11692983946694950073

namespace A094472

/-- `n*A000005(n+1)-A255385(n+1)` -/
def P11692983946694950073.Spec : Prop :=
  ∀ n, P11692983946694950073.a n = A094472 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11692983946694950073.correct : P11692983946694950073.Spec := by
  intro n
  simp only [A094472, Nat.add_sub_cancel, A094472.P11692983946694950073.a, A094472.P13859718929151834946.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A255385, A255385.P15739975789967617263.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094472

/-! ## A094472.P3002228383945560246

`(n+1)*Δ[A006218(n)]-A065387(n+1)`
-/

namespace A094472.P3002228383945560246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n) - A065387 (n + 1)

end

end A094472.P3002228383945560246

namespace A094472

/-- `(n+1)*Δ[A006218(n)]-A065387(n+1)` -/
def P3002228383945560246.Spec : Prop :=
  ∀ n, P3002228383945560246.a n = A094472 (n + 1)

end A094472

/-! ## A094472.P11223933576739570316

`(n+1)*Δ[A054519(n)]-A065387(n+1)`
-/

namespace A094472.P11223933576739570316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n) - A065387 (n + 1)

end

end A094472.P11223933576739570316

namespace A094472

/-- `(n+1)*Δ[A054519(n)]-A065387(n+1)` -/
def P11223933576739570316.Spec : Prop :=
  ∀ n, P11223933576739570316.a n = A094472 (n + 1)

end A094472

/-! ## A094472.P11918830629202726093

`(n+1)*A000005(n+1)-A065387(n+1)`
-/

namespace A094472.P11918830629202726093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000005 (n + 1) - A065387 (n + 1)

end

end A094472.P11918830629202726093

namespace A094472

/-- `(n+1)*A000005(n+1)-A065387(n+1)` -/
def P11918830629202726093.Spec : Prop :=
  ∀ n, P11918830629202726093.a n = A094472 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11918830629202726093.correct : P11918830629202726093.Spec := by
  intro n
  simp only [A094472, Nat.add_sub_cancel, A094472.P11918830629202726093.a, A094472.P13859718929151834946.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A065387, A065387.P11284875715279330998.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094472

/-! ## A094472.P3889588239128314042

`(n+1)*(∑{d}[n+1, #+1]-A000203(n+1))-A065387(n+1)`
-/

namespace A094472.P3889588239128314042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (((∑ d ∈ Nat.divisors (f1 n), (d + 1) : ℕ) : ℤ) - A000203 (n + 1)) - A065387 (n + 1)

end

end A094472.P3889588239128314042

namespace A094472

/-- `(n+1)*(∑{d}[n+1, #+1]-A000203(n+1))-A065387(n+1)` -/
def P3889588239128314042.Spec : Prop :=
  ∀ n, P3889588239128314042.a n = A094472 (n + 1)

end A094472

/-! ## A094472.P10006326276151983170

`A038040(n+1)-(A000203(n+1)+A000010(n+1))`
-/

namespace A094472.P10006326276151983170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038040 (n + 1) - (A000203 (n + 1) + A000010 (n + 1))

end

end A094472.P10006326276151983170

namespace A094472

/-- `A038040(n+1)-(A000203(n+1)+A000010(n+1))` -/
def P10006326276151983170.Spec : Prop :=
  ∀ n, P10006326276151983170.a n = A094472 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10006326276151983170.correct : P10006326276151983170.Spec := by
  intro n
  simp only [A094472, Nat.add_sub_cancel, A094472.P10006326276151983170.a, A094472.P13859718929151834946.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A038040, A038040.P16512896840577774730.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094472

/-! ## A094472.P13586131268547758693

`A081307(n+1)-(A000010(n+1)+A000005(n+1))`
-/

namespace A094472.P13586131268547758693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081307 (n + 1) - (A000010 (n + 1) + A000005 (n + 1))

end

end A094472.P13586131268547758693

namespace A094472

/-- `A081307(n+1)-(A000010(n+1)+A000005(n+1))` -/
def P13586131268547758693.Spec : Prop :=
  ∀ n, P13586131268547758693.a n = A094472 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13586131268547758693.correct : P13586131268547758693.Spec := by
  intro n
  simp only [A094472, Nat.add_sub_cancel, A094472.P13586131268547758693.a, A094472.P13859718929151834946.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A081307, A081307.P10355889230247830920.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094472

/-! ## A094472.P5062733379596675913

`A000203(n+1)+A094471(n+1)-A065387(n+1)`
-/

namespace A094472.P5062733379596675913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A094471 (n + 1) - A065387 (n + 1))

end

end A094472.P5062733379596675913

namespace A094472

/-- `A000203(n+1)+A094471(n+1)-A065387(n+1)` -/
def P5062733379596675913.Spec : Prop :=
  ∀ n, P5062733379596675913.a n = A094472 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5062733379596675913.correct : P5062733379596675913.Spec := by
  intro n
  simp only [A094472, Nat.add_sub_cancel, A094472.P5062733379596675913.a, A094472.P13859718929151834946.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A065387, A065387.P11284875715279330998.a, A094471, A094471.P10880822235094612413.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A038040, A038040.P16512896840577774730.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A094472

/-! ## A094472.P18173514924673757410

`(n+1)*∑{d}[n+1, A000040(A000040(#))%2]-A065387(n+1)`
-/

namespace A094472.P18173514924673757410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ d ∈ Nat.divisors (f1 n), Int.tmod (A000040 (A000040 d).toNat) 2) - A065387 (n + 1)

end

end A094472.P18173514924673757410

namespace A094472

/-- `(n+1)*∑{d}[n+1, A000040(A000040(#))%2]-A065387(n+1)` -/
def P18173514924673757410.Spec : Prop :=
  ∀ n, P18173514924673757410.a n = A094472 (n + 1)

end A094472

/-!
# A094473: Smallest prime factor of 2^n+3^n.

The programs for A094473, there is no canonical definition to state claims against.
-/

/-! ## A094473.P11232958083230317366

`A020639(A007689(2^val(n+1, 2)))`
-/

namespace A094473.P11232958083230317366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A007689 (2 ^ SequenceMachineLib.valuation (n + 1) 2)).toNat

end

end A094473.P11232958083230317366

/-!
# A094474: a(n) is the largest prime factor of 2^n + 3^n.

The programs for A094474, the canonical program `A094474.P5728663512082856571` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094474 has offset 1).

The definition of A094474 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A094474.P5728663512082856571

`A006530(A007689(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A094474

/-- `A006530(A007689(n+1))` -/
def P5728663512082856571.Spec : Prop :=
  ∀ n, P5728663512082856571.a n = A094474 (n + 1)

theorem P5728663512082856571.correct : P5728663512082856571.Spec := by
  intro n
  simp only [A094474, Nat.add_sub_cancel]

end A094474

/-! ## A094474.P15352311437068062416

`A006530(2^(n+1)+3^(n+1))`
-/

namespace A094474.P15352311437068062416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 ^ (n + 1) + 3 ^ (n + 1))

end

end A094474.P15352311437068062416

namespace A094474

/-- `A006530(2^(n+1)+3^(n+1))` -/
def P15352311437068062416.Spec : Prop :=
  ∀ n, P15352311437068062416.a n = A094474 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15352311437068062416.correct : P15352311437068062416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A094474] [A094474.P15352311437068062416.a, A094474.P5728663512082856571.a] [A006530, A006530.P7497384957521200611.a, A007689, A007689.P5844437503402331617.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A094474

/-! ## A094474.P4338476541869168643

`p?[A006530(A007689(n))%(7^n)]`
-/

namespace A094474.P4338476541869168643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006530 (A007689 n).toNat) (7 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094474.P4338476541869168643

namespace A094474

/-- `p?[A006530(A007689(n))%(7^n)]` -/
def P4338476541869168643.Spec : Prop :=
  ∀ n, P4338476541869168643.a n = A094474 (n + 1)

end A094474

/-! ## A094474.P16801543783049458120

`A002034(A007689(n+1))`
-/

namespace A094474.P16801543783049458120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A007689 (n + 1)).toNat

end

end A094474.P16801543783049458120

namespace A094474

/-- `A002034(A007689(n+1))` -/
def P16801543783049458120.Spec : Prop :=
  ∀ n, P16801543783049458120.a n = A094474 (n + 1)

end A094474

/-!
# A094479: Primes of the form p^4 + 16 where p is also a prime.

The programs for A094479, there is no canonical definition to state claims against.
-/

/-! ## A094479.P16635961533221123437

`A158361(1+n)^4+16`
-/

namespace A094479.P16635961533221123437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158361 (1 + n) ^ 4 + 16

end

end A094479.P16635961533221123437

/-! ## A094479.P10682247000628542125

`record[A006530(A134620(n+1))]^4+16`
-/

namespace A094479.P10682247000628542125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A134620 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 4 + 16

end

end A094479.P10682247000628542125

/-! ## A094479.P10209648870528166289

`A000583(A158361(1+n))+16`
-/

namespace A094479.P10209648870528166289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 (A158361 (1 + n)).toNat + 16

end

end A094479.P10209648870528166289

/-! ## A094479.P6596693580367364340

`∩[A250717(n+1), A287925(n+1)]`
-/

namespace A094479.P6596693580367364340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250717 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287925 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094479.P6596693580367364340

/-! ## A094479.P15525193775957589537

`record[A005065(A134620(n+1))]`
-/

namespace A094479.P15525193775957589537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005065 (A134620 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094479.P15525193775957589537

/-! ## A094479.P12253352882093775942

`A351244(2*A158361(n+1))`
-/

namespace A094479.P12253352882093775942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351244 (2 * A158361 (n + 1)).toNat

end

end A094479.P12253352882093775942

/-! ## A094479.P14780331729279704141

`A287925(A287927(n+1))`
-/

namespace A094479.P14780331729279704141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287925 (A287927 (n + 1)).toNat

end

end A094479.P14780331729279704141

/-! ## A094479.P7845549157672940318

`∑{p}[A001749(A287927(n+1)), A005065(#)]`
-/

namespace A094479.P7845549157672940318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001749 (A287927 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A005065 p

end

end A094479.P7845549157672940318

/-!
# A094480: Unhappy primes, primes that are also unhappy numbers.

The programs for A094480, there is no canonical definition to state claims against.
-/

/-! ## A094480.P8645499203338662439

`p?[A031177(n+1)]`
-/

namespace A094480.P8645499203338662439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031177 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094480.P8645499203338662439

/-! ## A094480.P11905829242918094289

`p?[lt[1, A031176(n)]]`
-/

namespace A094480.P11905829242918094289
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031176 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A094480.P11905829242918094289

/-! ## A094480.P2879357123601669771

`p?[comp[A007770(n+1)]]`
-/

namespace A094480.P2879357123601669771
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007770 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A094480.P2879357123601669771

/-! ## A094480.P14967155260135128483

`filter[A031177(n+1), A001055(#)]`
-/

namespace A094480.P14967155260135128483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031177 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001055 (f1 j).toNat = 1) n)

end

end A094480.P14967155260135128483

/-! ## A094480.P2369790573694509585

`filter[A031177(n+1), A001222(#)]`
-/

namespace A094480.P2369790573694509585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031177 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A094480.P2369790573694509585

/-! ## A094480.P12669871249544961542

`filter[A031177(n+1), A003415(#)]`
-/

namespace A094480.P12669871249544961542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031177 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A003415 (f1 j).toNat = 1) n)

end

end A094480.P12669871249544961542

/-! ## A094480.P5890752722255582810

`filter[A031177(n+1), A010051(#)]`
-/

namespace A094480.P5890752722255582810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031177 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A094480.P5890752722255582810

/-! ## A094480.P5753224988275999095

`filter[A031177(n+1), A080339(#)]`
-/

namespace A094480.P5753224988275999095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031177 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A094480.P5753224988275999095

/-! ## A094480.P7622248971108601370

`record[A006530(2*A031177(n+1))]`
-/

namespace A094480.P7622248971108601370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * A031177 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094480.P7622248971108601370

/-! ## A094480.P6554632327336489457

`record[A006530(lcm(2, A031177(n+1)))]`
-/

namespace A094480.P6554632327336489457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.lcm 2 (A031177 (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A094480.P6554632327336489457

/-!
# A094485: T(n, k) = Stirling1(n+1, k) - Stirling1(n, k-1), for 1 <= k <= n. Triangle read by rows.

The programs for A094485, there is no canonical definition to state claims against.
-/

/-! ## A094485.P12650619779412792401

`∑[-char[∑[n]]]*A008275(n+1)`
-/

namespace A094485.P12650619779412792401
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A008275 (n + 1)

end

end A094485.P12650619779412792401

/-! ## A094485.P16221839371378324467

`T(n-1,k-1)-row(n)*T(n-1,k)-A048994(comp[∑[n]])` with `a(0)=-1`
-/

namespace A094485.P16221839371378324467
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUp a n - A048994 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A094485.P16221839371378324467

/-! ## A094485.P2600360004751182901

`-(A002024(n+1)*A008275(n+1))`
-/

namespace A094485.P2600360004751182901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A002024 (n + 1) * A008275 (n + 1))

end

end A094485.P2600360004751182901

/-! ## A094485.P9995223097312011129

`-(A002024(n+1)*A048994(comp[∑[n]]))`
-/

namespace A094485.P9995223097312011129
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A002024 (n + 1) * A048994 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n))

end

end A094485.P9995223097312011129

/-! ## A094485.P16383539578159478550

`A008275(n+1)*(A024000(comp[∑[n]])+n)`
-/

namespace A094485.P16383539578159478550
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008275 (n + 1) * (A024000 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + (n : ℤ))

end

end A094485.P16383539578159478550

/-!
# A094487: Primes p such that 2^j+p^j are primes for j=0,1,2,4.

The programs for A094487, there is no canonical definition to state claims against.
-/

/-! ## A094487.P1958730686986984143

`∩[A107312(n+1), A158361(n+1)]`
-/

namespace A094487.P1958730686986984143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158361 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094487.P1958730686986984143

/-! ## A094487.P15386458929858388018

`∩[A158361(n+1), A192794(n+1)]`
-/

namespace A094487.P15386458929858388018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158361 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192794 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A094487.P15386458929858388018

/-!
# A094495: Table of binomial coefficients mod m^2, read by rows: T(m, n) = binomial(m, n) mod m^2.

The programs for A094495, the canonical program `A094495.P15303068755985020940` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094495 has offset 0).

The definition of A094495 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A094495.P16735519608743670270

`sqrt(A008459(n))%A028310(A003056(n))²`
-/

namespace A094495.P16735519608743670270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (A008459 n : ℝ))) (A028310 (A003056 n).toNat ^ 2)

end

end A094495.P16735519608743670270

namespace A094495

/-- `sqrt(A008459(n))%A028310(A003056(n))²` -/
def P16735519608743670270.Spec : Prop :=
  ∀ n, P16735519608743670270.a n = A094495 n

end A094495

/-! ## A094495.P15303068755985020940

`(A028326(n)/2)%A028310(A003056(n))²`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A094495

/-- `(A028326(n)/2)%A028310(A003056(n))²` -/
def P15303068755985020940.Spec : Prop :=
  ∀ n, P15303068755985020940.a n = A094495 n

theorem P15303068755985020940.correct : P15303068755985020940.Spec := by
  intro n
  simp only [A094495]

end A094495

/-! ## A094495.P17456065701892420636

`A007318(n)%or(A003056(n), A010054(n))²`
-/

namespace A094495.P17456065701892420636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007318 n) (Int.lor (A003056 n) (A010054 n) ^ 2)

end

end A094495.P17456065701892420636

namespace A094495

/-- `A007318(n)%or(A003056(n), A010054(n))²` -/
def P17456065701892420636.Spec : Prop :=
  ∀ n, P17456065701892420636.a n = A094495 n

end A094495

/-! ## A094495.P6519074050061855906

`A007318(n)%Δ[A110449(n)]`
-/

namespace A094495.P6519074050061855906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007318 n) (f1 (n + 1) - f1 n)

end

end A094495.P6519074050061855906

namespace A094495

/-- `A007318(n)%Δ[A110449(n)]` -/
def P6519074050061855906.Spec : Prop :=
  ∀ n, P6519074050061855906.a n = A094495 n

end A094495

/-! ## A094495.P4233434255618268567

`sqrt(A008459(n))%A028310(A003056(n)²)`
-/

namespace A094495.P4233434255618268567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (A008459 n : ℝ))) (A028310 (A003056 n ^ 2).toNat)

end

end A094495.P4233434255618268567

namespace A094495

/-- `sqrt(A008459(n))%A028310(A003056(n)²)` -/
def P4233434255618268567.Spec : Prop :=
  ∀ n, P4233434255618268567.a n = A094495 n

end A094495

/-! ## A094495.P188387233172922947

`(A028326(n)/2)%A028310(A003056(n)²)`
-/

namespace A094495.P188387233172922947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A028326 n : ℚ) / 2)) (A028310 (A003056 n ^ 2).toNat)

end

end A094495.P188387233172922947

namespace A094495

/-- `(A028326(n)/2)%A028310(A003056(n)²)` -/
def P188387233172922947.Spec : Prop :=
  ∀ n, P188387233172922947.a n = A094495 n

end A094495

/-! ## A094495.P7135538209676252557

`A061356(n+2)%A028310(A003056(n)²)`
-/

namespace A094495.P7135538209676252557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A061356 (n + 2)) (A028310 (A003056 n ^ 2).toNat)

end

end A094495.P7135538209676252557

namespace A094495

/-- `A061356(n+2)%A028310(A003056(n)²)` -/
def P7135538209676252557.Spec : Prop :=
  ∀ n, P7135538209676252557.a n = A094495 n

end A094495

/-! ## A094495.P5187789669144052100

`A007318(n)-A094496(n)`
-/

namespace A094495.P5187789669144052100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A094496 n

end

end A094495.P5187789669144052100

namespace A094495

/-- `A007318(n)-A094496(n)` -/
def P5187789669144052100.Spec : Prop :=
  ∀ n, P5187789669144052100.a n = A094495 n

end A094495

/-! ## A094495.P10293636294396389972

`Δ[A102363(n)]-A094496(n)`
-/

namespace A094495.P10293636294396389972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A094496 n

end

end A094495.P10293636294396389972

namespace A094495

/-- `Δ[A102363(n)]-A094496(n)` -/
def P10293636294396389972.Spec : Prop :=
  ∀ n, P10293636294396389972.a n = A094495 n

end A094495

/-! ## A094495.P10937862546384275634

`A152905(2*n)-A094496(n)`
-/

namespace A094495.P10937862546384275634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152905 (2 * n) - A094496 n

end

end A094495.P10937862546384275634

namespace A094495

/-- `A152905(2*n)-A094496(n)` -/
def P10937862546384275634.Spec : Prop :=
  ∀ n, P10937862546384275634.a n = A094495 n

end A094495

/-!
# A094496: Triangle read by rows: T(n,k) = binomial(n,k) - binomial(n,k) mod n^2, with T(0,0) = 1.

The programs for A094496, the canonical program `A094496.P5352265176090289686` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A094496 has offset 0).

The definition of A094496 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A094495, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A094496.P5352265176090289686

`A007318(C(row(n)+1, 2)+col(n))-A094495(C(row(n)+1, 2)+col(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A094496

/-- `A007318(C(row(n)+1, 2)+col(n))-A094495(C(row(n)+1, 2)+col(n))` -/
def P5352265176090289686.Spec : Prop :=
  ∀ n, P5352265176090289686.a n = A094496 n

theorem P5352265176090289686.correct : P5352265176090289686.Spec := by
  intro n
  simp only [A094496]

end A094496

/-! ## A094496.P15988676897616343177

`A007318(n)-A094495(n)`
-/

namespace A094496.P15988676897616343177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A094495 n

end

end A094496.P15988676897616343177

namespace A094496

/-- `A007318(n)-A094495(n)` -/
def P15988676897616343177.Spec : Prop :=
  ∀ n, P15988676897616343177.a n = A094496 n

end A094496

/-! ## A094496.P76195561420545904

`abs(A108086(n))-A094495(n)`
-/

namespace A094496.P76195561420545904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 n| - A094495 n

end

end A094496.P76195561420545904

namespace A094496

/-- `abs(A108086(n))-A094495(n)` -/
def P76195561420545904.Spec : Prop :=
  ∀ n, P76195561420545904.a n = A094496 n

end A094496

/-! ## A094496.P17527718490214646903

`abs(A117440(n))-A094495(n)`
-/

namespace A094496.P17527718490214646903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117440 n| - A094495 n

end

end A094496.P17527718490214646903

namespace A094496

/-- `abs(A117440(n))-A094495(n)` -/
def P17527718490214646903.Spec : Prop :=
  ∀ n, P17527718490214646903.a n = A094496 n

end A094496

/-! ## A094496.P12351473518158801023

`abs(A130595(n))-A094495(n)`
-/

namespace A094496.P12351473518158801023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n| - A094495 n

end

end A094496.P12351473518158801023

namespace A094496

/-- `abs(A130595(n))-A094495(n)` -/
def P12351473518158801023.Spec : Prop :=
  ∀ n, P12351473518158801023.a n = A094496 n

end A094496

/-! ## A094496.P14097853469758449076

`sqrt(A008459(n))-A094495(n)`
-/

namespace A094496.P14097853469758449076
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) - (A094495 n : ℝ)

end

end A094496.P14097853469758449076

namespace A094496

/-- `sqrt(A008459(n))-A094495(n)` -/
def P14097853469758449076.Spec : Prop :=
  ∀ n, P14097853469758449076.a n = (A094496 n : ℝ)

end A094496

/-! ## A094496.P7708030336879517369

`Δ[A102363(n)]-A094495(n)`
-/

namespace A094496.P7708030336879517369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A094495 n

end

end A094496.P7708030336879517369

namespace A094496

/-- `Δ[A102363(n)]-A094495(n)` -/
def P7708030336879517369.Spec : Prop :=
  ∀ n, P7708030336879517369.a n = A094496 n

end A094496

/-! ## A094496.P6709411739095168942

`A014473(n)+1-A094495(n)`
-/

namespace A094496.P6709411739095168942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + (1 - A094495 n)

end

end A094496.P6709411739095168942

namespace A094496

/-- `A014473(n)+1-A094495(n)` -/
def P6709411739095168942.Spec : Prop :=
  ∀ n, P6709411739095168942.a n = A094496 n

end A094496

/-! ## A094496.P16822673666273760112

`A028326(n)/2-A094495(n)`
-/

namespace A094496.P16822673666273760112
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028326 n : ℚ) / 2 - (A094495 n : ℚ)

end

end A094496.P16822673666273760112

namespace A094496

/-- `A028326(n)/2-A094495(n)` -/
def P16822673666273760112.Spec : Prop :=
  ∀ n, P16822673666273760112.a n = (A094496 n : ℚ)

end A094496

/-! ## A094496.P11657967027636613663

`A024000(A094495(n))+A014473(n)`
-/

namespace A094496.P11657967027636613663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A094495 n).toNat + A014473 n

end

end A094496.P11657967027636613663

namespace A094496

/-- `A024000(A094495(n))+A014473(n)` -/
def P11657967027636613663.Spec : Prop :=
  ∀ n, P11657967027636613663.a n = A094496 n

end A094496

/-! ## A094496.P11299947037056517400

`A004525(A028326(n))-A094495(n)`
-/

namespace A094496.P11299947037056517400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A028326 n).toNat - A094495 n

end

end A094496.P11299947037056517400

namespace A094496

/-- `A004525(A028326(n))-A094495(n)` -/
def P11299947037056517400.Spec : Prop :=
  ∀ n, P11299947037056517400.a n = A094496 n

end A094496

/-!
# A094498: Least prime factor of 2^(4*n) + 3^(4*n) = 16^n + 81^n.

The programs for A094498, there is no canonical definition to state claims against.
-/

/-! ## A094498.P5458406210003178017

`A094473(4*(1+n))`
-/

namespace A094498.P5458406210003178017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094473 (4 * (1 + n))

end

end A094498.P5458406210003178017

/-! ## A094498.P9939554357906770076

`p?[and(-5, A094473(n+1))]`
-/

namespace A094498.P9939554357906770076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-5) (A094473 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A094498.P9939554357906770076

/-! ## A094498.P13831224726142682085

`filter[A094473(n+1), A014577(#)]`
-/

namespace A094498.P13831224726142682085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A014577 (f1 j).toNat = 1) n)

end

end A094498.P13831224726142682085

/-! ## A094498.P4509000170418264260

`filter[A094473(n+1), A130198(#)]`
-/

namespace A094498.P4509000170418264260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A130198 (f1 j).toNat = 1) n)

end

end A094498.P4509000170418264260

/-! ## A094498.P7692725260736869622

`filter[A094473(n+1), A131078(#)]`
-/

namespace A094498.P7692725260736869622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A131078 (f1 j).toNat = 1) n)

end

end A094498.P7692725260736869622

/-! ## A094498.P10398424420980450068

`filter[A094473(n+1), A165211(#)]`
-/

namespace A094498.P10398424420980450068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A165211 (f1 j).toNat = 1) n)

end

end A094498.P10398424420980450068

/-! ## A094498.P18319661104743336887

`filter[A094473(n+1), A260397(#)]`
-/

namespace A094498.P18319661104743336887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A260397 (f1 j).toNat = 1) n)

end

end A094498.P18319661104743336887

/-! ## A094498.P16643806021104700806

`filter[A094473(n+1), A288381(#)]`
-/

namespace A094498.P16643806021104700806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288381 (f1 j).toNat = 1) n)

end

end A094498.P16643806021104700806

/-! ## A094498.P13483348790193497225

`filter[A094473(n+1), A342000(#)]`
-/

namespace A094498.P13483348790193497225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342000 (f1 j).toNat = 1) n)

end

end A094498.P13483348790193497225

/-! ## A094498.P8888243802006887941

`filter[A094473(n+1), A342892(#)]`
-/

namespace A094498.P8888243802006887941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094473 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A342892 (f1 j).toNat = 1) n)

end

end A094498.P8888243802006887941

/-!
# A094499: Smallest prime factor of 2^(2^n)+3^(2^n), i.e., exponents are powers of 2.

The programs for A094499, there is no canonical definition to state claims against.
-/

/-! ## A094499.P6394552043700706013

`A094473(2^(1+n))`
-/

namespace A094499.P6394552043700706013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094473 (2 ^ (1 + n))

end

end A094499.P6394552043700706013

/-! ## A094499.P4370067591541193973

`Δ[∑{d}[A000079(n), A094473(#)]]`
-/

namespace A094499.P4370067591541193973
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, A094473 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A094499.P4370067591541193973

