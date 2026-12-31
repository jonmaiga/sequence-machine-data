import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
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
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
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
import Seq.B011.C000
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
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.bitwise_constants
import Tactics.Generated.bitwise_constants_references
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.window7_closers_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A244501: Number of ways to place 3 points on an n X n X n triangular grid so that no pair of them has distance sqrt(3).

The programs for A244501, the canonical program `A244501.P14408432966412975608` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244501 has offset 2).

The definition of A244501 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244501.P14408432966412975608

`ogf((1+x+20x^2-4x^3-6x^4+14x^5-17x^6+6x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A244501

/-- `ogf((1+x+20x^2-4x^3-6x^4+14x^5-17x^6+6x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P14408432966412975608.Spec : Prop :=
  ∀ n, P14408432966412975608.a n = A244501 (n + 2)

theorem P14408432966412975608.correct : P14408432966412975608.Spec := by
  intro n
  simp only [A244501, Nat.add_sub_cancel]

end A244501

/-! ## A244501.P14694792106926458955

`A244500(∑[A287195(n+1)+1]+4)`
-/

namespace A244501.P14694792106926458955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287195 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244500 (∑ j ∈ Finset.range (n + 1), f1 j + 4).toNat

end

end A244501.P14694792106926458955

namespace A244501

/-- `A244500(∑[A287195(n+1)+1]+4)` -/
def P14694792106926458955.Spec : Prop :=
  ∀ n, P14694792106926458955.a n = A244501 (n + 2)

end A244501

/-!
# A244502: Number of ways to place 4 points on an n X n X n triangular grid so that no pair of them has distance sqrt(3).

The programs for A244502, the canonical program `A244502.P8605899584521363191` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244502 has offset 4).

The definition of A244502 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244502.P8605899584521363191

`ogf((33+81x-24x^2+236x^3-444x^4+333x^5-130x^6+30x^8-10x^9)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A244502

/-- `ogf((33+81x-24x^2+236x^3-444x^4+333x^5-130x^6+30x^8-10x^9)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P8605899584521363191.Spec : Prop :=
  ∀ n, P8605899584521363191.a n = A244502 (n + 4)

theorem P8605899584521363191.correct : P8605899584521363191.Spec := by
  intro n
  simp only [A244502, Nat.add_sub_cancel]

end A244502

/-!
# A244504: Number of distinct lines passing through at least two points in a triangular grid of side n.

The programs for A244504, there is no canonical definition to state claims against.
-/

/-! ## A244504.P6971767920095763431

`∑[3*A334087(n+2)]`
-/

namespace A244504.P6971767920095763431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A334087 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244504.P6971767920095763431

/-! ## A244504.P9295237798746495851

`∑[A008486(A334087(n+2))]`
-/

namespace A244504.P9295237798746495851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A334087 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244504.P9295237798746495851

/-! ## A244504.P3178866582161037948

`a(n-1)+(3*A334087(n+2))%A158493(n)` with `a(0)=3`
-/

namespace A244504.P3178866582161037948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  a (n - 1) + Int.tmod (3 * A334087 (n + 2)) (A158493 n)

end

end A244504.P3178866582161037948

/-! ## A244504.P10421839080632178108

`(a(n-1)+3*A334087(n+2))%A115226(n+1)` with `a(0)=3`
-/

namespace A244504.P10421839080632178108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  Int.tmod (a (n - 1) + 3 * A334087 (n + 2)) (A115226 (n + 1))

end

end A244504.P10421839080632178108

/-! ## A244504.P10528786070546431577

`A008585(∑[A334087(n+2)])`
-/

namespace A244504.P10528786070546431577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334087 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A244504.P10528786070546431577

/-!
# A244505: Greater of twin primes of (40n-23,40n-21).

The programs for A244505, the canonical program `A244505.P9278648048121045581` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244505 has offset 1).

The definition of A244505 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1251 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244505.P2122035069188704311

`∩[A139902(n+1), A282324(n+1)]`
-/

namespace A244505.P2122035069188704311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139902 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282324 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P2122035069188704311

namespace A244505

/-- `∩[A139902(n+1), A282324(n+1)]` -/
def P2122035069188704311.Spec : Prop :=
  ∀ n, (P2122035069188704311.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P1109187580612815585

`∩[A071696(n+1), A142190(n+1)]`
-/

namespace A244505.P1109187580612815585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071696 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P1109187580612815585

namespace A244505

/-- `∩[A071696(n+1), A142190(n+1)]` -/
def P1109187580612815585.Spec : Prop :=
  ∀ n, (P1109187580612815585.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P5987935153915029529

`∩[A142190(n+1), A282324(n+1)]`
-/

namespace A244505.P5987935153915029529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282324 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P5987935153915029529

namespace A244505

/-- `∩[A142190(n+1), A282324(n+1)]` -/
def P5987935153915029529.Spec : Prop :=
  ∀ n, (P5987935153915029529.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P13866251720602765539

`∩[A001359(n+1)+2, A142190(n+1)]`
-/

namespace A244505.P13866251720602765539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P13866251720602765539

namespace A244505

/-- `∩[A001359(n+1)+2, A142190(n+1)]` -/
def P13866251720602765539.Spec : Prop :=
  ∀ n, (P13866251720602765539.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P15838787509060805293

`∩[A142190(n+1), A269840(n+1)+2]`
-/

namespace A244505.P15838787509060805293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269840 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P15838787509060805293

namespace A244505

/-- `∩[A142190(n+1), A269840(n+1)+2]` -/
def P15838787509060805293.Spec : Prop :=
  ∀ n, (P15838787509060805293.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P13880339797203017239

`∩[A142190(n+1), A270225(n+1)+2]`
-/

namespace A244505.P13880339797203017239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270225 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P13880339797203017239

namespace A244505

/-- `∩[A142190(n+1), A270225(n+1)+2]` -/
def P13880339797203017239.Spec : Prop :=
  ∀ n, (P13880339797203017239.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P9278648048121045581

`∩[A139902(n+1), A181606(n+1)]`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A244505

/-- `∩[A139902(n+1), A181606(n+1)]` -/
def P9278648048121045581.Spec : Prop :=
  ∀ n, (P9278648048121045581.a n : ℤ) = A244505 (n + 1)

theorem P9278648048121045581.correct : P9278648048121045581.Spec := by
  intro n
  simp only [A244505, Nat.add_sub_cancel]

end A244505

/-! ## A244505.P12179487715177651881

`∩[A122565(n+1), A142190(n+1)]`
-/

namespace A244505.P12179487715177651881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122565 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P12179487715177651881

namespace A244505

/-- `∩[A122565(n+1), A142190(n+1)]` -/
def P12179487715177651881.Spec : Prop :=
  ∀ n, (P12179487715177651881.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P12851354444100686673

`∩[A126193(n+1)+2, A142190(n+1)]`
-/

namespace A244505.P12851354444100686673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126193 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P12851354444100686673

namespace A244505

/-- `∩[A126193(n+1)+2, A142190(n+1)]` -/
def P12851354444100686673.Spec : Prop :=
  ∀ n, (P12851354444100686673.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P7812926021023309150

`∩[A006512(n+1), A142190(n+1)]`
-/

namespace A244505.P7812926021023309150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P7812926021023309150

namespace A244505

/-- `∩[A006512(n+1), A142190(n+1)]` -/
def P7812926021023309150.Spec : Prop :=
  ∀ n, (P7812926021023309150.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P8546300124925316682

`∩[A067829(n+1), A142190(n+1)]`
-/

namespace A244505.P8546300124925316682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P8546300124925316682

namespace A244505

/-- `∩[A067829(n+1), A142190(n+1)]` -/
def P8546300124925316682.Spec : Prop :=
  ∀ n, (P8546300124925316682.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P14660996514643072740

`∩[A142190(n+1), A172057(n+1)]`
-/

namespace A244505.P14660996514643072740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P14660996514643072740

namespace A244505

/-- `∩[A142190(n+1), A172057(n+1)]` -/
def P14660996514643072740.Spec : Prop :=
  ∀ n, (P14660996514643072740.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P1248742748248145611

`∩[A142190(n+1), A267945(n+1)]`
-/

namespace A244505.P1248742748248145611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P1248742748248145611

namespace A244505

/-- `∩[A142190(n+1), A267945(n+1)]` -/
def P1248742748248145611.Spec : Prop :=
  ∀ n, (P1248742748248145611.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P5732123464536790028

`∩[A054799(n+1)+2, A142190(n+1)]`
-/

namespace A244505.P5732123464536790028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P5732123464536790028

namespace A244505

/-- `∩[A054799(n+1)+2, A142190(n+1)]` -/
def P5732123464536790028.Spec : Prop :=
  ∀ n, (P5732123464536790028.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P9835486623193232975

`∩[A063700(n+1)+2, A142190(n+1)]`
-/

namespace A244505.P9835486623193232975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P9835486623193232975

namespace A244505

/-- `∩[A063700(n+1)+2, A142190(n+1)]` -/
def P9835486623193232975.Spec : Prop :=
  ∀ n, (P9835486623193232975.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P13900696676692716666

`∩[A111166(n+1)+2, A142190(n+1)]`
-/

namespace A244505.P13900696676692716666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111166 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P13900696676692716666

namespace A244505

/-- `∩[A111166(n+1)+2, A142190(n+1)]` -/
def P13900696676692716666.Spec : Prop :=
  ∀ n, (P13900696676692716666.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P17796128194271086002

`∩[A124588(n+1)+2, A142190(n+1)]`
-/

namespace A244505.P17796128194271086002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124588 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P17796128194271086002

namespace A244505

/-- `∩[A124588(n+1)+2, A142190(n+1)]` -/
def P17796128194271086002.Spec : Prop :=
  ∀ n, (P17796128194271086002.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P4041937981007665202

`∩[A142190(n+1), A181747(n+1)+2]`
-/

namespace A244505.P4041937981007665202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181747 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P4041937981007665202

namespace A244505

/-- `∩[A142190(n+1), A181747(n+1)+2]` -/
def P4041937981007665202.Spec : Prop :=
  ∀ n, (P4041937981007665202.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P5262641617078906465

`∩[A142190(n+1), A238528(n+1)+2]`
-/

namespace A244505.P5262641617078906465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238528 (n + 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P5262641617078906465

namespace A244505

/-- `∩[A142190(n+1), A238528(n+1)+2]` -/
def P5262641617078906465.Spec : Prop :=
  ∀ n, (P5262641617078906465.a n : ℤ) = A244505 (n + 1)

end A244505

/-! ## A244505.P16999749029080946016

`∩[A142190(n+1), A339692(n+1)]`
-/

namespace A244505.P16999749029080946016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142190 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339692 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244505.P16999749029080946016

namespace A244505

/-- `∩[A142190(n+1), A339692(n+1)]` -/
def P16999749029080946016.Spec : Prop :=
  ∀ n, (P16999749029080946016.a n : ℤ) = A244505 (n + 1)

end A244505

/-!
# A244506: Number of ways to place the maximum number of points that can be placed on a j X j X j triangular grid, j=3n-2, so that no pair of them has distance sqrt(3).

The programs for A244506, there is no canonical definition to state claims against.
-/

/-! ## A244506.P4904709592141281040

`A244507(n+1)²`
-/

namespace A244506.P4904709592141281040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244507 (n + 1) ^ 2

end

end A244506.P4904709592141281040

/-! ## A244506.P9807052908195323240

`A297537(3*n+1)`
-/

namespace A244506.P9807052908195323240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297537 (3 * n + 1)

end

end A244506.P9807052908195323240

/-! ## A244506.P8783167060869659323

`record[A244507(A020986(n))²]`
-/

namespace A244506.P8783167060869659323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244507 (A020986 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244506.P8783167060869659323

/-! ## A244506.P7468182135625860857

`record[A244507(A025454(n))²]`
-/

namespace A244506.P7468182135625860857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244507 (A025454 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244506.P7468182135625860857

/-! ## A244506.P5885433582271089381

`record[A244507(A053632(n))²]`
-/

namespace A244506.P5885433582271089381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244507 (A053632 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244506.P5885433582271089381

/-!
# A244507: Square roots of A244506.

The programs for A244507, there is no canonical definition to state claims against.
-/

/-! ## A244507.P176825137564589090

`sqrt(A244506(n+1))`
-/

namespace A244507.P176825137564589090
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A244506 (n + 1) : ℝ)

end

end A244507.P176825137564589090

/-! ## A244507.P14080792430663430959

`sqrt(A297537(3*n+1))`
-/

namespace A244507.P14080792430663430959
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A297537 (3 * n + 1) : ℝ)

end

end A244507.P14080792430663430959

/-! ## A244507.P8969872354787730901

`root(A244506(n+1), A040000(n))`
-/

namespace A244507.P8969872354787730901
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A244506 (n + 1) : ℝ) ^ (1 / (A040000 n : ℝ))

end

end A244507.P8969872354787730901

/-! ## A244507.P16249550880789321836

`root(A244506(n+1), dr(A166616(n)))`
-/

namespace A244507.P16249550880789321836
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A244506 (n + 1) : ℝ) ^ (1 / (SequenceMachineLib.digitalRoot (A166616 n) : ℝ))

end

end A244507.P16249550880789321836

/-! ## A244507.P8974240389425460332

`root(A244506(n+1), p?[A025454(n)])`
-/

namespace A244507.P8974240389425460332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025454 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A244506 (n + 1) : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A244507.P8974240389425460332

/-!
# A244508: Number of odd prime powers (A246655) between 2^n and 2^(n+1).

The programs for A244508, there is no canonical definition to state claims against.
-/

/-! ## A244508.P9099212673252220149

`Δ[A024622(n)]-1`
-/

namespace A244508.P9099212673252220149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024622 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A244508.P9099212673252220149

/-! ## A244508.P3028208422763719460

`A304521(1+n)-1`
-/

namespace A244508.P3028208422763719460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304521 (1 + n) - 1

end

end A244508.P3028208422763719460

/-! ## A244508.P11038996983311269897

`Δ[A024622(n)+A001489(n)]`
-/

namespace A244508.P11038996983311269897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024622 n + A001489 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A244508.P11038996983311269897

/-! ## A244508.P12504373467453318874

`A182908(n+1)-A024622(n)`
-/

namespace A244508.P12504373467453318874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182908 (n + 1) - A024622 n

end

end A244508.P12504373467453318874

/-! ## A244508.P16886310543396221083

`A024622(n+1)-(A024622(n)+1)`
-/

namespace A244508.P16886310543396221083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024622 (n + 1) - (A024622 n + 1)

end

end A244508.P16886310543396221083

/-! ## A244508.P18104502165791827985

`A036380(n+1)+A036378(n)-1`
-/

namespace A244508.P18104502165791827985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036380 (n + 1) + (A036378 n - 1)

end

end A244508.P18104502165791827985

/-! ## A244508.P14859374756808637141

`A182908(round(sqrt(n²+1))+1)%A024622(n)`
-/

namespace A244508.P14859374756808637141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182908 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) + 1).toNat) (A024622 n)

end

end A244508.P14859374756808637141

/-! ## A244508.P12873762807023444142

`A182908(n+1)%(A024622(n)%A000051(n))`
-/

namespace A244508.P12873762807023444142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182908 (n + 1)) (Int.tmod (A024622 n) (A000051 n))

end

end A244508.P12873762807023444142

/-! ## A244508.P4193918929651375596

`A182908(n+1)-(A182908(A028310(n))+A057427(n))`
-/

namespace A244508.P4193918929651375596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182908 (n + 1) - (A182908 (A028310 n).toNat + A057427 n)

end

end A244508.P4193918929651375596

/-! ## A244508.P10751183473964992257

`A182908(n+1)+A057428(n)-A182908(A028310(n))`
-/

namespace A244508.P10751183473964992257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182908 (n + 1) + (A057428 n - A182908 (A028310 n).toNat)

end

end A244508.P10751183473964992257

/-!
# A244509: Order of GL_2(p), the general linear group over F_p, where p runs through the primes.

The programs for A244509, the canonical program `A244509.P12134030914393588250` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244509 has offset 1).

The definition of A244509 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244509.P12134030914393588250

`A127917(n+1)*(A000040(n+1)-1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A244509

/-- `A127917(n+1)*(A000040(n+1)-1)` -/
def P12134030914393588250.Spec : Prop :=
  ∀ n, P12134030914393588250.a n = A244509 (n + 1)

theorem P12134030914393588250.correct : P12134030914393588250.Spec := by
  intro n
  simp only [A244509, Nat.add_sub_cancel]

end A244509

/-! ## A244509.P10890418938112690494

`(A000040(n+1)-1)*A000040(n+1)*(A000040(n+1)²-1)`
-/

namespace A244509.P10890418938112690494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) - 1) * A000040 (n + 1) * (A000040 (n + 1) ^ 2 - 1)

end

end A244509.P10890418938112690494

namespace A244509

/-- `(A000040(n+1)-1)*A000040(n+1)*(A000040(n+1)²-1)` -/
def P10890418938112690494.Spec : Prop :=
  ∀ n, P10890418938112690494.a n = A244509 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10890418938112690494.correct : P10890418938112690494.Spec := by
  sequence_tactic Tactics.unfold_references [A244509] [A244509.P10890418938112690494.a, A244509.P12134030914393588250.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A127917, A127917.P3075272387178552324.a] {features := []}

end A244509

/-! ## A244509.P5969179364345339535

`2*A230325(n+1)`
-/

namespace A244509.P5969179364345339535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A230325 (n + 1)

end

end A244509.P5969179364345339535

namespace A244509

/-- `2*A230325(n+1)` -/
def P5969179364345339535.Spec : Prop :=
  ∀ n, P5969179364345339535.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P15850077854209995059

`A138403(n+1)-A036689(n+1)`
-/

namespace A244509.P15850077854209995059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138403 (n + 1) - A036689 (n + 1)

end

end A244509.P15850077854209995059

namespace A244509

/-- `A138403(n+1)-A036689(n+1)` -/
def P15850077854209995059.Spec : Prop :=
  ∀ n, P15850077854209995059.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P17953847665209354545

`A138402(n+1)-A127917(n+1)`
-/

namespace A244509.P17953847665209354545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138402 (n + 1) - A127917 (n + 1)

end

end A244509.P17953847665209354545

namespace A244509

/-- `A138402(n+1)-A127917(n+1)` -/
def P17953847665209354545.Spec : Prop :=
  ∀ n, P17953847665209354545.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P2092415845832810862

`A005722(n+1)*A036690(n+1)`
-/

namespace A244509.P2092415845832810862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005722 (n + 1) * A036690 (n + 1)

end

end A244509.P2092415845832810862

namespace A244509

/-- `A005722(n+1)*A036690(n+1)` -/
def P2092415845832810862.Spec : Prop :=
  ∀ n, P2092415845832810862.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P16105925554970334413

`A036689(n+1)*A084920(n+1)`
-/

namespace A244509.P16105925554970334413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036689 (n + 1) * A084920 (n + 1)

end

end A244509.P16105925554970334413

namespace A244509

/-- `A036689(n+1)*A084920(n+1)` -/
def P16105925554970334413.Spec : Prop :=
  ∀ n, P16105925554970334413.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P11153621392183796691

`A006093(n+1)*A127917(n+1)`
-/

namespace A244509.P11153621392183796691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) * A127917 (n + 1)

end

end A244509.P11153621392183796691

namespace A244509

/-- `A006093(n+1)*A127917(n+1)` -/
def P11153621392183796691.Spec : Prop :=
  ∀ n, P11153621392183796691.a n = A244509 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11153621392183796691.correct : P11153621392183796691.Spec := by
  sequence_tactic Tactics.unfold_references [A244509] [A244509.P11153621392183796691.a, A244509.P12134030914393588250.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A127917, A127917.P3075272387178552324.a] {features := []}

end A244509

/-! ## A244509.P13814712306274813469

`A037168(n+1)*A127918(n+1)`
-/

namespace A244509.P13814712306274813469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037168 (n + 1) * A127918 (n + 1)

end

end A244509.P13814712306274813469

namespace A244509

/-- `A037168(n+1)*A127918(n+1)` -/
def P13814712306274813469.Spec : Prop :=
  ∀ n, P13814712306274813469.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P4360330531832582954

`A130290(n+1)*A262354(n+1)`
-/

namespace A244509.P4360330531832582954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130290 (n + 1) * A262354 (n + 1)

end

end A244509.P4360330531832582954

namespace A244509

/-- `A130290(n+1)*A262354(n+1)` -/
def P4360330531832582954.Spec : Prop :=
  ∀ n, P4360330531832582954.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P2986411386339922545

`A006093(n+1)²*A036690(n+1)`
-/

namespace A244509.P2986411386339922545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) ^ 2 * A036690 (n + 1)

end

end A244509.P2986411386339922545

namespace A244509

/-- `A006093(n+1)²*A036690(n+1)` -/
def P2986411386339922545.Spec : Prop :=
  ∀ n, P2986411386339922545.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P7859902986665738140

`A127917(n+1)²/A036690(n+1)`
-/

namespace A244509.P7859902986665738140
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127917 (n + 1) ^ 2 : ℚ) / (A036690 (n + 1) : ℚ)

end

end A244509.P7859902986665738140

namespace A244509

/-- `A127917(n+1)²/A036690(n+1)` -/
def P7859902986665738140.Spec : Prop :=
  ∀ n, P7859902986665738140.a n = (A244509 (n + 1) : ℚ)

end A244509

/-! ## A244509.P2819595317555655238

`(A049001(n+1)+1)*A036689(n+1)`
-/

namespace A244509.P2819595317555655238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A049001 (n + 1) + 1) * A036689 (n + 1)

end

end A244509.P2819595317555655238

namespace A244509

/-- `(A049001(n+1)+1)*A036689(n+1)` -/
def P2819595317555655238.Spec : Prop :=
  ∀ n, P2819595317555655238.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P10674042040474676389

`(A040976(n+1)+1)*A127917(n+1)`
-/

namespace A244509.P10674042040474676389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040976 (n + 1) + 1) * A127917 (n + 1)

end

end A244509.P10674042040474676389

namespace A244509

/-- `(A040976(n+1)+1)*A127917(n+1)` -/
def P10674042040474676389.Spec : Prop :=
  ∀ n, P10674042040474676389.a n = A244509 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10674042040474676389.correct : P10674042040474676389.Spec := by
  sequence_tactic Tactics.unfold_references [A244509] [A244509.P10674042040474676389.a, A244509.P12134030914393588250.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, A127917, A127917.P3075272387178552324.a] {features := []}

end A244509

/-! ## A244509.P13696891306174179360

`(A319597(n+1)+1)*A005722(n+1)`
-/

namespace A244509.P13696891306174179360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A319597 (n + 1) + 1) * A005722 (n + 1)

end

end A244509.P13696891306174179360

namespace A244509

/-- `(A319597(n+1)+1)*A005722(n+1)` -/
def P13696891306174179360.Spec : Prop :=
  ∀ n, P13696891306174179360.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P4002642446566068314

`(A001248(n+1)-1)*A036689(n+1)`
-/

namespace A244509.P4002642446566068314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001248 (n + 1) - 1) * A036689 (n + 1)

end

end A244509.P4002642446566068314

namespace A244509

/-- `(A001248(n+1)-1)*A036689(n+1)` -/
def P4002642446566068314.Spec : Prop :=
  ∀ n, P4002642446566068314.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P12194191314822610558

`(A119959(n+1)-1)*A084920(n+1)`
-/

namespace A244509.P12194191314822610558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A119959 (n + 1) - 1) * A084920 (n + 1)

end

end A244509.P12194191314822610558

namespace A244509

/-- `(A119959(n+1)-1)*A084920(n+1)` -/
def P12194191314822610558.Spec : Prop :=
  ∀ n, P12194191314822610558.a n = A244509 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12194191314822610558.correct : P12194191314822610558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A244509] [A244509.P12194191314822610558.a, A244509.P12134030914393588250.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A084920, A084920.P13392903182497119137.a, A119959, A119959.P4281055522414307694.a, A127917, A127917.P3075272387178552324.a, A002061, A002061.P13016590216674735232.a]

end A244509

/-! ## A244509.P3971096737795918568

`(A079704(n+1)-2)*A008837(n+1)`
-/

namespace A244509.P3971096737795918568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A079704 (n + 1) - 2) * A008837 (n + 1)

end

end A244509.P3971096737795918568

namespace A244509

/-- `(A079704(n+1)-2)*A008837(n+1)` -/
def P3971096737795918568.Spec : Prop :=
  ∀ n, P3971096737795918568.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P18160535137246847340

`(A066872(n+1)-2)*A036689(n+1)`
-/

namespace A244509.P18160535137246847340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A066872 (n + 1) - 2) * A036689 (n + 1)

end

end A244509.P18160535137246847340

namespace A244509

/-- `(A066872(n+1)-2)*A036689(n+1)` -/
def P18160535137246847340.Spec : Prop :=
  ∀ n, P18160535137246847340.a n = A244509 (n + 1)

end A244509

/-! ## A244509.P11166202721630995985

`(A008864(n+1)-2)*A127917(n+1)`
-/

namespace A244509.P11166202721630995985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008864 (n + 1) - 2) * A127917 (n + 1)

end

end A244509.P11166202721630995985

namespace A244509

/-- `(A008864(n+1)-2)*A127917(n+1)` -/
def P11166202721630995985.Spec : Prop :=
  ∀ n, P11166202721630995985.a n = A244509 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11166202721630995985.correct : P11166202721630995985.Spec := by
  sequence_tactic Tactics.unfold_references [A244509] [A244509.P11166202721630995985.a, A244509.P12134030914393588250.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A127917, A127917.P3075272387178552324.a] {features := []}

end A244509

/-!
# A244510: a(0)=0; for n>0, choose a(n) to be the smallest number > a(n-1) such that the condition a(n) > Sum_{k=0..n} digsum(a(k)) holds.

The programs for A244510, there is no canonical definition to state claims against.
-/

/-! ## A244510.P12310509111092499169

`lt[A329562(n), A246780(or(1, n))]`
-/

namespace A244510.P12310509111092499169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329562 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246780 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244510.P12310509111092499169

/-! ## A244510.P16967549564902763250

`lt[A126646(∑{digits}[n, #]), A092857(n+1)]`
-/

namespace A244510.P16967549564902763250
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092857 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A244510.P16967549564902763250

/-! ## A244510.P16519452942790929141

`lt[n-9*floor(n/10), A110591(A045943(n))]`
-/

namespace A244510.P16519452942790929141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 9 * ⌊(n : ℚ) / 10⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110591 (A045943 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244510.P16519452942790929141

/-! ## A244510.P1927695913199176969

`lt[A001698(n-9*floor(n/10)), A000040(n+1)]`
-/

namespace A244510.P1927695913199176969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001698 ((n : ℤ) - 9 * ⌊(n : ℚ) / 10⌋).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244510.P1927695913199176969

/-! ## A244510.P8333254414341623550

`lt[A001700(n-9*floor(n/10)), A005384(n+1)]`
-/

namespace A244510.P8333254414341623550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 ((n : ℤ) - 9 * ⌊(n : ℚ) / 10⌋).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244510.P8333254414341623550

/-!
# A244511: Possible numbers of Hamiltonian cycles up to direction in 7-vertex graphs.

The programs for A244511, there is no canonical definition to state claims against.
-/

/-! ## A244511.P9732873236816643796

`lt[A249905(n), 8]`
-/

namespace A244511.P9732873236816643796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249905 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A244511.P9732873236816643796

/-! ## A244511.P4825860915707154535

`lt[A082039(A266072(n)), A239934(n+1)]`
-/

namespace A244511.P4825860915707154535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082039 (A266072 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239934 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244511.P4825860915707154535

/-! ## A244511.P6147442553142656868

`lt[A117172(2*n+1), A269810(A336159(n+3))]`
-/

namespace A244511.P6147442553142656868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117172 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269810 (A336159 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244511.P6147442553142656868

/-! ## A244511.P10720402973245074406

`lt[A320782(n), A020639(A206889(n+1))]`
-/

namespace A244511.P10720402973245074406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320782 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A206889 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A244511.P10720402973245074406

/-!
# A244513: Legendre symbol (prime(n), prime(n+1)).

The programs for A244513, there is no canonical definition to state claims against.
-/

/-! ## A244513.P7068070081195783364

`A226520(A072055(1+n)+A007504(n))`
-/

namespace A244513.P7068070081195783364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226520 (A072055 (1 + n) + A007504 n).toNat

end

end A244513.P7068070081195783364

/-! ## A244513.P7960213995593761819

`A097343(A006093(n+1)+∑[A000040(n+1)])`
-/

namespace A244513.P7960213995593761819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097343 (A006093 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A244513.P7960213995593761819

/-! ## A244513.P1611224428295586846

`A323377(A058331(n+1))`
-/

namespace A244513.P1611224428295586846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323377 (A058331 (n + 1)).toNat

end

end A244513.P1611224428295586846

/-! ## A244513.P16204622378071587757

`A106400(A393249(n))`
-/

namespace A244513.P16204622378071587757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (A393249 n).toNat

end

end A244513.P16204622378071587757

/-!
# A244514: Numbers n such that the integers formed by all cyclic permutations of the decimal digits of n have the same prime divisors.

The programs for A244514, there is no canonical definition to state claims against.
-/

/-! ## A244514.P13074838260879151242

`∪[A010785(n), A319055(A126371(n))]`
-/

namespace A244514.P13074838260879151242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010785 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319055 (A126371 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A244514.P13074838260879151242

/-! ## A244514.P3921179962939308153

`∪[A010785(n), A053645(A359672(3*n+1))]`
-/

namespace A244514.P3921179962939308153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010785 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (A359672 (3 * n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A244514.P3921179962939308153

/-!
# A244515: Number of partitions of n where the minimal multiplicity of any part is 2.

The programs for A244515, there is no canonical definition to state claims against.
-/

/-! ## A244515.P10270149225591350708

`A007690(1+n)-A100405(n+1)`
-/

namespace A244515.P10270149225591350708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007690 (1 + n) - A100405 (n + 1)

end

end A244515.P10270149225591350708

/-! ## A244515.P18356035385258042976

`A000041(n+1)-(A183558(n+1)+A100405(n+1))`
-/

namespace A244515.P18356035385258042976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - (A183558 (n + 1) + A100405 (n + 1))

end

end A244515.P18356035385258042976

/-! ## A244515.P13511405070289146317

`A243978(∑[1+n]+2)`
-/

namespace A244515.P13511405070289146317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243978 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A244515.P13511405070289146317

/-!
# A244516: Number of partitions of n where the minimal multiplicity of any part is 3.

The programs for A244516, there is no canonical definition to state claims against.
-/

/-! ## A244516.P5869934722078290625

`A100405(1+n)-A160974(n+1)`
-/

namespace A244516.P5869934722078290625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100405 (1 + n) - A160974 (n + 1)

end

end A244516.P5869934722078290625

/-! ## A244516.P15434431655455469128

`A243978(∑[round(acot(n)+n)+1])`
-/

namespace A244516.P15434431655455469128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243978 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A244516.P15434431655455469128

/-! ## A244516.P11558195344395006585

`A025458(A066375(n+1)-n)`
-/

namespace A244516.P11558195344395006585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025458 (A066375 (n + 1) - (n : ℤ)).toNat

end

end A244516.P11558195344395006585

/-! ## A244516.P5198798876892401134

`A161078(n+1)-A161053(A187829(n+1))`
-/

namespace A244516.P5198798876892401134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161078 (n + 1) - A161053 (A187829 (n + 1)).toNat

end

end A244516.P5198798876892401134

/-! ## A244516.P9091081422819896162

`A327051(A083061(n+1))`
-/

namespace A244516.P9091081422819896162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327051 (A083061 (n + 1)).toNat

end

end A244516.P9091081422819896162

/-!
# A244517: Number of partitions of n where the minimal multiplicity of any part is 4.

The programs for A244517, there is no canonical definition to state claims against.
-/

/-! ## A244517.P7194993708751453863

`A160974(n+1)-A160975(n+1)`
-/

namespace A244517.P7194993708751453863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160974 (n + 1) - A160975 (n + 1)

end

end A244517.P7194993708751453863

/-! ## A244517.P17223790439215728985

`A160974(n+1)-(A244518(n+1)+A160976(n+1))`
-/

namespace A244517.P17223790439215728985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160974 (n + 1) - (A244518 (n + 1) + A160976 (n + 1))

end

end A244517.P17223790439215728985

/-! ## A244517.P15903590699802753014

`A243978(∑[(char[3]+1)*(n+1)])`
-/

namespace A244517.P15903590699802753014
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0) + 1) * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243978 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A244517.P15903590699802753014

/-! ## A244517.P125120181769482860

`A243978(∑[C(2, n)+n+1])%A033505(n)`
-/

namespace A244517.P125120181769482860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 n + (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A243978 (∑ j ∈ Finset.range (n + 1), f1 j)) (A033505 n)

end

end A244517.P125120181769482860

/-! ## A244517.P851116447487712141

`A160974(n+1)-(A244518(n+1)+∑{d}[n+1, A002562(#)*A161030((n+1)/#)])`
-/

namespace A244517.P851116447487712141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160974 (n + 1) - (A244518 (n + 1) + ∑ d ∈ Nat.divisors (f1 n), A002562 d * A161030 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat)

end

end A244517.P851116447487712141

/-!
# A244518: Number of partitions of n where the minimal multiplicity of any part is 5.

The programs for A244518, there is no canonical definition to state claims against.
-/

/-! ## A244518.P11378853874058340546

`A160975(n+1)-A160976(n+1)`
-/

namespace A244518.P11378853874058340546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160975 (n + 1) - A160976 (n + 1)

end

end A244518.P11378853874058340546

/-! ## A244518.P13237265899907720166

`A160974(n+1)-A244517(n+1)-A160976(n+1)`
-/

namespace A244518.P13237265899907720166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160974 (n + 1) - A244517 (n + 1) - A160976 (n + 1)

end

end A244518.P13237265899907720166

/-! ## A244518.P15637750863833003556

`A243978(n*(n+3)/2+6)%A002212(n)`
-/

namespace A244518.P15637750863833003556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A243978 (SequenceMachineLib.roundAway ((n * (n + 3) : ℚ) / 2 + 6)).toNat) (A002212 n)

end

end A244518.P15637750863833003556

/-! ## A244518.P15103473875869927979

`A243978(A167499(n))%A000009(n)`
-/

namespace A244518.P15103473875869927979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A243978 (A167499 n).toNat) (A000009 n)

end

end A244518.P15103473875869927979

/-! ## A244518.P11373948603650740783

`A160975(n+1)-∑{d}[n+1, A002562(#)*A161030((n+1)/#)]`
-/

namespace A244518.P11373948603650740783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160975 (n + 1) - ∑ d ∈ Nat.divisors (f1 n), A002562 d * A161030 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A244518.P11373948603650740783

/-!
# A244519: Expansion of Product_{n>=1} (1 + H(x^n)) where H(x) is the g.f. of A000081.

The programs for A244519, there is no canonical definition to state claims against.
-/

/-! ## A244519.P409430612632750218

`A243283(A279551(n+1))`
-/

namespace A244519.P409430612632750218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243283 (A279551 (n + 1)).toNat

end

end A244519.P409430612632750218

/-! ## A244519.P2839106456582927104

`A385236(2*A287278(n))`
-/

namespace A244519.P2839106456582927104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385236 (2 * A287278 n).toNat

end

end A244519.P2839106456582927104

/-! ## A244519.P1803328757677697070

`A261104(∑[A182645(n+1)]-n)`
-/

namespace A244519.P1803328757677697070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182645 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)).toNat

end

end A244519.P1803328757677697070

/-! ## A244519.P6636227019729322033

`A092886(n)+A000196(A005638(n))`
-/

namespace A244519.P6636227019729322033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092886 n + A000196 (A005638 n).toNat

end

end A244519.P6636227019729322033

/-!
# A244520: a(n) = A080715(n+1) / 2.

The programs for A244520, there is no canonical definition to state claims against.
-/

/-! ## A244520.P14021927083513337142

`A080715(n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A244520.P14021927083513337142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080715 (n + 2) : ℚ) / 2

end

end A244520.P14021927083513337142

/-! ## A244520.P12249611704852209909

`Δ[A268403(1+n)/2]`
-/

namespace A244520.P12249611704852209909
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A268403 (1 + n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A244520.P12249611704852209909

/-! ## A244520.P5874467931778947845

`record[ceil(A080715(A328399(n))/2)]`
-/

namespace A244520.P5874467931778947845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A080715 (A328399 n).toNat : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244520.P5874467931778947845

/-! ## A244520.P9543746350273133916

`∑[A004525(Δ[A080715(1+n)])]`
-/

namespace A244520.P9543746350273133916
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080715 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244520.P9543746350273133916

/-! ## A244520.P3929446629076696726

`∩[A077064(n+2), A358816(n+2)]/2`
-/

namespace A244520.P3929446629076696726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077064 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358816 (n + 2)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A244520.P3929446629076696726

/-! ## A244520.P9004172033588278660

`∩[A112925(n+2), A358816(n+2)]/2`
-/

namespace A244520.P9004172033588278660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112925 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358816 (n + 2)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A244520.P9004172033588278660

/-! ## A244520.P18124041761534617820

`A000265(A080715(n+2))`
-/

namespace A244520.P18124041761534617820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A080715 (n + 2)).toNat

end

end A244520.P18124041761534617820

/-! ## A244520.P8947024052218509738

`A006530(Δ[A268403(n+1)]+4)-2`
-/

namespace A244520.P8947024052218509738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268403 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f1 (n + 1) - f1 n + 4).toNat - 2

end

end A244520.P8947024052218509738

/-! ## A244520.P17587109502166600020

`A328399(A080715(n+2)-2)`
-/

namespace A244520.P17587109502166600020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (A080715 (n + 2) - 2).toNat

end

end A244520.P17587109502166600020

/-! ## A244520.P771088517565258982

`∩[A007674(n+2), A358816(n+2)]/2`
-/

namespace A244520.P771088517565258982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007674 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358816 (n + 2)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A244520.P771088517565258982

/-! ## A244520.P12150786941653417639

`∩[A081083(n+2), A358816(n+2)]/2`
-/

namespace A244520.P12150786941653417639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081083 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358816 (n + 2)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A244520.P12150786941653417639

/-! ## A244520.P10503915073719945394

`∩[A344314(n+2), A358816(n+2)]/2`
-/

namespace A244520.P10503915073719945394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344314 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358816 (n + 2)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A244520.P10503915073719945394

/-! ## A244520.P5062728131565470699

`∩[A358816(n+2), A358817(n+2)]/2`
-/

namespace A244520.P5062728131565470699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358816 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358817 (n + 2)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A244520.P5062728131565470699

/-! ## A244520.P17614916836213517045

`∩[A344312(n+2), A358816(n+2)]/2`
-/

namespace A244520.P17614916836213517045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344312 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358816 (n + 2)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A244520.P17614916836213517045

/-! ## A244520.P16824080387053408121

`∩[A089269(n+2), A358816(n+2)]/2`
-/

namespace A244520.P16824080387053408121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089269 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358816 (n + 2)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A244520.P16824080387053408121

/-! ## A244520.P17303007047054779884

`∩[A034044(n+2), A358816(n+2)]/2`
-/

namespace A244520.P17303007047054779884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034044 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358816 (n + 2)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A244520.P17303007047054779884

/-!
# A244521: Number of pseudo-square parallelogram (psp) polyominoes by semiperimeter.

The programs for A244521, there is no canonical definition to state claims against.
-/

/-! ## A244521.P14096298299387809911

`A172471(A150113(n))`
-/

namespace A244521.P14096298299387809911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A150113 n).toNat

end

end A244521.P14096298299387809911

/-! ## A244521.P10638296229211701079

`A276581(A149040(n)+n)`
-/

namespace A244521.P10638296229211701079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276581 (A149040 n + (n : ℤ)).toNat

end

end A244521.P10638296229211701079

/-! ## A244521.P7144300802581867760

`A000267(floor(A150113(n)/2))`
-/

namespace A244521.P7144300802581867760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 ⌊(A150113 n : ℚ) / 2⌋.toNat

end

end A244521.P7144300802581867760

/-! ## A244521.P5103011726776434298

`A094536(n)+A053879(A019308(n))`
-/

namespace A244521.P5103011726776434298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094536 n + A053879 (A019308 n).toNat

end

end A244521.P5103011726776434298

/-!
# A244522: Number of simple involutions of length n.

The programs for A244522, there is no canonical definition to state claims against.
-/

/-! ## A244522.P12357340681111744103

`and(A001318(A380948(n+3)), A383828(n))`
-/

namespace A244522.P12357340681111744103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001318 (A380948 (n + 3)).toNat) (A383828 n)

end

end A244522.P12357340681111744103

/-! ## A244522.P8884271552752661328

`A321099(n)*A321102(A321152(2*(n+2)))`
-/

namespace A244522.P8884271552752661328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321099 n * A321102 (A321152 (2 * (n + 2))).toNat

end

end A244522.P8884271552752661328

/-! ## A244522.P5672063900996134343

`A333379(3*n+2)%A215406(A179512(n+1))`
-/

namespace A244522.P5672063900996134343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A333379 (3 * n + 2)) (A215406 (A179512 (n + 1)).toNat)

end

end A244522.P5672063900996134343

/-!
# A244523: Irregular triangle read by rows: T(n,k) is the number of identity trees with n nodes and maximal branching factor k.

The programs for A244523, there is no canonical definition to state claims against.
-/

/-! ## A244523.P1165647215552541381

`A386891(n*a(n-1))` with `a(0)=1`
-/

namespace A244523.P1165647215552541381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A386891 ((n : ℤ) * a (n - 1)).toNat

end

end A244523.P1165647215552541381

/-! ## A244523.P17481124735272423939

`A005136(A317327(n))`
-/

namespace A244523.P17481124735272423939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005136 (A317327 n).toNat

end

end A244523.P17481124735272423939

/-! ## A244523.P17612401643692937318

`A039980(A098886(n+1))`
-/

namespace A244523.P17612401643692937318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039980 (A098886 (n + 1)).toNat

end

end A244523.P17612401643692937318

/-! ## A244523.P11425313676450264621

`A086072(A251691(n+1))`
-/

namespace A244523.P11425313676450264621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086072 (A251691 (n + 1)).toNat

end

end A244523.P11425313676450264621

/-! ## A244523.P5136950691408304271

`A131962(A259966(n+1))`
-/

namespace A244523.P5136950691408304271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131962 (A259966 (n + 1)).toNat

end

end A244523.P5136950691408304271

/-!
# A244524: Number of pairs (f,g) of commuting maps {0,..,n-1}->{0,..,n-1} with 0 <= f(k), g(k) <= k.

The programs for A244524, there is no canonical definition to state claims against.
-/

/-! ## A244524.P5967732835760440274

`A006370(∏[3*n+1]/(3*n+1)+n!*ceil(2^(n-1)))`
-/

namespace A244524.P5967732835760440274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (3 * n + 1 : ℚ) + ((Nat.factorial n : ℤ) * ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℚ))).toNat

end

end A244524.P5967732835760440274

/-!
# A244525: Expansion of f(-x^1, -x^7) in powers of x where f(, ) is Ramanujan's general theta function.

The programs for A244525, the canonical program `A244525.P10571466511866612896` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244525 has offset 0).

The definition of A244525 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244525.P10571466511866612896

`(-1)^n*A214263(n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A244525

/-- `(-1)^n*A214263(n)` -/
def P10571466511866612896.Spec : Prop :=
  ∀ n, P10571466511866612896.a n = A244525 n

theorem P10571466511866612896.correct : P10571466511866612896.Spec := by
  intro n
  simp only [A244525]

end A244525

/-! ## A244525.P13904010612716586586

`A010052(16*n+9)*(-1)^n`
-/

namespace A244525.P13904010612716586586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (16 * n + 9) * (-1) ^ n

end

end A244525.P13904010612716586586

namespace A244525

/-- `A010052(16*n+9)*(-1)^n` -/
def P13904010612716586586.Spec : Prop :=
  ∀ n, P13904010612716586586.a n = A244525 n

end A244525

/-! ## A244525.P1870823648831170972

`(-C(4, col(2*n+1)+4))^n`
-/

namespace A244525.P1870823648831170972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-(Nat.choose 4 (SequenceMachineLib.triCol (2 * n + 1) + 4) : ℤ)) ^ n

end

end A244525.P1870823648831170972

namespace A244525

/-- `(-C(4, col(2*n+1)+4))^n` -/
def P1870823648831170972.Spec : Prop :=
  ∀ n, P1870823648831170972.a n = A244525 n

end A244525

/-! ## A244525.P17609540395739755298

`(-1)^n*char[∑[n*gcd(3, n%2)]]`
-/

namespace A244525.P17609540395739755298
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.gcd 3 (n % 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A244525.P17609540395739755298

namespace A244525

/-- `(-1)^n*char[∑[n*gcd(3, n%2)]]` -/
def P17609540395739755298.Spec : Prop :=
  ∀ n, P17609540395739755298.a n = A244525 n

end A244525

/-! ## A244525.P17452311888792482804

`(-1)^n*char[A074377(n)]`
-/

namespace A244525.P17452311888792482804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074377 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A244525.P17452311888792482804

namespace A244525

/-- `(-1)^n*char[A074377(n)]` -/
def P17452311888792482804.Spec : Prop :=
  ∀ n, P17452311888792482804.a n = A244525 n

end A244525

/-! ## A244525.P14444717414195633306

`xor(n, A023531(2*n))-n`
-/

namespace A244525.P14444717414195633306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A023531 (2 * n)) - (n : ℤ)

end

end A244525.P14444717414195633306

namespace A244525

/-- `xor(n, A023531(2*n))-n` -/
def P14444717414195633306.Spec : Prop :=
  ∀ n, P14444717414195633306.a n = A244525 n

end A244525

/-! ## A244525.P14266996608294835626

`(-A073423(2*n+1))^n`
-/

namespace A244525.P14266996608294835626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-A073423 (2 * n + 1)) ^ n

end

end A244525.P14266996608294835626

namespace A244525

/-- `(-A073423(2*n+1))^n` -/
def P14266996608294835626.Spec : Prop :=
  ∀ n, P14266996608294835626.a n = A244525 n

end A244525

/-! ## A244525.P15626835105647653483

`A023531(2*n)*A033999(n)`
-/

namespace A244525.P15626835105647653483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 (2 * n) * A033999 n

end

end A244525.P15626835105647653483

namespace A244525

/-- `A023531(2*n)*A033999(n)` -/
def P15626835105647653483.Spec : Prop :=
  ∀ n, P15626835105647653483.a n = A244525 n

/-- Found by the tactic `unfold_references`. -/
theorem P15626835105647653483.correct : P15626835105647653483.Spec := by
  sequence_tactic Tactics.unfold_references [A244525] [A244525.P15626835105647653483.a, A244525.P10571466511866612896.a] [A023531, A023531.P13036811505051547859.a, A033999, A033999.P17703899380244199787.a, A214263, A214263.P14358253122449274088.a, A010054, A010054.P18347828677204923252.a, A005369, A005369.P10796159359873341658.a] {features := ["sqrt"]}

end A244525

/-! ## A244525.P2163048658535152269

`A033999(n)*A073423(2*n+1)`
-/

namespace A244525.P2163048658535152269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A073423 (2 * n + 1)

end

end A244525.P2163048658535152269

namespace A244525

/-- `A033999(n)*A073423(2*n+1)` -/
def P2163048658535152269.Spec : Prop :=
  ∀ n, P2163048658535152269.a n = A244525 n

end A244525

/-! ## A244525.P7608481061947739898

`A000035(A246863(n)+A000035(n))-A000035(n)`
-/

namespace A244525.P7608481061947739898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A246863 n + A000035 n).toNat - A000035 n

end

end A244525.P7608481061947739898

namespace A244525

/-- `A000035(A246863(n)+A000035(n))-A000035(n)` -/
def P7608481061947739898.Spec : Prop :=
  ∀ n, P7608481061947739898.a n = A244525 n

end A244525

/-! ## A244525.P13297300090799374400

`A000035(A246863(n)+n)-A000035(n)`
-/

namespace A244525.P13297300090799374400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A246863 n + (n : ℤ)).toNat - A000035 n

end

end A244525.P13297300090799374400

namespace A244525

/-- `A000035(A246863(n)+n)-A000035(n)` -/
def P13297300090799374400.Spec : Prop :=
  ∀ n, P13297300090799374400.a n = A244525 n

end A244525

/-! ## A244525.P3473643063356717604

`xor(n, A073424(2*n+1))-n`
-/

namespace A244525.P3473643063356717604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A073424 (2 * n + 1)) - (n : ℤ)

end

end A244525.P3473643063356717604

namespace A244525

/-- `xor(n, A073424(2*n+1))-n` -/
def P3473643063356717604.Spec : Prop :=
  ∀ n, P3473643063356717604.a n = A244525 n

end A244525

/-! ## A244525.P9178575081329846622

`A143433(A123663(n+1))`
-/

namespace A244525.P9178575081329846622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143433 (A123663 (n + 1)).toNat

end

end A244525.P9178575081329846622

namespace A244525

/-- `A143433(A123663(n+1))` -/
def P9178575081329846622.Spec : Prop :=
  ∀ n, P9178575081329846622.a n = A244525 n

end A244525

/-! ## A244525.P739780322878384137

`A143434(Δ[n²])`
-/

namespace A244525.P739780322878384137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143434 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A244525.P739780322878384137

namespace A244525

/-- `A143434(Δ[n²])` -/
def P739780322878384137.Spec : Prop :=
  ∀ n, P739780322878384137.a n = A244525 n

end A244525

/-! ## A244525.P1633186797807271556

`A106459(Δ[n²])^n`
-/

namespace A244525.P1633186797807271556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106459 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat ^ n

end

end A244525.P1633186797807271556

namespace A244525

/-- `A106459(Δ[n²])^n` -/
def P1633186797807271556.Spec : Prop :=
  ∀ n, P1633186797807271556.a n = A244525 n

end A244525

/-! ## A244525.P7646744725960249088

`-A143433(2*n+1)`
-/

namespace A244525.P7646744725960249088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A143433 (2 * n + 1)

end

end A244525.P7646744725960249088

namespace A244525

/-- `-A143433(2*n+1)` -/
def P7646744725960249088.Spec : Prop :=
  ∀ n, P7646744725960249088.a n = A244525 n

end A244525

/-! ## A244525.P13089637836747818300

`xor(n, A010054(2*n+1))-n`
-/

namespace A244525.P13089637836747818300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A010054 (2 * n + 1)) - (n : ℤ)

end

end A244525.P13089637836747818300

namespace A244525

/-- `xor(n, A010054(2*n+1))-n` -/
def P13089637836747818300.Spec : Prop :=
  ∀ n, P13089637836747818300.a n = A244525 n

end A244525

/-! ## A244525.P4027932636346624992

`(floor(atan(A110813(2*n)))-1)^n`
-/

namespace A244525.P4027932636346624992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊Real.arctan (A110813 (2 * n) : ℝ)⌋ - 1) ^ n

end

end A244525.P4027932636346624992

namespace A244525

/-- `(floor(atan(A110813(2*n)))-1)^n` -/
def P4027932636346624992.Spec : Prop :=
  ∀ n, P4027932636346624992.a n = A244525 n

end A244525

/-! ## A244525.P17446959692424888624

`A010054(2*n+1)*A033999(n)`
-/

namespace A244525.P17446959692424888624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (2 * n + 1) * A033999 n

end

end A244525.P17446959692424888624

namespace A244525

/-- `A010054(2*n+1)*A033999(n)` -/
def P17446959692424888624.Spec : Prop :=
  ∀ n, P17446959692424888624.a n = A244525 n

/-- Found by the tactic `unfold_references`. -/
theorem P17446959692424888624.correct : P17446959692424888624.Spec := by
  sequence_tactic Tactics.unfold_references [A244525] [A244525.P17446959692424888624.a, A244525.P10571466511866612896.a] [A010054, A010054.P18347828677204923252.a, A033999, A033999.P17703899380244199787.a, A214263, A214263.P14358253122449274088.a, A005369, A005369.P10796159359873341658.a] {features := ["sqrt"]}

end A244525

/-! ## A244525.P17314557217640778177

`A101455(A010054(2*n+1)+2*n)`
-/

namespace A244525.P17314557217640778177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101455 (A010054 (2 * n + 1) + (2 * n : ℤ)).toNat

end

end A244525.P17314557217640778177

namespace A244525

/-- `A101455(A010054(2*n+1)+2*n)` -/
def P17314557217640778177.Spec : Prop :=
  ∀ n, P17314557217640778177.a n = A244525 n

end A244525

/-!
# A244526: Expansion of f(-x^3, -x^5)^2 in powers of x where f() is Ramanujan's two-variable theta function.

The programs for A244526, the canonical program `A244526.P12997096799988690478` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244526 has offset 0).

The definition of A244526 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244526.P10647926647346283485

`A244560(9*n)`
-/

namespace A244526.P10647926647346283485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244560 (9 * n)

end

end A244526.P10647926647346283485

namespace A244526

/-- `A244560(9*n)` -/
def P10647926647346283485.Spec : Prop :=
  ∀ n, P10647926647346283485.a n = A244526 n

end A244526

/-! ## A244526.P12997096799988690478

`∑{#}[n, A244465(#)*A244465(n-#)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A244526

/-- `∑{#}[n, A244465(#)*A244465(n-#)]` -/
def P12997096799988690478.Spec : Prop :=
  ∀ n, P12997096799988690478.a n = A244526 n

theorem P12997096799988690478.correct : P12997096799988690478.Spec := by
  intro n
  simp only [A244526]

end A244526

/-!
# A244527: Bisection of A030190 or of A030302.

The programs for A244527, there is no canonical definition to state claims against.
-/

/-! ## A244527.P8133894001806738068

`floor(sqrt(A319954(2*n)))`
-/

namespace A244527.P8133894001806738068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A319954 (2 * n))

end

end A244527.P8133894001806738068

/-! ## A244527.P9696392257490902800

`ceil(A319954(n+n)/9)`
-/

namespace A244527.P9696392257490902800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A319954 (n + n) : ℚ) / 9⌉

end

end A244527.P9696392257490902800

/-! ## A244527.P135127890072309515

`A057427(A000005(n+2)*A319954(2*n))`
-/

namespace A244527.P135127890072309515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A000005 (n + 2) * A319954 (2 * n)).toNat

end

end A244527.P135127890072309515

/-! ## A244527.P16523858946800989763

`char[fp[A356294(2*n+1)]]`
-/

namespace A244527.P16523858946800989763
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356294 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A244527.P16523858946800989763

/-! ## A244527.P5587809685087173439

`A030190(Δ[n²])`
-/

namespace A244527.P5587809685087173439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030190 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A244527.P5587809685087173439

/-! ## A244527.P13751308467188085972

`A030302(Δ[n²])`
-/

namespace A244527.P13751308467188085972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030302 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A244527.P13751308467188085972

/-! ## A244527.P10240180724794416320

`1-A030315(Δ[n²])`
-/

namespace A244527.P10240180724794416320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A030315 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A244527.P10240180724794416320

/-! ## A244527.P16657313996721987862

`A382115(2*n+1)%2`
-/

namespace A244527.P16657313996721987862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A382115 (2 * n + 1)) 2

end

end A244527.P16657313996721987862

/-! ## A244527.P3404072817442607485

`A054633(2*n+1)-A054633(2*n)`
-/

namespace A244527.P3404072817442607485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054633 (2 * n + 1) - A054633 (2 * n)

end

end A244527.P3404072817442607485

/-! ## A244527.P18054951312692853015

`A055143(2*n+1)%2`
-/

namespace A244527.P18054951312692853015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055143 (2 * n + 1)) 2

end

end A244527.P18054951312692853015

/-!
# A244528: Bisection of A030190 or of A030302.

The programs for A244528, there is no canonical definition to state claims against.
-/

/-! ## A244528.P14160218190981127407

`floor(sqrt(A319954(2*n+1)))`
-/

namespace A244528.P14160218190981127407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A319954 (2 * n + 1))

end

end A244528.P14160218190981127407

/-! ## A244528.P15157218375073590218

`A057427(A000005(n+2)*A319954(2*n+1))`
-/

namespace A244528.P15157218375073590218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A000005 (n + 2) * A319954 (2 * n + 1)).toNat

end

end A244528.P15157218375073590218

/-! ## A244528.P14309869165983102222

`A030190(2*(1+n))`
-/

namespace A244528.P14309869165983102222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030190 (2 * (1 + n))

end

end A244528.P14309869165983102222

/-! ## A244528.P7848718783709077658

`A030302(2*(1+n))`
-/

namespace A244528.P7848718783709077658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030302 (2 * (1 + n))

end

end A244528.P7848718783709077658

/-! ## A244528.P7036062009747803563

`A382115(2*(n+1))%2`
-/

namespace A244528.P7036062009747803563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A382115 (2 * (n + 1))) 2

end

end A244528.P7036062009747803563

/-! ## A244528.P15445221112220085906

`A054633(2*(n+1))-A054633(2*n+1)`
-/

namespace A244528.P15445221112220085906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054633 (2 * (n + 1)) - A054633 (2 * n + 1)

end

end A244528.P15445221112220085906

/-! ## A244528.P13971293066902133105

`1-A030315(2*(n+1))`
-/

namespace A244528.P13971293066902133105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A030315 (2 * (n + 1))

end

end A244528.P13971293066902133105

/-! ## A244528.P3765881973852803480

`xor(1, A030315(2*n+2))`
-/

namespace A244528.P3765881973852803480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A030315 (2 * n + 2))

end

end A244528.P3765881973852803480

/-! ## A244528.P8553585338692932929

`Δ[n-∑[A030315(2*n)]]`
-/

namespace A244528.P8553585338692932929
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030315 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A244528.P8553585338692932929

/-! ## A244528.P12171245519631967710

`A030315(A030315(2*n)+Δ[A030315(2*n)])`
-/

namespace A244528.P12171245519631967710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030315 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030315 (A030315 (2 * n) + (f1 (n + 1) - f1 n)).toNat

end

end A244528.P12171245519631967710

/-! ## A244528.P70483168950762563

`and(1, A055143(2*(n+1)))`
-/

namespace A244528.P70483168950762563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A055143 (2 * (n + 1)))

end

end A244528.P70483168950762563

/-! ## A244528.P12476373298816975416

`A055143(2*(n+1))-2*A055143(2*n+1)`
-/

namespace A244528.P12476373298816975416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055143 (2 * (n + 1)) - 2 * A055143 (2 * n + 1)

end

end A244528.P12476373298816975416

/-! ## A244528.P17314709795917441100

`A091422(n+1)%2`
-/

namespace A244528.P17314709795917441100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091422 (n + 1)) 2

end

end A244528.P17314709795917441100

/-! ## A244528.P15625235391614387945

`and(1, A091422(A000027(n+1)))`
-/

namespace A244528.P15625235391614387945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A091422 (A000027 (n + 1)).toNat)

end

end A244528.P15625235391614387945

/-! ## A244528.P11117370062296287133

`and(A000322(n), A091422(n+1))`
-/

namespace A244528.P11117370062296287133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000322 n) (A091422 (n + 1))

end

end A244528.P11117370062296287133

/-! ## A244528.P966448713899178894

`and(A000328(n), A091422(n+1))`
-/

namespace A244528.P966448713899178894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000328 n) (A091422 (n + 1))

end

end A244528.P966448713899178894

/-! ## A244528.P13694955774806760237

`and(A001513(n), A091422(n+1))`
-/

namespace A244528.P13694955774806760237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001513 n) (A091422 (n + 1))

end

end A244528.P13694955774806760237

/-! ## A244528.P4305854762327210288

`and(A001535(n), A091422(n+1))`
-/

namespace A244528.P4305854762327210288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001535 n) (A091422 (n + 1))

end

end A244528.P4305854762327210288

/-! ## A244528.P15919727259894350296

`and(A001546(n), A091422(n+1))`
-/

namespace A244528.P15919727259894350296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001546 n) (A091422 (n + 1))

end

end A244528.P15919727259894350296

/-! ## A244528.P2141945053111955204

`and(A001844(n), A091422(n+1))`
-/

namespace A244528.P2141945053111955204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001844 n) (A091422 (n + 1))

end

end A244528.P2141945053111955204

/-!
# A244529: Prime numbers whose decimal expansion contains no repeated digits or zeros, whose digits cannot be rearranged to form another prime number.

The programs for A244529, there is no canonical definition to state claims against.
-/

/-! ## A244529.P8584682923899687138

`filter[A360040(n+1), A168046(#)]`
-/

namespace A244529.P8584682923899687138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A244529.P8584682923899687138

/-! ## A244529.P14027774895251703235

`filter[A360041(n+1), A168046(#)]`
-/

namespace A244529.P14027774895251703235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360041 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A244529.P14027774895251703235

/-! ## A244529.P287420544669184100

`filter[A360040(n+1), A209929(#)]`
-/

namespace A244529.P287420544669184100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A209929 (f1 j).toNat = 1) n)

end

end A244529.P287420544669184100

/-! ## A244529.P6417853374770481563

`filter[A360041(n+1), A209929(#)]`
-/

namespace A244529.P6417853374770481563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360041 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A209929 (f1 j).toNat = 1) n)

end

end A244529.P6417853374770481563

/-! ## A244529.P11229043059393285865

`∩[A038618(n+1), A360040(n+1)]`
-/

namespace A244529.P11229043059393285865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038618 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244529.P11229043059393285865

/-!
# A244530: Number T(n,k) of ordered unlabeled rooted trees with n nodes such that the minimal outdegree of inner nodes equals k; triangle T(n,k), n>=1, 0<=k<=n-1, read by rows.

The programs for A244530, there is no canonical definition to state claims against.
-/

/-! ## A244530.P18081630539471103212

`A271424(n)-A122365(A283666(n+1))`
-/

namespace A244530.P18081630539471103212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271424 n - A122365 (A283666 (n + 1)).toNat

end

end A244530.P18081630539471103212

/-! ## A244530.P9259821126761672867

`A271424(n)-A271424(A283666(n+1)!)`
-/

namespace A244530.P9259821126761672867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271424 n - A271424 (Nat.factorial (A283666 (n + 1)).toNat)

end

end A244530.P9259821126761672867

/-! ## A244530.P13840417525352521018

`A319951(A238123(n)²)`
-/

namespace A244530.P13840417525352521018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319951 (A238123 n ^ 2).toNat

end

end A244530.P13840417525352521018

/-! ## A244530.P1188877253046799602

`A131625(A238123(n)+1)`
-/

namespace A244530.P1188877253046799602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131625 (A238123 n + 1).toNat

end

end A244530.P1188877253046799602

/-! ## A244530.P16340144683986362305

`A271424(n)-A082784(A066722(n+1))`
-/

namespace A244530.P16340144683986362305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271424 n - A082784 (A066722 (n + 1)).toNat

end

end A244530.P16340144683986362305

/-!
# A244531: Number of ordered unlabeled rooted trees with n nodes such that the minimal outdegree of inner nodes equals 2.

The programs for A244531, there is no canonical definition to state claims against.
-/

/-! ## A244531.P4228100756161863274

`A005043(n+2)-A114997(n+2)`
-/

namespace A244531.P4228100756161863274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005043 (n + 2) - A114997 (n + 2)

end

end A244531.P4228100756161863274

/-! ## A244531.P11078845450915656279

`A244530(∑[n+2]+4)`
-/

namespace A244531.P11078845450915656279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244530 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A244531.P11078845450915656279

/-!
# A244532: Number of ordered unlabeled rooted trees with n nodes such that the minimal outdegree of inner nodes equals 3.

The programs for A244532, there is no canonical definition to state claims against.
-/

/-! ## A244532.P3013475868276548703

`A114997(n+3)-A215341(n+3)`
-/

namespace A244532.P3013475868276548703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114997 (n + 3) - A215341 (n + 3)

end

end A244532.P3013475868276548703

/-! ## A244532.P9046787758865164992

`A244530(A052905(n)+9)`
-/

namespace A244532.P9046787758865164992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244530 (A052905 n + 9).toNat

end

end A244532.P9046787758865164992

/-!
# A244533: Number of ordered unlabeled rooted trees with n nodes such that the minimal outdegree of inner nodes equals 4.

The programs for A244533, there is no canonical definition to state claims against.
-/

/-! ## A244533.P13604636665595750916

`A244530(A167499(n+3))`
-/

namespace A244533.P13604636665595750916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244530 (A167499 (n + 3)).toNat

end

end A244533.P13604636665595750916

/-!
# A244534: Number of ordered unlabeled rooted trees with n nodes such that the minimal outdegree of inner nodes equals 5.

The programs for A244534, there is no canonical definition to state claims against.
-/

/-! ## A244534.P15816033594527099320

`A244530(A166136(n+4))`
-/

namespace A244534.P15816033594527099320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244530 (A166136 (n + 4)).toNat

end

end A244534.P15816033594527099320

/-!
# A244535: Number of ordered unlabeled rooted trees with n nodes such that the minimal outdegree of inner nodes equals 6.

The programs for A244535, there is no canonical definition to state claims against.
-/

/-! ## A244535.P4648475534109273644

`A244530(A167487(n+5))`
-/

namespace A244535.P4648475534109273644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244530 (A167487 (n + 5)).toNat

end

end A244535.P4648475534109273644

/-!
# A244536: Number of ordered unlabeled rooted trees with n nodes such that the minimal outdegree of inner nodes equals 7.

The programs for A244536, there is no canonical definition to state claims against.
-/

/-! ## A244536.P16920643139473678637

`A244530(A167499(n+6)+3)`
-/

namespace A244536.P16920643139473678637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244530 (A167499 (n + 6) + 3).toNat

end

end A244536.P16920643139473678637

/-!
# A244537: Number of ordered unlabeled rooted trees with n nodes such that the minimal outdegree of inner nodes equals 8.

The programs for A244537, there is no canonical definition to state claims against.
-/

/-! ## A244537.P17498487378972994024

`A244530(A133263(n+8)+7)`
-/

namespace A244537.P17498487378972994024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244530 (A133263 (n + 8) + 7).toNat

end

end A244537.P17498487378972994024

/-!
# A244538: Number of ordered unlabeled rooted trees with n nodes such that the minimal outdegree of inner nodes equals 9.

The programs for A244538, there is no canonical definition to state claims against.
-/

/-! ## A244538.P1575240551004851692

`A244530(A133263(n+9)+8)`
-/

namespace A244538.P1575240551004851692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244530 (A133263 (n + 9) + 8).toNat

end

end A244538.P1575240551004851692

/-!
# A244539: Number of ordered unlabeled rooted trees with n nodes such that the minimal outdegree of inner nodes equals 10.

The programs for A244539, there is no canonical definition to state claims against.
-/

/-! ## A244539.P9842452357818195772

`A244530(A161680(n+11)+11)`
-/

namespace A244539.P9842452357818195772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244530 (A161680 (n + 11) + 11).toNat

end

end A244539.P9842452357818195772

/-!
# A244540: Expansion of phi(q) * (phi(q) + phi(q^2)) / 2 in powers of q where phi() is a Ramanujan theta function.

The programs for A244540, there is no canonical definition to state claims against.
-/

/-! ## A244540.P15870995129152826925

`(A004018(n)+A033715(n))/2`
-/

namespace A244540.P15870995129152826925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004018 n + A033715 n : ℚ) / 2

end

end A244540.P15870995129152826925

/-! ## A244540.P4637578980909109406

`A244543(2*n)`
-/

namespace A244540.P4637578980909109406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244543 (2 * n)

end

end A244540.P4637578980909109406

/-! ## A244540.P6203554223824768839

`A004526(A033715(n)+A004018(n))`
-/

namespace A244540.P6203554223824768839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A033715 n + A004018 n).toNat

end

end A244540.P6203554223824768839

/-! ## A244540.P18216392658257688314

`A004524(A033715(n)+A004018(n)+1)`
-/

namespace A244540.P18216392658257688314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A033715 n + A004018 n + 1).toNat

end

end A244540.P18216392658257688314

/-! ## A244540.P18116803076289155887

`A025480(A033715(n)+A033999(n)*A104794(n))`
-/

namespace A244540.P18116803076289155887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A033715 n + A033999 n * A104794 n).toNat

end

end A244540.P18116803076289155887

/-! ## A244540.P15083089545831972805

`A110654(A033715(n)+A033999(n)*A104794(n))`
-/

namespace A244540.P15083089545831972805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A033715 n + A033999 n * A104794 n).toNat

end

end A244540.P15083089545831972805

/-! ## A244540.P13991482230764422704

`A244544(2*n)`
-/

namespace A244540.P13991482230764422704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244544 (2 * n)

end

end A244540.P13991482230764422704

/-! ## A244540.P17957063995696864706

`A025480(A033715(n)+A104794(2*n))`
-/

namespace A244540.P17957063995696864706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A033715 n + A104794 (2 * n)).toNat

end

end A244540.P17957063995696864706

/-! ## A244540.P5273997959469843410

`A110654(A033715(n)+A104794(2*n))`
-/

namespace A244540.P5273997959469843410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A033715 n + A104794 (2 * n)).toNat

end

end A244540.P5273997959469843410

/-!
# A244541: Numbers n such that n +/ - the product of digits of n are both palindromes.

The programs for A244541, there is no canonical definition to state claims against.
-/

/-! ## A244541.P6627878856046632557

`∩[A229546(n+1), A229547(n+2)]`
-/

namespace A244541.P6627878856046632557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229546 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229547 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244541.P6627878856046632557

/-! ## A244541.P1066734439700812060

`∪[A244542(n+1), A244547(n+1)]`
-/

namespace A244541.P1066734439700812060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A244541.P1066734439700812060

/-!
# A244542: Palindromes n such that n +/ - the product of digits of n are both palindromes.

The programs for A244542, there is no canonical definition to state claims against.
-/

/-! ## A244542.P8008911498935219422

`record[A055483(A244541(n+1))]`
-/

namespace A244542.P8008911498935219422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055483 (A244541 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244542.P8008911498935219422

/-! ## A244542.P6901836184146694428

`∩[A085429(n), A244541(n+1)]`
-/

namespace A244542.P6901836184146694428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085429 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244541 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244542.P6901836184146694428

/-! ## A244542.P4157314645858815506

`∩[A002113(n+1), A244541(n+1)]`
-/

namespace A244542.P4157314645858815506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244541 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244542.P4157314645858815506

/-! ## A244542.P14832046045899014738

`∩[A061379(n+1), A244541(n+1)]`
-/

namespace A244542.P14832046045899014738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061379 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244541 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244542.P14832046045899014738

/-! ## A244542.P17341293561952768825

`∩[A061917(n+1), A244541(n+1)]`
-/

namespace A244542.P17341293561952768825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244541 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244542.P17341293561952768825

/-!
# A244543: Expansion of phi(q^2) * (phi(q) + phi(q^2)) / 2 in powers of q where phi() is a Ramanujan theta function.

The programs for A244543, there is no canonical definition to state claims against.
-/

/-! ## A244543.P4828183624541118402

`2*A244544(n)-A244540(n)`
-/

namespace A244543.P4828183624541118402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A244544 n - A244540 n

end

end A244543.P4828183624541118402

/-! ## A244543.P8791430080572978508

`A005843(A244544(n))-A244540(n)`
-/

namespace A244543.P8791430080572978508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A244544 n).toNat - A244540 n

end

end A244543.P8791430080572978508

/-! ## A244543.P5271784499188832707

`A244540(n)-A000035(n)*A004531(n)`
-/

namespace A244543.P5271784499188832707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244540 n - A000035 n * A004531 n

end

end A244543.P5271784499188832707

/-! ## A244543.P11689209313204693198

`2*A244544(n)-A244544(2*n)`
-/

namespace A244543.P11689209313204693198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A244544 n - A244544 (2 * n)

end

end A244543.P11689209313204693198

/-! ## A244543.P14865637790058269698

`A005843(A244544(n))-A244544(2*n)`
-/

namespace A244543.P14865637790058269698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A244544 n).toNat - A244544 (2 * n)

end

end A244543.P14865637790058269698

/-!
# A244544: Expansion of (phi(q) + phi(q^2))^2 / 4 in powers of q where phi() is a Ramanujan theta function.

The programs for A244544, there is no canonical definition to state claims against.
-/

/-! ## A244544.P6962976497760608011

`(A244543(n)+A244540(n))/2`
-/

namespace A244544.P6962976497760608011
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244543 n + A244540 n : ℚ) / 2

end

end A244544.P6962976497760608011

/-! ## A244544.P16337203321543650733

`A004525(A244543(n)+A244540(n))`
-/

namespace A244544.P16337203321543650733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A244543 n + A244540 n).toNat

end

end A244544.P16337203321543650733

/-! ## A244544.P11892699753036715065

`A004526(A244543(n)+A244540(n))`
-/

namespace A244544.P11892699753036715065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A244543 n + A244540 n).toNat

end

end A244544.P11892699753036715065

/-! ## A244544.P13460413882839693545

`A110654(A244543(n)+A244540(n))`
-/

namespace A244544.P13460413882839693545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A244543 n + A244540 n).toNat

end

end A244544.P13460413882839693545

/-! ## A244544.P3910052645116347098

`A028242(A244540(n)+A244543(n)+1)`
-/

namespace A244544.P3910052645116347098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A244540 n + (A244543 n + 1)).toNat

end

end A244544.P3910052645116347098

/-! ## A244544.P15045745831524192318

`A244540(n)-A004526(A244540(n)-A244543(n))`
-/

namespace A244544.P15045745831524192318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244540 n - A004526 (A244540 n - A244543 n).toNat

end

end A244544.P15045745831524192318

/-! ## A244544.P5088597069055307821

`(A244543(A109043(n))+A244543(n))/2`
-/

namespace A244544.P5088597069055307821
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244543 (A109043 n).toNat + A244543 n : ℚ) / 2

end

end A244544.P5088597069055307821

/-! ## A244544.P8559670729139926710

`A078898(A244543(2*n)+A244543(n))`
-/

namespace A244544.P8559670729139926710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A244543 (2 * n) + A244543 n).toNat

end

end A244544.P8559670729139926710

/-! ## A244544.P8119439182415843039

`∑{#}[n, A093709(#)*A093709(n-#)]`
-/

namespace A244544.P8119439182415843039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A093709 k * A093709 (n - k)

end

end A244544.P8119439182415843039

/-!
# A244547: Numbers k with nonzero digits such that k +/ - the product of digits of k are both palindromes.

The programs for A244547, there is no canonical definition to state claims against.
-/

/-! ## A244547.P5385234495669069433

`filter[A244541(n+1), A209929(#)]`
-/

namespace A244547.P5385234495669069433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A209929 (f1 j).toNat = 1) n)

end

end A244547.P5385234495669069433

/-! ## A244547.P12303796756642475416

`∩[A214678(n+1), A244541(n+1)]`
-/

namespace A244547.P12303796756642475416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214678 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244541 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244547.P12303796756642475416

/-! ## A244547.P4712897504386056628

`filter[A244541(n+1), A168046(#)]`
-/

namespace A244547.P4712897504386056628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A244547.P4712897504386056628

/-! ## A244547.P405448450522776136

`∩[A062998(n+1), A244541(n+1)]`
-/

namespace A244547.P405448450522776136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244541 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244547.P405448450522776136

/-!
# A244548: Palindromes n with nonzero digits such that n +/ - the product of digits of n are both palindromes.

The programs for A244548, there is no canonical definition to state claims against.
-/

/-! ## A244548.P7537575172744444737

`∩[A114341(n+1), A229761(n+1)]`
-/

namespace A244548.P7537575172744444737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114341 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229761 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244548.P7537575172744444737

/-! ## A244548.P4925810991351374005

`∩[A056525(n+1), A244547(n+1)]`
-/

namespace A244548.P4925810991351374005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056525 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244548.P4925810991351374005

/-! ## A244548.P9470555604455295327

`∩[A114341(n+1), A244547(n+1)]`
-/

namespace A244548.P9470555604455295327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114341 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244548.P9470555604455295327

/-! ## A244548.P2971919393183185010

`∩[A229761(n+1), A244547(n+1)]`
-/

namespace A244548.P2971919393183185010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229761 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244547 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244548.P2971919393183185010

/-! ## A244548.P12844006150391527669

`record[A055483(A244547(n+1))]`
-/

namespace A244548.P12844006150391527669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055483 (A244547 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244548.P12844006150391527669

/-!
# A244551: Numbers k such that k +- (sum of digits of k) are both palindromes.

The programs for A244551, there is no canonical definition to state claims against.
-/

/-! ## A244551.P17487214645618341077

`∩[A229545(n+1), A229621(n+2)]`
-/

namespace A244551.P17487214645618341077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229545 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229621 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244551.P17487214645618341077

/-! ## A244551.P8400389247855962237

`record[A123108(A341903(n+1))]`
-/

namespace A244551.P8400389247855962237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A341903 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244551.P8400389247855962237

/-! ## A244551.P8722988902094194416

`A324293(∑[record[A071015(n+1)]])`
-/

namespace A244551.P8722988902094194416
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071015 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324293 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A244551.P8722988902094194416

/-!
# A244552: Palindromes j such that j +- the sum of digits of j are both palindromes.

The programs for A244552, there is no canonical definition to state claims against.
-/

/-! ## A244552.P5843335186885489955

`record[A055483(A244551(n+1))]`
-/

namespace A244552.P5843335186885489955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055483 (A244551 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244552.P5843335186885489955

/-! ## A244552.P17395238925217125973

`filter[A244551(n+1), A136522(#)]`
-/

namespace A244552.P17395238925217125973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244551 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A244552.P17395238925217125973

/-! ## A244552.P12591901854568586295

`filter[A229622(n+1), A275606(#)]`
-/

namespace A244552.P12591901854568586295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A275606 (f1 j).toNat = 1) n)

end

end A244552.P12591901854568586295

/-! ## A244552.P12944256712774167442

`∩[A056142(n), A244551(n+1)]`
-/

namespace A244552.P12944256712774167442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056142 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244551 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244552.P12944256712774167442

/-! ## A244552.P14336005092683118385

`∩[A002113(n+1), A244551(n+1)]`
-/

namespace A244552.P14336005092683118385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244551 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A244552.P14336005092683118385

/-!
# A244553: Expansion of phi(q^2) * (phi(q) - phi(q^2)) / 2 in powers of q where phi() is a Ramanujan theta function.

The programs for A244553, the canonical program `A244553.P6482115881436918326` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244553 has offset 1).

The definition of A244553 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244553.P5260188676946979854

`A033715(1+n)-A244543(n+1)`
-/

namespace A244553.P5260188676946979854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033715 (1 + n) - A244543 (n + 1)

end

end A244553.P5260188676946979854

namespace A244553

/-- `A033715(1+n)-A244543(n+1)` -/
def P5260188676946979854.Spec : Prop :=
  ∀ n, P5260188676946979854.a n = A244553 (n + 1)

end A244553

/-! ## A244553.P5965298889445785474

`2*A002325(n+1)-A244543(n+1)`
-/

namespace A244553.P5965298889445785474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002325 (n + 1) - A244543 (n + 1)

end

end A244553.P5965298889445785474

namespace A244553

/-- `2*A002325(n+1)-A244543(n+1)` -/
def P5965298889445785474.Spec : Prop :=
  ∀ n, P5965298889445785474.a n = A244553 (n + 1)

end A244553

/-! ## A244553.P18254048418916467933

`A244540(n+1)-(A244554(n+1)+A244543(n+1))`
-/

namespace A244553.P18254048418916467933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244540 (n + 1) - (A244554 (n + 1) + A244543 (n + 1))

end

end A244553.P18254048418916467933

namespace A244553

/-- `A244540(n+1)-(A244554(n+1)+A244543(n+1))` -/
def P18254048418916467933.Spec : Prop :=
  ∀ n, P18254048418916467933.a n = A244553 (n + 1)

end A244553

/-! ## A244553.P6482115881436918326

`A134015(2*(n+1))+A002325(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A244553

/-- `A134015(2*(n+1))+A002325(n+1)` -/
def P6482115881436918326.Spec : Prop :=
  ∀ n, P6482115881436918326.a n = A244553 (n + 1)

theorem P6482115881436918326.correct : P6482115881436918326.Spec := by
  intro n
  simp only [A244553, Nat.add_sub_cancel]

end A244553

/-! ## A244553.P6826761569957323630

`A134013(2*(n+1))-A244554(n+1)`
-/

namespace A244553.P6826761569957323630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134013 (2 * (n + 1)) - A244554 (n + 1)

end

end A244553.P6826761569957323630

namespace A244553

/-- `A134013(2*(n+1))-A244554(n+1)` -/
def P6826761569957323630.Spec : Prop :=
  ∀ n, P6826761569957323630.a n = A244553 (n + 1)

end A244553

/-!
# A244554: Expansion of phi(q) * (phi(q) - phi(q^2)) / 2 in powers of q where phi() is a Ramanujan theta function.

The programs for A244554, the canonical program `A244554.P4002939539755767008` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244554 has offset 1).

The definition of A244554 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A243747, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A244554.P6771851543099050307

`(A004018(n+1)-A033715(n+1))/2`
-/

namespace A244554.P6771851543099050307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004018 (n + 1) - A033715 (n + 1) : ℚ) / 2

end

end A244554.P6771851543099050307

namespace A244554

/-- `(A004018(n+1)-A033715(n+1))/2` -/
def P6771851543099050307.Spec : Prop :=
  ∀ n, P6771851543099050307.a n = (A244554 (n + 1) : ℚ)

end A244554

/-! ## A244554.P4002939539755767008

`A243747(2*(n+1))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A244554

/-- `A243747(2*(n+1))` -/
def P4002939539755767008.Spec : Prop :=
  ∀ n, P4002939539755767008.a n = A244554 (n + 1)

theorem P4002939539755767008.correct : P4002939539755767008.Spec := by
  intro n
  simp only [A244554, Nat.add_sub_cancel]

end A244554

/-! ## A244554.P14103750231695114485

`A105673(n+1)-A002325(n+1)`
-/

namespace A244554.P14103750231695114485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105673 (n + 1) - A002325 (n + 1)

end

end A244554.P14103750231695114485

namespace A244554

/-- `A105673(n+1)-A002325(n+1)` -/
def P14103750231695114485.Spec : Prop :=
  ∀ n, P14103750231695114485.a n = A244554 (n + 1)

end A244554

/-! ## A244554.P8611369111796535628

`2*A002654(n+1)-A002325(n+1)`
-/

namespace A244554.P8611369111796535628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002654 (n + 1) - A002325 (n + 1)

end

end A244554.P8611369111796535628

namespace A244554

/-- `2*A002654(n+1)-A002325(n+1)` -/
def P8611369111796535628.Spec : Prop :=
  ∀ n, P8611369111796535628.a n = A244554 (n + 1)

end A244554

/-! ## A244554.P18438077363345228897

`A004018(n+1)-A244540(n+1)`
-/

namespace A244554.P18438077363345228897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004018 (n + 1) - A244540 (n + 1)

end

end A244554.P18438077363345228897

namespace A244554

/-- `A004018(n+1)-A244540(n+1)` -/
def P18438077363345228897.Spec : Prop :=
  ∀ n, P18438077363345228897.a n = A244554 (n + 1)

end A244554

/-! ## A244554.P6733393858106671090

`A244540(n+1)-A033715(n+1)`
-/

namespace A244554.P6733393858106671090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244540 (n + 1) - A033715 (n + 1)

end

end A244554.P6733393858106671090

namespace A244554

/-- `A244540(n+1)-A033715(n+1)` -/
def P6733393858106671090.Spec : Prop :=
  ∀ n, P6733393858106671090.a n = A244554 (n + 1)

end A244554

/-! ## A244554.P12753133560703627924

`A244540(n+1)-(A002325(n+1)+A002325(n+1))`
-/

namespace A244554.P12753133560703627924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244540 (n + 1) - (A002325 (n + 1) + A002325 (n + 1))

end

end A244554.P12753133560703627924

namespace A244554

/-- `A244540(n+1)-(A002325(n+1)+A002325(n+1))` -/
def P12753133560703627924.Spec : Prop :=
  ∀ n, P12753133560703627924.a n = A244554 (n + 1)

end A244554

/-! ## A244554.P8939177169656439826

`-A244553(2*(n+1))`
-/

namespace A244554.P8939177169656439826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A244553 (2 * (n + 1))

end

end A244554.P8939177169656439826

namespace A244554

/-- `-A244553(2*(n+1))` -/
def P8939177169656439826.Spec : Prop :=
  ∀ n, P8939177169656439826.a n = A244554 (n + 1)

end A244554

/-! ## A244554.P3201562318937229574

`A244553(2*n+2)-2*A244553(2*n+2)`
-/

namespace A244554.P3201562318937229574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244553 (2 * n + 2) - 2 * A244553 (2 * n + 2)

end

end A244554.P3201562318937229574

namespace A244554

/-- `A244553(2*n+2)-2*A244553(2*n+2)` -/
def P3201562318937229574.Spec : Prop :=
  ∀ n, P3201562318937229574.a n = A244554 (n + 1)

end A244554

/-! ## A244554.P6966699198861276135

`A035184(A259445(2*(n+1)))-A002325(n+1)`
-/

namespace A244554.P6966699198861276135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035184 (A259445 (2 * (n + 1))).toNat - A002325 (n + 1)

end

end A244554.P6966699198861276135

namespace A244554

/-- `A035184(A259445(2*(n+1)))-A002325(n+1)` -/
def P6966699198861276135.Spec : Prop :=
  ∀ n, P6966699198861276135.a n = A244554 (n + 1)

end A244554

/-! ## A244554.P6738816594915489768

`A244543(2*(n+1))-A033715(n+1)`
-/

namespace A244554.P6738816594915489768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244543 (2 * (n + 1)) - A033715 (n + 1)

end

end A244554.P6738816594915489768

namespace A244554

/-- `A244543(2*(n+1))-A033715(n+1)` -/
def P6738816594915489768.Spec : Prop :=
  ∀ n, P6738816594915489768.a n = A244554 (n + 1)

end A244554

/-!
# A244555: Primes which remain prime when the last digit is replaced by its square.

The programs for A244555, there is no canonical definition to state claims against.
-/

/-! ## A244555.P15736513005280511596

`A078133(A077168(n)+4)`
-/

namespace A244555.P15736513005280511596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078133 (A077168 n + 4).toNat

end

end A244555.P15736513005280511596

/-! ## A244555.P7710079691625735050

`A216227(comp[A216227(n+2)]+2)`
-/

namespace A244555.P7710079691625735050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216227 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216227 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2)

end

end A244555.P7710079691625735050

/-! ## A244555.P9297600112566691801

`A020603(A262524(n+1))`
-/

namespace A244555.P9297600112566691801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020603 (A262524 (n + 1)).toNat

end

end A244555.P9297600112566691801

/-! ## A244555.P10682919809089794927

`A078875(A128870(n+1))`
-/

namespace A244555.P10682919809089794927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078875 (A128870 (n + 1)).toNat

end

end A244555.P10682919809089794927

/-! ## A244555.P14422038302388035167

`A087685(A382083(n+2))`
-/

namespace A244555.P14422038302388035167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087685 (A382083 (n + 2)).toNat

end

end A244555.P14422038302388035167

/-!
# A244556: Primes p that do not remain prime if their last digit is replaced by its square.

The programs for A244556, there is no canonical definition to state claims against.
-/

/-! ## A244556.P6630031046153417722

`p?[eq[A143240(3*n), A143242(3*n+1)]]`
-/

namespace A244556.P6630031046153417722
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143240 (3 * n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143242 (3 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A244556.P6630031046153417722

/-!
# A244557: Numbers obtained by concatenating the squares of the digits of prime(n).

The programs for A244557, there is no canonical definition to state claims against.
-/

/-! ## A244557.P8370746572969131804

`A048385(A000040(n+1))`
-/

namespace A244557.P8370746572969131804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048385 (A000040 (n + 1)).toNat

end

end A244557.P8370746572969131804

/-! ## A244557.P15227620439021096108

`A048385(Δ[A007504(n)])`
-/

namespace A244557.P15227620439021096108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048385 (f1 (n + 1) - f1 n).toNat

end

end A244557.P15227620439021096108

/-!
# A244558: Numbers obtained by concatenating the squares of the digits of Fibonacci(n).

The programs for A244558, there is no canonical definition to state claims against.
-/

/-! ## A244558.P7500839451361512988

`A048385(A000045(n+1))`
-/

namespace A244558.P7500839451361512988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048385 (A000045 (n + 1)).toNat

end

end A244558.P7500839451361512988

/-!
# A244559: Numbers obtained by concatenating the squares of the digits of n!.

The programs for A244559, there is no canonical definition to state claims against.
-/

/-! ## A244559.P16331834337536549257

`A048385(A000142(n+1))`
-/

namespace A244559.P16331834337536549257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048385 (A000142 (n + 1)).toNat

end

end A244559.P16331834337536549257

/-! ## A244559.P2797333803937193888

`A048385((n+1)!)`
-/

namespace A244559.P2797333803937193888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048385 (Nat.factorial (n + 1))

end

end A244559.P2797333803937193888

/-!
# A244560: Expansion of f(-x^1, -x^7)^2 in powers of x where f() is Ramanujan's two-variable theta function.

The programs for A244560, the canonical program `A244560.P1630382384106322749` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244560 has offset 0).

The definition of A244560 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A244560.P1630382384106322749

`A244526(n+1)-A226192(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A244560

/-- `A244526(n+1)-A226192(n+1)` -/
def P1630382384106322749.Spec : Prop :=
  ∀ n, P1630382384106322749.a n = A244560 n

theorem P1630382384106322749.correct : P1630382384106322749.Spec := by
  intro n
  simp only [A244560]

end A244560

/-! ## A244560.P18187189172909237395

`A244526(9*n+10)`
-/

namespace A244560.P18187189172909237395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244526 (9 * n + 10)

end

end A244560.P18187189172909237395

namespace A244560

/-- `A244526(9*n+10)` -/
def P18187189172909237395.Spec : Prop :=
  ∀ n, P18187189172909237395.a n = A244560 n

end A244560

/-! ## A244560.P6076366399525207949

`∑{#}[n, A244525(#)*A244525(n-#)]`
-/

namespace A244560.P6076366399525207949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A244525 k * A244525 (n - k)

end

end A244560.P6076366399525207949

namespace A244560

/-- `∑{#}[n, A244525(#)*A244525(n-#)]` -/
def P6076366399525207949.Spec : Prop :=
  ∀ n, P6076366399525207949.a n = A244560 n

end A244560

/-! ## A244560.P9347202442754699559

`A143377(A197421(n+2)%A143360(n+1))`
-/

namespace A244560.P9347202442754699559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143377 (Int.tmod (A197421 (n + 2)) (A143360 (n + 1))).toNat

end

end A244560.P9347202442754699559

namespace A244560

/-- `A143377(A197421(n+2)%A143360(n+1))` -/
def P9347202442754699559.Spec : Prop :=
  ∀ n, P9347202442754699559.a n = A244560 n

end A244560

/-!
# A244567: Triangle T(n,k) in which the n-th row lists in increasing order all values s such that n is in the trajectory of the 'Reverse and Add!' sequence starting with s; triangle T(n,k), n>=0, 1<=k<=A244569(n), read by rows.

The programs for A244567, there is no canonical definition to state claims against.
-/

/-! ## A244567.P6509506516935672983

`A254112(A233583(n+1))%A000027(A000079(n))`
-/

namespace A244567.P6509506516935672983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A254112 (A233583 (n + 1)).toNat) (A000027 (A000079 n).toNat)

end

end A244567.P6509506516935672983

/-! ## A244567.P3219132130007975323

`A254112(A028310(n))%A336906(n)`
-/

namespace A244567.P3219132130007975323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A254112 (A028310 n).toNat) (A336906 n)

end

end A244567.P3219132130007975323

/-! ## A244567.P17455477143722165029

`A254112(A233583(n+1))%A336906(n)`
-/

namespace A244567.P17455477143722165029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A254112 (A233583 (n + 1)).toNat) (A336906 n)

end

end A244567.P17455477143722165029

/-! ## A244567.P17572434021015091245

`A001221(A077957(2*n))*A254112(A028310(n))`
-/

namespace A244567.P17572434021015091245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A077957 (2 * n)).toNat * A254112 (A028310 n).toNat

end

end A244567.P17572434021015091245

/-! ## A244567.P3904152030742591446

`A175469(n+4)%A005117(A289574(n))`
-/

namespace A244567.P3904152030742591446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175469 (n + 4)) (A005117 (A289574 n).toNat)

end

end A244567.P3904152030742591446

/-!
# A244568: Smallest value s such that n is in the trajectory of the 'Reverse and Add!' sequence starting with s.

The programs for A244568, there is no canonical definition to state claims against.
-/

/-! ## A244568.P10937913000380851145

`A244567(∑[A244569(n)]-A244569(n))`
-/

namespace A244568.P10937913000380851145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244569 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244567 (∑ j ∈ Finset.range (n + 1), f1 j - A244569 n).toNat

end

end A244568.P10937913000380851145

/-! ## A244568.P4638392612523591148

`A030101(A030101(n)%A096900(3*(n+1)))`
-/

namespace A244568.P4638392612523591148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (Int.tmod (A030101 n) (A096900 (3 * (n + 1)))).toNat

end

end A244568.P4638392612523591148

/-! ## A244568.P10382396140841915878

`A327539(n)%A347700(A137761(n+2))`
-/

namespace A244568.P10382396140841915878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327539 n) (A347700 (A137761 (n + 2)).toNat)

end

end A244568.P10382396140841915878

/-! ## A244568.P9426372564393731057

`(lcm(16, n)/16)%A173462((n+1)²/∏{p}[n+1, #])`
-/

namespace A244568.P9426372564393731057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((Nat.lcm 16 n : ℚ) / 16)) (A173462 (SequenceMachineLib.roundAway (((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat)

end

end A244568.P9426372564393731057

/-! ## A244568.P6410268730884794115

`(lcm(16, n)/16)%A122385(A098550(2*(n+1)))`
-/

namespace A244568.P6410268730884794115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((Nat.lcm 16 n : ℚ) / 16)) (A122385 (A098550 (2 * (n + 1))).toNat)

end

end A244568.P6410268730884794115

/-!
# A244569: Number of values s such that n is in the trajectory of the 'Reverse and Add!' sequence starting with s.

The programs for A244569, there is no canonical definition to state claims against.
-/

/-! ## A244569.P15669381644146230149

`1+A298972(n)`
-/

namespace A244569.P15669381644146230149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A298972 n

end

end A244569.P15669381644146230149

/-! ## A244569.P2319722489234583378

`A005496(A298972(n))`
-/

namespace A244569.P2319722489234583378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (A298972 n).toNat

end

end A244569.P2319722489234583378

/-! ## A244569.P11969744387746048634

`A008619(2*A298972(n))`
-/

namespace A244569.P11969744387746048634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A298972 n).toNat

end

end A244569.P11969744387746048634

/-! ## A244569.P17957593997989870935

`A328399(2*A298972(n))`
-/

namespace A244569.P17957593997989870935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (2 * A298972 n).toNat

end

end A244569.P17957593997989870935

/-! ## A244569.P1859119715026301901

`A008621(4*A298972(n))`
-/

namespace A244569.P1859119715026301901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (4 * A298972 n).toNat

end

end A244569.P1859119715026301901

/-! ## A244569.P1645432441970824919

`A000005(2^A298972(n))`
-/

namespace A244569.P1645432441970824919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A298972 n : ℤ))).toNat

end

end A244569.P1645432441970824919

/-! ## A244569.P7340243896203978171

`A001511(2^A298972(n))`
-/

namespace A244569.P7340243896203978171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A298972 n : ℤ))).toNat

end

end A244569.P7340243896203978171

/-! ## A244569.P17838068486031995382

`1-A001057(2*A298972(n))`
-/

namespace A244569.P17838068486031995382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A001057 (2 * A298972 n).toNat

end

end A244569.P17838068486031995382

/-! ## A244569.P726551905848417072

`A001222(2*2^A298972(n))`
-/

namespace A244569.P726551905848417072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway (2 * (2 : ℚ) ^ (A298972 n : ℤ))).toNat

end

end A244569.P726551905848417072

/-! ## A244569.P9147019330656857450

`A001057(or(1, 2*A298972(n)))`
-/

namespace A244569.P9147019330656857450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (Int.lor 1 (2 * A298972 n)).toNat

end

end A244569.P9147019330656857450

/-!
# A244570: Smallest prime p >= prime(n) such that p*prime(n)+2 is prime.

The programs for A244570, there is no canonical definition to state claims against.
-/

/-! ## A244570.P4529748651116299527

`A065091(A243158(n+2)+1+n)`
-/

namespace A244570.P4529748651116299527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A243158 (n + 2) + 1 + (n : ℤ)).toNat

end

end A244570.P4529748651116299527

/-! ## A244570.P10558109036018337102

`A000040(A243158(n+2)+2+n)`
-/

namespace A244570.P10558109036018337102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A243158 (n + 2) + 2 + (n : ℤ)).toNat

end

end A244570.P10558109036018337102

/-! ## A244570.P10247677150700155291

`A008578(A243158(n+2)+n+3)`
-/

namespace A244570.P10247677150700155291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A243158 (n + 2) + (n + 3 : ℤ)).toNat

end

end A244570.P10247677150700155291

/-!
# A244571: Smallest prime p >= prime(n) such that p*prime(n)-2 is prime.

The programs for A244571, there is no canonical definition to state claims against.
-/

/-! ## A244571.P15549656011751365898

`A065091(A243154(n+2)+n+1)`
-/

namespace A244571.P15549656011751365898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A243154 (n + 2) + (n + 1 : ℤ)).toNat

end

end A244571.P15549656011751365898

/-! ## A244571.P1540034511241679240

`A000040(A243154(2+n)+n+2)`
-/

namespace A244571.P1540034511241679240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A243154 (2 + n) + (n + 2 : ℤ)).toNat

end

end A244571.P1540034511241679240

/-! ## A244571.P10646971649983168263

`A014673(A242489(n+2)-1)`
-/

namespace A244571.P10646971649983168263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (A242489 (n + 2) - 1).toNat

end

end A244571.P10646971649983168263

/-! ## A244571.P16105584144060250751

`A032742(A242489(n+2)-1)`
-/

namespace A244571.P16105584144060250751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A242489 (n + 2) - 1).toNat

end

end A244571.P16105584144060250751

/-! ## A244571.P16630607504229270325

`A033677(A242489(n+2)-1)`
-/

namespace A244571.P16630607504229270325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (A242489 (n + 2) - 1).toNat

end

end A244571.P16630607504229270325

/-!
# A244572: a(n) = max(A244570(n), A244571(n)).

The programs for A244572, there is no canonical definition to state claims against.
-/

/-! ## A244572.P362984002732940409

`max(A244570(n+2), A244571(n+2))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A244572.P362984002732940409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A244570 (n + 2)) (A244571 (n + 2))

end

end A244572.P362984002732940409

/-! ## A244572.P1184735427013616120

`A006530(A244570(n+2)*A244571(n+2))`
-/

namespace A244572.P1184735427013616120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A244570 (n + 2) * A244571 (n + 2)).toNat

end

end A244572.P1184735427013616120

/-! ## A244572.P6444478782161548259

`A014673(A244570(n+2)*A244571(n+2))`
-/

namespace A244572.P6444478782161548259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (A244570 (n + 2) * A244571 (n + 2)).toNat

end

end A244572.P6444478782161548259

/-! ## A244572.P67048402192866841

`A032742(A244570(n+2)*A244571(n+2))`
-/

namespace A244572.P67048402192866841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A244570 (n + 2) * A244571 (n + 2)).toNat

end

end A244572.P67048402192866841

/-!
# A244573: Numbers n such that 10*n + d - digsum(10*n + d) is a palindrome for any d in {0,1,2,3,4,5,6,7,8,9}.

The programs for A244573, there is no canonical definition to state claims against.
-/

/-! ## A244573.P17082918476857140210

`floor(A229621(10*n+12)/10)`
-/

namespace A244573.P17082918476857140210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A229621 (10 * n + 12) : ℚ) / 10⌋

end

end A244573.P17082918476857140210

/-! ## A244573.P16493501395992329206

`A229621(10*(n+1)+1)/10`
-/

namespace A244573.P16493501395992329206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A229621 (10 * (n + 1) + 1) : ℚ) / 10

end

end A244573.P16493501395992329206

/-! ## A244573.P15645605319716415909

`record[floor(A229621(xor(6, n)+12)/10)]`
-/

namespace A244573.P15645605319716415909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A229621 (Nat.xor 6 n + 12) : ℚ) / 10⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244573.P15645605319716415909

/-! ## A244573.P18334156080813478139

`record[floor(A229621(A185048(n+1)+12)/10)]`
-/

namespace A244573.P18334156080813478139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A229621 (A185048 (n + 1) + 12).toNat : ℚ) / 10⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244573.P18334156080813478139

/-! ## A244573.P7299153933622860570

`record[floor(A229621(A124782(n)+12)/10)]`
-/

namespace A244573.P7299153933622860570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A229621 (A124782 n + 12).toNat : ℚ) / 10⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244573.P7299153933622860570

/-!
# A244575: Absolute discriminants of complex quadratic fields with 3-class group of type (3,3,3), thus having an infinite class tower.

The programs for A244575, there is no canonical definition to state claims against.
-/

/-! ## A244575.P2627985871355876688

`A244574(A174285(n+1)+A010785(n+4))`
-/

namespace A244575.P2627985871355876688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244574 (A174285 (n + 1) + A010785 (n + 4)).toNat

end

end A244575.P2627985871355876688

/-!
# A244576: Sum of all proper divisors of all positive integers <= prime(n).

The programs for A244576, the canonical program `A244576.P4626810035088509024` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244576 has offset 1).

The definition of A244576 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A244049, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A244576.P4626810035088509024

`A244049(A000040(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A244576

/-- `A244049(A000040(n+1))` -/
def P4626810035088509024.Spec : Prop :=
  ∀ n, P4626810035088509024.a n = A244576 (n + 1)

theorem P4626810035088509024.correct : P4626810035088509024.Spec := by
  intro n
  simp only [A244576, Nat.add_sub_cancel]

end A244576

/-! ## A244576.P6361387301043755790

`A244578(n+1)-A006093(n+1)`
-/

namespace A244576.P6361387301043755790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244578 (n + 1) - A006093 (n + 1)

end

end A244576.P6361387301043755790

namespace A244576

/-- `A244578(n+1)-A006093(n+1)` -/
def P6361387301043755790.Spec : Prop :=
  ∀ n, P6361387301043755790.a n = A244576 (n + 1)

end A244576

/-! ## A244576.P14774339392263272589

`A244049(p?[xor(1, n)])`
-/

namespace A244576.P14774339392263272589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244049 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A244576.P14774339392263272589

namespace A244576

/-- `A244049(p?[xor(1, n)])` -/
def P14774339392263272589.Spec : Prop :=
  ∀ n, P14774339392263272589.a n = A244576 (n + 1)

end A244576

/-!
# A244578: Sum of all aliquot divisors of all positive integers <= prime(n).

The programs for A244578, the canonical program `A244578.P4846969564591678736` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244578 has offset 1).

The definition of A244578 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A153485, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A244578.P4846969564591678736

`A153485(A000040(n+1))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A244578

/-- `A153485(A000040(n+1))` -/
def P4846969564591678736.Spec : Prop :=
  ∀ n, P4846969564591678736.a n = A244578 (n + 1)

theorem P4846969564591678736.correct : P4846969564591678736.Spec := by
  intro n
  simp only [A244578, Nat.add_sub_cancel]

end A244578

/-! ## A244578.P4549076940973718196

`A244576(n+1)+A006093(n+1)`
-/

namespace A244578.P4549076940973718196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244576 (n + 1) + A006093 (n + 1)

end

end A244578.P4549076940973718196

namespace A244578

/-- `A244576(n+1)+A006093(n+1)` -/
def P4549076940973718196.Spec : Prop :=
  ∀ n, P4549076940973718196.a n = A244578 (n + 1)

end A244578

/-! ## A244578.P905702714745105389

`A008837(n+1)-A050482(n+1)`
-/

namespace A244578.P905702714745105389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008837 (n + 1) - A050482 (n + 1)

end

end A244578.P905702714745105389

namespace A244578

/-- `A008837(n+1)-A050482(n+1)` -/
def P905702714745105389.Spec : Prop :=
  ∀ n, P905702714745105389.a n = A244578 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P905702714745105389.correct : P905702714745105389.Spec := by
  sequence_tactic Tactics.window7_closers_references [A244578] [A244578.P905702714745105389.a, A244578.P4846969564591678736.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008837, A008837.P8759727606906235899.a, A050482, A050482.P1462171223400709831.a, A153485, A153485.P1399869421749084233.a, A000217, A000217.P10269402890581615239.a, A004125, A004125.P17154347137318566864.a, A111490, A111490.P12273219940558635463.f2, A111490.P12273219940558635463.f1, A111490.P12273219940558635463.a]

end A244578

/-! ## A244578.P5895639633673447254

`A244583(n+1)-A034953(n+1)`
-/

namespace A244578.P5895639633673447254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244583 (n + 1) - A034953 (n + 1)

end

end A244578.P5895639633673447254

namespace A244578

/-- `A244583(n+1)-A034953(n+1)` -/
def P5895639633673447254.Spec : Prop :=
  ∀ n, P5895639633673447254.a n = A244578 (n + 1)

end A244578

/-! ## A244578.P18041267573804115054

`A244583(n+1)-A036690(n+1)/2`
-/

namespace A244578.P18041267573804115054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A244583 (n + 1) : ℚ) - (A036690 (n + 1) : ℚ) / 2

end

end A244578.P18041267573804115054

namespace A244578

/-- `A244583(n+1)-A036690(n+1)/2` -/
def P18041267573804115054.Spec : Prop :=
  ∀ n, P18041267573804115054.a n = (A244578 (n + 1) : ℚ)

end A244578

/-! ## A244578.P13058566420773657016

`A034953(n+1)-(A050482(n+1)+A000040(n+1))`
-/

namespace A244578.P13058566420773657016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034953 (n + 1) - (A050482 (n + 1) + A000040 (n + 1))

end

end A244578.P13058566420773657016

namespace A244578

/-- `A034953(n+1)-(A050482(n+1)+A000040(n+1))` -/
def P13058566420773657016.Spec : Prop :=
  ∀ n, P13058566420773657016.a n = A244578 (n + 1)

end A244578

/-! ## A244578.P9635438661244406034

`A153485(p?[comp[n²]])`
-/

namespace A244578.P9635438661244406034
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153485 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A244578.P9635438661244406034

namespace A244578

/-- `A153485(p?[comp[n²]])` -/
def P9635438661244406034.Spec : Prop :=
  ∀ n, P9635438661244406034.a n = A244578 (n + 1)

end A244578

/-! ## A244578.P1302284312203740214

`∑{d}[p?[xor(1, n)+1], A153485(#)]`
-/

namespace A244578.P1302284312203740214
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A153485 d

end

end A244578.P1302284312203740214

namespace A244578

/-- `∑{d}[p?[xor(1, n)+1], A153485(#)]` -/
def P1302284312203740214.Spec : Prop :=
  ∀ n, P1302284312203740214.a n = A244578 (n + 1)

end A244578

/-! ## A244578.P14739402792361390437

`A244048(A008864(n+1))`
-/

namespace A244578.P14739402792361390437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244048 (A008864 (n + 1)).toNat

end

end A244578.P14739402792361390437

namespace A244578

/-- `A244048(A008864(n+1))` -/
def P14739402792361390437.Spec : Prop :=
  ∀ n, P14739402792361390437.a n = A244578 (n + 1)

end A244578

/-! ## A244578.P2155623383547868173

`A008837(n+1)-A004125(A000040(n+1))`
-/

namespace A244578.P2155623383547868173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008837 (n + 1) - A004125 (A000040 (n + 1)).toNat

end

end A244578.P2155623383547868173

namespace A244578

/-- `A008837(n+1)-A004125(A000040(n+1))` -/
def P2155623383547868173.Spec : Prop :=
  ∀ n, P2155623383547868173.a n = A244578 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2155623383547868173.correct : P2155623383547868173.Spec := by
  sequence_tactic Tactics.window7_closers_references [A244578] [A244578.P2155623383547868173.a, A244578.P4846969564591678736.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A004125, A004125.P17154347137318566864.a, A008837, A008837.P8759727606906235899.a, A153485, A153485.P1399869421749084233.a, A000217, A000217.P10269402890581615239.a, A111490, A111490.P12273219940558635463.f2, A111490.P12273219940558635463.f1, A111490.P12273219940558635463.a]

end A244578

/-!
# A244579: Numbers k with the property that the number of parts in the symmetric representation of sigma(k) equals the number of divisors of k.

The programs for A244579, there is no canonical definition to state claims against.
-/

/-! ## A244579.P4861853641465828220

`record[A053626(or(1, n))]`
-/

namespace A244579.P4861853641465828220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053626 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244579.P4861853641465828220

/-! ## A244579.P3482630208264659152

`record[A053627(or(1, n))]`
-/

namespace A244579.P3482630208264659152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053627 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244579.P3482630208264659152

/-! ## A244579.P9103315723626251332

`A182991(n+2)/2`
-/

namespace A244579.P9103315723626251332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182991 (n + 2) : ℚ) / 2

end

end A244579.P9103315723626251332

/-! ## A244579.P4581320070570431560

`record[A053626(2*n+1)]`
-/

namespace A244579.P4581320070570431560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053626 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244579.P4581320070570431560

/-! ## A244579.P8873439443501623336

`record[A053627(2*n+1)]`
-/

namespace A244579.P8873439443501623336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053627 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A244579.P8873439443501623336

/-! ## A244579.P17963003110913452437

`lt[A243982(n+1), 1]+1`
-/

namespace A244579.P17963003110913452437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243982 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A244579.P17963003110913452437

/-! ## A244579.P5178646976228354271

`lt[A338021(n+1), 1]+1`
-/

namespace A244579.P5178646976228354271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338021 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A244579.P5178646976228354271

/-! ## A244579.P14386827369314886737

`filter[2*n+1, A250068(#)]`
-/

namespace A244579.P14386827369314886737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A250068 (f1 j) = 1) n)

end

end A244579.P14386827369314886737

/-! ## A244579.P148295509269460983

`filter[2*n+1, A400194(#)]`
-/

namespace A244579.P148295509269460983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A400194 (f1 j) = 1) n)

end

end A244579.P148295509269460983

/-! ## A244579.P7686732677464111225

`filter[2*n+1, A400195(#)]`
-/

namespace A244579.P7686732677464111225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A400195 (f1 j) = 1) n)

end

end A244579.P7686732677464111225

/-!
# A244580: Square array read by antidiagonals related to the symmetric representation of sigma.

The programs for A244580, there is no canonical definition to state claims against.
-/

/-! ## A244580.P7013479239173782743

`round(sqrt(2*(n+1))-A056978(A008288(n)²))`
-/

namespace A244580.P7013479239173782743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ) - (A056978 (A008288 n ^ 2).toNat : ℝ))

end

end A244580.P7013479239173782743

/-! ## A244580.P14773122550190928038

`∑[A010054(n)]-A070176(A022166(n))`
-/

namespace A244580.P14773122550190928038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A070176 (A022166 n).toNat

end

end A244580.P14773122550190928038

/-! ## A244580.P851057668434700968

`A002024(n+1)-A070176(A022166(n))`
-/

namespace A244580.P851057668434700968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) - A070176 (A022166 n).toNat

end

end A244580.P851057668434700968

/-! ## A244580.P917475214741078434

`A003056(n)+1-A070176(A022166(n))`
-/

namespace A244580.P917475214741078434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n + (1 - A070176 (A022166 n).toNat)

end

end A244580.P917475214741078434

/-! ## A244580.P13085059988958118494

`A067132(lcm(A036561(n), A210789(n+1)))`
-/

namespace A244580.P13085059988958118494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067132 (Int.lcm (A036561 n) (A210789 (n + 1)))

end

end A244580.P13085059988958118494

/-!
# A244581: Multisets of multisets corresponding to integer partitions lambda, drawn from |lambda| symbols, where the sizes of the multisets are given by the elements of lambda as is the total number of occurrences of each symbol.

The programs for A244581, there is no canonical definition to state claims against.
-/

/-! ## A244581.P11708066535143893433

`A187446(A380401(n))`
-/

namespace A244581.P11708066535143893433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187446 (A380401 n).toNat

end

end A244581.P11708066535143893433

/-! ## A244581.P10998397386737901790

`A083901(A380401(n)%A380393(2*(n+2)))`
-/

namespace A244581.P10998397386737901790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083901 (Int.tmod (A380401 n) (A380393 (2 * (n + 2)))).toNat

end

end A244581.P10998397386737901790

/-!
# A244583: a(n) = sum of all divisors of all positive integers <= prime(n).

The programs for A244583, the canonical program `A244583.P1388980908316134735` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244583 has offset 1).

The definition of A244583 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244583.P14161524600935060148

`A001248(n+1)-A050482(n+1)`
-/

namespace A244583.P14161524600935060148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) - A050482 (n + 1)

end

end A244583.P14161524600935060148

namespace A244583

/-- `A001248(n+1)-A050482(n+1)` -/
def P14161524600935060148.Spec : Prop :=
  ∀ n, P14161524600935060148.a n = A244583 (n + 1)

end A244583

/-! ## A244583.P1388980908316134735

`A024916(A000040(n+1))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A244583

/-- `A024916(A000040(n+1))` -/
def P1388980908316134735.Spec : Prop :=
  ∀ n, P1388980908316134735.a n = A244583 (n + 1)

theorem P1388980908316134735.correct : P1388980908316134735.Spec := by
  intro n
  simp only [A244583, Nat.add_sub_cancel]

end A244583

/-! ## A244583.P14431632546813154065

`∑[A358683(n+1)]`
-/

namespace A244583.P14431632546813154065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358683 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A244583.P14431632546813154065

namespace A244583

/-- `∑[A358683(n+1)]` -/
def P14431632546813154065.Spec : Prop :=
  ∀ n, P14431632546813154065.a n = A244583 (n + 1)

end A244583

/-! ## A244583.P4868594393236908303

`A000040(n+1)²-A050482(n+1)`
-/

namespace A244583.P4868594393236908303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2 - A050482 (n + 1)

end

end A244583.P4868594393236908303

namespace A244583

/-- `A000040(n+1)²-A050482(n+1)` -/
def P4868594393236908303.Spec : Prop :=
  ∀ n, P4868594393236908303.a n = A244583 (n + 1)

end A244583

/-! ## A244583.P17562649488075579164

`A036690(n+1)-(A050482(n+1)+A000040(n+1))`
-/

namespace A244583.P17562649488075579164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036690 (n + 1) - (A050482 (n + 1) + A000040 (n + 1))

end

end A244583.P17562649488075579164

namespace A244583

/-- `A036690(n+1)-(A050482(n+1)+A000040(n+1))` -/
def P17562649488075579164.Spec : Prop :=
  ∀ n, P17562649488075579164.a n = A244583 (n + 1)

end A244583

/-! ## A244583.P7177530718915169531

`A244578(n+1)+A034953(n+1)`
-/

namespace A244583.P7177530718915169531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244578 (n + 1) + A034953 (n + 1)

end

end A244583.P7177530718915169531

namespace A244583

/-- `A244578(n+1)+A034953(n+1)` -/
def P7177530718915169531.Spec : Prop :=
  ∀ n, P7177530718915169531.a n = A244583 (n + 1)

end A244583

/-! ## A244583.P12129779088207576130

`A024916(p?[comp[n²]])`
-/

namespace A244583.P12129779088207576130
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024916 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A244583.P12129779088207576130

namespace A244583

/-- `A024916(p?[comp[n²]])` -/
def P12129779088207576130.Spec : Prop :=
  ∀ n, P12129779088207576130.a n = A244583 (n + 1)

end A244583

/-! ## A244583.P8735416551392993369

`A160664(Δ[A007504(n)])-1`
-/

namespace A244583.P8735416551392993369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (f1 (n + 1) - f1 n).toNat - 1

end

end A244583.P8735416551392993369

namespace A244583

/-- `A160664(Δ[A007504(n)])-1` -/
def P8735416551392993369.Spec : Prop :=
  ∀ n, P8735416551392993369.a n = A244583 (n + 1)

end A244583

/-! ## A244583.P4275923245740479288

`A160664(p?[A114112(n+1)])-1`
-/

namespace A244583.P4275923245740479288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat - 1

end

end A244583.P4275923245740479288

namespace A244583

/-- `A160664(p?[A114112(n+1)])-1` -/
def P4275923245740479288.Spec : Prop :=
  ∀ n, P4275923245740479288.a n = A244583 (n + 1)

end A244583

/-! ## A244583.P4962534331556204722

`A160664(A014692(n+1)+n)-1`
-/

namespace A244583.P4962534331556204722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 (A014692 (n + 1) + (n : ℤ)).toNat - 1

end

end A244583.P4962534331556204722

namespace A244583

/-- `A160664(A014692(n+1)+n)-1` -/
def P4962534331556204722.Spec : Prop :=
  ∀ n, P4962534331556204722.a n = A244583 (n + 1)

end A244583

/-!
# A244584: a(n) = n OR 3.

The programs for A244584, the canonical program `A244584.P16738395715254007377` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244584 has offset 0).

The definition of A244584 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244584.P16738395715254007377

`or(n, 3)`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A244584

/-- `or(n, 3)` -/
def P16738395715254007377.Spec : Prop :=
  ∀ n, (P16738395715254007377.a n : ℤ) = A244584 n

theorem P16738395715254007377.correct : P16738395715254007377.Spec := by
  intro n
  simp only [A244584]

end A244584

/-! ## A244584.P14133058689977693645

`n+(3*n+3)%4`
-/

namespace A244584.P14133058689977693645
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + (3 * n + 3) % 4

end

end A244584.P14133058689977693645

namespace A244584

/-- `n+(3*n+3)%4` -/
def P14133058689977693645.Spec : Prop :=
  ∀ n, (P14133058689977693645.a n : ℤ) = A244584 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P14133058689977693645.correct : P14133058689977693645.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244584] [A244584.P14133058689977693645.a, A244584.P16738395715254007377.a] []

end A244584

/-! ## A244584.P12502605134758833276

`4*floor((n+4)/4)-1`
-/

namespace A244584.P12502605134758833276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ⌊(n + 4 : ℚ) / 4⌋ - 1

end

end A244584.P12502605134758833276

namespace A244584

/-- `4*floor((n+4)/4)-1` -/
def P12502605134758833276.Spec : Prop :=
  ∀ n, P12502605134758833276.a n = A244584 n

end A244584

/-! ## A244584.P9614962213829603360

`ogf((3+x^4)/(1-x-x^4+x^5))`
-/

namespace A244584.P9614962213829603360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 0, 0, 1] [1, -1, 0, 0, -1, 1] n

end

end A244584.P9614962213829603360

namespace A244584

/-- `ogf((3+x^4)/(1-x-x^4+x^5))` -/
def P9614962213829603360.Spec : Prop :=
  ∀ n, P9614962213829603360.a n = A244584 n

end A244584

/-! ## A244584.P16475937553152827332

`fp[fp[xor(3, n)]]`
-/

namespace A244584.P16475937553152827332
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A244584.P16475937553152827332

namespace A244584

/-- `fp[fp[xor(3, n)]]` -/
def P16475937553152827332.Spec : Prop :=
  ∀ n, (P16475937553152827332.a n : ℤ) = A244584 n

end A244584

/-! ## A244584.P10784834010277153013

`and(n, -4)+3`
-/

namespace A244584.P10784834010277153013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-4) + 3

end

end A244584.P10784834010277153013

namespace A244584

/-- `and(n, -4)+3` -/
def P10784834010277153013.Spec : Prop :=
  ∀ n, P10784834010277153013.a n = A244584 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P10784834010277153013.correct : P10784834010277153013.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244584] [A244584.P10784834010277153013.a, A244584.P16738395715254007377.a] []

end A244584

/-! ## A244584.P8224954868946440822

`xor(3, and(n, -4))`
-/

namespace A244584.P8224954868946440822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (Int.land (n : ℤ) (-4))

end

end A244584.P8224954868946440822

namespace A244584

/-- `xor(3, and(n, -4))` -/
def P8224954868946440822.Spec : Prop :=
  ∀ n, P8224954868946440822.a n = A244584 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P8224954868946440822.correct : P8224954868946440822.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244584] [A244584.P8224954868946440822.a, A244584.P16738395715254007377.a] []

end A244584

/-! ## A244584.P13395121089936212760

`3-n%4+n`
-/

namespace A244584.P13395121089936212760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ((n % 4 : ℕ) : ℤ) + (n : ℤ)

end

end A244584.P13395121089936212760

namespace A244584

/-- `3-n%4+n` -/
def P13395121089936212760.Spec : Prop :=
  ∀ n, P13395121089936212760.a n = A244584 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P13395121089936212760.correct : P13395121089936212760.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244584] [A244584.P13395121089936212760.a, A244584.P16738395715254007377.a] []

end A244584

/-! ## A244584.P16464597090772389681

`xor(3, n)%4+n`
-/

namespace A244584.P16464597090772389681
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n % 4 + n

end

end A244584.P16464597090772389681

namespace A244584

/-- `xor(3, n)%4+n` -/
def P16464597090772389681.Spec : Prop :=
  ∀ n, (P16464597090772389681.a n : ℤ) = A244584 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P16464597090772389681.correct : P16464597090772389681.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244584] [A244584.P16464597090772389681.a, A244584.P16738395715254007377.a] []

end A244584

/-! ## A244584.P3317806305125285585

`xor(3, n-and(3, n))`
-/

namespace A244584.P3317806305125285585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 ((n : ℤ) - (Nat.land 3 n : ℤ))

end

end A244584.P3317806305125285585

namespace A244584

/-- `xor(3, n-and(3, n))` -/
def P3317806305125285585.Spec : Prop :=
  ∀ n, P3317806305125285585.a n = A244584 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P3317806305125285585.correct : P3317806305125285585.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244584] [A244584.P3317806305125285585.a, A244584.P16738395715254007377.a] []

end A244584

/-! ## A244584.P14982525575799476370

`xor(n, xor(7, n)%4)`
-/

namespace A244584.P14982525575799476370
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (Nat.xor 7 n % 4)

end

end A244584.P14982525575799476370

namespace A244584

/-- `xor(n, xor(7, n)%4)` -/
def P14982525575799476370.Spec : Prop :=
  ∀ n, (P14982525575799476370.a n : ℤ) = A244584 n

end A244584

/-! ## A244584.P6115694489900550671

`xor(3, xor(n, and(3, n)))`
-/

namespace A244584.P6115694489900550671
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (Nat.xor n (Nat.land 3 n))

end

end A244584.P6115694489900550671

namespace A244584

/-- `xor(3, xor(n, and(3, n)))` -/
def P6115694489900550671.Spec : Prop :=
  ∀ n, (P6115694489900550671.a n : ℤ) = A244584 n

end A244584

/-! ## A244584.P12680538543862909356

`fp[and(n, -4)]-1`
-/

namespace A244584.P12680538543862909356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A244584.P12680538543862909356

namespace A244584

/-- `fp[and(n, -4)]-1` -/
def P12680538543862909356.Spec : Prop :=
  ∀ n, P12680538543862909356.a n = A244584 n

end A244584

/-! ## A244584.P2618283541124129258

`3-and(3-n, -4)`
-/

namespace A244584.P2618283541124129258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - Int.land (3 - (n : ℤ)) (-4)

end

end A244584.P2618283541124129258

namespace A244584

/-- `3-and(3-n, -4)` -/
def P2618283541124129258.Spec : Prop :=
  ∀ n, P2618283541124129258.a n = A244584 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P2618283541124129258.correct : P2618283541124129258.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244584] [A244584.P2618283541124129258.a, A244584.P16738395715254007377.a] []

end A244584

/-! ## A244584.P4527364982283587377

`xor(3, 4*floor(n/4))`
-/

namespace A244584.P4527364982283587377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (4 * ⌊(n : ℚ) / 4⌋)

end

end A244584.P4527364982283587377

namespace A244584

/-- `xor(3, 4*floor(n/4))` -/
def P4527364982283587377.Spec : Prop :=
  ∀ n, P4527364982283587377.a n = A244584 n

end A244584

/-! ## A244584.P14803538366322369612

`fp[n-and(3, n)]-1`
-/

namespace A244584.P14803538366322369612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.land 3 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - 1

end

end A244584.P14803538366322369612

namespace A244584

/-- `fp[n-and(3, n)]-1` -/
def P14803538366322369612.Spec : Prop :=
  ∀ n, P14803538366322369612.a n = A244584 n

end A244584

/-! ## A244584.P16045067710869374197

`fp[∑[and(2, n^3)²]]`
-/

namespace A244584.P16045067710869374197
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (n ^ 3) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A244584.P16045067710869374197

namespace A244584

/-- `fp[∑[and(2, n^3)²]]` -/
def P16045067710869374197.Spec : Prop :=
  ∀ n, (P16045067710869374197.a n : ℤ) = A244584 n

end A244584

/-! ## A244584.P7852050092396649124

`(xor(3, n)+n+3)/2`
-/

namespace A244584.P7852050092396649124
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 3 n + (n + 3) : ℚ) / 2

end

end A244584.P7852050092396649124

namespace A244584

/-- `(xor(3, n)+n+3)/2` -/
def P7852050092396649124.Spec : Prop :=
  ∀ n, P7852050092396649124.a n = (A244584 n : ℚ)

end A244584

/-! ## A244584.P9134557789299581218

`fp[4*round((n-1)/4)]`
-/

namespace A244584.P9134557789299581218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) / 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A244584.P9134557789299581218

namespace A244584

/-- `fp[4*round((n-1)/4)]` -/
def P9134557789299581218.Spec : Prop :=
  ∀ n, (P9134557789299581218.a n : ℤ) = A244584 n

end A244584

/-! ## A244584.P5343169370643068953

`a(n-4)+4` with `a(0)=3, a(1)=3, a(2)=3, a(3)=3`
-/

namespace A244584.P5343169370643068953
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 3, 3, 3] fun n a =>
  a (n - 4) + 4

end

end A244584.P5343169370643068953

namespace A244584

/-- `a(n-4)+4` -/
def P5343169370643068953.Spec : Prop :=
  ∀ n, (P5343169370643068953.a n : ℤ) = A244584 n

end A244584

/-!
# A244586: a(n) = n OR 4.

The programs for A244586, the canonical program `A244586.P7940218175795131863` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244586 has offset 0).

The definition of A244586 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244586.P7940218175795131863

`or(n, 4)`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A244586

/-- `or(n, 4)` -/
def P7940218175795131863.Spec : Prop :=
  ∀ n, (P7940218175795131863.a n : ℤ) = A244586 n

theorem P7940218175795131863.correct : P7940218175795131863.Spec := by
  intro n
  simp only [A244586]

end A244586

/-! ## A244586.P4991348261225657714

`n+4*floor((n+4)%8/4)`
-/

namespace A244586.P4991348261225657714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + 4 * ⌊(((n + 4) % 8 : ℕ) : ℚ) / 4⌋

end

end A244586.P4991348261225657714

namespace A244586

/-- `n+4*floor((n+4)%8/4)` -/
def P4991348261225657714.Spec : Prop :=
  ∀ n, P4991348261225657714.a n = A244586 n

end A244586

/-! ## A244586.P14682628688116323605

`2+n+2*(-1)^floor(n/4)`
-/

namespace A244586.P14682628688116323605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + n : ℚ) + 2 * (-1 : ℚ) ^ (⌊(n : ℚ) / 4⌋ : ℤ)

end

end A244586.P14682628688116323605

namespace A244586

/-- `2+n+2*(-1)^floor(n/4)` -/
def P14682628688116323605.Spec : Prop :=
  ∀ n, P14682628688116323605.a n = (A244586 n : ℚ)

end A244586

/-! ## A244586.P13483689801445384438

`ogf((4-3x+x^5)/(1-2x+x^2+x^4-2x^5+x^6))`
-/

namespace A244586.P13483689801445384438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -3, 0, 0, 0, 1] [1, -2, 1, 0, 1, -2, 1] n

end

end A244586.P13483689801445384438

namespace A244586

/-- `ogf((4-3x+x^5)/(1-2x+x^2+x^4-2x^5+x^6))` -/
def P13483689801445384438.Spec : Prop :=
  ∀ n, P13483689801445384438.a n = A244586 n

end A244586

/-! ## A244586.P16583487257818031244

`and(n, -5)+4`
-/

namespace A244586.P16583487257818031244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-5) + 4

end

end A244586.P16583487257818031244

namespace A244586

/-- `and(n, -5)+4` -/
def P16583487257818031244.Spec : Prop :=
  ∀ n, P16583487257818031244.a n = A244586 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P16583487257818031244.correct : P16583487257818031244.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244586] [A244586.P16583487257818031244.a, A244586.P7940218175795131863.a] []

end A244586

/-! ## A244586.P783635024762996626

`xor(4, and(n, -5))`
-/

namespace A244586.P783635024762996626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 (Int.land (n : ℤ) (-5))

end

end A244586.P783635024762996626

namespace A244586

/-- `xor(4, and(n, -5))` -/
def P783635024762996626.Spec : Prop :=
  ∀ n, P783635024762996626.a n = A244586 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P783635024762996626.correct : P783635024762996626.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244586] [A244586.P783635024762996626.a, A244586.P7940218175795131863.a] []

end A244586

/-! ## A244586.P13472698320778427878

`(n+3-xor(n, -5))/2`
-/

namespace A244586.P13472698320778427878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 3 : ℤ) - Int.xor (n : ℤ) (-5) : ℚ) / 2

end

end A244586.P13472698320778427878

namespace A244586

/-- `(n+3-xor(n, -5))/2` -/
def P13472698320778427878.Spec : Prop :=
  ∀ n, P13472698320778427878.a n = (A244586 n : ℚ)

/-- Found by the tactic `bitwise_constants`. -/
theorem P13472698320778427878.correct : P13472698320778427878.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244586] [A244586.P13472698320778427878.a, A244586.P7940218175795131863.a] []

end A244586

/-! ## A244586.P13281301418449498651

`ceil((xor(4, n)+n+3)/2)`
-/

namespace A244586.P13281301418449498651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 4 n + (n + 3) : ℚ) / 2⌉

end

end A244586.P13281301418449498651

namespace A244586

/-- `ceil((xor(4, n)+n+3)/2)` -/
def P13281301418449498651.Spec : Prop :=
  ∀ n, P13281301418449498651.a n = A244586 n

end A244586

/-! ## A244586.P5032467484190347431

`round((xor(4, n)+n+3)/2)`
-/

namespace A244586.P5032467484190347431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 4 n + (n + 3) : ℚ) / 2)

end

end A244586.P5032467484190347431

namespace A244586

/-- `round((xor(4, n)+n+3)/2)` -/
def P5032467484190347431.Spec : Prop :=
  ∀ n, P5032467484190347431.a n = A244586 n

end A244586

/-! ## A244586.P4864877498199483118

`2*n-a(n-4)` with `a(0)=4, a(1)=5, a(2)=6, a(3)=7`
-/

namespace A244586.P4864877498199483118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 5, 6, 7] fun n a =>
  (2 * n : ℤ) - a (n - 4)

end

end A244586.P4864877498199483118

namespace A244586

/-- `2*n-a(n-4)` -/
def P4864877498199483118.Spec : Prop :=
  ∀ n, P4864877498199483118.a n = A244586 n

end A244586

/-! ## A244586.P11543138840453176192

`(fo[xor(4, n-1)]+n+3)/2`
-/

namespace A244586.P11543138840453176192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 4 ((n : ℤ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + (n + 3) : ℚ) / 2

end

end A244586.P11543138840453176192

namespace A244586

/-- `(fo[xor(4, n-1)]+n+3)/2` -/
def P11543138840453176192.Spec : Prop :=
  ∀ n, P11543138840453176192.a n = (A244586 n : ℚ)

end A244586

/-! ## A244586.P7554630874268715504

`∑[2-a(n-4)]-1` with `a(0)=5, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A244586.P7554630874268715504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 1, 1, 1] fun n f1 =>
  2 - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A244586.P7554630874268715504

namespace A244586

/-- `∑[2-a(n-4)]-1` -/
def P7554630874268715504.Spec : Prop :=
  ∀ n, P7554630874268715504.a n = A244586 n

end A244586

/-! ## A244586.P10468360266273224484

`max(n, A004445(n))`
-/

namespace A244586.P10468360266273224484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (n : ℤ) (A004445 n)

end

end A244586.P10468360266273224484

namespace A244586

/-- `max(n, A004445(n))` -/
def P10468360266273224484.Spec : Prop :=
  ∀ n, P10468360266273224484.a n = A244586 n

end A244586

/-! ## A244586.P9726168240272756787

`and(A244587(n), A244588(n))`
-/

namespace A244586.P9726168240272756787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A244587 n) (A244588 n)

end

end A244586.P9726168240272756787

namespace A244586

/-- `and(A244587(n), A244588(n))` -/
def P9726168240272756787.Spec : Prop :=
  ∀ n, P9726168240272756787.a n = A244586 n

end A244586

/-! ## A244586.P14192733741691104414

`xor(A059841(n), A244587(n))`
-/

namespace A244586.P14192733741691104414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A059841 n) (A244587 n)

end

end A244586.P14192733741691104414

namespace A244586

/-- `xor(A059841(n), A244587(n))` -/
def P14192733741691104414.Spec : Prop :=
  ∀ n, P14192733741691104414.a n = A244586 n

end A244586

/-! ## A244586.P4448741348749795387

`floor(log2(A335161(n)))`
-/

namespace A244586.P4448741348749795387
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A335161 n).toNat

end

end A244586.P4448741348749795387

namespace A244586

/-- `floor(log2(A335161(n)))` -/
def P4448741348749795387.Spec : Prop :=
  ∀ n, (P4448741348749795387.a n : ℤ) = A244586 n

end A244586

/-!
# A244587: a(n) = n OR 5.

The programs for A244587, the canonical program `A244587.P12497443490309036214` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244587 has offset 0).

The definition of A244587 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244587.P12497443490309036214

`or(n, 5)`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A244587

/-- `or(n, 5)` -/
def P12497443490309036214.Spec : Prop :=
  ∀ n, (P12497443490309036214.a n : ℤ) = A244587 n

theorem P12497443490309036214.correct : P12497443490309036214.Spec := by
  intro n
  simp only [A244587]

end A244587

/-! ## A244587.P4749885047650499858

`ogf((5-3x^2+x^4+x^6)/(1-x-x^2+x^3+x^4-x^5-x^6+x^7))`
-/

namespace A244587.P4749885047650499858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 0, -3, 0, 1, 0, 1] [1, -1, -1, 1, 1, -1, -1, 1] n

end

end A244587.P4749885047650499858

namespace A244587

/-- `ogf((5-3x^2+x^4+x^6)/(1-x-x^2+x^3+x^4-x^5-x^6+x^7))` -/
def P4749885047650499858.Spec : Prop :=
  ∀ n, P4749885047650499858.a n = A244587 n

end A244587

/-! ## A244587.P7411609958363044135

`n+(n+1)%2+4*floor((n+4)%8/4)`
-/

namespace A244587.P7411609958363044135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + (n + 1) % 2 : ℕ) : ℤ) + 4 * ⌊(((n + 4) % 8 : ℕ) : ℚ) / 4⌋

end

end A244587.P7411609958363044135

namespace A244587

/-- `n+(n+1)%2+4*floor((n+4)%8/4)` -/
def P7411609958363044135.Spec : Prop :=
  ∀ n, P7411609958363044135.a n = A244587 n

end A244587

/-! ## A244587.P9891102866431728765

`(2*n+4*(-1)^floor(n/4)+(-1)^n+5)/2`
-/

namespace A244587.P9891102866431728765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℚ) + 4 * (-1 : ℚ) ^ (⌊(n : ℚ) / 4⌋ : ℤ) + ((-1) ^ n : ℚ) + 5) / 2

end

end A244587.P9891102866431728765

namespace A244587

/-- `(2*n+4*(-1)^floor(n/4)+(-1)^n+5)/2` -/
def P9891102866431728765.Spec : Prop :=
  ∀ n, P9891102866431728765.a n = (A244587 n : ℚ)

end A244587

/-! ## A244587.P13251178248020809011

`and(n, -6)+5`
-/

namespace A244587.P13251178248020809011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-6) + 5

end

end A244587.P13251178248020809011

namespace A244587

/-- `and(n, -6)+5` -/
def P13251178248020809011.Spec : Prop :=
  ∀ n, P13251178248020809011.a n = A244587 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P13251178248020809011.correct : P13251178248020809011.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244587] [A244587.P13251178248020809011.a, A244587.P12497443490309036214.a] []

end A244587

/-! ## A244587.P13217471876895853133

`xor(5, and(n, -6))`
-/

namespace A244587.P13217471876895853133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (Int.land (n : ℤ) (-6))

end

end A244587.P13217471876895853133

namespace A244587

/-- `xor(5, and(n, -6))` -/
def P13217471876895853133.Spec : Prop :=
  ∀ n, P13217471876895853133.a n = A244587 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P13217471876895853133.correct : P13217471876895853133.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244587] [A244587.P13217471876895853133.a, A244587.P12497443490309036214.a] []

end A244587

/-! ## A244587.P12566917212622817117

`5-(and(5, n)-n)`
-/

namespace A244587.P12566917212622817117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - ((Nat.land 5 n : ℤ) - (n : ℤ))

end

end A244587.P12566917212622817117

namespace A244587

/-- `5-(and(5, n)-n)` -/
def P12566917212622817117.Spec : Prop :=
  ∀ n, P12566917212622817117.a n = A244587 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P12566917212622817117.correct : P12566917212622817117.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244587] [A244587.P12566917212622817117.a, A244587.P12497443490309036214.a] []

end A244587

/-! ## A244587.P17155159826497594412

`A244586(A109613(n))`
-/

namespace A244587.P17155159826497594412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244586 (A109613 n).toNat

end

end A244587.P17155159826497594412

namespace A244587

/-- `A244586(A109613(n))` -/
def P17155159826497594412.Spec : Prop :=
  ∀ n, P17155159826497594412.a n = A244587 n

end A244587

/-! ## A244587.P72044930606272905

`A244586(n)+A059841(n)`
-/

namespace A244587.P72044930606272905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244586 n + A059841 n

end

end A244587.P72044930606272905

namespace A244587

/-- `A244586(n)+A059841(n)` -/
def P72044930606272905.Spec : Prop :=
  ∀ n, P72044930606272905.a n = A244587 n

/-- Found by the tactic `bitwise_constants_references`. -/
theorem P72044930606272905.correct : P72044930606272905.Spec := by
  sequence_tactic Tactics.bitwise_constants_references [A244587] [A244587.P72044930606272905.a, A244587.P12497443490309036214.a] [A059841, A059841.P7264174615531153985.a, A244586, A244586.P7940218175795131863.a]

end A244587

/-! ## A244587.P3418114620889464062

`A004446(and(n, A004446(n)))`
-/

namespace A244587.P3418114620889464062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004446 (Int.land (n : ℤ) (A004446 n)).toNat

end

end A244587.P3418114620889464062

namespace A244587

/-- `A004446(and(n, A004446(n)))` -/
def P3418114620889464062.Spec : Prop :=
  ∀ n, P3418114620889464062.a n = A244587 n

end A244587

/-! ## A244587.P4932831694368197944

`2*A174091(A004526(n))+1`
-/

namespace A244587.P4932831694368197944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A174091 (A004526 n).toNat + 1

end

end A244587.P4932831694368197944

namespace A244587

/-- `2*A174091(A004526(n))+1` -/
def P4932831694368197944.Spec : Prop :=
  ∀ n, P4932831694368197944.a n = A244587 n

end A244587

/-! ## A244587.P18022643411197643419

`A115419(n+1)-(A174091(n)+1)`
-/

namespace A244587.P18022643411197643419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115419 (n + 1) - (A174091 n + 1)

end

end A244587.P18022643411197643419

namespace A244587

/-- `A115419(n+1)-(A174091(n)+1)` -/
def P18022643411197643419.Spec : Prop :=
  ∀ n, P18022643411197643419.a n = A244587 n

end A244587

/-! ## A244587.P8936089158389393682

`A115419(A109613(n))-A244584(n)`
-/

namespace A244587.P8936089158389393682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115419 (A109613 n).toNat - A244584 n

end

end A244587.P8936089158389393682

namespace A244587

/-- `A115419(A109613(n))-A244584(n)` -/
def P8936089158389393682.Spec : Prop :=
  ∀ n, P8936089158389393682.a n = A244587 n

end A244587

/-! ## A244587.P5839760659571985126

`A115419(A244586(n))-A244588(n)`
-/

namespace A244587.P5839760659571985126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115419 (A244586 n).toNat - A244588 n

end

end A244587.P5839760659571985126

namespace A244587

/-- `A115419(A244586(n))-A244588(n)` -/
def P5839760659571985126.Spec : Prop :=
  ∀ n, P5839760659571985126.a n = A244587 n

end A244587

/-! ## A244587.P5564471417745161241

`A244588(A109613(n))+n-A174091(n)`
-/

namespace A244587.P5564471417745161241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244588 (A109613 n).toNat + (n : ℤ) - A174091 n

end

end A244587.P5564471417745161241

namespace A244587

/-- `A244588(A109613(n))+n-A174091(n)` -/
def P5564471417745161241.Spec : Prop :=
  ∀ n, P5564471417745161241.a n = A244587 n

end A244587

/-! ## A244587.P11983691744182696752

`A244586(A244584(n))+n-A174091(n)`
-/

namespace A244587.P11983691744182696752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244586 (A244584 n).toNat + (n : ℤ) - A174091 n

end

end A244587.P11983691744182696752

namespace A244587

/-- `A244586(A244584(n))+n-A174091(n)` -/
def P11983691744182696752.Spec : Prop :=
  ∀ n, P11983691744182696752.a n = A244587 n

/-- Found by the tactic `bitwise_constants_references`. -/
theorem P11983691744182696752.correct : P11983691744182696752.Spec := by
  sequence_tactic Tactics.bitwise_constants_references [A244587] [A244587.P11983691744182696752.a, A244587.P12497443490309036214.a] [A174091, A174091.P8346778560199504610.a, A244584, A244584.P16738395715254007377.a, A244586, A244586.P7940218175795131863.a]

end A244587

/-!
# A244588: a(n) = n OR 6.

The programs for A244588, the canonical program `A244588.P9944880604603588958` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244588 has offset 0).

The definition of A244588 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244588.P9944880604603588958

`or(n, 6)`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A244588

/-- `or(n, 6)` -/
def P9944880604603588958.Spec : Prop :=
  ∀ n, (P9944880604603588958.a n : ℤ) = A244588 n

theorem P9944880604603588958.correct : P9944880604603588958.Spec := by
  intro n
  simp only [A244588]

end A244588

/-! ## A244588.P16108835412284887051

`and(n, -7)+6`
-/

namespace A244588.P16108835412284887051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-7) + 6

end

end A244588.P16108835412284887051

namespace A244588

/-- `and(n, -7)+6` -/
def P16108835412284887051.Spec : Prop :=
  ∀ n, P16108835412284887051.a n = A244588 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P16108835412284887051.correct : P16108835412284887051.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244588] [A244588.P16108835412284887051.a, A244588.P9944880604603588958.a] []

end A244588

/-! ## A244588.P15212638132989005856

`xor(6, and(n, -7))`
-/

namespace A244588.P15212638132989005856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 6 (Int.land (n : ℤ) (-7))

end

end A244588.P15212638132989005856

namespace A244588

/-- `xor(6, and(n, -7))` -/
def P15212638132989005856.Spec : Prop :=
  ∀ n, P15212638132989005856.a n = A244588 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P15212638132989005856.correct : P15212638132989005856.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244588] [A244588.P15212638132989005856.a, A244588.P9944880604603588958.a] []

end A244588

/-! ## A244588.P17318031154460898387

`6-(and(6, n)-n)`
-/

namespace A244588.P17318031154460898387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - ((Nat.land 6 n : ℤ) - (n : ℤ))

end

end A244588.P17318031154460898387

namespace A244588

/-- `6-(and(6, n)-n)` -/
def P17318031154460898387.Spec : Prop :=
  ∀ n, P17318031154460898387.a n = A244588 n

/-- Found by the tactic `bitwise_constants`. -/
theorem P17318031154460898387.correct : P17318031154460898387.Spec := by
  sequence_tactic Tactics.bitwise_constants [A244588] [A244588.P17318031154460898387.a, A244588.P9944880604603588958.a] []

end A244588

/-! ## A244588.P12747882057779850554

`(xor(6, n)+n)/2+3`
-/

namespace A244588.P12747882057779850554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 6 n + n : ℚ) / 2 + 3

end

end A244588.P12747882057779850554

namespace A244588

/-- `(xor(6, n)+n)/2+3` -/
def P12747882057779850554.Spec : Prop :=
  ∀ n, P12747882057779850554.a n = (A244588 n : ℚ)

end A244588

/-! ## A244588.P12942909977575530091

`∑[6*(n+1)²]%8+n`
-/

namespace A244588.P12942909977575530091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 8 + n

end

end A244588.P12942909977575530091

namespace A244588

/-- `∑[6*(n+1)²]%8+n` -/
def P12942909977575530091.Spec : Prop :=
  ∀ n, (P12942909977575530091.a n : ℤ) = A244588 n

end A244588

/-! ## A244588.P14597781145557683201

`2*(3-A004526(n)%4)+n`
-/

namespace A244588.P14597781145557683201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (3 - Int.tmod (A004526 n) 4) + (n : ℤ)

end

end A244588.P14597781145557683201

namespace A244588

/-- `2*(3-A004526(n)%4)+n` -/
def P14597781145557683201.Spec : Prop :=
  ∀ n, P14597781145557683201.a n = A244588 n

end A244588

/-! ## A244588.P13635272621182365463

`A244586(A174091(n))`
-/

namespace A244588.P13635272621182365463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244586 (A174091 n).toNat

end

end A244588.P13635272621182365463

namespace A244588

/-- `A244586(A174091(n))` -/
def P13635272621182365463.Spec : Prop :=
  ∀ n, P13635272621182365463.a n = A244588 n

/-- Found by the tactic `bitwise_constants_references`. -/
theorem P13635272621182365463.correct : P13635272621182365463.Spec := by
  sequence_tactic Tactics.bitwise_constants_references [A244588] [A244588.P13635272621182365463.a, A244588.P9944880604603588958.a] [A174091, A174091.P8346778560199504610.a, A244586, A244586.P7940218175795131863.a]

end A244588

/-! ## A244588.P1850129817229967807

`A004447(and(n, A004447(n)))`
-/

namespace A244588.P1850129817229967807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004447 (Int.land (n : ℤ) (A004447 n)).toNat

end

end A244588.P1850129817229967807

namespace A244588

/-- `A004447(and(n, A004447(n)))` -/
def P1850129817229967807.Spec : Prop :=
  ∀ n, P1850129817229967807.a n = A244588 n

end A244588

/-! ## A244588.P4345134420976587804

`A115419(n+1)-(A109613(n)+1)`
-/

namespace A244588.P4345134420976587804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115419 (n + 1) - (A109613 n + 1)

end

end A244588.P4345134420976587804

namespace A244588

/-- `A115419(n+1)-(A109613(n)+1)` -/
def P4345134420976587804.Spec : Prop :=
  ∀ n, P4345134420976587804.a n = A244588 n

end A244588

/-! ## A244588.P1457002114355963138

`A115419(A174091(n))-A244584(n)`
-/

namespace A244588.P1457002114355963138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115419 (A174091 n).toNat - A244584 n

end

end A244588.P1457002114355963138

namespace A244588

/-- `A115419(A174091(n))-A244584(n)` -/
def P1457002114355963138.Spec : Prop :=
  ∀ n, P1457002114355963138.a n = A244588 n

end A244588

/-! ## A244588.P10531064865051196400

`A115419(A244586(n))-A244587(n)`
-/

namespace A244588.P10531064865051196400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115419 (A244586 n).toNat - A244587 n

end

end A244588.P10531064865051196400

namespace A244588

/-- `A115419(A244586(n))-A244587(n)` -/
def P10531064865051196400.Spec : Prop :=
  ∀ n, P10531064865051196400.a n = A244588 n

end A244588

/-! ## A244588.P6103011506764125455

`A174091(n)+A244587(n)-A109613(n)`
-/

namespace A244588.P6103011506764125455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174091 n + (A244587 n - A109613 n)

end

end A244588.P6103011506764125455

namespace A244588

/-- `A174091(n)+A244587(n)-A109613(n)` -/
def P6103011506764125455.Spec : Prop :=
  ∀ n, P6103011506764125455.a n = A244588 n

end A244588

/-! ## A244588.P14173165916297040145

`A244584(n)+A244586(n)-A109613(n)`
-/

namespace A244588.P14173165916297040145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244584 n + (A244586 n - A109613 n)

end

end A244588.P14173165916297040145

namespace A244588

/-- `A244584(n)+A244586(n)-A109613(n)` -/
def P14173165916297040145.Spec : Prop :=
  ∀ n, P14173165916297040145.a n = A244588 n

end A244588

/-! ## A244588.P7265155177952620925

`A115419(n+1)+A174091(n)-A047566(n+1)`
-/

namespace A244588.P7265155177952620925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115419 (n + 1) + (A174091 n - A047566 (n + 1))

end

end A244588.P7265155177952620925

namespace A244588

/-- `A115419(n+1)+A174091(n)-A047566(n+1)` -/
def P7265155177952620925.Spec : Prop :=
  ∀ n, P7265155177952620925.a n = A244588 n

end A244588

/-! ## A244588.P16603034233962752969

`A028242(A244587(A005843(A244586(n))))`
-/

namespace A244588.P16603034233962752969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A244587 (A005843 (A244586 n).toNat).toNat).toNat

end

end A244588.P16603034233962752969

namespace A244588

/-- `A028242(A244587(A005843(A244586(n))))` -/
def P16603034233962752969.Spec : Prop :=
  ∀ n, P16603034233962752969.a n = A244588 n

end A244588

/-!
# A244589: E.g.f. A(x) satisfies the property that the sum of the coefficients of x^k, k=0..n, in A(x)^n equals (n+1)^n.

The programs for A244589, there is no canonical definition to state claims against.
-/

/-! ## A244589.P12114197796261248225

`A162699(A117264(n))`
-/

namespace A244589.P12114197796261248225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162699 (A117264 n).toNat

end

end A244589.P12114197796261248225

/-!
# A244590: a(n) = sum( floor(k*n/8), k=1..7 ).

The programs for A244590, the canonical program `A244590.P15541902687039525621` is in `Seq.B000.C038`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A244590 has offset 0).

The definition of A244590 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A244590.P15541902687039525621

`(gcd(n, 8)-(n+8)+n*8)/2`

The canonical program, it is in `Seq.B000.C038`.
-/

namespace A244590

/-- `(gcd(n, 8)-(n+8)+n*8)/2` -/
def P15541902687039525621.Spec : Prop :=
  ∀ n, P15541902687039525621.a n = (A244590 n : ℚ)

end A244590

/-! ## A244590.P1195214870673574230

`ogf((4x^2+3x^3+5x^4+2x^5+4x^6+3x^7+7x^8)/(1-x-x^8+x^9))`
-/

namespace A244590.P1195214870673574230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4, 3, 5, 2, 4, 3, 7] [1, -1, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A244590.P1195214870673574230

namespace A244590

/-- `ogf((4x^2+3x^3+5x^4+2x^5+4x^6+3x^7+7x^8)/(1-x-x^8+x^9))` -/
def P1195214870673574230.Spec : Prop :=
  ∀ n, P1195214870673574230.a n = A244590 n

end A244590

/-! ## A244590.P4670638084710152848

`A259572(A167487(5+n)+1)`
-/

namespace A244590.P4670638084710152848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259572 (A167487 (5 + n) + 1).toNat

end

end A244590.P4670638084710152848

namespace A244590

/-- `A259572(A167487(5+n)+1)` -/
def P4670638084710152848.Spec : Prop :=
  ∀ n, P4670638084710152848.a n = A244590 n

end A244590

/-!
# A244591: Zero followed by the terms of A032924 arranged to give the unique path to the n-th node of a complete, rooted and ordered binary tree.

The programs for A244591, there is no canonical definition to state claims against.
-/

/-! ## A244591.P5297178727315463005

`A030102(eq[1, A054390(n)])`
-/

namespace A244591.P5297178727315463005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054390 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030102 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A244591.P5297178727315463005

/-! ## A244591.P9443007309381415212

`A263273(eq[1, A054390(n)])`
-/

namespace A244591.P9443007309381415212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054390 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263273 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A244591.P9443007309381415212

/-! ## A244591.P4682355997603804063

`A321464(eq[1, A054390(n)])`
-/

namespace A244591.P4682355997603804063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054390 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321464 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A244591.P4682355997603804063

/-! ## A244591.P3865332476553193517

`A321726(eq[1, A054390(n)])`
-/

namespace A244591.P3865332476553193517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054390 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321726 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A244591.P3865332476553193517

/-! ## A244591.P13047399049601826218

`A153775(A059893(n+1))-1`
-/

namespace A244591.P13047399049601826218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153775 (A059893 (n + 1)).toNat - 1

end

end A244591.P13047399049601826218

/-!
# A244593: Decimal expansion of z_c = phi^5 (where phi is the golden ratio), a lattice statistics constant which is the exact value of the critical activity of the hard hexagon model.

The programs for A244593, there is no canonical definition to state claims against.
-/

/-! ## A244593.P16845729150831911590

`A296182(n-char[1])`
-/

namespace A244593.P16845729150831911590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296182 (n - (if ∃ j, f1 j = n then 1 else 0) + 1)

end

end A244593.P16845729150831911590

/-! ## A244593.P16321773064766359518

`A239798(A159075(n)+n)`
-/

namespace A244593.P16321773064766359518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239798 ((A159075 n + (n : ℤ)).toNat + 1)

end

end A244593.P16321773064766359518

/-! ## A244593.P3625913776735380533

`gcd(A239798(n), A296182(n))`
-/

namespace A244593.P3625913776735380533
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A239798 (n + 1)) (A296182 (n + 1))

end

end A244593.P3625913776735380533

/-! ## A244593.P12087856568398633029

`abs(or(A154955(n+1), A296182(n)))`
-/

namespace A244593.P12087856568398633029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor (A154955 (n + 1)) (A296182 (n + 1))|

end

end A244593.P12087856568398633029

/-! ## A244593.P13766686903302119238

`A239798(n)-A000038(A004442(n))`
-/

namespace A244593.P13766686903302119238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239798 (n + 1) - A000038 (A004442 n).toNat

end

end A244593.P13766686903302119238

/-! ## A244593.P7129980087009492823

`A239798(n)-A000038(A008624(n))`
-/

namespace A244593.P7129980087009492823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239798 (n + 1) - A000038 (A008624 n).toNat

end

end A244593.P7129980087009492823

/-! ## A244593.P1343501455177747225

`A239798(n)-A000038(A123108(n))`
-/

namespace A244593.P1343501455177747225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239798 (n + 1) - A000038 (A123108 n).toNat

end

end A244593.P1343501455177747225

/-! ## A244593.P14915819109914737351

`A239798(n-A159075(n))-A159075(n)`
-/

namespace A244593.P14915819109914737351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239798 (((n : ℤ) - A159075 n).toNat + 1) - A159075 n

end

end A244593.P14915819109914737351

/-! ## A244593.P1081735629444210658

`A018783(A081259(a(n-2)+1))*A296182(n)` with `a(0)=1, a(1)=1`
-/

namespace A244593.P1081735629444210658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A018783 (A081259 (a (n - 2) + 1).toNat).toNat * A296182 (n + 1)

end

end A244593.P1081735629444210658

/-!
# A244594: G.f. satisfies: A(x) = (3 + A(x)^3) / (4 - x).

The programs for A244594, there is no canonical definition to state claims against.
-/

/-! ## A244594.P15544949948352992337

`A026424(A002866(n))-A112936(n)`
-/

namespace A244594.P15544949948352992337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026424 (A002866 n).toNat - A112936 n

end

end A244594.P15544949948352992337

/-! ## A244594.P14502289486089334238

`A333692(A052813(n))+A108707(n+1)`
-/

namespace A244594.P14502289486089334238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333692 (A052813 n).toNat + A108707 (n + 1)

end

end A244594.P14502289486089334238

/-!
# A244595: Prime numbers whose decimal expansion has the same digit sum as its hexadecimal expansion. Only digits 0-9 are allowed in the hex expansion.

The programs for A244595, there is no canonical definition to state claims against.
-/

/-! ## A244595.P4022839975457676501

`A244597(A077168(n))`
-/

namespace A244595.P4022839975457676501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244597 (A077168 n).toNat

end

end A244595.P4022839975457676501

/-! ## A244595.P14942000993038167443

`A060653(A244597(n+1))`
-/

namespace A244595.P14942000993038167443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060653 (A244597 (n + 1)).toNat

end

end A244595.P14942000993038167443

