import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B009.C000
import Seq.Opaque.C000
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C009
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C022
import Seq.Opaque.C024
import Tactics.Generated.keepers_merged
import Tactics.generating_function

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A403401: Class numbers associated with A162857: a(n) is the class number of Q(sqrt(-A162857(n))).

The programs for A403401, there is no canonical definition to state claims against.
-/

/-! ## A403401.P4138899622967675123

`filter[A403405(n+1), A000035(#)]`
-/

namespace A403401.P4138899622967675123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403405 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A403401.P4138899622967675123

/-! ## A403401.P15667292886757443145

`A014599(A062737(n+1))`
-/

namespace A403401.P15667292886757443145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014599 (A062737 (n + 1)).toNat

end

end A403401.P15667292886757443145

/-! ## A403401.P11764693931672801503

`A058305(A162857(n+1))`
-/

namespace A403401.P11764693931672801503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058305 (A162857 (n + 1)).toNat

end

end A403401.P11764693931672801503

/-!
# A403402: Class numbers associated with A045637: a(n) is the class number of Q(sqrt(A045637(n))).

The programs for A403402, there is no canonical definition to state claims against.
-/

/-! ## A403402.P4030726488384138993

`filter[A403406(n+1), A000035(#)]`
-/

namespace A403402.P4030726488384138993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403406 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A403402.P4030726488384138993

/-!
# A403403: Squarefree numbers of the form 4*p - 1, p prime.

The programs for A403403, there is no canonical definition to state claims against.
-/

/-! ## A403403.P16918101870887349657

`eq[A070821(n+1), A363395(n)]`
-/

namespace A403403.P16918101870887349657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070821 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363395 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A403403.P16918101870887349657

/-!
# A403404: Squarefree numbers of the form p^2 + 4, p prime.

The programs for A403404, the canonical program `A403404.P14986417858030485272` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403404 has offset 1).

The definition of A403404 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2185 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403404.P14986417858030485272

`∩[A287922(n+1), A308464(n+1)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A403404

/-- `∩[A287922(n+1), A308464(n+1)]` -/
def P14986417858030485272.Spec : Prop :=
  ∀ n, (P14986417858030485272.a n : ℤ) = A403404 (n + 1)

theorem P14986417858030485272.correct : P14986417858030485272.Spec := by
  intro n
  simp only [A403404, Nat.add_sub_cancel]

end A403404

/-! ## A403404.P9596308098520946586

`record[A013946(p?[2*n+1])]`
-/

namespace A403404.P9596308098520946586
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013946 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A403404.P9596308098520946586

namespace A403404

/-- `record[A013946(p?[2*n+1])]` -/
def P9596308098520946586.Spec : Prop :=
  ∀ n, P9596308098520946586.a n = A403404 (n + 1)

end A403404

/-! ## A403404.P5963366149435221247

`record[A259912(p?[2*n+1])]`
-/

namespace A403404.P5963366149435221247
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259912 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A403404.P5963366149435221247

namespace A403404

/-- `record[A259912(p?[2*n+1])]` -/
def P5963366149435221247.Spec : Prop :=
  ∀ n, P5963366149435221247.a n = A403404 (n + 1)

end A403404

/-! ## A403404.P4412447901770046154

`∩[A225533(n+1), A308464(n+1)]`
-/

namespace A403404.P4412447901770046154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308464 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403404.P4412447901770046154

namespace A403404

/-- `∩[A225533(n+1), A308464(n+1)]` -/
def P4412447901770046154.Spec : Prop :=
  ∀ n, (P4412447901770046154.a n : ℤ) = A403404 (n + 1)

end A403404

/-! ## A403404.P5423841299563234898

`∩[A045636(n+1), A308464(n+1)]`
-/

namespace A403404.P5423841299563234898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308464 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403404.P5423841299563234898

namespace A403404

/-- `∩[A045636(n+1), A308464(n+1)]` -/
def P5423841299563234898.Spec : Prop :=
  ∀ n, (P5423841299563234898.a n : ℤ) = A403404 (n + 1)

end A403404

/-! ## A403404.P4517458223644390400

`∩[A045636(n+1), A231754(n+1)]`
-/

namespace A403404.P4517458223644390400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403404.P4517458223644390400

namespace A403404

/-- `∩[A045636(n+1), A231754(n+1)]` -/
def P4517458223644390400.Spec : Prop :=
  ∀ n, (P4517458223644390400.a n : ℤ) = A403404 (n + 1)

end A403404

/-! ## A403404.P9377032416408414095

`∩[A231754(n+1), A287922(n+1)]`
-/

namespace A403404.P9377032416408414095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231754 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287922 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403404.P9377032416408414095

namespace A403404

/-- `∩[A231754(n+1), A287922(n+1)]` -/
def P9377032416408414095.Spec : Prop :=
  ∀ n, (P9377032416408414095.a n : ℤ) = A403404 (n + 1)

end A403404

/-! ## A403404.P14807291070071280012

`∩[A214723(n+1), A231754(n+1)]`
-/

namespace A403404.P14807291070071280012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403404.P14807291070071280012

namespace A403404

/-- `∩[A214723(n+1), A231754(n+1)]` -/
def P14807291070071280012.Spec : Prop :=
  ∀ n, (P14807291070071280012.a n : ℤ) = A403404 (n + 1)

end A403404

/-! ## A403404.P2603331721690565867

`∩[A214723(n+1), A308464(n+1)]`
-/

namespace A403404.P2603331721690565867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308464 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403404.P2603331721690565867

namespace A403404

/-- `∩[A214723(n+1), A308464(n+1)]` -/
def P2603331721690565867.Spec : Prop :=
  ∀ n, (P2603331721690565867.a n : ℤ) = A403404 (n + 1)

end A403404

/-! ## A403404.P5274061263861287227

`filter[A287922(n+1), A008966(#)]`
-/

namespace A403404.P5274061263861287227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287922 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A403404.P5274061263861287227

namespace A403404

/-- `filter[A287922(n+1), A008966(#)]` -/
def P5274061263861287227.Spec : Prop :=
  ∀ n, P5274061263861287227.a n = A403404 (n + 1)

end A403404

/-!
# A403405: Class numbers associated with A403403: a(n) is the class number of Q(sqrt(-A403403(n))).

The programs for A403405, there is no canonical definition to state claims against.
-/

/-! ## A403405.P3771369632262000643

`A058305(A403403(n+1))`
-/

namespace A403405.P3771369632262000643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058305 (A403403 (n + 1)).toNat

end

end A403405.P3771369632262000643

/-! ## A403405.P90787145802127119

`A064531(A093608(n))`
-/

namespace A403405.P90787145802127119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064531 (A093608 n).toNat

end

end A403405.P90787145802127119

/-! ## A403405.P14344987063151119767

`A265404(A298311(n))`
-/

namespace A403405.P14344987063151119767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265404 (A298311 n).toNat

end

end A403405.P14344987063151119767

/-!
# A403406: Class numbers associated with A403404: a(n) is the class number of Q(sqrt(A403404(n))).

The programs for A403406, there is no canonical definition to state claims against.
-/

/-! ## A403406.P11487999668687290034

`A202053(A403404(n+1))`
-/

namespace A403406.P11487999668687290034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202053 (A403404 (n + 1)).toNat

end

end A403406.P11487999668687290034

/-!
# A403413: Number of 2-dimensional accelerating lattice walks of n-1 steps starting at (0, 0) and ending at (n, n), where the j-th step is chosen from {(0, 0), (j, 0), (-j, 0), (0, j), (0, -j)}.

The programs for A403413, there is no canonical definition to state claims against.
-/

/-! ## A403413.P2270445540898874287

`A233761(A133102(n+1))`
-/

namespace A403413.P2270445540898874287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233761 (A133102 (n + 1)).toNat

end

end A403413.P2270445540898874287

/-! ## A403413.P4905235569660696741

`A403230(A233585(n+2))`
-/

namespace A403413.P4905235569660696741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403230 (A233585 (n + 2)).toNat

end

end A403413.P4905235569660696741

/-!
# A403414: Number of binary relations on an n-element set at distance exactly 1 from the nearest symmetric relation, where distance is the number of ordered pairs in the symmetric difference.

The programs for A403414, the canonical program `A403414.P4683743530393247690` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403414 has offset 0).

The definition of A403414 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403414.P4683743530393247690

`C(n, 2)*2^(n*(n+1)/2)`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403414

/-- `C(n, 2)*2^(n*(n+1)/2)` -/
def P4683743530393247690.Spec : Prop :=
  ∀ n, P4683743530393247690.a n = (A403414 n : ℝ)

end A403414

/-! ## A403414.P6446699712145445991

`n*(n-1)*2^(n*(n+1)/2-1)`
-/

namespace A403414.P6446699712145445991
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((n : ℤ) - 1) : ℝ) * (2 : ℝ) ^ ((n * (n + 1) : ℚ) / 2 - 1 : ℝ)

end

end A403414.P6446699712145445991

namespace A403414

/-- `n*(n-1)*2^(n*(n+1)/2-1)` -/
def P6446699712145445991.Spec : Prop :=
  ∀ n, P6446699712145445991.a n = (A403414 n : ℝ)

end A403414

/-! ## A403414.P8181005171730648820

`2^∑[n]*C(n, 2)`
-/

namespace A403414.P8181005171730648820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f1 j) * Nat.choose n 2

end

end A403414.P8181005171730648820

namespace A403414

/-- `2^∑[n]*C(n, 2)` -/
def P8181005171730648820.Spec : Prop :=
  ∀ n, (P8181005171730648820.a n : ℤ) = A403414 n

end A403414

/-! ## A403414.P4023046833760449013

`A103904(n+1)+A006125(n+1)-A095340(n+1)`
-/

namespace A403414.P4023046833760449013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103904 (n + 1) + A006125 (n + 1) - A095340 (n + 1)

end

end A403414.P4023046833760449013

namespace A403414

/-- `A103904(n+1)+A006125(n+1)-A095340(n+1)` -/
def P4023046833760449013.Spec : Prop :=
  ∀ n, P4023046833760449013.a n = A403414 n

end A403414

/-!
# A403427: Expansion of Product_{k>=1} (1 - x^k)^2 * E_4(x) * E_6(x).

The programs for A403427, there is no canonical definition to state claims against.
-/

/-! ## A403427.P3914149095556387419

`∑{#}[n, A002107(#)*A013974(n-#)]`
-/

namespace A403427.P3914149095556387419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A002107 k * A013974 (n - k)

end

end A403427.P3914149095556387419

/-!
# A403428: Expansion of Product_{k>=1} (1 - x^k)^2 * E_4(x)^2 * E_6(x).

The programs for A403428, there is no canonical definition to state claims against.
-/

/-! ## A403428.P18294345760746312343

`∑{#}[n, A002107(#)*A058550(n-#)]`
-/

namespace A403428.P18294345760746312343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A002107 k * A058550 (n - k)

end

end A403428.P18294345760746312343

/-!
# A403429: Expansion of Product_{k>=1} (1 - x^k)^4 * E_4(x).

The programs for A403429, there is no canonical definition to state claims against.
-/

/-! ## A403429.P17235848520643786586

`∑{#}[n, A000727(#)*A004009(n-#)]`
-/

namespace A403429.P17235848520643786586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000727 k * A004009 (n - k)

end

end A403429.P17235848520643786586

/-!
# A403430: Expansion of Product_{k>=1} (1 - x^k)^4 * E_4(x) * E_6(x).

The programs for A403430, there is no canonical definition to state claims against.
-/

/-! ## A403430.P13770305839688119073

`∑{#}[n, A000727(#)*A013974(n-#)]`
-/

namespace A403430.P13770305839688119073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000727 k * A013974 (n - k)

end

end A403430.P13770305839688119073

/-!
# A403431: Expansion of Product_{k>=1} (1 - x^k)^4 * E_4(x)^2.

The programs for A403431, there is no canonical definition to state claims against.
-/

/-! ## A403431.P4809864527236744065

`∑{#}[n, A000727(#)*A008410(n-#)]`
-/

namespace A403431.P4809864527236744065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000727 k * A008410 (n - k)

end

end A403431.P4809864527236744065

/-! ## A403431.P17710945115859632423

`∑{#}[n, A122266(#)*A122266(n-#)]`
-/

namespace A403431.P17710945115859632423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A122266 k * A122266 (n - k)

end

end A403431.P17710945115859632423

/-!
# A403432: Expansion of Product_{k>=1} (1 - x^k)^4 * E_4(x)^2 * E_6(x).

The programs for A403432, there is no canonical definition to state claims against.
-/

/-! ## A403432.P16648080595295064367

`∑{#}[n, A000727(#)*A058550(n-#)]`
-/

namespace A403432.P16648080595295064367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000727 k * A058550 (n - k)

end

end A403432.P16648080595295064367

/-!
# A403433: Expansion of Product_{k>=1} (1 - x^k)^4 * E_6(x).

The programs for A403433, there is no canonical definition to state claims against.
-/

/-! ## A403433.P8444504531374995597

`∑{#}[n, A000727(#)*A013973(n-#)]`
-/

namespace A403433.P8444504531374995597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000727 k * A013973 (n - k)

end

end A403433.P8444504531374995597

/-!
# A403434: Expansion of Product_{k>=1} (1 - x^k)^6 * E_4(x).

The programs for A403434, there is no canonical definition to state claims against.
-/

/-! ## A403434.P8115041729865451238

`∑{#}[n, A000729(#)*A004009(n-#)]`
-/

namespace A403434.P8115041729865451238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000729 k * A004009 (n - k)

end

end A403434.P8115041729865451238

/-!
# A403435: Expansion of Product_{k>=1} (1 - x^k)^6 * E_4(x) * E_6(x).

The programs for A403435, there is no canonical definition to state claims against.
-/

/-! ## A403435.P1122718831766597719

`∑{#}[n, A000729(#)*A013974(n-#)]`
-/

namespace A403435.P1122718831766597719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000729 k * A013974 (n - k)

end

end A403435.P1122718831766597719

/-!
# A403436: Expansion of Product_{k>=1} (1 - x^k)^6 * E_4(x)^2.

The programs for A403436, there is no canonical definition to state claims against.
-/

/-! ## A403436.P1405216905100586890

`∑{#}[n, A000729(#)*A008410(n-#)]`
-/

namespace A403436.P1405216905100586890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000729 k * A008410 (n - k)

end

end A403436.P1405216905100586890

/-!
# A403437: Expansion of Product_{k>=1} (1 - x^k)^6 * E_4(x)^2 * E_6(x).

The programs for A403437, there is no canonical definition to state claims against.
-/

/-! ## A403437.P69789499752541171

`∑{#}[n, A000729(#)*A058550(n-#)]`
-/

namespace A403437.P69789499752541171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000729 k * A058550 (n - k)

end

end A403437.P69789499752541171

/-!
# A403438: Expansion of Product_{k>=1} (1 - x^k)^6 * E_6(x).

The programs for A403438, there is no canonical definition to state claims against.
-/

/-! ## A403438.P5122033153600460824

`∑{#}[n, A000729(#)*A013973(n-#)]`
-/

namespace A403438.P5122033153600460824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000729 k * A013973 (n - k)

end

end A403438.P5122033153600460824

/-!
# A403439: Expansion of Product_{k>=1} (1 - x^k)^8 * E_4(x) * E_6(x).

The programs for A403439, there is no canonical definition to state claims against.
-/

/-! ## A403439.P16736006509537539428

`∑{#}[n, A000731(#)*A013974(n-#)]`
-/

namespace A403439.P16736006509537539428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000731 k * A013974 (n - k)

end

end A403439.P16736006509537539428

/-!
# A403440: Expansion of Product_{k>=1} (1 - x^k)^8 * E_4(x)^2.

The programs for A403440, there is no canonical definition to state claims against.
-/

/-! ## A403440.P13348315934146376421

`∑{#}[n, A000731(#)*A008410(n-#)]`
-/

namespace A403440.P13348315934146376421
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000731 k * A008410 (n - k)

end

end A403440.P13348315934146376421

/-! ## A403440.P2635528643860512923

`∑{#}[n, A403429(#)*A403429(n-#)]`
-/

namespace A403440.P2635528643860512923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A403429 k * A403429 (n - k)

end

end A403440.P2635528643860512923

/-!
# A403441: Expansion of Product_{k>=1} (1 - x^k)^8 * E_4(x)^2 * E_6(x).

The programs for A403441, there is no canonical definition to state claims against.
-/

/-! ## A403441.P16205902459392066968

`∑{#}[n, A000731(#)*A058550(n-#)]`
-/

namespace A403441.P16205902459392066968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000731 k * A058550 (n - k)

end

end A403441.P16205902459392066968

/-!
# A403442: Expansion of Product_{k>=1} (1 - x^k)^8 * E_6(x).

The programs for A403442, there is no canonical definition to state claims against.
-/

/-! ## A403442.P13123241676407051740

`∑{#}[n, A000731(#)*A013973(n-#)]`
-/

namespace A403442.P13123241676407051740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000731 k * A013973 (n - k)

end

end A403442.P13123241676407051740

/-!
# A403443: Expansion of Product_{k>=1} (1 - x^k)^10 * E_4(x) * E_6(x).

The programs for A403443, there is no canonical definition to state claims against.
-/

/-! ## A403443.P17549053353075128616

`∑{#}[n, A010818(#)*A013974(n-#)]`
-/

namespace A403443.P17549053353075128616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A010818 k * A013974 (n - k)

end

end A403443.P17549053353075128616

/-!
# A403444: Expansion of Product_{k>=1} (1 - x^k)^10 * E_6(x).

The programs for A403444, there is no canonical definition to state claims against.
-/

/-! ## A403444.P7464543354015911407

`∑{#}[n, A010818(#)*A013973(n-#)]`
-/

namespace A403444.P7464543354015911407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A010818 k * A013973 (n - k)

end

end A403444.P7464543354015911407

/-!
# A403445: Expansion of Product_{k>=1} (1 - x^k)^14 * E_4(x).

The programs for A403445, there is no canonical definition to state claims against.
-/

/-! ## A403445.P15193078449902779289

`∑{#}[n, A010821(#)*A004009(n-#)]`
-/

namespace A403445.P15193078449902779289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A010821 k * A004009 (n - k)

end

end A403445.P15193078449902779289

/-!
# A403446: Expansion of Product_{k>=1} (1 - x^k)^14 * E_4(x)^2.

The programs for A403446, there is no canonical definition to state claims against.
-/

/-! ## A403446.P14219143338186497276

`∑{#}[n, A010821(#)*A008410(n-#)]`
-/

namespace A403446.P14219143338186497276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A010821 k * A008410 (n - k)

end

end A403446.P14219143338186497276

/-!
# A403447: Expansion of Product_{k>=1} (1 - x^k)^16 * E_4(x).

The programs for A403447, there is no canonical definition to state claims against.
-/

/-! ## A403447.P9121798157367745890

`∑{#}[n, A000739(#)*A004009(n-#)]`
-/

namespace A403447.P9121798157367745890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000739 k * A004009 (n - k)

end

end A403447.P9121798157367745890

/-!
# A403448: Expansion of Product_{k>=1} (1 - x^k)^16 * E_4(x) * E_6(x).

The programs for A403448, there is no canonical definition to state claims against.
-/

/-! ## A403448.P13655893286198185090

`∑{#}[n, A000739(#)*A013974(n-#)]`
-/

namespace A403448.P13655893286198185090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000739 k * A013974 (n - k)

end

end A403448.P13655893286198185090

/-!
# A403449: Expansion of Product_{k>=1} (1 - x^k)^16 * E_6(x).

The programs for A403449, there is no canonical definition to state claims against.
-/

/-! ## A403449.P12854788816264720867

`∑{#}[n, A000739(#)*A013973(n-#)]`
-/

namespace A403449.P12854788816264720867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000739 k * A013973 (n - k)

end

end A403449.P12854788816264720867

/-!
# A403450: Expansion of Product_{k>=1} (1 - x^k)^18 * E_4(x).

The programs for A403450, there is no canonical definition to state claims against.
-/

/-! ## A403450.P15896851560495731365

`∑{#}[n, A010824(#)*A004009(n-#)]`
-/

namespace A403450.P15896851560495731365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A010824 k * A004009 (n - k)

end

end A403450.P15896851560495731365

/-!
# A403451: Expansion of Product_{k>=1} (1 - x^k)^18 * E_4(x)^2.

The programs for A403451, there is no canonical definition to state claims against.
-/

/-! ## A403451.P16102722319792437229

`∑{#}[n, A010824(#)*A008410(n-#)]`
-/

namespace A403451.P16102722319792437229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A010824 k * A008410 (n - k)

end

end A403451.P16102722319792437229

/-!
# A403452: Expansion of Product_{k>=1} (1 - x^k)^20 * E_6(x).

The programs for A403452, there is no canonical definition to state claims against.
-/

/-! ## A403452.P5100339356393021245

`∑{#}[n, A010826(#)*A013973(n-#)]`
-/

namespace A403452.P5100339356393021245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A010826 k * A013973 (n - k)

end

end A403452.P5100339356393021245

/-!
# A403453: Expansion of Product_{k>=1} (1 - x^k)^22 * E_4(x).

The programs for A403453, there is no canonical definition to state claims against.
-/

/-! ## A403453.P7705575439410304838

`∑{#}[n, A010828(#)*A004009(n-#)]`
-/

namespace A403453.P7705575439410304838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A010828 k * A004009 (n - k)

end

end A403453.P7705575439410304838

/-!
# A403454: Expansion of Product_{k>=1} (1 - x^k)^4 * E_2(x).

The programs for A403454, there is no canonical definition to state claims against.
-/

/-! ## A403454.P4802904104144515500

`(6*n+1)*A000727(n)`
-/

namespace A403454.P4802904104144515500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * n + 1 : ℤ) * A000727 n

end

end A403454.P4802904104144515500

/-! ## A403454.P15946801387449432911

`∑{#}[n, A000727(#)*A006352(n-#)]`
-/

namespace A403454.P15946801387449432911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000727 k * A006352 (n - k)

end

end A403454.P15946801387449432911

/-! ## A403454.P2824379483399735505

`A000727(n)*A016921(n)`
-/

namespace A403454.P2824379483399735505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000727 n * A016921 n

end

end A403454.P2824379483399735505

/-!
# A403455: Expansion of Product_{k>=1} (1 - x^k)^6 * E_2(x).

The programs for A403455, there is no canonical definition to state claims against.
-/

/-! ## A403455.P2940771957821358940

`(4*n+1)*A000729(n)`
-/

namespace A403455.P2940771957821358940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 : ℤ) * A000729 n

end

end A403455.P2940771957821358940

/-! ## A403455.P14750877005516629559

`∑{#}[n, A000729(#)*A006352(n-#)]`
-/

namespace A403455.P14750877005516629559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000729 k * A006352 (n - k)

end

end A403455.P14750877005516629559

/-! ## A403455.P16579923651374859755

`A000729(n)*A016813(n)`
-/

namespace A403455.P16579923651374859755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000729 n * A016813 n

end

end A403455.P16579923651374859755

/-!
# A403456: Expansion of Product_{k>=1} (1 - x^k)^8 * E_2(x).

The programs for A403456, there is no canonical definition to state claims against.
-/

/-! ## A403456.P13475874406789429895

`(3*n+1)*A000731(n)`
-/

namespace A403456.P13475874406789429895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 1 : ℤ) * A000731 n

end

end A403456.P13475874406789429895

/-! ## A403456.P12432151227625763897

`∑{#}[n, A000731(#)*A006352(n-#)]`
-/

namespace A403456.P12432151227625763897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000731 k * A006352 (n - k)

end

end A403456.P12432151227625763897

/-! ## A403456.P5652482880944262278

`A000731(n)*A016777(n)`
-/

namespace A403456.P5652482880944262278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000731 n * A016777 n

end

end A403456.P5652482880944262278

/-!
# A403477: Primes equal to perimeter + inradius of a primitive Pythagorean triple.

The programs for A403477, there is no canonical definition to state claims against.
-/

/-! ## A403477.P8171704689319248606

`p?[A403478(n+1)]`
-/

namespace A403477.P8171704689319248606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A403477.P8171704689319248606

/-! ## A403477.P9202739233508981139

`∩[A038889(n+1), A403478(n+1)]`
-/

namespace A403477.P9202739233508981139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038889 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P9202739233508981139

/-! ## A403477.P18284661429900592067

`∩[A296938(n+1), A403478(n+1)]`
-/

namespace A403477.P18284661429900592067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296938 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P18284661429900592067

/-! ## A403477.P953329570361935495

`∩[A065396(n+1), A403478(n+1)]`
-/

namespace A403477.P953329570361935495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P953329570361935495

/-! ## A403477.P5826099992408252009

`∩[A071621(n+1), A403478(n+1)]`
-/

namespace A403477.P5826099992408252009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P5826099992408252009

/-! ## A403477.P14861107195983054976

`∩[A078138(n+1), A403478(n+1)]`
-/

namespace A403477.P14861107195983054976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078138 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P14861107195983054976

/-! ## A403477.P14108561855576948990

`∩[A106118(n+1), A403478(n+1)]`
-/

namespace A403477.P14108561855576948990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106118 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P14108561855576948990

/-! ## A403477.P12613490264743462697

`∩[A138837(n+1), A403478(n+1)]`
-/

namespace A403477.P12613490264743462697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138837 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P12613490264743462697

/-! ## A403477.P16364705130644884138

`∩[A000040(n+1), A403478(n+1)]`
-/

namespace A403477.P16364705130644884138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P16364705130644884138

/-! ## A403477.P14641559398687122597

`∩[A004139(n+1), A403478(n+1)]`
-/

namespace A403477.P14641559398687122597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P14641559398687122597

/-! ## A403477.P566529254692022246

`∩[A006005(n+1), A403478(n+1)]`
-/

namespace A403477.P566529254692022246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P566529254692022246

/-! ## A403477.P2276565148759062373

`∩[A008578(n+1), A403478(n+1)]`
-/

namespace A403477.P2276565148759062373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P2276565148759062373

/-! ## A403477.P10329731487219621213

`∩[A033946(n+1), A403478(n+1)]`
-/

namespace A403477.P10329731487219621213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P10329731487219621213

/-! ## A403477.P16517618150981980578

`∩[A045319(n+1), A403478(n+1)]`
-/

namespace A403477.P16517618150981980578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P16517618150981980578

/-! ## A403477.P1328409465720748496

`∩[A045344(n+1), A403478(n+1)]`
-/

namespace A403477.P1328409465720748496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P1328409465720748496

/-! ## A403477.P14906908722070590091

`∩[A046022(n+1), A403478(n+1)]`
-/

namespace A403477.P14906908722070590091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P14906908722070590091

/-! ## A403477.P12097995579539183727

`∩[A051948(n+1), A403478(n+1)]`
-/

namespace A403477.P12097995579539183727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P12097995579539183727

/-! ## A403477.P11815952246081350747

`∩[A053813(n+1), A403478(n+1)]`
-/

namespace A403477.P11815952246081350747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P11815952246081350747

/-! ## A403477.P14042854864137098843

`∩[A065091(n+1), A403478(n+1)]`
-/

namespace A403477.P14042854864137098843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P14042854864137098843

/-! ## A403477.P4943679083074938442

`∩[A066050(n+1), A403478(n+1)]`
-/

namespace A403477.P4943679083074938442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403478 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403477.P4943679083074938442

/-!
# A403479: Number of unlabeled digraphs with n vertices that are both self-complementary and self-converse.

The programs for A403479, there is no canonical definition to state claims against.
-/

/-! ## A403479.P8038950328760851907

`A274883(A108567(n))`
-/

namespace A403479.P8038950328760851907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274883 (A108567 n).toNat

end

end A403479.P8038950328760851907

/-! ## A403479.P17093651093181736794

`A368523(A274538(n))`
-/

namespace A403479.P17093651093181736794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368523 (A274538 n).toNat

end

end A403479.P17093651093181736794

/-!
# A403481: a(n) = (2^n - 2)*(2^n - 1) + 1.

The programs for A403481, the canonical program `A403481.P11102778170253497679` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403481 has offset 0).

The definition of A403481 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^n-2)*(2^n-1)+1` (program `A403481.P11102778170253497679`, by `A403481.P11102778170253497679.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A403481.P16683316221315848720

`ogf((1-6x+14x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A403481.P16683316221315848720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 14] [1, -7, 14, -8] n

end

end A403481.P16683316221315848720

namespace A403481

/-- `ogf((1-6x+14x^2)/(1-7x+14x^2-8x^3))` -/
def P16683316221315848720.Spec : Prop :=
  ∀ n, P16683316221315848720.a n = A403481 n

/-- Found by the tactic `generating_function`. -/
theorem P16683316221315848720.correct : P16683316221315848720.Spec := by
  sequence_tactic Tactics.generating_function [A403481] [A403481.P16683316221315848720.a, A403481.P11102778170253497679.a] [] {numerator := [1, -6, 14], denominator := [1, -7, 14, -8], expansion := "program", features := []}

end A403481

/-! ## A403481.P15372608288691999231

`4^n-3*2^n+3`
-/

namespace A403481.P15372608288691999231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) - (3 * 2 ^ n : ℤ) + 3

end

end A403481.P15372608288691999231

namespace A403481

/-- `4^n-3*2^n+3` -/
def P15372608288691999231.Spec : Prop :=
  ∀ n, P15372608288691999231.a n = A403481 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15372608288691999231.correct : P15372608288691999231.Spec := by
  sequence_tactic Tactics.keepers_merged [A403481] [A403481.P15372608288691999231.a, A403481.P11102778170253497679.a] []

end A403481

/-! ## A403481.P11102778170253497679

`(2^n-2)*(2^n-1)+1`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403481

/-- `(2^n-2)*(2^n-1)+1` -/
def P11102778170253497679.Spec : Prop :=
  ∀ n, P11102778170253497679.a n = A403481 n

theorem P11102778170253497679.correct : P11102778170253497679.Spec := by
  intro n
  simp only [A403481]

end A403481

/-! ## A403481.P6266903101362882233

`4^n-∑[2*a(n-1)]` with `a(0)=0, a(1)=3`
-/

namespace A403481.P6266903101362882233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A403481.P6266903101362882233

namespace A403481

/-- `4^n-∑[2*a(n-1)]` -/
def P6266903101362882233.Spec : Prop :=
  ∀ n, P6266903101362882233.a n = A403481 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6266903101362882233.correct : P6266903101362882233.Spec := by
  sequence_tactic Tactics.keepers_merged [A403481] [A403481.P6266903101362882233.f1, A403481.P6266903101362882233.a, A403481.P11102778170253497679.a] []

end A403481

/-! ## A403481.P17203471591144811396

`xor(A024036(n), A131128(n))`
-/

namespace A403481.P17203471591144811396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A024036 n) (A131128 n)

end

end A403481.P17203471591144811396

namespace A403481

/-- `xor(A024036(n), A131128(n))` -/
def P17203471591144811396.Spec : Prop :=
  ∀ n, P17203471591144811396.a n = A403481 n

end A403481

/-! ## A403481.P15631016780950793113

`xor(A048578(n), A170939(n))`
-/

namespace A403481.P15631016780950793113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A048578 n) (A170939 n)

end

end A403481.P15631016780950793113

namespace A403481

/-- `xor(A048578(n), A170939(n))` -/
def P15631016780950793113.Spec : Prop :=
  ∀ n, P15631016780950793113.a n = A403481 n

end A403481

/-! ## A403481.P8266045407033872944

`xor(A088037(n+1), A164094(n))`
-/

namespace A403481.P8266045407033872944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A088037 (n + 1)) (A164094 n)

end

end A403481.P8266045407033872944

namespace A403481

/-- `xor(A088037(n+1), A164094(n))` -/
def P8266045407033872944.Spec : Prop :=
  ∀ n, P8266045407033872944.a n = A403481 n

end A403481

/-! ## A403481.P2052335323560354064

`A002042(n)%A092431(n+1)`
-/

namespace A403481.P2052335323560354064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002042 n) (A092431 (n + 1))

end

end A403481.P2052335323560354064

namespace A403481

/-- `A002042(n)%A092431(n+1)` -/
def P2052335323560354064.Spec : Prop :=
  ∀ n, P2052335323560354064.a n = A403481 n

end A403481

/-! ## A403481.P16267463853858985152

`A086221(n+1)%A156760(n)`
-/

namespace A403481.P16267463853858985152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086221 (n + 1)) (A156760 n)

end

end A403481.P16267463853858985152

namespace A403481

/-- `A086221(n+1)%A156760(n)` -/
def P16267463853858985152.Spec : Prop :=
  ∀ n, P16267463853858985152.a n = A403481 n

end A403481

/-!
# A403484: Exponent of the highest power of 2 dividing the n-th Perrin number A001608(n).

The programs for A403484, the canonical program `A403484.P4577954293149009905` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403484 has offset 2).

The definition of A403484 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403484.P4577954293149009905

`A007814(A001608(n+2))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A403484

/-- `A007814(A001608(n+2))` -/
def P4577954293149009905.Spec : Prop :=
  ∀ n, P4577954293149009905.a n = A403484 (n + 2)

theorem P4577954293149009905.correct : P4577954293149009905.Spec := by
  intro n
  simp only [A403484, Nat.add_sub_cancel]

end A403484

/-! ## A403484.P869729162917856353

`val(A001608(n+2), 2)`
-/

namespace A403484.P869729162917856353
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A001608 (n + 2)).toNat 2

end

end A403484.P869729162917856353

namespace A403484

/-- `val(A001608(n+2), 2)` -/
def P869729162917856353.Spec : Prop :=
  ∀ n, (P869729162917856353.a n : ℤ) = A403484 (n + 2)

end A403484

/-! ## A403484.P10678889282232440467

`val(A231101(n+2), 2)`
-/

namespace A403484.P10678889282232440467
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A231101 (n + 2)).toNat 2

end

end A403484.P10678889282232440467

namespace A403484

/-- `val(A231101(n+2), 2)` -/
def P10678889282232440467.Spec : Prop :=
  ∀ n, (P10678889282232440467.a n : ℤ) = A403484 (n + 2)

end A403484

/-! ## A403484.P7596486754014085865

`val(A192932(n+2), 4)`
-/

namespace A403484.P7596486754014085865
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A192932 (n + 2)).toNat 4

end

end A403484.P7596486754014085865

namespace A403484

/-- `val(A192932(n+2), 4)` -/
def P7596486754014085865.Spec : Prop :=
  ∀ n, (P7596486754014085865.a n : ℤ) = A403484 (n + 2)

end A403484

/-! ## A403484.P16063914485088972545

`A363805(A075676(n))`
-/

namespace A403484.P16063914485088972545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363805 (A075676 n).toNat

end

end A403484.P16063914485088972545

namespace A403484

/-- `A363805(A075676(n))` -/
def P16063914485088972545.Spec : Prop :=
  ∀ n, P16063914485088972545.a n = A403484 (n + 2)

end A403484

/-!
# A403485: Exponent of the highest power of 2 dividing P(n), where P(n) = A000931(n+5) is the (n+5)-th Padovan number.

The programs for A403485, the canonical program `A403485.P3678370575158170934` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403485 has offset 0).

The definition of A403485 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403485.P3678370575158170934

`A007814(A000931(n+5))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A403485

/-- `A007814(A000931(n+5))` -/
def P3678370575158170934.Spec : Prop :=
  ∀ n, P3678370575158170934.a n = A403485 n

theorem P3678370575158170934.correct : P3678370575158170934.Spec := by
  intro n
  simp only [A403485]

end A403485

/-! ## A403485.P14614406251069917213

`val(A134816(n+1), 2)`
-/

namespace A403485.P14614406251069917213
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A134816 (n + 1)).toNat 2

end

end A403485.P14614406251069917213

namespace A403485

/-- `val(A134816(n+1), 2)` -/
def P14614406251069917213.Spec : Prop :=
  ∀ n, (P14614406251069917213.a n : ℤ) = A403485 n

end A403485

/-! ## A403485.P12556799176361736840

`val(A182097(n+2), 2)`
-/

namespace A403485.P12556799176361736840
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A182097 (n + 2)).toNat 2

end

end A403485.P12556799176361736840

namespace A403485

/-- `val(A182097(n+2), 2)` -/
def P12556799176361736840.Spec : Prop :=
  ∀ n, (P12556799176361736840.a n : ℤ) = A403485 n

end A403485

/-! ## A403485.P16381408833127674757

`A007814(A134816(n+1))`
-/

namespace A403485.P16381408833127674757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A134816 (n + 1)).toNat

end

end A403485.P16381408833127674757

namespace A403485

/-- `A007814(A134816(n+1))` -/
def P16381408833127674757.Spec : Prop :=
  ∀ n, P16381408833127674757.a n = A403485 n

end A403485

/-! ## A403485.P1749454944059323966

`val(A290821(n+1), 2)`
-/

namespace A403485.P1749454944059323966
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A290821 (n + 1)).toNat 2

end

end A403485.P1749454944059323966

namespace A403485

/-- `val(A290821(n+1), 2)` -/
def P1749454944059323966.Spec : Prop :=
  ∀ n, (P1749454944059323966.a n : ℤ) = A403485 n

end A403485

/-!
# A403486: Exponent of the highest power of 2 dividing P(n) + 1, where P(n) = A001608(n) is the n-th Perrin number.

The programs for A403486, the canonical program `A403486.P8839778641653266259` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403486 has offset 0).

The definition of A403486 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403486.P8839778641653266259

`A007814(A001608(n)+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A403486

/-- `A007814(A001608(n)+1)` -/
def P8839778641653266259.Spec : Prop :=
  ∀ n, P8839778641653266259.a n = A403486 n

theorem P8839778641653266259.correct : P8839778641653266259.Spec := by
  intro n
  simp only [A403486]

end A403486

/-! ## A403486.P2464577500316166853

`A170942(A179283(n+2))`
-/

namespace A403486.P2464577500316166853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170942 (A179283 (n + 2)).toNat

end

end A403486.P2464577500316166853

namespace A403486

/-- `A170942(A179283(n+2))` -/
def P2464577500316166853.Spec : Prop :=
  ∀ n, P2464577500316166853.a n = A403486 n

end A403486

/-!
# A403487: Exponent of the highest power of 2 dividing P(n) - 1, where P(n) = A000931(n+5) is the (n+5)-th Padovan number.

The programs for A403487, the canonical program `A403487.P10513891414598319348` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403487 has offset 3).

The definition of A403487 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403487.P10513891414598319348

`A007814(A023434(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A403487

/-- `A007814(A023434(n+1))` -/
def P10513891414598319348.Spec : Prop :=
  ∀ n, P10513891414598319348.a n = A403487 (n + 3)

theorem P10513891414598319348.correct : P10513891414598319348.Spec := by
  intro n
  simp only [A403487, Nat.add_sub_cancel]

end A403487

/-! ## A403487.P5351811107171894334

`A007814(A000931(n+8)-1)`
-/

namespace A403487.P5351811107171894334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A000931 (n + 8) - 1).toNat

end

end A403487.P5351811107171894334

namespace A403487

/-- `A007814(A000931(n+8)-1)` -/
def P5351811107171894334.Spec : Prop :=
  ∀ n, P5351811107171894334.a n = A403487 (n + 3)

end A403487

/-! ## A403487.P6811335584970033081

`val(A023434(n+1), 2)`
-/

namespace A403487.P6811335584970033081
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A023434 (n + 1)).toNat 2

end

end A403487.P6811335584970033081

namespace A403487

/-- `val(A023434(n+1), 2)` -/
def P6811335584970033081.Spec : Prop :=
  ∀ n, (P6811335584970033081.a n : ℤ) = A403487 (n + 3)

end A403487

/-! ## A403487.P16195167261739443534

`A105243(A001843(n+4))`
-/

namespace A403487.P16195167261739443534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105243 (A001843 (n + 4)).toNat

end

end A403487.P16195167261739443534

namespace A403487

/-- `A105243(A001843(n+4))` -/
def P16195167261739443534.Spec : Prop :=
  ∀ n, P16195167261739443534.a n = A403487 (n + 3)

end A403487

/-! ## A403487.P3494288677539785651

`A219238(A326399(A004273(A229035(n+1))))`
-/

namespace A403487.P3494288677539785651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219238 (A326399 (A004273 (A229035 (n + 1)).toNat).toNat).toNat

end

end A403487.P3494288677539785651

namespace A403487

/-- `A219238(A326399(A004273(A229035(n+1))))` -/
def P3494288677539785651.Spec : Prop :=
  ∀ n, P3494288677539785651.a n = A403487 (n + 3)

end A403487

/-!
# A403488: Exponent of the highest power of 3 dividing A000930(n-1) - 1.

The programs for A403488, the canonical program `A403488.P16674803357373542763` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403488 has offset 4).

The definition of A403488 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403488.P16674803357373542763

`A007949(A077868(n))`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A403488

/-- `A007949(A077868(n))` -/
def P16674803357373542763.Spec : Prop :=
  ∀ n, P16674803357373542763.a n = A403488 (n + 4)

theorem P16674803357373542763.correct : P16674803357373542763.Spec := by
  intro n
  simp only [A403488, Nat.add_sub_cancel]

end A403488

/-! ## A403488.P5255558691794034684

`A007949(A000930(n+3)-1)`
-/

namespace A403488.P5255558691794034684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A000930 (n + 3) - 1).toNat

end

end A403488.P5255558691794034684

namespace A403488

/-- `A007949(A000930(n+3)-1)` -/
def P5255558691794034684.Spec : Prop :=
  ∀ n, P5255558691794034684.a n = A403488 (n + 4)

end A403488

/-! ## A403488.P3336145334000951151

`val(A077868(n), 3)`
-/

namespace A403488.P3336145334000951151
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A077868 n).toNat 3

end

end A403488.P3336145334000951151

namespace A403488

/-- `val(A077868(n), 3)` -/
def P3336145334000951151.Spec : Prop :=
  ∀ n, (P3336145334000951151.a n : ℤ) = A403488 (n + 4)

end A403488

/-! ## A403488.P14786837680085068485

`A403492(2*A077868(n))`
-/

namespace A403488.P14786837680085068485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403492 (2 * A077868 n).toNat

end

end A403488.P14786837680085068485

namespace A403488

/-- `A403492(2*A077868(n))` -/
def P14786837680085068485.Spec : Prop :=
  ∀ n, P14786837680085068485.a n = A403488 (n + 4)

end A403488

/-! ## A403488.P15852524300236680638

`A292252(A104880(n))`
-/

namespace A403488.P15852524300236680638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292252 (A104880 n).toNat

end

end A403488.P15852524300236680638

namespace A403488

/-- `A292252(A104880(n))` -/
def P15852524300236680638.Spec : Prop :=
  ∀ n, P15852524300236680638.a n = A403488 (n + 4)

end A403488

/-!
# A403489: Exponent of the highest power of 3 dividing A000930(n-1) + 1.

The programs for A403489, the canonical program `A403489.P2002025276509004442` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403489 has offset 1).

The definition of A403489 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403489.P2002025276509004442

`A227835(and(n+1, n+3))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A403489

/-- `A227835(and(n+1, n+3))` -/
def P2002025276509004442.Spec : Prop :=
  ∀ n, P2002025276509004442.a n = A403489 (n + 1)

theorem P2002025276509004442.correct : P2002025276509004442.Spec := by
  intro n
  simp only [A403489, Nat.add_sub_cancel]

end A403489

/-! ## A403489.P8506362520918772352

`val(A224868(n+2), 3)`
-/

namespace A403489.P8506362520918772352
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A224868 (n + 2)).toNat 3

end

end A403489.P8506362520918772352

namespace A403489

/-- `val(A224868(n+2), 3)` -/
def P8506362520918772352.Spec : Prop :=
  ∀ n, (P8506362520918772352.a n : ℤ) = A403489 (n + 1)

end A403489

/-! ## A403489.P9233742251519792715

`val(A302506(n+3), 9)`
-/

namespace A403489.P9233742251519792715
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A302506 (n + 3)).toNat 9

end

end A403489.P9233742251519792715

namespace A403489

/-- `val(A302506(n+3), 9)` -/
def P9233742251519792715.Spec : Prop :=
  ∀ n, (P9233742251519792715.a n : ℤ) = A403489 (n + 1)

end A403489

/-! ## A403489.P6581413334727213291

`val(A049864(n+3), 3)`
-/

namespace A403489.P6581413334727213291
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A049864 (n + 3)).toNat 3

end

end A403489.P6581413334727213291

namespace A403489

/-- `val(A049864(n+3), 3)` -/
def P6581413334727213291.Spec : Prop :=
  ∀ n, (P6581413334727213291.a n : ℤ) = A403489 (n + 1)

end A403489

/-! ## A403489.P15083036496293465303

`val(A049867(n+3), 3)`
-/

namespace A403489.P15083036496293465303
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A049867 (n + 3)).toNat 3

end

end A403489.P15083036496293465303

namespace A403489

/-- `val(A049867(n+3), 3)` -/
def P15083036496293465303.Spec : Prop :=
  ∀ n, (P15083036496293465303.a n : ℤ) = A403489 (n + 1)

end A403489

/-! ## A403489.P4890266453259415885

`val(A259596(n+3), 6)`
-/

namespace A403489.P4890266453259415885
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A259596 (n + 3)).toNat 6

end

end A403489.P4890266453259415885

namespace A403489

/-- `val(A259596(n+3), 6)` -/
def P4890266453259415885.Spec : Prop :=
  ∀ n, (P4890266453259415885.a n : ℤ) = A403489 (n + 1)

end A403489

/-!
# A403490: Exponent of the highest power of 2 dividing the n-th Lucas number A000032(n).

The programs for A403490, the canonical program `A403490.P7284292749621840977` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403490 has offset 0).

The definition of A403490 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403490.P7284292749621840977

`a(n-6)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2, a(4)=0, a(5)=0`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403490

/-- `a(n-6)` -/
def P7284292749621840977.Spec : Prop :=
  ∀ n, (P7284292749621840977.a n : ℤ) = A403490 n

theorem P7284292749621840977.correct : P7284292749621840977.Spec := by
  intro n
  simp only [A403490]

end A403490

/-!
# A403491: Exponent of the highest power of 2 dividing A077939(n-1).

The programs for A403491, the canonical program `A403491.P1867855389177690549` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403491 has offset 1).

The definition of A403491 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 247 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403491.P1867855389177690549

`val(A077939(n), 2)`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A403491

/-- `val(A077939(n), 2)` -/
def P1867855389177690549.Spec : Prop :=
  ∀ n, (P1867855389177690549.a n : ℤ) = A403491 (n + 1)

theorem P1867855389177690549.correct : P1867855389177690549.Spec := by
  intro n
  simp only [A403491, Nat.add_sub_cancel]

end A403491

/-! ## A403491.P4780305894255561604

`A275342(A118244(n+1))`
-/

namespace A403491.P4780305894255561604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275342 (A118244 (n + 1)).toNat

end

end A403491.P4780305894255561604

namespace A403491

/-- `A275342(A118244(n+1))` -/
def P4780305894255561604.Spec : Prop :=
  ∀ n, P4780305894255561604.a n = A403491 (n + 1)

end A403491

/-! ## A403491.P15673824069641137875

`A325194(A131984(n+1))`
-/

namespace A403491.P15673824069641137875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325194 (A131984 (n + 1)).toNat

end

end A403491.P15673824069641137875

namespace A403491

/-- `A325194(A131984(n+1))` -/
def P15673824069641137875.Spec : Prop :=
  ∀ n, P15673824069641137875.a n = A403491 (n + 1)

end A403491

/-!
# A403492: Exponent of the highest power of 3 dividing A077939(n-1).

The programs for A403492, the canonical program `A403492.P7412126089455428632` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403492 has offset 1).

The definition of A403492 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403492.P7412126089455428632

`val(lcm(2, n)+2, 3)`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403492

/-- `val(lcm(2, n)+2, 3)` -/
def P7412126089455428632.Spec : Prop :=
  ∀ n, (P7412126089455428632.a n : ℤ) = A403492 (n + 1)

theorem P7412126089455428632.correct : P7412126089455428632.Spec := by
  intro n
  simp only [A403492, Nat.add_sub_cancel]

end A403492

/-! ## A403492.P8834636238568489908

`val(or(1, n)+1, 3)`
-/

namespace A403492.P8834636238568489908
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.lor 1 n + 1) 3

end

end A403492.P8834636238568489908

namespace A403492

/-- `val(or(1, n)+1, 3)` -/
def P8834636238568489908.Spec : Prop :=
  ∀ n, (P8834636238568489908.a n : ℤ) = A403492 (n + 1)

end A403492

/-! ## A403492.P3368833382882194192

`val(gcd(2, n)+n, 3)`
-/

namespace A403492.P3368833382882194192
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.gcd 2 n + n) 3

end

end A403492.P3368833382882194192

namespace A403492

/-- `val(gcd(2, n)+n, 3)` -/
def P3368833382882194192.Spec : Prop :=
  ∀ n, (P3368833382882194192.a n : ℤ) = A403492 (n + 1)

end A403492

/-! ## A403492.P375057466679034986

`val(∑[char[2*n]], 3)`
-/

namespace A403492.P375057466679034986
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 3

end

end A403492.P375057466679034986

namespace A403492

/-- `val(∑[char[2*n]], 3)` -/
def P375057466679034986.Spec : Prop :=
  ∀ n, (P375057466679034986.a n : ℤ) = A403492 (n + 1)

end A403492

/-! ## A403492.P3860906802470252909

`A007949(A008619(n))`
-/

namespace A403492.P3860906802470252909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A008619 n).toNat

end

end A403492.P3860906802470252909

namespace A403492

/-- `A007949(A008619(n))` -/
def P3860906802470252909.Spec : Prop :=
  ∀ n, P3860906802470252909.a n = A403492 (n + 1)

end A403492

/-! ## A403492.P14742815142147819539

`A168570(A151842(n+1))`
-/

namespace A403492.P14742815142147819539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168570 (A151842 (n + 1)).toNat

end

end A403492.P14742815142147819539

namespace A403492

/-- `A168570(A151842(n+1))` -/
def P14742815142147819539.Spec : Prop :=
  ∀ n, P14742815142147819539.a n = A403492 (n + 1)

end A403492

/-! ## A403492.P18397677041478381219

`A227835(A047420(n+1))`
-/

namespace A403492.P18397677041478381219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227835 (A047420 (n + 1)).toNat

end

end A403492.P18397677041478381219

namespace A403492

/-- `A227835(A047420(n+1))` -/
def P18397677041478381219.Spec : Prop :=
  ∀ n, P18397677041478381219.a n = A403492 (n + 1)

end A403492

/-! ## A403492.P3409323551656865617

`A253786(A076217(n+1))`
-/

namespace A403492.P3409323551656865617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253786 (A076217 (n + 1)).toNat

end

end A403492.P3409323551656865617

namespace A403492

/-- `A253786(A076217(n+1))` -/
def P3409323551656865617.Spec : Prop :=
  ∀ n, P3409323551656865617.a n = A403492 (n + 1)

end A403492

/-! ## A403492.P7274522594491123155

`dr(val(2^(n+2)-(n+3), 3))`
-/

namespace A403492.P7274522594491123155
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (SequenceMachineLib.valuation ((2 ^ (n + 2) : ℤ) - (n + 3 : ℤ)).toNat 3 : ℤ)

end

end A403492.P7274522594491123155

namespace A403492

/-- `dr(val(2^(n+2)-(n+3), 3))` -/
def P7274522594491123155.Spec : Prop :=
  ∀ n, (P7274522594491123155.a n : ℤ) = A403492 (n + 1)

end A403492

/-! ## A403492.P14578440245545644007

`A087466(A322026(A077043(n+1)+n+1))`
-/

namespace A403492.P14578440245545644007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087466 (A322026 (A077043 (n + 1) + (n + 1 : ℤ)).toNat).toNat

end

end A403492.P14578440245545644007

namespace A403492

/-- `A087466(A322026(A077043(n+1)+n+1))` -/
def P14578440245545644007.Spec : Prop :=
  ∀ n, P14578440245545644007.a n = A403492 (n + 1)

end A403492

/-! ## A403492.P17117780655113224311

`A243759(A266438(n+1))`
-/

namespace A403492.P17117780655113224311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243759 (A266438 (n + 1)).toNat

end

end A403492.P17117780655113224311

namespace A403492

/-- `A243759(A266438(n+1))` -/
def P17117780655113224311.Spec : Prop :=
  ∀ n, P17117780655113224311.a n = A403492 (n + 1)

end A403492

