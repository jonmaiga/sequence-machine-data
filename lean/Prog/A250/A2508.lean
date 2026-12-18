import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C004
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.Opaque.C002
import Seq.Opaque.C004
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C020
import Seq.Opaque.C022
import SequenceMachineLib.Triangle

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A250800: Number of (3+1) X (n+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250800, the canonical program `A250800.P9506410717277370261` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250800 has offset 1).

The definition of A250800 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 324 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250800.P9506410717277370261

`ogf((58-110x+46x^2+46x^3-32x^4)/(1-5x+8x^2-3x^3-3x^4+2x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250800

/-- `ogf((58-110x+46x^2+46x^3-32x^4)/(1-5x+8x^2-3x^3-3x^4+2x^5))` -/
def P9506410717277370261.Spec : Prop :=
  ∀ n, P9506410717277370261.a n = A250800 (n + 1)

theorem P9506410717277370261.correct : P9506410717277370261.Spec := by
  intro n
  simp only [A250800, Nat.add_sub_cancel]

end A250800

/-! ## A250800.P9411940474108958042

`A250797(∑[n+2]+4)`
-/

namespace A250800.P9411940474108958042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250800.P9411940474108958042

namespace A250800

/-- `A250797(∑[n+2]+4)` -/
def P9411940474108958042.Spec : Prop :=
  ∀ n, P9411940474108958042.a n = A250800 (n + 1)

end A250800

/-!
# A250801: Number of (4+1) X (n+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250801, the canonical program `A250801.P5125931085347797165` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250801 has offset 1).

The definition of A250801 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 321 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250801.P5125931085347797165

`ogf((140-70x-250x^2+296x^3+164x^4-250x^5-30x^6+64x^7)/(1-4x+2x^2+9x^3-9x^4-6x^5+8x^6+x^7-2x^8))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250801

/-- `ogf((140-70x-250x^2+296x^3+164x^4-250x^5-30x^6+64x^7)/(1-4x+2x^2+9x^3-9x^4-6x^5+8x^6+x^7-2x^8))` -/
def P5125931085347797165.Spec : Prop :=
  ∀ n, P5125931085347797165.a n = A250801 (n + 1)

theorem P5125931085347797165.correct : P5125931085347797165.Spec := by
  intro n
  simp only [A250801, Nat.add_sub_cancel]

end A250801

/-! ## A250801.P16957490448870032823

`A250797(∑[n+3]+7)`
-/

namespace A250801.P16957490448870032823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250801.P16957490448870032823

namespace A250801

/-- `A250797(∑[n+3]+7)` -/
def P16957490448870032823.Spec : Prop :=
  ∀ n, P16957490448870032823.a n = A250801 (n + 1)

end A250801

/-!
# A250802: Number of (5+1) X (n+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250802, there is no canonical definition to state claims against.
-/

/-! ## A250802.P9959221905279695970

`A250797(A167499(n+3))`
-/

namespace A250802.P9959221905279695970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (A167499 (n + 3)).toNat

end

end A250802.P9959221905279695970

/-!
# A250803: Number of (6+1)X(n+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250803, there is no canonical definition to state claims against.
-/

/-! ## A250803.P14475939868907592826

`A250797(A167614(n+4)+3)`
-/

namespace A250803.P14475939868907592826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (A167614 (n + 4) + 3).toNat

end

end A250803.P14475939868907592826

/-!
# A250804: Number of (7+1)X(n+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250804, there is no canonical definition to state claims against.
-/

/-! ## A250804.P8537924826677351944

`A250797(A167614(n+5)+4)`
-/

namespace A250804.P8537924826677351944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250797 (A167614 (n + 5) + 4).toNat

end

end A250804.P8537924826677351944

/-!
# A250805: Number of (n+1)X(n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250805, there is no canonical definition to state claims against.
-/

/-! ## A250805.P439523088917408254

`A250812(∑[4*n]+1)`
-/

namespace A250805.P439523088917408254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250805.P439523088917408254

/-! ## A250805.P10131237746193628272

`record[A250812(A330613(n+1))]`
-/

namespace A250805.P10131237746193628272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250805.P10131237746193628272

/-! ## A250805.P17685362145226212447

`record[A003982(n)*A250812(n+1)]`
-/

namespace A250805.P17685362145226212447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A250812 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250805.P17685362145226212447

/-! ## A250805.P10193525356403408017

`record[gcd(A214292(n), A250812(n+1))]`
-/

namespace A250805.P10193525356403408017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A214292 n) (A250812 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250805.P10193525356403408017

/-!
# A250806: Number of (n+1) X (2+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250806, the canonical program `A250806.P1827923252376342859` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250806 has offset 1).

The definition of A250806 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 205 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250806.P1939508449675976581

`ogf((100-221x+141x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A250806.P1939508449675976581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [100, -221, 141] [1, -6, 11, -6] n

end

end A250806.P1939508449675976581

namespace A250806

/-- `ogf((100-221x+141x^2)/(1-6x+11x^2-6x^3))` -/
def P1939508449675976581.Spec : Prop :=
  ∀ n, P1939508449675976581.a n = A250806 (n + 1)

end A250806

/-! ## A250806.P1827923252376342859

`(126*3^(n+1)-99*2^(n+1)+20)/2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250806

/-- `(126*3^(n+1)-99*2^(n+1)+20)/2` -/
def P1827923252376342859.Spec : Prop :=
  ∀ n, P1827923252376342859.a n = (A250806 (n + 1) : ℚ)

end A250806

/-! ## A250806.P5290485148837185810

`A250812(∑[2+n])`
-/

namespace A250806.P5290485148837185810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250806.P5290485148837185810

namespace A250806

/-- `A250812(∑[2+n])` -/
def P5290485148837185810.Spec : Prop :=
  ∀ n, P5290485148837185810.a n = A250806 (n + 1)

end A250806

/-! ## A250806.P17438061846377411972

`record[A250812(abs(A201163(n)))]`
-/

namespace A250806.P17438061846377411972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250806.P17438061846377411972

namespace A250806

/-- `record[A250812(abs(A201163(n)))]` -/
def P17438061846377411972.Spec : Prop :=
  ∀ n, P17438061846377411972.a n = A250806 (n + 1)

end A250806

/-! ## A250806.P81456268966026693

`record[A250812(A061579(n+1))]`
-/

namespace A250806.P81456268966026693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (A061579 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250806.P81456268966026693

namespace A250806

/-- `record[A250812(A061579(n+1))]` -/
def P81456268966026693.Spec : Prop :=
  ∀ n, P81456268966026693.a n = A250806 (n + 1)

end A250806

/-!
# A250807: Number of (n+1) X (3+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250807, the canonical program `A250807.P12891980027772627183` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250807 has offset 1).

The definition of A250807 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 204 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250807.P6944214180741758876

`ogf((225-477x+318x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A250807.P6944214180741758876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [225, -477, 318] [1, -6, 11, -6] n

end

end A250807.P6944214180741758876

namespace A250807

/-- `ogf((225-477x+318x^2)/(1-6x+11x^2-6x^3))` -/
def P6944214180741758876.Spec : Prop :=
  ∀ n, P6944214180741758876.a n = A250807 (n + 1)

end A250807

/-! ## A250807.P12891980027772627183

`(304*3^(n+1)-264*2^(n+1)+66)/2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250807

/-- `(304*3^(n+1)-264*2^(n+1)+66)/2` -/
def P12891980027772627183.Spec : Prop :=
  ∀ n, P12891980027772627183.a n = (A250807 (n + 1) : ℚ)

end A250807

/-! ## A250807.P15988025517137773668

`A250812(∑[n+3]+1)`
-/

namespace A250807.P15988025517137773668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250807.P15988025517137773668

namespace A250807

/-- `A250812(∑[n+3]+1)` -/
def P15988025517137773668.Spec : Prop :=
  ∀ n, P15988025517137773668.a n = A250807 (n + 1)

end A250807

/-! ## A250807.P13047535895545553412

`record[A250812(A198464(n+1))]`
-/

namespace A250807.P13047535895545553412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250807.P13047535895545553412

namespace A250807

/-- `record[A250812(A198464(n+1))]` -/
def P13047535895545553412.Spec : Prop :=
  ∀ n, P13047535895545553412.a n = A250807 (n + 1)

end A250807

/-!
# A250808: Number of (n+1) X (4+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250808, the canonical program `A250808.P10582283039686054511` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250808 has offset 1).

The definition of A250808 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 203 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250808.P18031180046054987287

`ogf((441-915x+636x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A250808.P18031180046054987287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [441, -915, 636] [1, -6, 11, -6] n

end

end A250808.P18031180046054987287

namespace A250808

/-- `ogf((441-915x+636x^2)/(1-6x+11x^2-6x^3))` -/
def P18031180046054987287.Spec : Prop :=
  ∀ n, P18031180046054987287.a n = A250808 (n + 1)

end A250808

/-! ## A250808.P10582283039686054511

`(620*3^(n+1)-570*2^(n+1)+162)/2`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250808

/-- `(620*3^(n+1)-570*2^(n+1)+162)/2` -/
def P10582283039686054511.Spec : Prop :=
  ∀ n, P10582283039686054511.a n = (A250808 (n + 1) : ℚ)

end A250808

/-! ## A250808.P5726659052402679948

`A250812(∑[n+4]+3)`
-/

namespace A250808.P5726659052402679948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250808.P5726659052402679948

namespace A250808

/-- `A250812(∑[n+4]+3)` -/
def P5726659052402679948.Spec : Prop :=
  ∀ n, P5726659052402679948.a n = A250808 (n + 1)

end A250808

/-!
# A250809: Number of (n+1) X (5+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250809, there is no canonical definition to state claims against.
-/

/-! ## A250809.P14642870920113019882

`A250812(∑[n+5]+6)`
-/

namespace A250809.P14642870920113019882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250809.P14642870920113019882

/-!
# A250810: Number of (n+1) X (6+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250810, there is no canonical definition to state claims against.
-/

/-! ## A250810.P10995016748749020204

`A250812(∑[n+6]+10)`
-/

namespace A250810.P10995016748749020204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A250810.P10995016748749020204

/-!
# A250811: Number of (n+1) X (7+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250811, there is no canonical definition to state claims against.
-/

/-! ## A250811.P7662651801700940525

`A250812(A055999(n+4))`
-/

namespace A250811.P7662651801700940525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (A055999 (n + 4)).toNat

end

end A250811.P7662651801700940525

/-!
# A250813: Number of (1+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250813, the canonical program `A250813.P17255010122716669867` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250813 has offset 1).

The definition of A250813 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250813.P4240668278955633368

`ogf((36-80x+85x^2-44x^3+9x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A250813.P4240668278955633368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [36, -80, 85, -44, 9] [1, -5, 10, -10, 5, -1] n

end

end A250813.P4240668278955633368

namespace A250813

/-- `ogf((36-80x+85x^2-44x^3+9x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4240668278955633368.Spec : Prop :=
  ∀ n, P4240668278955633368.a n = A250813 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4240668278955633368.correct : P4240668278955633368.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250813, Nat.add_sub_cancel, A250813.P4240668278955633368.a, A250813.P17255010122716669867.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A250813

/-! ## A250813.P11521508984724165251

`1/4*(n+1)^4+5/2*(n+1)^3+37/4*(n+1)²+15*(n+1)+9`
-/

namespace A250813.P11521508984724165251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * ((n + 1) ^ 4 : ℚ) + (5 : ℚ) / 2 * ((n + 1) ^ 3 : ℚ) + (37 : ℚ) / 4 * ((n + 1) ^ 2 : ℚ) + (15 * (n + 1) : ℚ) + 9

end

end A250813.P11521508984724165251

namespace A250813

/-- `1/4*(n+1)^4+5/2*(n+1)^3+37/4*(n+1)²+15*(n+1)+9` -/
def P11521508984724165251.Spec : Prop :=
  ∀ n, P11521508984724165251.a n = (A250813 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11521508984724165251.correct : P11521508984724165251.Spec := by
  intro n
  simp only [A250813, Nat.add_sub_cancel, A250813.P11521508984724165251.a, A250813.P17255010122716669867.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A250813

/-! ## A250813.P7191099172142164607

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=36, a(1)=100, a(2)=225, a(3)=441, a(4)=784`
-/

namespace A250813.P7191099172142164607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [36, 100, 225, 441, 784] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A250813.P7191099172142164607

namespace A250813

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P7191099172142164607.Spec : Prop :=
  ∀ n, P7191099172142164607.a n = A250813 (n + 1)

end A250813

/-! ## A250813.P17255010122716669867

`C(4+n, 2)²`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250813

/-- `C(4+n, 2)²` -/
def P17255010122716669867.Spec : Prop :=
  ∀ n, (P17255010122716669867.a n : ℤ) = A250813 (n + 1)

theorem P17255010122716669867.correct : P17255010122716669867.Spec := by
  intro n
  simp only [A250813, Nat.add_sub_cancel]

end A250813

/-! ## A250813.P16211251131782971888

`C(4+n, 2)^2`
-/

namespace A250813.P16211251131782971888
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 + n) 2 ^ 2

end

end A250813.P16211251131782971888

namespace A250813

/-- `C(4+n, 2)^2` -/
def P16211251131782971888.Spec : Prop :=
  ∀ n, (P16211251131782971888.a n : ℤ) = A250813 (n + 1)

/-- Found by the tactic `unfold`. -/
theorem P16211251131782971888.correct : P16211251131782971888.Spec := by
  intro n
  simp only [A250813, Nat.add_sub_cancel, A250813.P16211251131782971888.a, A250813.P17255010122716669867.a, SequenceMachineLib.memo_apply]

end A250813

/-! ## A250813.P587967923586980902

`record[C(abs(4-n), 2)²]`
-/

namespace A250813.P587967923586980902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |4 - (n : ℤ)|.toNat 2 ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250813.P587967923586980902

namespace A250813

/-- `record[C(abs(4-n), 2)²]` -/
def P587967923586980902.Spec : Prop :=
  ∀ n, (P587967923586980902.a n : ℤ) = A250813 (n + 1)

end A250813

/-! ## A250813.P16911650115747054397

`lcm(n+3, n+4)²/4`
-/

namespace A250813.P16911650115747054397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 3) (n + 4) ^ 2 : ℚ) / 4

end

end A250813.P16911650115747054397

namespace A250813

/-- `lcm(n+3, n+4)²/4` -/
def P16911650115747054397.Spec : Prop :=
  ∀ n, P16911650115747054397.a n = (A250813 (n + 1) : ℚ)

end A250813

/-! ## A250813.P18089370809567382216

`record[a(n-1)+n]²` with `a(0)=6, a(1)=1`
-/

namespace A250813.P18089370809567382216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 1] fun n f1 =>
  f1 (n - 1) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A250813.P18089370809567382216

namespace A250813

/-- `record[a(n-1)+n]²` -/
def P18089370809567382216.Spec : Prop :=
  ∀ n, (P18089370809567382216.a n : ℤ) = A250813 (n + 1)

end A250813

/-! ## A250813.P15268686653424822263

`∑[a(n-1)+1]^2` with `a(0)=6, a(1)=4`
-/

namespace A250813.P15268686653424822263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 4] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A250813.P15268686653424822263

namespace A250813

/-- `∑[a(n-1)+1]^2` -/
def P15268686653424822263.Spec : Prop :=
  ∀ n, (P15268686653424822263.a n : ℤ) = A250813 (n + 1)

end A250813

/-! ## A250813.P17007208447345573214

`C(n+4, 2)*C(n+4, 2)`
-/

namespace A250813.P17007208447345573214
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 4) 2 * Nat.choose (n + 4) 2

end

end A250813.P17007208447345573214

namespace A250813

/-- `C(n+4, 2)*C(n+4, 2)` -/
def P17007208447345573214.Spec : Prop :=
  ∀ n, (P17007208447345573214.a n : ℤ) = A250813 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P17007208447345573214.correct : P17007208447345573214.Spec := by
  intro n
  simp only [A250813, Nat.add_sub_cancel, A250813.P17007208447345573214.a, A250813.P17255010122716669867.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A250813

/-! ## A250813.P1835995473587021517

`record[a(n-1)+n]^2` with `a(0)=6, a(1)=1`
-/

namespace A250813.P1835995473587021517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 1] fun n f1 =>
  f1 (n - 1) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A250813.P1835995473587021517

namespace A250813

/-- `record[a(n-1)+n]^2` -/
def P1835995473587021517.Spec : Prop :=
  ∀ n, (P1835995473587021517.a n : ℤ) = A250813 (n + 1)

end A250813

/-! ## A250813.P12937923089783381399

`(∑[a(n-1)-1]-3)²` with `a(0)=-3`
-/

namespace A250813.P12937923089783381399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-3] fun n f1 =>
  f1 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j - 3) ^ 2

end

end A250813.P12937923089783381399

namespace A250813

/-- `(∑[a(n-1)-1]-3)²` -/
def P12937923089783381399.Spec : Prop :=
  ∀ n, P12937923089783381399.a n = A250813 (n + 1)

end A250813

/-! ## A250813.P14754174571222657840

`(∑[n+3]+3)^(2%(n+3))`
-/

namespace A250813.P14754174571222657840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 3) ^ (2 % (n + 3))

end

end A250813.P14754174571222657840

namespace A250813

/-- `(∑[n+3]+3)^(2%(n+3))` -/
def P14754174571222657840.Spec : Prop :=
  ∀ n, (P14754174571222657840.a n : ℤ) = A250813 (n + 1)

end A250813

/-! ## A250813.P723384630111838575

`(∑[n+3]+3)^gcd(2, 2*n)`
-/

namespace A250813.P723384630111838575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 3) ^ Nat.gcd 2 (2 * n)

end

end A250813.P723384630111838575

namespace A250813

/-- `(∑[n+3]+3)^gcd(2, 2*n)` -/
def P723384630111838575.Spec : Prop :=
  ∀ n, (P723384630111838575.a n : ℤ) = A250813 (n + 1)

end A250813

/-! ## A250813.P8109937178463497162

`record[((n-3-(3-n)²)/2)²]`
-/

namespace A250813.P8109937178463497162
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 3 - (3 - (n : ℤ)) ^ 2 : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250813.P8109937178463497162

namespace A250813

/-- `record[((n-3-(3-n)²)/2)²]` -/
def P8109937178463497162.Spec : Prop :=
  ∀ n, P8109937178463497162.a n = (A250813 (n + 1) : ℚ)

end A250813

/-! ## A250813.P5198084391294252035

`sqrt(A059977(n+2))`
-/

namespace A250813.P5198084391294252035
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A059977 (n + 2) : ℝ)

end

end A250813.P5198084391294252035

namespace A250813

/-- `sqrt(A059977(n+2))` -/
def P5198084391294252035.Spec : Prop :=
  ∀ n, P5198084391294252035.a n = (A250813 (n + 1) : ℝ)

end A250813

/-! ## A250813.P1128133278237272793

`A208138(n+3)/9`
-/

namespace A250813.P1128133278237272793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208138 (n + 3) : ℚ) / 9

end

end A250813.P1128133278237272793

namespace A250813

/-- `A208138(n+3)/9` -/
def P1128133278237272793.Spec : Prop :=
  ∀ n, P1128133278237272793.a n = (A250813 (n + 1) : ℚ)

end A250813

/-!
# A250814: Number of (2+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250814, the canonical program `A250814.P10410478434106724363` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250814 has offset 1).

The definition of A250814 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250814.P3343948729261447549

`ogf((129-266x+268x^2-134x^3+27x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A250814.P3343948729261447549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [129, -266, 268, -134, 27] [1, -5, 10, -10, 5, -1] n

end

end A250814.P3343948729261447549

namespace A250814

/-- `ogf((129-266x+268x^2-134x^3+27x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P3343948729261447549.Spec : Prop :=
  ∀ n, P3343948729261447549.a n = A250814 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3343948729261447549.correct : P3343948729261447549.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250814, Nat.add_sub_cancel, A250814.P3343948729261447549.a, A250814.P10410478434106724363.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A250814

/-! ## A250814.P10410478434106724363

`(n+1)^4+10*(n+1)^3+37*(n+1)²+54*(n+1)+27`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250814

/-- `(n+1)^4+10*(n+1)^3+37*(n+1)²+54*(n+1)+27` -/
def P10410478434106724363.Spec : Prop :=
  ∀ n, (P10410478434106724363.a n : ℤ) = A250814 (n + 1)

theorem P10410478434106724363.correct : P10410478434106724363.Spec := by
  intro n
  simp only [A250814, Nat.add_sub_cancel]

end A250814

/-! ## A250814.P2150143765621020042

`A250812(∑[1+n]+2)`
-/

namespace A250814.P2150143765621020042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250814.P2150143765621020042

namespace A250814

/-- `A250812(∑[1+n]+2)` -/
def P2150143765621020042.Spec : Prop :=
  ∀ n, P2150143765621020042.a n = A250814 (n + 1)

end A250814

/-! ## A250814.P13840950398150578640

`record[A250812(A133825(n)+2)]`
-/

namespace A250814.P13840950398150578640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (A133825 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250814.P13840950398150578640

namespace A250814

/-- `record[A250812(A133825(n)+2)]` -/
def P13840950398150578640.Spec : Prop :=
  ∀ n, P13840950398150578640.a n = A250814 (n + 1)

end A250814

/-! ## A250814.P5606390283476750319

`A004280(A062392(n+3)+A000217(n))`
-/

namespace A250814.P5606390283476750319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004280 (A062392 (n + 3) + A000217 n).toNat

end

end A250814.P5606390283476750319

namespace A250814

/-- `A004280(A062392(n+3)+A000217(n))` -/
def P5606390283476750319.Spec : Prop :=
  ∀ n, P5606390283476750319.a n = A250814 (n + 1)

end A250814

/-!
# A250815: Number of (3+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250815, the canonical program `A250815.P228963502006732682` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250815 has offset 1).

The definition of A250815 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250815.P5945438913776872298

`ogf((432-845x+826x^2-404x^3+81x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A250815.P5945438913776872298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [432, -845, 826, -404, 81] [1, -5, 10, -10, 5, -1] n

end

end A250815.P5945438913776872298

namespace A250815

/-- `ogf((432-845x+826x^2-404x^3+81x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P5945438913776872298.Spec : Prop :=
  ∀ n, P5945438913776872298.a n = A250815 (n + 1)

end A250815

/-! ## A250815.P228963502006732682

`15/4*(n+1)^4+36*(n+1)^3+527/4*(n+1)²+359/2*(n+1)+81`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250815

/-- `15/4*(n+1)^4+36*(n+1)^3+527/4*(n+1)²+359/2*(n+1)+81` -/
def P228963502006732682.Spec : Prop :=
  ∀ n, P228963502006732682.a n = (A250815 (n + 1) : ℚ)

end A250815

/-! ## A250815.P915840630370656699

`A250812(∑[n+2]+4)`
-/

namespace A250815.P915840630370656699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250815.P915840630370656699

namespace A250815

/-- `A250812(∑[n+2]+4)` -/
def P915840630370656699.Spec : Prop :=
  ∀ n, P915840630370656699.a n = A250815 (n + 1)

end A250815

/-!
# A250816: Number of (4+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250816, the canonical program `A250816.P7660121819014735989` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250816 has offset 1).

The definition of A250816 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250816.P7660121819014735989

`13*(n+1)^4+121*(n+1)^3+439*(n+1)²+573*(n+1)+243`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250816

/-- `13*(n+1)^4+121*(n+1)^3+439*(n+1)²+573*(n+1)+243` -/
def P7660121819014735989.Spec : Prop :=
  ∀ n, (P7660121819014735989.a n : ℤ) = A250816 (n + 1)

theorem P7660121819014735989.correct : P7660121819014735989.Spec := by
  intro n
  simp only [A250816, Nat.add_sub_cancel]

end A250816

/-! ## A250816.P1806328639000573652

`A250812(∑[n+3]+7)`
-/

namespace A250816.P1806328639000573652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250816.P1806328639000573652

namespace A250816

/-- `A250812(∑[n+3]+7)` -/
def P1806328639000573652.Spec : Prop :=
  ∀ n, P1806328639000573652.a n = A250816 (n + 1)

end A250816

/-!
# A250817: Number of (5+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250817, there is no canonical definition to state claims against.
-/

/-! ## A250817.P320734261643584667

`A250812(∑[n+4]+11)`
-/

namespace A250817.P320734261643584667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A250817.P320734261643584667

/-!
# A250818: Number of (6+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250818, there is no canonical definition to state claims against.
-/

/-! ## A250818.P6818716059289914113

`A250812(∑[n+5]+16)`
-/

namespace A250818.P6818716059289914113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A250818.P6818716059289914113

/-! ## A250818.P3656388323739161164

`or(1, A250812(eq[7, A131818(n+1)]))`
-/

namespace A250818.P3656388323739161164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A250812 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n))

end

end A250818.P3656388323739161164

/-!
# A250819: Number of (7+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250819, there is no canonical definition to state claims against.
-/

/-! ## A250819.P122760010151590659

`A250812(A167487(n+5))`
-/

namespace A250819.P122760010151590659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250812 (A167487 (n + 5)).toNat

end

end A250819.P122760010151590659

/-!
# A250820: Number of (n+2) X (1+2) 0..1 arrays with nondecreasing maximum minus minimum of every three consecutive values in every row and column.

The programs for A250820, the canonical program `A250820.P13041496644950716169` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250820 has offset 1).

The definition of A250820 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 155 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250820.P11924698879542603398

`(∑[round(ϕ*a(n-1))]+4)^3` with `a(0)=4`
-/

namespace A250820.P11924698879542603398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (f1 (n - 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 4) ^ 3

end

end A250820.P11924698879542603398

namespace A250820

/-- `(∑[round(ϕ*a(n-1))]+4)^3` -/
def P11924698879542603398.Spec : Prop :=
  ∀ n, P11924698879542603398.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P13041496644950716169

`(2*A020732(n))^3`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A250820

/-- `(2*A020732(n))^3` -/
def P13041496644950716169.Spec : Prop :=
  ∀ n, P13041496644950716169.a n = A250820 (n + 1)

theorem P13041496644950716169.correct : P13041496644950716169.Spec := by
  intro n
  simp only [A250820, Nat.add_sub_cancel]

end A250820

/-! ## A250820.P4280224787006532632

`A019274(5+n)^3`
-/

namespace A250820.P4280224787006532632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019274 (5 + n) ^ 3

end

end A250820.P4280224787006532632

namespace A250820

/-- `A019274(5+n)^3` -/
def P4280224787006532632.Spec : Prop :=
  ∀ n, P4280224787006532632.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P12287892961530683230

`Δ[A192960(n+2)]^3`
-/

namespace A250820.P12287892961530683230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192960 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A250820.P12287892961530683230

namespace A250820

/-- `Δ[A192960(n+2)]^3` -/
def P12287892961530683230.Spec : Prop :=
  ∀ n, P12287892961530683230.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P4734844800678363132

`(A154691(n+2)+1)^3`
-/

namespace A250820.P4734844800678363132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A154691 (n + 2) + 1) ^ 3

end

end A250820.P4734844800678363132

namespace A250820

/-- `(A154691(n+2)+1)^3` -/
def P4734844800678363132.Spec : Prop :=
  ∀ n, P4734844800678363132.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P14318496640762673047

`(A168193(n+2)+2)^3`
-/

namespace A250820.P14318496640762673047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A168193 (n + 2) + 2) ^ 3

end

end A250820.P14318496640762673047

namespace A250820

/-- `(A168193(n+2)+2)^3` -/
def P14318496640762673047.Spec : Prop :=
  ∀ n, P14318496640762673047.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P15269994277365828485

`(A090991(n+2)-2)^3`
-/

namespace A250820.P15269994277365828485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A090991 (n + 2) - 2) ^ 3

end

end A250820.P15269994277365828485

namespace A250820

/-- `(A090991(n+2)-2)^3` -/
def P15269994277365828485.Spec : Prop :=
  ∀ n, P15269994277365828485.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P13806304817804920451

`(A166863(n+2)+3)^3`
-/

namespace A250820.P13806304817804920451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A166863 (n + 2) + 3) ^ 3

end

end A250820.P13806304817804920451

namespace A250820

/-- `(A166863(n+2)+3)^3` -/
def P13806304817804920451.Spec : Prop :=
  ∀ n, P13806304817804920451.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P8050576410928797980

`(A054886(n+3)-2)^3`
-/

namespace A250820.P8050576410928797980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054886 (n + 3) - 2) ^ 3

end

end A250820.P8050576410928797980

namespace A250820

/-- `(A054886(n+3)-2)^3` -/
def P8050576410928797980.Spec : Prop :=
  ∀ n, P8050576410928797980.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P10882621668440219316

`(A078642(n+3)-2)^3`
-/

namespace A250820.P10882621668440219316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A078642 (n + 3) - 2) ^ 3

end

end A250820.P10882621668440219316

namespace A250820

/-- `(A078642(n+3)-2)^3` -/
def P10882621668440219316.Spec : Prop :=
  ∀ n, P10882621668440219316.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P6631341385906045837

`(A163714(n+3)-2)^3`
-/

namespace A250820.P6631341385906045837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A163714 (n + 3) - 2) ^ 3

end

end A250820.P6631341385906045837

namespace A250820

/-- `(A163714(n+3)-2)^3` -/
def P6631341385906045837.Spec : Prop :=
  ∀ n, P6631341385906045837.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P13702574934731200841

`A179999(2*(n+3))^3`
-/

namespace A250820.P13702574934731200841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179999 (2 * (n + 3)) ^ 3

end

end A250820.P13702574934731200841

namespace A250820

/-- `A179999(2*(n+3))^3` -/
def P13702574934731200841.Spec : Prop :=
  ∀ n, P13702574934731200841.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P5474664873775616507

`(A204644(n+2)/2)^3`
-/

namespace A250820.P5474664873775616507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A204644 (n + 2) : ℚ) / 2) ^ 3

end

end A250820.P5474664873775616507

namespace A250820

/-- `(A204644(n+2)/2)^3` -/
def P5474664873775616507.Spec : Prop :=
  ∀ n, P5474664873775616507.a n = (A250820 (n + 1) : ℚ)

end A250820

/-! ## A250820.P17285958760692260506

`A094707(2*n+7)^3`
-/

namespace A250820.P17285958760692260506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094707 (2 * n + 7) ^ 3

end

end A250820.P17285958760692260506

namespace A250820

/-- `A094707(2*n+7)^3` -/
def P17285958760692260506.Spec : Prop :=
  ∀ n, P17285958760692260506.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P6743747853573801142

`(A131269(n+3)+n+2)^3`
-/

namespace A250820.P6743747853573801142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A131269 (n + 3) + (n + 2 : ℤ)) ^ 3

end

end A250820.P6743747853573801142

namespace A250820

/-- `(A131269(n+3)+n+2)^3` -/
def P6743747853573801142.Spec : Prop :=
  ∀ n, P6743747853573801142.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P15620816098875777008

`(A104161(n+3)+n+3)^3`
-/

namespace A250820.P15620816098875777008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A104161 (n + 3) + (n + 3 : ℤ)) ^ 3

end

end A250820.P15620816098875777008

namespace A250820

/-- `(A104161(n+3)+n+3)^3` -/
def P15620816098875777008.Spec : Prop :=
  ∀ n, P15620816098875777008.a n = A250820 (n + 1)

end A250820

/-! ## A250820.P7198132500842501743

`(∑[A001595(n+2)+1]+4)^3`
-/

namespace A250820.P7198132500842501743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + 4) ^ 3

end

end A250820.P7198132500842501743

namespace A250820

/-- `(∑[A001595(n+2)+1]+4)^3` -/
def P7198132500842501743.Spec : Prop :=
  ∀ n, P7198132500842501743.a n = A250820 (n + 1)

end A250820

/-!
# A250821: Number of (n+2)X(2+2) 0..1 arrays with nondecreasing maximum minus minimum of every three consecutive values in every row and column.

The programs for A250821, there is no canonical definition to state claims against.
-/

/-! ## A250821.P7880392625909506996

`A250826(∑[n+1]+2)`
-/

namespace A250821.P7880392625909506996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250826 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250821.P7880392625909506996

/-! ## A250821.P13211272410104976748

`record[A250826(n+3)^A185018(n)]`
-/

namespace A250821.P13211272410104976748
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250826 (n + 3) : ℚ) ^ (A185018 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250821.P13211272410104976748

/-! ## A250821.P1891992635516251616

`record[A010054(n+1)*A250826(n+3)]`
-/

namespace A250821.P1891992635516251616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 1) * A250826 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250821.P1891992635516251616

/-! ## A250821.P4704309384609647976

`record[root(A250826(n+2), A215474(n+1))]`
-/

namespace A250821.P4704309384609647976
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A250826 (n + 2) : ℝ) ^ (1 / (A215474 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250821.P4704309384609647976

/-!
# A250822: Number of (n+2) X (3+2) 0..1 arrays with nondecreasing maximum minus minimum of every three consecutive values in every row and column.

The programs for A250822, there is no canonical definition to state claims against.
-/

/-! ## A250822.P1426704405523055740

`A250826(∑[n+2]+4)`
-/

namespace A250822.P1426704405523055740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250826 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250822.P1426704405523055740

/-!
# A250823: Number of (n+2) X (4+2) 0..1 arrays with nondecreasing maximum minus minimum of every three consecutive values in every row and column.

The programs for A250823, there is no canonical definition to state claims against.
-/

/-! ## A250823.P10694392794641797794

`A250826(A374004(n+1))`
-/

namespace A250823.P10694392794641797794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250826 (A374004 (n + 1)).toNat

end

end A250823.P10694392794641797794

/-! ## A250823.P1711278386232144731

`A250826(A141214(n+1))`
-/

namespace A250823.P1711278386232144731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250826 (A141214 (n + 1)).toNat

end

end A250823.P1711278386232144731

/-!
# A250824: Number of (n+2)X(5+2) 0..1 arrays with nondecreasing maximum minus minimum of every three consecutive values in every row and column.

The programs for A250824, there is no canonical definition to state claims against.
-/

/-! ## A250824.P8807010516498495657

`A250826(A374005(n+1))`
-/

namespace A250824.P8807010516498495657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250826 (A374005 (n + 1)).toNat

end

end A250824.P8807010516498495657

/-!
# A250825: Number of (n+2)X(6+2) 0..1 arrays with nondecreasing maximum minus minimum of every three consecutive values in every row and column.

The programs for A250825, there is no canonical definition to state claims against.
-/

/-! ## A250825.P14386062593920802151

`A250826(A374007(n+1))`
-/

namespace A250825.P14386062593920802151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250826 (A374007 (n + 1)).toNat

end

end A250825.P14386062593920802151

/-!
# A250826: T(n,k)=Number of (n+2)X(k+2) 0..1 arrays with nondecreasing maximum minus minimum of every three consecutive values in every row and column.

The programs for A250826, there is no canonical definition to state claims against.
-/

/-! ## A250826.P7173904910629401362

`A250504(n+1)-A075206(A128103(n))`
-/

namespace A250826.P7173904910629401362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250504 (n + 1) - A075206 (A128103 n).toNat

end

end A250826.P7173904910629401362

/-!
# A250827: Number of (n+1) X (1+1) 0..4 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250827, there is no canonical definition to state claims against.
-/

/-! ## A250827.P17455842044655638011

`A250832(∑[n]+1)`
-/

namespace A250827.P17455842044655638011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250832 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250827.P17455842044655638011

/-! ## A250827.P3276402953802364456

`record[root(A250832(n+1), A132813(n))]`
-/

namespace A250827.P3276402953802364456
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A250832 (n + 1) : ℝ) ^ (1 / (A132813 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250827.P3276402953802364456

/-! ## A250827.P12958611972724488733

`record[gcd(A002262(n), A250832(n+1))]`
-/

namespace A250827.P12958611972724488733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A250832 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250827.P12958611972724488733

/-!
# A250828: Number of (n+1)X(2+1) 0..4 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250828, there is no canonical definition to state claims against.
-/

/-! ## A250828.P17742727430204773996

`A250832(∑[n+1]+2)`
-/

namespace A250828.P17742727430204773996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250832 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250828.P17742727430204773996

/-! ## A250828.P8856941180962192417

`record[root(A250832(n+2), A132813(n))]`
-/

namespace A250828.P8856941180962192417
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A250832 (n + 2) : ℝ) ^ (1 / (A132813 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250828.P8856941180962192417

/-! ## A250828.P12642553456023546207

`record[gcd(A002262(n), A250832(n+2))]`
-/

namespace A250828.P12642553456023546207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A250832 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250828.P12642553456023546207

/-!
# A250829: Number of (n+1)X(3+1) 0..4 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250829, there is no canonical definition to state claims against.
-/

/-! ## A250829.P9579004780709500167

`A250832(∑[n+3]-(n-3))`
-/

namespace A250829.P9579004780709500167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250832 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - 3)).toNat

end

end A250829.P9579004780709500167

/-!
# A250830: Number of (n+1)X(4+1) 0..4 arrays with nondecreasing maximum of every two consecutive values in every row and column.

The programs for A250830, there is no canonical definition to state claims against.
-/

/-! ## A250830.P8824844363694009064

`A250832(A052905(n)+9)`
-/

namespace A250830.P8824844363694009064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250832 (A052905 n + 9).toNat

end

end A250830.P8824844363694009064

/-! ## A250830.P5773110838102578506

`A250832(A055998(n+2))`
-/

namespace A250830.P5773110838102578506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250832 (A055998 (n + 2)).toNat

end

end A250830.P5773110838102578506

/-!
# A250833: Number of (n+1) X (n+1) 0..2 arrays with no 2 X 2 subblock having a diagonal absolute difference less than its antidiagonal absolute difference.

The programs for A250833, there is no canonical definition to state claims against.
-/

/-! ## A250833.P11524706213623497406

`A250841((n+1)²+n²)`
-/

namespace A250833.P11524706213623497406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250841 ((n + 1) ^ 2 + n ^ 2)

end

end A250833.P11524706213623497406

/-!
# A250834: Number of (n+1) X (1+1) 0..2 arrays with no 2 X 2 subblock having a diagonal absolute difference less than its antidiagonal absolute difference.

The programs for A250834, the canonical program `A250834.P10473327542163953027` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250834 has offset 1).

The definition of A250834 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 126 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250834.P10473327542163953027

`ogf((55-107x+62x^2-54x^3)/(1-8x+13x^2-8x^3+6x^4))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250834

/-- `ogf((55-107x+62x^2-54x^3)/(1-8x+13x^2-8x^3+6x^4))` -/
def P10473327542163953027.Spec : Prop :=
  ∀ n, P10473327542163953027.a n = A250834 (n + 1)

theorem P10473327542163953027.correct : P10473327542163953027.Spec := by
  intro n
  simp only [A250834, Nat.add_sub_cancel]

end A250834

/-! ## A250834.P13316605997704007771

`A250841(∑[n]+1)`
-/

namespace A250834.P13316605997704007771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250841 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250834.P13316605997704007771

namespace A250834

/-- `A250841(∑[n]+1)` -/
def P13316605997704007771.Spec : Prop :=
  ∀ n, P13316605997704007771.a n = A250834 (n + 1)

end A250834

/-! ## A250834.P11678131701623560123

`record[root(A250841(n+1), A051237(n+1))]`
-/

namespace A250834.P11678131701623560123
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A250841 (n + 1) : ℝ) ^ (1 / (A051237 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250834.P11678131701623560123

namespace A250834

/-- `record[root(A250841(n+1), A051237(n+1))]` -/
def P11678131701623560123.Spec : Prop :=
  ∀ n, P11678131701623560123.a n = (A250834 (n + 1) : ℝ)

end A250834

/-! ## A250834.P10685657351873474673

`record[gcd(A229685(n+1), A250841(n+1))]`
-/

namespace A250834.P10685657351873474673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A229685 (n + 1)) (A250841 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250834.P10685657351873474673

namespace A250834

/-- `record[gcd(A229685(n+1), A250841(n+1))]` -/
def P10685657351873474673.Spec : Prop :=
  ∀ n, (P10685657351873474673.a n : ℤ) = A250834 (n + 1)

end A250834

/-!
# A250835: Number of (n+1)X(2+1) 0..2 arrays with no 2X2 subblock having a diagonal absolute difference less than its antidiagonal absolute difference.

The programs for A250835, there is no canonical definition to state claims against.
-/

/-! ## A250835.P5732981990611669702

`A250841(∑[n+1]+2)`
-/

namespace A250835.P5732981990611669702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250841 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250835.P5732981990611669702

/-! ## A250835.P17751073668102548033

`record[A250841(abs(A201163(n)))]`
-/

namespace A250835.P17751073668102548033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250841 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250835.P17751073668102548033

/-! ## A250835.P5129464103740957993

`record[A250841(Δ[A003453(n+5)])]`
-/

namespace A250835.P5129464103740957993
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250841 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250835.P5129464103740957993

/-!
# A250836: Number of (n+1)X(3+1) 0..2 arrays with no 2X2 subblock having a diagonal absolute difference less than its antidiagonal absolute difference.

The programs for A250836, there is no canonical definition to state claims against.
-/

/-! ## A250836.P10657797954200540126

`A250841(∑[n+2]+4)`
-/

namespace A250836.P10657797954200540126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250841 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250836.P10657797954200540126

/-! ## A250836.P2903507076176686721

`record[gcd(A025581(n), A250841(n+4))]`
-/

namespace A250836.P2903507076176686721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025581 n) (A250841 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250836.P2903507076176686721

/-! ## A250836.P7186636655184920264

`record[root(A250841(n+4), A286158(n+1))]`
-/

namespace A250836.P7186636655184920264
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A250841 (n + 4) : ℝ) ^ (1 / (A286158 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250836.P7186636655184920264

/-!
# A250837: Number of (n+1)X(4+1) 0..2 arrays with no 2X2 subblock having a diagonal absolute difference less than its antidiagonal absolute difference.

The programs for A250837, there is no canonical definition to state claims against.
-/

/-! ## A250837.P10086899597047886104

`A250841(A374004(n+1))`
-/

namespace A250837.P10086899597047886104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250841 (A374004 (n + 1)).toNat

end

end A250837.P10086899597047886104

/-! ## A250837.P2733024915493924952

`A250841(A141214(n+1))`
-/

namespace A250837.P2733024915493924952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250841 (A141214 (n + 1)).toNat

end

end A250837.P2733024915493924952

/-!
# A250838: Number of (n+1)X(5+1) 0..2 arrays with no 2X2 subblock having a diagonal absolute difference less than its antidiagonal absolute difference.

The programs for A250838, there is no canonical definition to state claims against.
-/

/-! ## A250838.P5972665817844506634

`A250841(A374005(n+1))`
-/

namespace A250838.P5972665817844506634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250841 (A374005 (n + 1)).toNat

end

end A250838.P5972665817844506634

/-!
# A250839: Number of (n+1)X(6+1) 0..2 arrays with no 2X2 subblock having a diagonal absolute difference less than its antidiagonal absolute difference.

The programs for A250839, there is no canonical definition to state claims against.
-/

/-! ## A250839.P7945709262417672617

`A250841(A374007(n+1))`
-/

namespace A250839.P7945709262417672617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250841 (A374007 (n + 1)).toNat

end

end A250839.P7945709262417672617

/-!
# A250842: Primes of the form 5^x + y^5 with x, y > 0.

The programs for A250842, there is no canonical definition to state claims against.
-/

/-! ## A250842.P7811340642443642016

`filter[A250546(n+4), A328771(#)]`
-/

namespace A250842.P7811340642443642016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250546 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A328771 (f1 j).toNat = 1) n)

end

end A250842.P7811340642443642016

/-!
# A250843: Primes of the form 6^x + y^6 with x, y > 0.

The programs for A250843, there is no canonical definition to state claims against.
-/

/-! ## A250843.P10285852550210189806

`p?[A250547(n+3)]`
-/

namespace A250843.P10285852550210189806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250547 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A250843.P10285852550210189806

/-!
# A250845: Number of (n+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250845, there is no canonical definition to state claims against.
-/

/-! ## A250845.P12628530426743574790

`A250853(∑[4*n]+1)`
-/

namespace A250845.P12628530426743574790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250845.P12628530426743574790

/-! ## A250845.P9821120799602336432

`record[A250853(A330613(n+1))]`
-/

namespace A250845.P9821120799602336432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250845.P9821120799602336432

/-! ## A250845.P12931722234390573201

`record[A214505(n)*A250853(n+1)]`
-/

namespace A250845.P12931722234390573201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A250853 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250845.P12931722234390573201

/-! ## A250845.P4195721735462896868

`record[gcd(A003987(n), A250853(n+1))]`
-/

namespace A250845.P4195721735462896868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A250853 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250845.P4195721735462896868

/-!
# A250846: Number of (n+1) X (1+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250846, the canonical program `A250846.P4921775147774914046` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250846 has offset 1).

The definition of A250846 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250846.P18388592678835442688

`ogf((100-457x+740x^2-384x^3)/(1-10x+35x^2-50x^3+24x^4))`
-/

namespace A250846.P18388592678835442688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [100, -457, 740, -384] [1, -10, 35, -50, 24] n

end

end A250846.P18388592678835442688

namespace A250846

/-- `ogf((100-457x+740x^2-384x^3)/(1-10x+35x^2-50x^3+24x^4))` -/
def P18388592678835442688.Spec : Prop :=
  ∀ n, P18388592678835442688.a n = A250846 (n + 1)

end A250846

/-! ## A250846.P4921775147774914046

`(832*4^(n+1)-846*3^(n+1)+204*2^(n+1)+2)/12`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250846

/-- `(832*4^(n+1)-846*3^(n+1)+204*2^(n+1)+2)/12` -/
def P4921775147774914046.Spec : Prop :=
  ∀ n, P4921775147774914046.a n = (A250846 (n + 1) : ℚ)

end A250846

/-! ## A250846.P4233627629106689484

`A250853(∑[1+n])`
-/

namespace A250846.P4233627629106689484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250846.P4233627629106689484

namespace A250846

/-- `A250853(∑[1+n])` -/
def P4233627629106689484.Spec : Prop :=
  ∀ n, P4233627629106689484.a n = A250846 (n + 1)

end A250846

/-! ## A250846.P11081766530263864263

`record[A250853(A133825(n))]`
-/

namespace A250846.P11081766530263864263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (A133825 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250846.P11081766530263864263

namespace A250846

/-- `record[A250853(A133825(n))]` -/
def P11081766530263864263.Spec : Prop :=
  ∀ n, P11081766530263864263.a n = A250846 (n + 1)

end A250846

/-! ## A250846.P10748335693880912000

`record[A250853(A115017(n+1))]`
-/

namespace A250846.P10748335693880912000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (A115017 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250846.P10748335693880912000

namespace A250846

/-- `record[A250853(A115017(n+1))]` -/
def P10748335693880912000.Spec : Prop :=
  ∀ n, P10748335693880912000.a n = A250846 (n + 1)

end A250846

/-!
# A250847: Number of (n+1) X (2+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250847, there is no canonical definition to state claims against.
-/

/-! ## A250847.P16666560265071512527

`A250853(∑[2+n])`
-/

namespace A250847.P16666560265071512527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250847.P16666560265071512527

/-! ## A250847.P997573410573372947

`record[A250853(abs(A201163(n)))]`
-/

namespace A250847.P997573410573372947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250847.P997573410573372947

/-! ## A250847.P12482567947937090338

`record[A250853(A061579(n+1))]`
-/

namespace A250847.P12482567947937090338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (A061579 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250847.P12482567947937090338

/-! ## A250847.P17252413073553197834

`record[A023531(n+2)*A250853(n+2)]`
-/

namespace A250847.P17252413073553197834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 (n + 2) * A250853 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250847.P17252413073553197834

/-!
# A250848: Number of (n+1) X (3+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250848, there is no canonical definition to state claims against.
-/

/-! ## A250848.P10317037580410508548

`A250853(∑[n+3]+1)`
-/

namespace A250848.P10317037580410508548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250848.P10317037580410508548

/-! ## A250848.P15404037673989724168

`record[A250853(A198464(n+1))]`
-/

namespace A250848.P15404037673989724168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250848.P15404037673989724168

/-!
# A250849: Number of (n+1) X (4+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250849, there is no canonical definition to state claims against.
-/

/-! ## A250849.P319190113914408209

`A250853(∑[n+4]+3)`
-/

namespace A250849.P319190113914408209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250849.P319190113914408209

/-!
# A250850: Number of (n+1) X (5+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250850, there is no canonical definition to state claims against.
-/

/-! ## A250850.P810877744245288011

`A250853(∑[n+5]+6)`
-/

namespace A250850.P810877744245288011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250850.P810877744245288011

/-!
# A250851: Number of (n+1) X (6+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250851, there is no canonical definition to state claims against.
-/

/-! ## A250851.P6341809695384903254

`A250853(A052905(n+3))`
-/

namespace A250851.P6341809695384903254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (A052905 (n + 3)).toNat

end

end A250851.P6341809695384903254

/-!
# A250852: Number of (n+1) X (7+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250852, there is no canonical definition to state claims against.
-/

/-! ## A250852.P16959585246806710063

`A250853(eq[7, 1+row(n)-col(n)]+1)`
-/

namespace A250852.P16959585246806710063
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A250852.P16959585246806710063

/-!
# A250854: Number of (2+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250854, there is no canonical definition to state claims against.
-/

/-! ## A250854.P4008830734306735902

`A250853(∑[n+1]+2)`
-/

namespace A250854.P4008830734306735902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250854.P4008830734306735902

/-! ## A250854.P16718879111115297669

`record[A250853(A133825(n)+2)]`
-/

namespace A250854.P16718879111115297669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (A133825 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250854.P16718879111115297669

/-! ## A250854.P12501223029583590639

`record[A250853(A130270(n+1)+2)]`
-/

namespace A250854.P12501223029583590639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (A130270 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250854.P12501223029583590639

/-! ## A250854.P4802486105371303163

`record[A023531(n)*A250853(n+3)]`
-/

namespace A250854.P4802486105371303163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A250853 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250854.P4802486105371303163

/-!
# A250855: Number of (3+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250855, there is no canonical definition to state claims against.
-/

/-! ## A250855.P8537355933674256064

`A250853(∑[n+2]+4)`
-/

namespace A250855.P8537355933674256064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250855.P8537355933674256064

/-!
# A250856: Number of (4+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250856, there is no canonical definition to state claims against.
-/

/-! ## A250856.P12715387953385966889

`A250853(∑[n+3]+7)`
-/

namespace A250856.P12715387953385966889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250856.P12715387953385966889

/-!
# A250857: Number of (5+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250857, there is no canonical definition to state claims against.
-/

/-! ## A250857.P11879482920637616488

`A250853(∑[n+4]+11)`
-/

namespace A250857.P11879482920637616488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A250857.P11879482920637616488

/-!
# A250858: Number of (6+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250858, there is no canonical definition to state claims against.
-/

/-! ## A250858.P5938033841764050757

`A250853(A166136(n+4))`
-/

namespace A250858.P5938033841764050757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (A166136 (n + 4)).toNat

end

end A250858.P5938033841764050757

/-!
# A250859: Number of (7+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction.

The programs for A250859, there is no canonical definition to state claims against.
-/

/-! ## A250859.P15638167026873871441

`A250853(A167487(n+5))`
-/

namespace A250859.P15638167026873871441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250853 (A167487 (n + 5)).toNat

end

end A250859.P15638167026873871441

/-!
# A250860: Number of (n+2)X(n+2) 0..3 arrays with nondecreasing sum of every three consecutive values in every row and column.

The programs for A250860, there is no canonical definition to state claims against.
-/

/-! ## A250860.P493371841137417103

`A250868((n+1)²+n²)`
-/

namespace A250860.P493371841137417103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250868 ((n + 1) ^ 2 + n ^ 2)

end

end A250860.P493371841137417103

/-!
# A250861: Number of (n+2) X (1+2) 0..3 arrays with nondecreasing sum of every three consecutive values in every row and column.

The programs for A250861, there is no canonical definition to state claims against.
-/

/-! ## A250861.P2926633829601721761

`A251191(n+1)²/A251190(n+1)`
-/

namespace A250861.P2926633829601721761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A251191 (n + 1) ^ 2 : ℚ) / (A251190 (n + 1) : ℚ)

end

end A250861.P2926633829601721761

/-! ## A250861.P6054121436450229005

`A251190(n+1)/A250594(n+1)*A251191(n+1)`
-/

namespace A250861.P6054121436450229005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A251190 (n + 1) : ℚ) / (A250594 (n + 1) : ℚ) * (A251191 (n + 1) : ℚ)

end

end A250861.P6054121436450229005

/-! ## A250861.P7746795406998860379

`A250862(n+1)²/A250863(n+1)`
-/

namespace A250861.P7746795406998860379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250862 (n + 1) ^ 2 : ℚ) / (A250863 (n + 1) : ℚ)

end

end A250861.P7746795406998860379

/-! ## A250861.P3499961240327359668

`(A250596(n+1)/A250594(n+1)*A251188(n+1))²/A251190(n+1)`
-/

namespace A250861.P3499961240327359668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A250596 (n + 1) : ℚ) / (A250594 (n + 1) : ℚ) * (A251188 (n + 1) : ℚ)) ^ 2 / (A251190 (n + 1) : ℚ)

end

end A250861.P3499961240327359668

/-! ## A250861.P7602385945483932690

`A251192(A374008(n+1))`
-/

namespace A250861.P7602385945483932690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251192 (A374008 (n + 1)).toNat

end

end A250861.P7602385945483932690

/-!
# A250862: Number of (n+2)X(2+2) 0..3 arrays with nondecreasing sum of every three consecutive values in every row and column.

The programs for A250862, there is no canonical definition to state claims against.
-/

/-! ## A250862.P14642912073304879609

`sqrt(A250861(n+1)*A250863(n+1))`
-/

namespace A250862.P14642912073304879609
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A250861 (n + 1) * A250863 (n + 1) : ℝ)

end

end A250862.P14642912073304879609

/-! ## A250862.P3746515383384210129

`A250863(n+1)²/A250864(n+1)`
-/

namespace A250862.P3746515383384210129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250863 (n + 1) ^ 2 : ℚ) / (A250864 (n + 1) : ℚ)

end

end A250862.P3746515383384210129

/-! ## A250862.P2259646388197081802

`A250868(∑[n+1]+2)`
-/

namespace A250862.P2259646388197081802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250868 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250862.P2259646388197081802

/-! ## A250862.P5308113394875816613

`record[A250868(abs(A201163(n)))]`
-/

namespace A250862.P5308113394875816613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250868 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250862.P5308113394875816613

/-! ## A250862.P14980048277240322518

`record[A250868(Δ[A003453(n+5)])]`
-/

namespace A250862.P14980048277240322518
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250868 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250862.P14980048277240322518

/-!
# A250863: Number of (n+2)X(3+2) 0..3 arrays with nondecreasing sum of every three consecutive values in every row and column.

The programs for A250863, there is no canonical definition to state claims against.
-/

/-! ## A250863.P11508090290865535919

`A250862(n+1)²/A250861(n+1)`
-/

namespace A250863.P11508090290865535919
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250862 (n + 1) ^ 2 : ℚ) / (A250861 (n + 1) : ℚ)

end

end A250863.P11508090290865535919

/-! ## A250863.P15504990114457402622

`sqrt(A250862(n+1)*A250864(n+1))`
-/

namespace A250863.P15504990114457402622
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A250862 (n + 1) * A250864 (n + 1) : ℝ)

end

end A250863.P15504990114457402622

/-! ## A250863.P13904550124524848165

`A250868(∑[n+1]+2)²/A250861(n+1)`
-/

namespace A250863.P13904550124524848165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250868 (∑ j ∈ Finset.range (n + 1), f1 j + 2) ^ 2 : ℚ) / (A250861 (n + 1) : ℚ)

end

end A250863.P13904550124524848165

/-! ## A250863.P15026095423900757741

`sqrt(A250864(n+1)*A250868(∑[n+1]+2))`
-/

namespace A250863.P15026095423900757741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A250864 (n + 1) * A250868 (∑ j ∈ Finset.range (n + 1), f1 j + 2) : ℝ)

end

end A250863.P15026095423900757741

/-! ## A250863.P1356689581305962179

`A250868(∑[n+2]+4)`
-/

namespace A250863.P1356689581305962179
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250868 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250863.P1356689581305962179

/-!
# A250864: Number of (n+2)X(4+2) 0..3 arrays with nondecreasing sum of every three consecutive values in every row and column.

The programs for A250864, there is no canonical definition to state claims against.
-/

/-! ## A250864.P14598137043539944257

`A250863(n+1)²/A250862(n+1)`
-/

namespace A250864.P14598137043539944257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250863 (n + 1) ^ 2 : ℚ) / (A250862 (n + 1) : ℚ)

end

end A250864.P14598137043539944257

/-! ## A250864.P9128132781794522233

`A250863(n+1)²/sqrt(A250861(n+1)*A250863(n+1))`
-/

namespace A250864.P9128132781794522233
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A250863 (n + 1) ^ 2 : ℝ) / Real.sqrt (A250861 (n + 1) * A250863 (n + 1) : ℝ)

end

end A250864.P9128132781794522233

/-! ## A250864.P7093443497435621490

`A250863(n+1)²/A250868(∑[n+1]+2)`
-/

namespace A250864.P7093443497435621490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250863 (n + 1) ^ 2 : ℚ) / (A250868 (∑ j ∈ Finset.range (n + 1), f1 j + 2) : ℚ)

end

end A250864.P7093443497435621490

/-!
# A250865: Number of (n+2)X(5+2) 0..3 arrays with nondecreasing sum of every three consecutive values in every row and column.

The programs for A250865, there is no canonical definition to state claims against.
-/

/-! ## A250865.P6614387201198551898

`sqrt(A250864(n+1)*A250866(n+1))`
-/

namespace A250865.P6614387201198551898
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A250864 (n + 1) * A250866 (n + 1) : ℝ)

end

end A250865.P6614387201198551898

/-! ## A250865.P5504988466595662073

`A250868(A052905(n+2)+1)`
-/

namespace A250865.P5504988466595662073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250868 (A052905 (n + 2) + 1).toNat

end

end A250865.P5504988466595662073

/-! ## A250865.P8620180848273205456

`A250866(n+1)²/A250867(n+1)`
-/

namespace A250865.P8620180848273205456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250866 (n + 1) ^ 2 : ℚ) / (A250867 (n + 1) : ℚ)

end

end A250865.P8620180848273205456

/-!
# A250866: Number of (n+2)X(6+2) 0..3 arrays with nondecreasing sum of every three consecutive values in every row and column.

The programs for A250866, there is no canonical definition to state claims against.
-/

/-! ## A250866.P16704055879620665480

`A250865(n+1)²/A250864(n+1)`
-/

namespace A250866.P16704055879620665480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250865 (n + 1) ^ 2 : ℚ) / (A250864 (n + 1) : ℚ)

end

end A250866.P16704055879620665480

/-! ## A250866.P9508667676249993914

`A250868(A167499(n+4)+1)`
-/

namespace A250866.P9508667676249993914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250868 (A167499 (n + 4) + 1).toNat

end

end A250866.P9508667676249993914

/-! ## A250866.P3225436857930196339

`sqrt(A250865(n+1)*A250867(n+1))`
-/

namespace A250866.P3225436857930196339
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A250865 (n + 1) * A250867 (n + 1) : ℝ)

end

end A250866.P3225436857930196339

/-!
# A250867: Number of (n+2)X(7+2) 0..3 arrays with nondecreasing sum of every three consecutive values in every row and column.

The programs for A250867, there is no canonical definition to state claims against.
-/

/-! ## A250867.P14990694376787041505

`A250866(n+1)²/A250865(n+1)`
-/

namespace A250867.P14990694376787041505
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A250866 (n + 1) ^ 2 : ℚ) / (A250865 (n + 1) : ℚ)

end

end A250867.P14990694376787041505

/-! ## A250867.P116715769332131002

`A250868(A055999(n+4))`
-/

namespace A250867.P116715769332131002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250868 (A055999 (n + 4)).toNat

end

end A250867.P116715769332131002

/-!
# A250869: Number of (n+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250869, there is no canonical definition to state claims against.
-/

/-! ## A250869.P9396971132365951575

`A250877(∑[4*n]+1)`
-/

namespace A250869.P9396971132365951575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250869.P9396971132365951575

/-! ## A250869.P14639363338807907724

`record[A250877(Δ[A235355(n)])]`
-/

namespace A250869.P14639363338807907724
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250869.P14639363338807907724

/-! ## A250869.P2486210148490316142

`record[A250877(A178218(n+1))]`
-/

namespace A250869.P2486210148490316142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (A178218 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250869.P2486210148490316142

/-! ## A250869.P1177433675968635096

`record[A250877(A330613(n+1))]`
-/

namespace A250869.P1177433675968635096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250869.P1177433675968635096

/-!
# A250870: Number of (n+1) X (1+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250870, the canonical program `A250870.P2490819051968522962` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250870 has offset 1).

The definition of A250870 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 163 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250870.P4689473390196197075

`ogf((90-280x+192x^2)/(1-8x+19x^2-12x^3))`
-/

namespace A250870.P4689473390196197075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [90, -280, 192] [1, -8, 19, -12] n

end

end A250870.P4689473390196197075

namespace A250870

/-- `ogf((90-280x+192x^2)/(1-8x+19x^2-12x^3))` -/
def P4689473390196197075.Spec : Prop :=
  ∀ n, P4689473390196197075.a n = A250870 (n + 1)

end A250870

/-! ## A250870.P8941971826462612655

`(128*4^(n+1)-81*3^(n+1)+1)/3`
-/

namespace A250870.P8941971826462612655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((128 * 4 ^ (n + 1) : ℤ) - (81 * 3 ^ (n + 1) : ℤ) + 1 : ℚ) / 3

end

end A250870.P8941971826462612655

namespace A250870

/-- `(128*4^(n+1)-81*3^(n+1)+1)/3` -/
def P8941971826462612655.Spec : Prop :=
  ∀ n, P8941971826462612655.a n = (A250870 (n + 1) : ℚ)

end A250870

/-! ## A250870.P2490819051968522962

`2*A016208(2+n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A250870

/-- `2*A016208(2+n)` -/
def P2490819051968522962.Spec : Prop :=
  ∀ n, P2490819051968522962.a n = A250870 (n + 1)

theorem P2490819051968522962.correct : P2490819051968522962.Spec := by
  intro n
  simp only [A250870, Nat.add_sub_cancel]

end A250870

/-! ## A250870.P2215674124184342896

`A120664(n+4)-2`
-/

namespace A250870.P2215674124184342896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120664 (n + 4) - 2

end

end A250870.P2215674124184342896

namespace A250870

/-- `A120664(n+4)-2` -/
def P2215674124184342896.Spec : Prop :=
  ∀ n, P2215674124184342896.a n = A250870 (n + 1)

end A250870

/-! ## A250870.P11383750219695164658

`A304974(2*n+9)`
-/

namespace A250870.P11383750219695164658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304974 (2 * n + 9)

end

end A250870.P11383750219695164658

namespace A250870

/-- `A304974(2*n+9)` -/
def P11383750219695164658.Spec : Prop :=
  ∀ n, P11383750219695164658.a n = A250870 (n + 1)

end A250870

/-! ## A250870.P13994514075800731596

`A016208(n+2)+A016208(n+2)`
-/

namespace A250870.P13994514075800731596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016208 (n + 2) + A016208 (n + 2)

end

end A250870.P13994514075800731596

namespace A250870

/-- `A016208(n+2)+A016208(n+2)` -/
def P13994514075800731596.Spec : Prop :=
  ∀ n, P13994514075800731596.a n = A250870 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P13994514075800731596.correct : P13994514075800731596.Spec := by
  intro n
  simp only [A250870, Nat.add_sub_cancel, A250870.P13994514075800731596.a, A250870.P2490819051968522962.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A250870

/-! ## A250870.P15775765224115078600

`A171477(n+2)+A016269(n+2)`
-/

namespace A250870.P15775765224115078600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171477 (n + 2) + A016269 (n + 2)

end

end A250870.P15775765224115078600

namespace A250870

/-- `A171477(n+2)+A016269(n+2)` -/
def P15775765224115078600.Spec : Prop :=
  ∀ n, P15775765224115078600.a n = A250870 (n + 1)

end A250870

/-! ## A250870.P17707138655262787962

`A083584(n+3)-A058481(n+4)`
-/

namespace A250870.P17707138655262787962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083584 (n + 3) - A058481 (n + 4)

end

end A250870.P17707138655262787962

namespace A250870

/-- `A083584(n+3)-A058481(n+4)` -/
def P17707138655262787962.Spec : Prop :=
  ∀ n, P17707138655262787962.a n = A250870 (n + 1)

end A250870

/-!
# A250871: Number of (n+1) X (2+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250871, the canonical program `A250871.P2573691612901626524` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250871 has offset 1).

The definition of A250871 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250871.P2573691612901626524

`(472*4^(n+1)-378*3^(n+1)+54*2^(n+1)+2)/3`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250871

/-- `(472*4^(n+1)-378*3^(n+1)+54*2^(n+1)+2)/3` -/
def P2573691612901626524.Spec : Prop :=
  ∀ n, P2573691612901626524.a n = (A250871 (n + 1) : ℚ)

end A250871

/-! ## A250871.P9581046324683506122

`A250877(∑[2+n])`
-/

namespace A250871.P9581046324683506122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250871.P9581046324683506122

namespace A250871

/-- `A250877(∑[2+n])` -/
def P9581046324683506122.Spec : Prop :=
  ∀ n, P9581046324683506122.a n = A250871 (n + 1)

end A250871

/-! ## A250871.P17008016924278601345

`record[A250877(A061579(n+1))]`
-/

namespace A250871.P17008016924278601345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (A061579 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250871.P17008016924278601345

namespace A250871

/-- `record[A250877(A061579(n+1))]` -/
def P17008016924278601345.Spec : Prop :=
  ∀ n, P17008016924278601345.a n = A250871 (n + 1)

end A250871

/-! ## A250871.P17001981857447781999

`record[A250877(A333530(n+1))]`
-/

namespace A250871.P17001981857447781999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (A333530 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250871.P17001981857447781999

namespace A250871

/-- `record[A250877(A333530(n+1))]` -/
def P17001981857447781999.Spec : Prop :=
  ∀ n, P17001981857447781999.a n = A250871 (n + 1)

end A250871

/-! ## A250871.P13824377519753349546

`record[A250877(A099375(n)+1+n)]`
-/

namespace A250871.P13824377519753349546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (A099375 n + 1 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250871.P13824377519753349546

namespace A250871

/-- `record[A250877(A099375(n)+1+n)]` -/
def P13824377519753349546.Spec : Prop :=
  ∀ n, P13824377519753349546.a n = A250871 (n + 1)

end A250871

/-!
# A250872: Number of (n+1) X (3+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250872, there is no canonical definition to state claims against.
-/

/-! ## A250872.P8616448206115792726

`A250877(∑[n+3]+1)`
-/

namespace A250872.P8616448206115792726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250872.P8616448206115792726

/-!
# A250873: Number of (n+1) X (4+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250873, there is no canonical definition to state claims against.
-/

/-! ## A250873.P1677812064460000622

`A250877(∑[n+4]+3)`
-/

namespace A250873.P1677812064460000622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250873.P1677812064460000622

/-!
# A250874: Number of (n+1) X (5+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250874, there is no canonical definition to state claims against.
-/

/-! ## A250874.P11286174429745482463

`A250877(C(n+3, 2)+3*(n-1)+11)`
-/

namespace A250874.P11286174429745482463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 ((Nat.choose (n + 3) 2 : ℤ) + 3 * ((n : ℤ) - 1) + 11).toNat

end

end A250874.P11286174429745482463

/-!
# A250875: Number of (n+1) X (6+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250875, there is no canonical definition to state claims against.
-/

/-! ## A250875.P9674399264579794585

`A250877(∑[n+6]+10)`
-/

namespace A250875.P9674399264579794585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A250875.P9674399264579794585

/-!
# A250876: Number of (n+1) X (7+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250876, there is no canonical definition to state claims against.
-/

/-! ## A250876.P9397105742791225777

`A250877(A055999(n+4))`
-/

namespace A250876.P9397105742791225777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (A055999 (n + 4)).toNat

end

end A250876.P9397105742791225777

/-!
# A250878: Number of (1+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250878, the canonical program `A250878.P14780115222893296796` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250878 has offset 1).

The definition of A250878 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250878.P7792954360538524074

`ogf((90-72x+66x^2-16x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A250878.P7792954360538524074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [90, -72, 66, -16] [1, -4, 6, -4, 1] n

end

end A250878.P7792954360538524074

namespace A250878

/-- `ogf((90-72x+66x^2-16x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P7792954360538524074.Spec : Prop :=
  ∀ n, P7792954360538524074.a n = A250878 (n + 1)

end A250878

/-! ## A250878.P14780115222893296796

`34/3*(n+1)^3+28*(n+1)²+104/3*(n+1)+16`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250878

/-- `34/3*(n+1)^3+28*(n+1)²+104/3*(n+1)+16` -/
def P14780115222893296796.Spec : Prop :=
  ∀ n, P14780115222893296796.a n = (A250878 (n + 1) : ℚ)

end A250878

/-! ## A250878.P9672378943570161783

`A250877(∑[n]+1)`
-/

namespace A250878.P9672378943570161783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250878.P9672378943570161783

namespace A250878

/-- `A250877(∑[n]+1)` -/
def P9672378943570161783.Spec : Prop :=
  ∀ n, P9672378943570161783.a n = A250878 (n + 1)

end A250878

/-! ## A250878.P15883947326401647801

`record[A250877(A114091(n+1))]`
-/

namespace A250878.P15883947326401647801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (A114091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250878.P15883947326401647801

namespace A250878

/-- `record[A250877(A114091(n+1))]` -/
def P15883947326401647801.Spec : Prop :=
  ∀ n, P15883947326401647801.a n = A250878 (n + 1)

end A250878

/-!
# A250879: Number of (2+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250879, the canonical program `A250879.P256864472030488727` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250879 has offset 1).

The definition of A250879 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250879.P256864472030488727

`ogf((440-304x+258x^2-64x^3)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250879

/-- `ogf((440-304x+258x^2-64x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P256864472030488727.Spec : Prop :=
  ∀ n, P256864472030488727.a n = A250879 (n + 1)

theorem P256864472030488727.correct : P256864472030488727.Spec := by
  intro n
  simp only [A250879, Nat.add_sub_cancel]

end A250879

/-! ## A250879.P7428710936216838256

`55*(n+1)^3+155*(n+1)²+166*(n+1)+64`
-/

namespace A250879.P7428710936216838256
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  55 * (n + 1) ^ 3 + 155 * (n + 1) ^ 2 + 166 * (n + 1) + 64

end

end A250879.P7428710936216838256

namespace A250879

/-- `55*(n+1)^3+155*(n+1)²+166*(n+1)+64` -/
def P7428710936216838256.Spec : Prop :=
  ∀ n, (P7428710936216838256.a n : ℤ) = A250879 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7428710936216838256.correct : P7428710936216838256.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250879, Nat.add_sub_cancel, A250879.P7428710936216838256.a, A250879.P256864472030488727.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A250879

/-! ## A250879.P13760463969579484953

`A250877(∑[n+1]+2)`
-/

namespace A250879.P13760463969579484953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A250879.P13760463969579484953

namespace A250879

/-- `A250877(∑[n+1]+2)` -/
def P13760463969579484953.Spec : Prop :=
  ∀ n, P13760463969579484953.a n = A250879 (n + 1)

end A250879

/-! ## A250879.P8211662551358468355

`record[A250877(A133263(abs(1-n)))]`
-/

namespace A250879.P8211662551358468355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (A133263 |1 - (n : ℤ)|.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250879.P8211662551358468355

namespace A250879

/-- `record[A250877(A133263(abs(1-n)))]` -/
def P8211662551358468355.Spec : Prop :=
  ∀ n, P8211662551358468355.a n = A250879 (n + 1)

end A250879

/-! ## A250879.P16052979454665104114

`record[gcd(A094053(n+1), A250877(n+3))]`
-/

namespace A250879.P16052979454665104114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A094053 (n + 1)) (A250877 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250879.P16052979454665104114

namespace A250879

/-- `record[gcd(A094053(n+1), A250877(n+3))]` -/
def P16052979454665104114.Spec : Prop :=
  ∀ n, (P16052979454665104114.a n : ℤ) = A250879 (n + 1)

end A250879

/-!
# A250880: Number of (3+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250880, there is no canonical definition to state claims against.
-/

/-! ## A250880.P15933816168067277661

`A250877(∑[n+2]+4)`
-/

namespace A250880.P15933816168067277661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A250880.P15933816168067277661

/-!
# A250881: Number of (4+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250881, there is no canonical definition to state claims against.
-/

/-! ## A250881.P3166712444655349422

`A250877(∑[n+3]+7)`
-/

namespace A250881.P3166712444655349422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A250881.P3166712444655349422

/-!
# A250882: Number of (5+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250882, there is no canonical definition to state claims against.
-/

/-! ## A250882.P5977786418862813191

`A250877(∑[n+4]+11)`
-/

namespace A250882.P5977786418862813191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A250882.P5977786418862813191

/-!
# A250883: Number of (6+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250883, there is no canonical definition to state claims against.
-/

/-! ## A250883.P13197343645164404113

`A250877(A056115(n)+21)`
-/

namespace A250883.P13197343645164404113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (A056115 n + 21).toNat

end

end A250883.P13197343645164404113

/-!
# A250884: Number of (7+1)X(n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

The programs for A250884, there is no canonical definition to state claims against.
-/

/-! ## A250884.P11472188775499040200

`A250877(C(n+8, 2)-n)`
-/

namespace A250884.P11472188775499040200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250877 (Nat.choose (n + 8) 2 - n)

end

end A250884.P11472188775499040200

/-!
# A250885: G.f. A(x) satisfies: x = A(x) * (1 - A(x)) * (1 - 3*A(x)).

The programs for A250885, there is no canonical definition to state claims against.
-/

/-! ## A250885.P12832071161677877327

`A116414((n+1)*2*n)/(n+1)`
-/

namespace A250885.P12832071161677877327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116414 ((n + 1) * (2 * n)) : ℚ) / (n + 1 : ℚ)

end

end A250885.P12832071161677877327

/-!
# A250886: G.f. A(x) satisfies: x = A(x) * (1 + A(x)) * (1 - 2*A(x)).

The programs for A250886, there is no canonical definition to state claims against.
-/

/-! ## A250886.P3525984924561494840

`A073370(A046092(n))/(n+1)`
-/

namespace A250886.P3525984924561494840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073370 (A046092 n).toNat : ℚ) / (n + 1 : ℚ)

end

end A250886.P3525984924561494840

/-! ## A250886.P12286834667958051327

`A371399(n)/(n+1)`
-/

namespace A250886.P12286834667958051327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A371399 n : ℚ) / (n + 1 : ℚ)

end

end A250886.P12286834667958051327

/-!
# A250887: G.f. A(x) satisfies: x = A(x) * (1 + A(x)) * (1 - 3*A(x)).

The programs for A250887, there is no canonical definition to state claims against.
-/

/-! ## A250887.P10077222577968630507

`or(lt[0, ∏{digits}[n, (1-#)²]], A027307(n*(n*(n-5)+5)²))`
-/

namespace A250887.P10077222577968630507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => (1 - (x : ℤ)) ^ 2).prod

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) (A027307 ((n : ℤ) * ((n : ℤ) * ((n : ℤ) - 5) + 5) ^ 2).toNat)

end

end A250887.P10077222577968630507

/-!
# A250888: G.f. A(x) satisfies: x = A(x) * (1 + A(x)) * (1 - 4*A(x)).

The programs for A250888, there is no canonical definition to state claims against.
-/

/-! ## A250888.P16350154605283290097

`A032796(∑[∑[A015456(n)]])`
-/

namespace A250888.P16350154605283290097
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015456 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032796 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A250888.P16350154605283290097

/-!
# A250889: G.f. A(x) satisfies: x = A(x) * (1 + 2*A(x)) * (1 - 3*A(x)).

The programs for A250889, there is no canonical definition to state claims against.
-/

/-! ## A250889.P15904392460654038936

`A118176(A370345(n+1)+∑{p}[A151762(2*n)+1, #])`
-/

namespace A250889.P15904392460654038936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151762 (2 * n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118176 (A370345 (n + 1) + ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ)).toNat

end

end A250889.P15904392460654038936

/-!
# A250890: G.f. A(x) satisfies: x = A(x) * (1 + 2*A(x)) * (1 - 5*A(x)).

The programs for A250890, there is no canonical definition to state claims against.
-/

/-! ## A250890.P8714048593754310551

`A071562(A362354(n))-n`
-/

namespace A250890.P8714048593754310551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071562 (A362354 n).toNat - (n : ℤ)

end

end A250890.P8714048593754310551

/-!
# A250891: Number of (n+1) X (1+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250891, the canonical program `A250891.P6377554879723697303` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250891 has offset 1).

The definition of A250891 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 205 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250891.P6377554879723697303

`ogf((37-171x+264x^2-132x^3-8x^4+2x^5)/(1-8x+23x^2-28x^3+12x^4))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250891

/-- `ogf((37-171x+264x^2-132x^3-8x^4+2x^5)/(1-8x+23x^2-28x^3+12x^4))` -/
def P6377554879723697303.Spec : Prop :=
  ∀ n, P6377554879723697303.a n = A250891 (n + 1)

theorem P6377554879723697303.correct : P6377554879723697303.Spec := by
  intro n
  simp only [A250891, Nat.add_sub_cancel]

end A250891

/-! ## A250891.P15168839015646249589

`A250898(∑[1+n])`
-/

namespace A250891.P15168839015646249589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250891.P15168839015646249589

namespace A250891

/-- `A250898(∑[1+n])` -/
def P15168839015646249589.Spec : Prop :=
  ∀ n, P15168839015646249589.a n = A250891 (n + 1)

end A250891

/-! ## A250891.P10215002295290111668

`record[A250898(abs(A122432(n)))]`
-/

namespace A250891.P10215002295290111668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 |A122432 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250891.P10215002295290111668

namespace A250891

/-- `record[A250898(abs(A122432(n)))]` -/
def P10215002295290111668.Spec : Prop :=
  ∀ n, P10215002295290111668.a n = A250891 (n + 1)

end A250891

/-! ## A250891.P9557915542798041802

`record[A250898(A115017(n+1))]`
-/

namespace A250891.P9557915542798041802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (A115017 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250891.P9557915542798041802

namespace A250891

/-- `record[A250898(A115017(n+1))]` -/
def P9557915542798041802.Spec : Prop :=
  ∀ n, P9557915542798041802.a n = A250891 (n + 1)

end A250891

/-! ## A250891.P15075354388008494373

`record[A250898(A130270(n+1))]`
-/

namespace A250891.P15075354388008494373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (A130270 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250891.P15075354388008494373

namespace A250891

/-- `record[A250898(A130270(n+1))]` -/
def P15075354388008494373.Spec : Prop :=
  ∀ n, P15075354388008494373.a n = A250891 (n + 1)

end A250891

/-!
# A250892: Number of (n+1) X (2+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250892, there is no canonical definition to state claims against.
-/

/-! ## A250892.P5693719806590298490

`A250898(∑[2+n])`
-/

namespace A250892.P5693719806590298490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A250892.P5693719806590298490

/-! ## A250892.P6426247393268563740

`record[A250898(A193974(n))]`
-/

namespace A250892.P6426247393268563740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (A193974 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250892.P6426247393268563740

/-! ## A250892.P1147785634213605735

`record[A250898(abs(A201163(n)))]`
-/

namespace A250892.P1147785634213605735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250892.P1147785634213605735

/-! ## A250892.P5629830672179728748

`record[A250898(A061579(n+1))]`
-/

namespace A250892.P5629830672179728748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (A061579 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250892.P5629830672179728748

/-! ## A250892.P14447878176666200373

`record[A250898(A198455(n+1))]`
-/

namespace A250892.P14447878176666200373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (A198455 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250892.P14447878176666200373

/-!
# A250893: Number of (n+1) X (3+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250893, there is no canonical definition to state claims against.
-/

/-! ## A250893.P380400727999007873

`A250898(∑[n+3]+1)`
-/

namespace A250893.P380400727999007873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250893.P380400727999007873

/-! ## A250893.P8487796936129981668

`record[A250898(A056536(n+5)-3)]`
-/

namespace A250893.P8487796936129981668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (A056536 (n + 5) - 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250893.P8487796936129981668

/-!
# A250894: Number of (n+1) X (4+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250894, there is no canonical definition to state claims against.
-/

/-! ## A250894.P4369963056838432837

`A250898(∑[n+4]+3)`
-/

namespace A250894.P4369963056838432837
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A250894.P4369963056838432837

/-!
# A250895: Number of (n+1) X (5+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250895, there is no canonical definition to state claims against.
-/

/-! ## A250895.P4375166683909593474

`A250898(∑[n+5]+6)`
-/

namespace A250895.P4375166683909593474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A250895.P4375166683909593474

/-!
# A250896: Number of (n+1) X (6+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250896, there is no canonical definition to state claims against.
-/

/-! ## A250896.P9252730342822257684

`A250898(Δ[n²]+∑[n+4]+11)`
-/

namespace A250896.P9252730342822257684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((∑ j ∈ Finset.range (n + 1), f2 j + 11 : ℕ) : ℤ)).toNat

end

end A250896.P9252730342822257684

/-!
# A250897: Number of (n+1) X (7+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250897, there is no canonical definition to state claims against.
-/

/-! ## A250897.P14858412934667151760

`A250898(A055999(n+4))`
-/

namespace A250897.P14858412934667151760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (A055999 (n + 4)).toNat

end

end A250897.P14858412934667151760

/-!
# A250899: Number of (1+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing absolute value of x(i,j)-x(i-1,j) in the j direction.

The programs for A250899, the canonical program `A250899.P4976412491676346014` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A250899 has offset 1).

The definition of A250899 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 205 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A250899.P481769054536172295

`(7-2^(4+n+1)+3^(3+n+1)+(2+2^(3+n+1))*(n+1))/2`
-/

namespace A250899.P481769054536172295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 - (2 ^ (4 + (n + 1)) : ℤ) + (3 ^ (3 + (n + 1)) : ℤ) + ((2 + 2 ^ (3 + (n + 1))) * (n + 1) : ℤ) : ℚ) / 2

end

end A250899.P481769054536172295

namespace A250899

/-- `(7-2^(4+n+1)+3^(3+n+1)+(2+2^(3+n+1))*(n+1))/2` -/
def P481769054536172295.Spec : Prop :=
  ∀ n, P481769054536172295.a n = (A250899 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P481769054536172295.correct : P481769054536172295.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A250899, Nat.add_sub_cancel, A250899.P481769054536172295.a, A250899.P4976412491676346014.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A250899

/-! ## A250899.P4976412491676346014

`ogf((37-206x+407x^2-348x^3+108x^4)/(1-9x+31x^2-51x^3+40x^4-12x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A250899

/-- `ogf((37-206x+407x^2-348x^3+108x^4)/(1-9x+31x^2-51x^3+40x^4-12x^5))` -/
def P4976412491676346014.Spec : Prop :=
  ∀ n, P4976412491676346014.a n = A250899 (n + 1)

theorem P4976412491676346014.correct : P4976412491676346014.Spec := by
  intro n
  simp only [A250899, Nat.add_sub_cancel]

end A250899

/-! ## A250899.P11140166973710051090

`A250898(∑[n]+1)`
-/

namespace A250899.P11140166973710051090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A250899.P11140166973710051090

namespace A250899

/-- `A250898(∑[n]+1)` -/
def P11140166973710051090.Spec : Prop :=
  ∀ n, P11140166973710051090.a n = A250899 (n + 1)

end A250899

/-! ## A250899.P14144299811231393349

`record[A250898(A056536(n+1))]`
-/

namespace A250899.P14144299811231393349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250898 (A056536 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A250899.P14144299811231393349

namespace A250899

/-- `record[A250898(A056536(n+1))]` -/
def P14144299811231393349.Spec : Prop :=
  ∀ n, P14144299811231393349.a n = A250899 (n + 1)

end A250899

