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
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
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
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A309300: (1/8) times the sum of the elements of all subsets of [n] whose sum is divisible by eight.

The programs for A309300, the canonical program `A309300.P5814254119861103721` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309300 has offset 0).

The definition of A309300 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309300.P5814254119861103721

`ogf((x^4-3x^5+4x^6-5x^7+4x^8+2x^9-6x^10+4x^11-8x^12+16x^13)/(1-6x+12x^2-8x^3))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309300

/-- `ogf((x^4-3x^5+4x^6-5x^7+4x^8+2x^9-6x^10+4x^11-8x^12+16x^13)/(1-6x+12x^2-8x^3))` -/
def P5814254119861103721.Spec : Prop :=
  ∀ n, P5814254119861103721.a n = A309300 n

theorem P5814254119861103721.correct : P5814254119861103721.Spec := by
  intro n
  simp only [A309300]

end A309300

/-! ## A309300.P356749773561928108

`floor((A261664(n)-A124093(n+1))/4)`
-/

namespace A309300.P356749773561928108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A261664 n - A124093 (n + 1) : ℚ) / 4⌋

end

end A309300.P356749773561928108

namespace A309300

/-- `floor((A261664(n)-A124093(n+1))/4)` -/
def P356749773561928108.Spec : Prop :=
  ∀ n, P356749773561928108.a n = A309300 n

end A309300

/-! ## A309300.P2227913815241546447

`A002265(A261664(n)-A003714(n))`
-/

namespace A309300.P2227913815241546447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A261664 n - A003714 n).toNat

end

end A309300.P2227913815241546447

namespace A309300

/-- `A002265(A261664(n)-A003714(n))` -/
def P2227913815241546447.Spec : Prop :=
  ∀ n, P2227913815241546447.a n = A309300 n

end A309300

/-! ## A309300.P17117708205214708132

`A143996(floor(cosh(1-n)))`
-/

namespace A309300.P17117708205214708132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143996 ⌊Real.cosh (1 - (n : ℤ) : ℝ)⌋.toNat

end

end A309300.P17117708205214708132

namespace A309300

/-- `A143996(floor(cosh(1-n)))` -/
def P17117708205214708132.Spec : Prop :=
  ∀ n, P17117708205214708132.a n = A309300 n

end A309300

/-! ## A309300.P14084243779086314070

`A331162(A110158(n))`
-/

namespace A309300.P14084243779086314070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331162 (A110158 n).toNat

end

end A309300.P14084243779086314070

namespace A309300

/-- `A331162(A110158(n))` -/
def P14084243779086314070.Spec : Prop :=
  ∀ n, P14084243779086314070.a n = A309300 n

end A309300

/-!
# A309301: (1/9) times the sum of the elements of all subsets of [n] whose sum is divisible by nine.

The programs for A309301, there is no canonical definition to state claims against.
-/

/-! ## A309301.P7653926302126723563

`∑[A339985(A087051(n))]`
-/

namespace A309301.P7653926302126723563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339985 (A087051 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A309301.P7653926302126723563

/-! ## A309301.P17548849952001473261

`∑[A118759(A339985(n))]`
-/

namespace A309301.P17548849952001473261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A339985 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A309301.P17548849952001473261

/-! ## A309301.P4828692501361384106

`∑[A000194(A339985(n)²)]`
-/

namespace A309301.P4828692501361384106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A339985 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A309301.P4828692501361384106

/-! ## A309301.P7829476326533994721

`∑[A000196(A339985(n)²)]`
-/

namespace A309301.P7829476326533994721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A339985 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A309301.P7829476326533994721

/-! ## A309301.P16783177119713237249

`∑[A038690(A339985(n)²)]`
-/

namespace A309301.P16783177119713237249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038690 (A339985 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A309301.P16783177119713237249

/-!
# A309302: (1/10) times the sum of the elements of all subsets of [n] whose sum is divisible by ten.

The programs for A309302, there is no canonical definition to state claims against.
-/

/-! ## A309302.P9055414693629947053

`A185714(A067659(∑[n+1]))`
-/

namespace A309302.P9055414693629947053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185714 (A067659 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A309302.P9055414693629947053

/-! ## A309302.P13276616374806945692

`A002024(A000111(n))-A238861(n)`
-/

namespace A309302.P13276616374806945692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A000111 n).toNat - A238861 n

end

end A309302.P13276616374806945692

/-! ## A309302.P1810958459529077369

`floor(∑[A293994(n)/9])`
-/

namespace A309302.P1810958459529077369
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293994 n : ℚ) / 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A309302.P1810958459529077369

/-! ## A309302.P14227001165437164249

`round(A002369(n+1)/17)`
-/

namespace A309302.P14227001165437164249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A002369 (n + 1) : ℚ) / 17)

end

end A309302.P14227001165437164249

/-! ## A309302.P9329673517856895356

`A145805(A257863(n))`
-/

namespace A309302.P9329673517856895356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145805 (A257863 n).toNat

end

end A309302.P9329673517856895356

/-!
# A309303: Expansion of g.f. (sqrt(x+1) - sqrt(1-3*x))/(2*(x+1)^(3/2)).

The programs for A309303, the canonical program `A309303.P18394327980956294694` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309303 has offset 0).

The definition of A309303 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 219 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A309303.P18394327980956294694

`A005043(n-1)-a(n-1)` with `a(0)=0`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A309303

/-- `A005043(n-1)-a(n-1)` -/
def P18394327980956294694.Spec : Prop :=
  ∀ n, P18394327980956294694.a n = A309303 n

theorem P18394327980956294694.correct : P18394327980956294694.Spec := by
  intro n
  simp only [A309303]

end A309303

/-! ## A309303.P3907601808448166263

`A086246(n+1)-a(n-1)-abs(A099323(n+1))` with `a(0)=0`
-/

namespace A309303.P3907601808448166263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A086246 (n + 1) - a (n - 1) - |A099323 (n + 1)|

end

end A309303.P3907601808448166263

namespace A309303

/-- `A086246(n+1)-a(n-1)-abs(A099323(n+1))` -/
def P3907601808448166263.Spec : Prop :=
  ∀ n, P3907601808448166263.a n = A309303 n

end A309303

/-! ## A309303.P8842252890986267853

`A168049(n+1)-a(n-1)-abs(A099323(n+1))` with `a(0)=0`
-/

namespace A309303.P8842252890986267853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A168049 (n + 1) - a (n - 1) - |A099323 (n + 1)|

end

end A309303.P8842252890986267853

namespace A309303

/-- `A168049(n+1)-a(n-1)-abs(A099323(n+1))` -/
def P8842252890986267853.Spec : Prop :=
  ∀ n, P8842252890986267853.a n = A309303 n

end A309303

/-! ## A309303.P9362521880093847988

`A001006(n-1)-a(n-1)-abs(A099323(n+1))` with `a(0)=0`
-/

namespace A309303.P9362521880093847988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A001006 (n - 1) - a (n - 1) - |A099323 (n + 1)|

end

end A309303.P9362521880093847988

namespace A309303

/-- `A001006(n-1)-a(n-1)-abs(A099323(n+1))` -/
def P9362521880093847988.Spec : Prop :=
  ∀ n, P9362521880093847988.a n = A309303 n

end A309303

/-! ## A309303.P1445269322798876334

`A086246(n+1)-a(n-1)-abs(A174297(n+2))` with `a(0)=0`
-/

namespace A309303.P1445269322798876334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A086246 (n + 1) - a (n - 1) - |A174297 (n + 2)|

end

end A309303.P1445269322798876334

namespace A309303

/-- `A086246(n+1)-a(n-1)-abs(A174297(n+2))` -/
def P1445269322798876334.Spec : Prop :=
  ∀ n, P1445269322798876334.a n = A309303 n

end A309303

/-! ## A309303.P6463859387913658558

`A168049(n+1)-a(n-1)-abs(A174297(n+2))` with `a(0)=0`
-/

namespace A309303.P6463859387913658558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A168049 (n + 1) - a (n - 1) - |A174297 (n + 2)|

end

end A309303.P6463859387913658558

namespace A309303

/-- `A168049(n+1)-a(n-1)-abs(A174297(n+2))` -/
def P6463859387913658558.Spec : Prop :=
  ∀ n, P6463859387913658558.a n = A309303 n

end A309303

/-! ## A309303.P16678320765199763102

`A086246(n+1)-a(n-1)-A099323(A008619(2*n))/(-1)^n` with `a(0)=0`
-/

namespace A309303.P16678320765199763102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (A086246 (n + 1) : ℚ) - a (n - 1) - (A099323 (A008619 (2 * n)).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A309303.P16678320765199763102

namespace A309303

/-- `A086246(n+1)-a(n-1)-A099323(A008619(2*n))/(-1)^n` -/
def P16678320765199763102.Spec : Prop :=
  ∀ n, P16678320765199763102.a n = (A309303 n : ℚ)

end A309303

/-! ## A309303.P5033225836449174016

`A086246(n+1)-a(n-1)-(2*A082395(n+1)-A097332(n))` with `a(0)=0`
-/

namespace A309303.P5033225836449174016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A086246 (n + 1) - a (n - 1) - (2 * A082395 (n + 1) - A097332 n)

end

end A309303.P5033225836449174016

namespace A309303

/-- `A086246(n+1)-a(n-1)-(2*A082395(n+1)-A097332(n))` -/
def P5033225836449174016.Spec : Prop :=
  ∀ n, P5033225836449174016.a n = A309303 n

end A309303

/-! ## A309303.P13854169584274869400

`A372342(n)-A194589(n)`
-/

namespace A309303.P13854169584274869400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372342 n - A194589 n

end

end A309303.P13854169584274869400

namespace A309303

/-- `A372342(n)-A194589(n)` -/
def P13854169584274869400.Spec : Prop :=
  ∀ n, P13854169584274869400.a n = A309303 n

end A309303

/-! ## A309303.P17444122936282330809

`A113682(n)-A278646(n)`
-/

namespace A309303.P17444122936282330809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113682 n - A278646 n

end

end A309303.P17444122936282330809

namespace A309303

/-- `A113682(n)-A278646(n)` -/
def P17444122936282330809.Spec : Prop :=
  ∀ n, P17444122936282330809.a n = A309303 n

end A309303

/-! ## A309303.P9914063053699947565

`A113682(n)-A005043(n)*A005408(n)`
-/

namespace A309303.P9914063053699947565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113682 n - A005043 n * A005408 n

end

end A309303.P9914063053699947565

namespace A309303

/-- `A113682(n)-A005043(n)*A005408(n)` -/
def P9914063053699947565.Spec : Prop :=
  ∀ n, P9914063053699947565.a n = A309303 n

end A309303

/-! ## A309303.P14189003423583217728

`A260056(A002378(n))-A278646(n)`
-/

namespace A309303.P14189003423583217728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260056 (A002378 n).toNat - A278646 n

end

end A309303.P14189003423583217728

namespace A309303

/-- `A260056(A002378(n))-A278646(n)` -/
def P14189003423583217728.Spec : Prop :=
  ∀ n, P14189003423583217728.a n = A309303 n

end A309303

/-! ## A309303.P8653515909355963703

`A260056(A005843(∑[n]))-A278646(n)`
-/

namespace A309303.P8653515909355963703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260056 (A005843 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat - A278646 n

end

end A309303.P8653515909355963703

namespace A309303

/-- `A260056(A005843(∑[n]))-A278646(n)` -/
def P8653515909355963703.Spec : Prop :=
  ∀ n, P8653515909355963703.a n = A309303 n

end A309303

/-!
# A309306: Sums of two numbers such that neither of their number of divisors divides n but the number of divisors of their product and difference do.

The programs for A309306, there is no canonical definition to state claims against.
-/

/-! ## A309306.P10632505752933225523

`A274430(p?[A274432(n+1)+10])`
-/

namespace A309306.P10632505752933225523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274432 (n + 1) + 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274430 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A309306.P10632505752933225523

/-!
# A309307: Number of unitary divisors of n (excluding 1).

The programs for A309307, the canonical program `A309307.P44992058381034953` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309307 has offset 1).

The definition of A309307 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309307.P44992058381034953

`A034444(n+1)-1`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A309307

/-- `A034444(n+1)-1` -/
def P44992058381034953.Spec : Prop :=
  ∀ n, P44992058381034953.a n = A309307 (n + 1)

theorem P44992058381034953.correct : P44992058381034953.Spec := by
  intro n
  simp only [A309307, Nat.add_sub_cancel]

end A309307

/-! ## A309307.P7347710136500161015

`2^A001221(n+1)-1`
-/

namespace A309307.P7347710136500161015
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001221 (n + 1) : ℤ) - 1

end

end A309307.P7347710136500161015

namespace A309307

/-- `2^A001221(n+1)-1` -/
def P7347710136500161015.Spec : Prop :=
  ∀ n, P7347710136500161015.a n = (A309307 (n + 1) : ℚ)

end A309307

/-! ## A309307.P13864046447909717517

`A000225(A001221(n+1))`
-/

namespace A309307.P13864046447909717517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A001221 (n + 1)).toNat

end

end A309307.P13864046447909717517

namespace A309307

/-- `A000225(A001221(n+1))` -/
def P13864046447909717517.Spec : Prop :=
  ∀ n, P13864046447909717517.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P3341794133323643375

`∏{p}[n+1, 2%#²]-1`
-/

namespace A309307.P3341794133323643375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), 2 % p ^ 2 : ℕ) : ℤ) - 1

end

end A309307.P3341794133323643375

namespace A309307

/-- `∏{p}[n+1, 2%#²]-1` -/
def P3341794133323643375.Spec : Prop :=
  ∀ n, P3341794133323643375.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P11175786438072501549

`∏{p}[n+1, ceil(root(2, #))]-1`
-/

namespace A309307.P11175786438072501549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈(2 : ℝ) ^ (1 / (p : ℝ))⌉ - 1

end

end A309307.P11175786438072501549

namespace A309307

/-- `∏{p}[n+1, ceil(root(2, #))]-1` -/
def P11175786438072501549.Spec : Prop :=
  ∀ n, P11175786438072501549.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P5927326366350587521

`∏{e}[n+1, ceil(root(2, #))]-1`
-/

namespace A309307.P5927326366350587521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈(2 : ℝ) ^ (1 / (Nat.factorization (f1 n) p : ℝ))⌉ - 1

end

end A309307.P5927326366350587521

namespace A309307

/-- `∏{e}[n+1, ceil(root(2, #))]-1` -/
def P5927326366350587521.Spec : Prop :=
  ∀ n, P5927326366350587521.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P5134923175559126925

`2^∑{p}[n+1, gcd(n, #)]-1`
-/

namespace A309307.P5134923175559126925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p) : ℤ) - 1

end

end A309307.P5134923175559126925

namespace A309307

/-- `2^∑{p}[n+1, gcd(n, #)]-1` -/
def P5134923175559126925.Spec : Prop :=
  ∀ n, P5134923175559126925.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P12809541348414076551

`2^∑{e}[∏{p}[n+1, #], #]-1`
-/

namespace A309307.P12809541348414076551
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℤ) - 1

end

end A309307.P12809541348414076551

namespace A309307

/-- `2^∑{e}[∏{p}[n+1, #], #]-1` -/
def P12809541348414076551.Spec : Prop :=
  ∀ n, P12809541348414076551.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P5340610005434845924

`2^∑{p}[n+1, ceil(1/#)]-1`
-/

namespace A309307.P5340610005434845924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (p : ℚ)⌉ : ℤ) - 1

end

end A309307.P5340610005434845924

namespace A309307

/-- `2^∑{p}[n+1, ceil(1/#)]-1` -/
def P5340610005434845924.Spec : Prop :=
  ∀ n, P5340610005434845924.a n = (A309307 (n + 1) : ℚ)

end A309307

/-! ## A309307.P3361617784039700052

`abs(∏{e}[n+1, 2*(-1)^#])-1`
-/

namespace A309307.P3361617784039700052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ p ∈ Nat.primeFactors (f1 n), 2 * (-1) ^ Nat.factorization (f1 n) p| - 1

end

end A309307.P3361617784039700052

namespace A309307

/-- `abs(∏{e}[n+1, 2*(-1)^#])-1` -/
def P3361617784039700052.Spec : Prop :=
  ∀ n, P3361617784039700052.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P12946060422270615296

`val(A294876(n+1), 2)`
-/

namespace A309307.P12946060422270615296
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A294876 (n + 1)).toNat 2

end

end A309307.P12946060422270615296

namespace A309307

/-- `val(A294876(n+1), 2)` -/
def P12946060422270615296.Spec : Prop :=
  ∀ n, (P12946060422270615296.a n : ℤ) = A309307 (n + 1)

end A309307

/-! ## A309307.P5612830784921245961

`A032741(∏{p}[n+1, #])`
-/

namespace A309307.P5612830784921245961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A309307.P5612830784921245961

namespace A309307

/-- `A032741(∏{p}[n+1, #])` -/
def P5612830784921245961.Spec : Prop :=
  ∀ n, P5612830784921245961.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P5090817170084442510

`A056595(∏{p}[n+1, #])`
-/

namespace A309307.P5090817170084442510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056595 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A309307.P5090817170084442510

namespace A309307

/-- `A056595(∏{p}[n+1, #])` -/
def P5090817170084442510.Spec : Prop :=
  ∀ n, P5090817170084442510.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P3983146640979613563

`A095960(∏{p}[n+1, #])`
-/

namespace A309307.P3983146640979613563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095960 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A309307.P3983146640979613563

namespace A309307

/-- `A095960(∏{p}[n+1, #])` -/
def P3983146640979613563.Spec : Prop :=
  ∀ n, P3983146640979613563.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P1132712176533628410

`A178638(∏{p}[n+1, #])`
-/

namespace A309307.P1132712176533628410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178638 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A309307.P1132712176533628410

namespace A309307

/-- `A178638(∏{p}[n+1, #])` -/
def P1132712176533628410.Spec : Prop :=
  ∀ n, P1132712176533628410.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P3314335461717123250

`A183093(∏{p}[n+1, #])`
-/

namespace A309307.P3314335461717123250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183093 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A309307.P3314335461717123250

namespace A309307

/-- `A183093(∏{p}[n+1, #])` -/
def P3314335461717123250.Spec : Prop :=
  ∀ n, P3314335461717123250.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P5058872655375096521

`A183096(∏{p}[n+1, #])`
-/

namespace A309307.P5058872655375096521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183096 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A309307.P5058872655375096521

namespace A309307

/-- `A183096(∏{p}[n+1, #])` -/
def P5058872655375096521.Spec : Prop :=
  ∀ n, P5058872655375096521.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P7318678626533497105

`A291208(∏{p}[n+1, #])`
-/

namespace A309307.P7318678626533497105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291208 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A309307.P7318678626533497105

namespace A309307

/-- `A291208(∏{p}[n+1, #])` -/
def P7318678626533497105.Spec : Prop :=
  ∀ n, P7318678626533497105.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P13744406024343182086

`A293227(∏{p}[n+1, #])`
-/

namespace A309307.P13744406024343182086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293227 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A309307.P13744406024343182086

namespace A309307

/-- `A293227(∏{p}[n+1, #])` -/
def P13744406024343182086.Spec : Prop :=
  ∀ n, P13744406024343182086.a n = A309307 (n + 1)

end A309307

/-! ## A309307.P2616408069597892699

`A304326(∏{p}[n+1, #])`
-/

namespace A309307.P2616408069597892699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304326 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A309307.P2616408069597892699

namespace A309307

/-- `A304326(∏{p}[n+1, #])` -/
def P2616408069597892699.Spec : Prop :=
  ∀ n, P2616408069597892699.a n = A309307 (n + 1)

end A309307

/-!
# A309308: Least number k with A309004(k) = n.

The programs for A309308, there is no canonical definition to state claims against.
-/

/-! ## A309308.P5088160343161126012

`A181821(A304938(n+1))`
-/

namespace A309308.P5088160343161126012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (A304938 (n + 1)).toNat

end

end A309308.P5088160343161126012

/-! ## A309308.P11285082788857198358

`A119500(A194101(n+1)+A119501(n+1))`
-/

namespace A309308.P11285082788857198358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119500 (A194101 (n + 1) + A119501 (n + 1)).toNat

end

end A309308.P11285082788857198358

/-!
# A309309: Indices of records in A309004.

The programs for A309309, there is no canonical definition to state claims against.
-/

/-! ## A309309.P1561849889268990239

`A129902(a(n-1))` with `a(0)=1, a(1)=12`
-/

namespace A309309.P1561849889268990239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  A129902 (a (n - 1)).toNat

end

end A309309.P1561849889268990239

/-! ## A309309.P8028696681689628471

`sqrt(A358262(and(-2, 2^n)))`
-/

namespace A309309.P8028696681689628471
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A358262 (Int.land (-2) (2 ^ n : ℤ)).toNat : ℝ)

end

end A309309.P8028696681689628471

/-!
# A309311: a(1)=1, a(2)=2; thereafter a(n+1) = Sum_{i=m..n} a(i) where m = (n+1)-k and k is the last digit of a(n), except if k=0, k=1, or k>n then a(n+1) = Sum_{i=1..n} a(i).

The programs for A309311, there is no canonical definition to state claims against.
-/

/-! ## A309311.P8454438596402173301

`A123580(A000213(n))+A048788(n)`
-/

namespace A309311.P8454438596402173301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123580 (A000213 n).toNat + A048788 n

end

end A309311.P8454438596402173301

/-! ## A309311.P422468033869465531

`A174873(A344432(n)+A070667(n+1))`
-/

namespace A309311.P422468033869465531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174873 (A344432 n + A070667 (n + 1)).toNat

end

end A309311.P422468033869465531

/-!
# A309312: Areas of Heronian triangles that uniquely define the lengths of the triangle's sides.

The programs for A309312, there is no canonical definition to state claims against.
-/

/-! ## A309312.P5982678930435817217

`A188158(eq[1, A301384(1+n)]+1)`
-/

namespace A309312.P5982678930435817217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301384 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188158 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A309312.P5982678930435817217

/-! ## A309312.P1556438888990807670

`record[root(A188158(1+n), A301384(n+1))]`
-/

namespace A309312.P1556438888990807670
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A188158 (1 + n) : ℝ) ^ (1 / (A301384 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309312.P1556438888990807670

/-! ## A309312.P9178217893580471255

`eq[1, A051584(n+1)]+1`
-/

namespace A309312.P9178217893580471255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051584 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A309312.P9178217893580471255

/-! ## A309312.P10659299871505281531

`filter[A008458(n), A051584(#)]`
-/

namespace A309312.P10659299871505281531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A051584 (f1 j).toNat = 1) n)

end

end A309312.P10659299871505281531

/-! ## A309312.P17593065962923130621

`filter[A188158(n+1), A051584(#)]`
-/

namespace A309312.P17593065962923130621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188158 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A051584 (f1 j).toNat = 1) n)

end

end A309312.P17593065962923130621

/-! ## A309312.P13935665820471633101

`eq[1, A051584(A028310(n))]`
-/

namespace A309312.P13935665820471633101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051584 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A309312.P13935665820471633101

/-! ## A309312.P2314327229474925897

`A014681(eq[1, A051584(n+1)])`
-/

namespace A309312.P2314327229474925897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051584 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A309312.P2314327229474925897

/-!
# A309313: Number of simple labeled graphs on 2n nodes with exactly n connected components that are trees or cycles.

The programs for A309313, there is no canonical definition to state claims against.
-/

/-! ## A309313.P10694977110125654708

`A215861(C(2*n+1, 2)+n)`
-/

namespace A309313.P10694977110125654708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215861 (Nat.choose (2 * n + 1) 2 + n)

end

end A309313.P10694977110125654708

/-! ## A309313.P10240874272685649224

`A215861(∑[4*n])`
-/

namespace A309313.P10240874272685649224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215861 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A309313.P10240874272685649224

/-!
# A309314: BII-numbers of hyperforests.

The programs for A309314, there is no canonical definition to state claims against.
-/

/-! ## A309314.P8643869096688249423

`∪[A309326(n+1), A326752(n+1)]`
-/

namespace A309314.P8643869096688249423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A309314.P8643869096688249423

/-! ## A309314.P11742784203696637249

`A326704(lt[Δ[A326704(n+1)], n+1])`
-/

namespace A309314.P11742784203696637249
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326704 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326704 (SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n)

end

end A309314.P11742784203696637249

/-!
# A309315: Number of 5-colorings of an n-wheel graph.

The programs for A309315, the canonical program `A309315.P4132703612750112775` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309315 has offset 3).

The definition of A309315 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309315.P10568729128797218558

`ogf(60/(1-2x-3x^2))`
-/

namespace A309315.P10568729128797218558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [60] [1, -2, -3] n

end

end A309315.P10568729128797218558

namespace A309315

/-- `ogf(60/(1-2x-3x^2))` -/
def P10568729128797218558.Spec : Prop :=
  ∀ n, P10568729128797218558.a n = A309315 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P10568729128797218558.correct : P10568729128797218558.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A309315, Nat.add_sub_cancel, A309315.P10568729128797218558.a, A309315.P4132703612750112775.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A309315

/-! ## A309315.P4132703612750112775

`2*a(n-1)+3*a(n-2)` with `a(0)=60, a(1)=120`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309315

/-- `2*a(n-1)+3*a(n-2)` -/
def P4132703612750112775.Spec : Prop :=
  ∀ n, (P4132703612750112775.a n : ℤ) = A309315 (n + 3)

theorem P4132703612750112775.correct : P4132703612750112775.Spec := by
  intro n
  simp only [A309315, Nat.add_sub_cancel]

end A309315

/-! ## A309315.P13596145963584174324

`5*3^(n+2)-15*(-1)^(n+3)`
-/

namespace A309315.P13596145963584174324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * 3 ^ (n + 2) : ℤ) - 15 * (-1) ^ (n + 3)

end

end A309315.P13596145963584174324

namespace A309315

/-- `5*3^(n+2)-15*(-1)^(n+3)` -/
def P13596145963584174324.Spec : Prop :=
  ∀ n, P13596145963584174324.a n = A309315 (n + 3)

/-- Found by the tactic `recursion_induction`. -/
theorem P13596145963584174324.correct : P13596145963584174324.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A309315, Nat.add_sub_cancel, A309315.P13596145963584174324.a, A309315.P4132703612750112775.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A309315, Nat.add_sub_cancel, A309315.P13596145963584174324.a, A309315.P4132703612750112775.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A309315

/-! ## A309315.P2530447375776911882

`15*Δ[A164907(n)]`
-/

namespace A309315.P2530447375776911882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164907 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * (f1 (n + 1) - f1 n)

end

end A309315.P2530447375776911882

namespace A309315

/-- `15*Δ[A164907(n)]` -/
def P2530447375776911882.Spec : Prop :=
  ∀ n, P2530447375776911882.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2530447375776911882.correct : P2530447375776911882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P2530447375776911882.f1, A309315.P2530447375776911882.a, A309315.P4132703612750112775.a] [A164907, A164907.P5530758451428404576.a]

end A309315

/-! ## A309315.P3434666986969645384

`∑[60*A046717(n)]`
-/

namespace A309315.P3434666986969645384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  60 * A046717 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A309315.P3434666986969645384

namespace A309315

/-- `∑[60*A046717(n)]` -/
def P3434666986969645384.Spec : Prop :=
  ∀ n, P3434666986969645384.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3434666986969645384.correct : P3434666986969645384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P3434666986969645384.f1, A309315.P3434666986969645384.a, A309315.P4132703612750112775.a] [A046717, A046717.P6816879839242327483.a]

end A309315

/-! ## A309315.P11876421699520469400

`60*Δ[A039300(n)]`
-/

namespace A309315.P11876421699520469400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039300 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  60 * (f1 (n + 1) - f1 n)

end

end A309315.P11876421699520469400

namespace A309315

/-- `60*Δ[A039300(n)]` -/
def P11876421699520469400.Spec : Prop :=
  ∀ n, P11876421699520469400.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11876421699520469400.correct : P11876421699520469400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P11876421699520469400.f1, A309315.P11876421699520469400.a, A309315.P4132703612750112775.a] [A039300, A039300.P12812337894662455855.a]

end A309315

/-! ## A309315.P14704113723089712860

`5*A218034(n+2)`
-/

namespace A309315.P14704113723089712860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A218034 (n + 2)

end

end A309315.P14704113723089712860

namespace A309315

/-- `5*A218034(n+2)` -/
def P14704113723089712860.Spec : Prop :=
  ∀ n, P14704113723089712860.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14704113723089712860.correct : P14704113723089712860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P14704113723089712860.a, A309315.P4132703612750112775.a] [A218034, A218034.P254039683009823123.a]

end A309315

/-! ## A309315.P7351869478927332612

`5*A226493(n+2)`
-/

namespace A309315.P7351869478927332612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A226493 (n + 2)

end

end A309315.P7351869478927332612

namespace A309315

/-- `5*A226493(n+2)` -/
def P7351869478927332612.Spec : Prop :=
  ∀ n, P7351869478927332612.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7351869478927332612.correct : P7351869478927332612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P7351869478927332612.a, A309315.P4132703612750112775.a] [A226493, A226493.P13246878929426534135.a, A015518, A015518.P6264788535366608161.a]

end A309315

/-! ## A309315.P18184010847655276907

`10*A120471(n+1)`
-/

namespace A309315.P18184010847655276907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A120471 (n + 1)

end

end A309315.P18184010847655276907

namespace A309315

/-- `10*A120471(n+1)` -/
def P18184010847655276907.Spec : Prop :=
  ∀ n, P18184010847655276907.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18184010847655276907.correct : P18184010847655276907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P18184010847655276907.a, A309315.P4132703612750112775.a] [A120471, A120471.P1065442861071889028.a, A015518, A015518.P6264788535366608161.a]

end A309315

/-! ## A309315.P16346534313470310151

`15*A105723(n+1)`
-/

namespace A309315.P16346534313470310151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A105723 (n + 1)

end

end A309315.P16346534313470310151

namespace A309315

/-- `15*A105723(n+1)` -/
def P16346534313470310151.Spec : Prop :=
  ∀ n, P16346534313470310151.a n = A309315 (n + 3)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P16346534313470310151.correct : P16346534313470310151.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A309315, Nat.add_sub_cancel, A309315.P16346534313470310151.a, A309315.P4132703612750112775.a, A105723, A105723.P18140863241470504792.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A309315, Nat.add_sub_cancel, A309315.P16346534313470310151.a, A309315.P4132703612750112775.a, A105723, A105723.P18140863241470504792.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A309315

/-! ## A309315.P1085842535457337736

`60*A015518(n+1)`
-/

namespace A309315.P1085842535457337736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  60 * A015518 (n + 1)

end

end A309315.P1085842535457337736

namespace A309315

/-- `60*A015518(n+1)` -/
def P1085842535457337736.Spec : Prop :=
  ∀ n, P1085842535457337736.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1085842535457337736.correct : P1085842535457337736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P1085842535457337736.a, A309315.P4132703612750112775.a] [A015518, A015518.P6264788535366608161.a]

end A309315

/-! ## A309315.P8426025921722773531

`60*(A080926(n)+1)`
-/

namespace A309315.P8426025921722773531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  60 * (A080926 n + 1)

end

end A309315.P8426025921722773531

namespace A309315

/-- `60*(A080926(n)+1)` -/
def P8426025921722773531.Spec : Prop :=
  ∀ n, P8426025921722773531.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8426025921722773531.correct : P8426025921722773531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P8426025921722773531.a, A309315.P4132703612750112775.a] [A080926, A080926.P13495431233528803592.a]

end A309315

/-! ## A309315.P3729119730512912252

`5*6*A152011(n+1)`
-/

namespace A309315.P3729119730512912252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (6 * A152011 (n + 1))

end

end A309315.P3729119730512912252

namespace A309315

/-- `5*6*A152011(n+1)` -/
def P3729119730512912252.Spec : Prop :=
  ∀ n, P3729119730512912252.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3729119730512912252.correct : P3729119730512912252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P3729119730512912252.a, A309315.P4132703612750112775.a] [A152011, A152011.P9746076011406795181.a]

end A309315

/-! ## A309315.P14192695790644581828

`2*10*A054878(n+2)`
-/

namespace A309315.P14192695790644581828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (10 * A054878 (n + 2))

end

end A309315.P14192695790644581828

namespace A309315

/-- `2*10*A054878(n+2)` -/
def P14192695790644581828.Spec : Prop :=
  ∀ n, P14192695790644581828.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14192695790644581828.correct : P14192695790644581828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P14192695790644581828.a, A309315.P4132703612750112775.a] [A054878, A054878.P4362425859578288367.a]

end A309315

/-! ## A309315.P1473552532833708840

`Δ[Δ[3*a(n-1)]-a(n-1)]` with `a(0)=15`
-/

namespace A309315.P1473552532833708840
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [15] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [15] fun n f1 =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309315.P1473552532833708840

namespace A309315

/-- `Δ[Δ[3*a(n-1)]-a(n-1)]` -/
def P1473552532833708840.Spec : Prop :=
  ∀ n, P1473552532833708840.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged`. -/
theorem P1473552532833708840.correct : P1473552532833708840.Spec := by
  sequence_tactic Tactics.keepers_merged [A309315] [A309315.P1473552532833708840.f2, A309315.P1473552532833708840.f1, A309315.P1473552532833708840.a, A309315.P4132703612750112775.a] []

end A309315

/-! ## A309315.P11685442373232228044

`Δ[20*A006342(n+1)]`
-/

namespace A309315.P11685442373232228044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  20 * A006342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309315.P11685442373232228044

namespace A309315

/-- `Δ[20*A006342(n+1)]` -/
def P11685442373232228044.Spec : Prop :=
  ∀ n, P11685442373232228044.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11685442373232228044.correct : P11685442373232228044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P11685442373232228044.f1, A309315.P11685442373232228044.a, A309315.P4132703612750112775.a] [A006342, A006342.P16070883464243912782.a]

end A309315

/-! ## A309315.P5038987327976197647

`Δ[30*A122983(n+1)]`
-/

namespace A309315.P5038987327976197647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  30 * A122983 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309315.P5038987327976197647

namespace A309315

/-- `Δ[30*A122983(n+1)]` -/
def P5038987327976197647.Spec : Prop :=
  ∀ n, P5038987327976197647.a n = A309315 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5038987327976197647.correct : P5038987327976197647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309315] [A309315.P5038987327976197647.f1, A309315.P5038987327976197647.a, A309315.P4132703612750112775.a] [A122983, A122983.P4975975740937140405.a]

end A309315

/-!
# A309316: Euler primary pretenders: a(n) is the smallest odd composite k such that n^((k+1)/2) == +-n (mod k).

The programs for A309316, there is no canonical definition to state claims against.
-/

/-! ## A309316.P4427506630427719528

`A366930(n*A318812(3*n+1))`
-/

namespace A309316.P4427506630427719528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366930 ((n : ℤ) * A318812 (3 * n + 1)).toNat

end

end A309316.P4427506630427719528

/-! ## A309316.P4914008121572538826

`A366930(n^A251092(n+5))`
-/

namespace A309316.P4914008121572538826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366930 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A251092 (n + 5) : ℤ))).toNat

end

end A309316.P4914008121572538826

/-!
# A309317: a(n) is the maximum number of consecutive primes that can be produced as the differences of n integers.

The programs for A309317, there is no canonical definition to state claims against.
-/

/-! ## A309317.P8000601794267811641

`A000040(n+1)-A035211(A246106(3*n+4))`
-/

namespace A309317.P8000601794267811641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A035211 (A246106 (3 * n + 4)).toNat

end

end A309317.P8000601794267811641

/-!
# A309318: a(n) is the number of polygons whose vertices are the (2*n+1)-th roots of unity and whose 2*n+1 sides all have distinct slopes.

The programs for A309318, there is no canonical definition to state claims against.
-/

/-! ## A309318.P148736872530782772

`A084461(∏[∑[n+1]])`
-/

namespace A309318.P148736872530782772
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084461 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A309318.P148736872530782772

/-!
# A309319: E.g.f.: 1/Product_{k>0} (1 - x^(2*k)/(2*k)) (even powers only).

The programs for A309319, there is no canonical definition to state claims against.
-/

/-! ## A309319.P7967979941321106219

`A080683(A306417(n)+A091000(2*n+1))`
-/

namespace A309319.P7967979941321106219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080683 (A306417 n + A091000 (2 * n + 1)).toNat

end

end A309319.P7967979941321106219

/-!
# A309321: The number of primes between two consecutive palindromic primes, bounds excluded.

The programs for A309321, there is no canonical definition to state claims against.
-/

/-! ## A309321.P11822402442060784975

`A075807(n+2)-A075807(n+1)-1`
-/

namespace A309321.P11822402442060784975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075807 (n + 2) - A075807 (n + 1) - 1

end

end A309321.P11822402442060784975

/-! ## A309321.P8878728924710959005

`Δ[A075807(1+n)]-1`
-/

namespace A309321.P8878728924710959005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075807 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A309321.P8878728924710959005

/-! ## A309321.P17098090633967666458

`A075807(n+2)-(A075807(n+1)+1)`
-/

namespace A309321.P17098090633967666458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075807 (n + 2) - (A075807 (n + 1) + 1)

end

end A309321.P17098090633967666458

/-! ## A309321.P3806469234569897910

`Δ[A000720(A002385(n+1))]-1`
-/

namespace A309321.P3806469234569897910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A002385 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A309321.P3806469234569897910

/-!
# A309322: Expansion of Sum_{k>=1} phi(k) * x^k/(1 - x^k)^3, where phi = Euler totient function (A000010).

The programs for A309322, the canonical program `A309322.P6198726568580367255` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309322 has offset 1).

The definition of A309322 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309322.P5520136579950005133

`∑{d}[n+1, A000010((n+1)/#)*#*(#+1)/2]`
-/

namespace A309322.P5520136579950005133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * (d : ℤ) * (d + 1 : ℤ) : ℚ) / 2

end

end A309322.P5520136579950005133

namespace A309322

/-- `∑{d}[n+1, A000010((n+1)/#)*#*(#+1)/2]` -/
def P5520136579950005133.Spec : Prop :=
  ∀ n, P5520136579950005133.a n = (A309322 (n + 1) : ℚ)

end A309322

/-! ## A309322.P6198726568580367255

`(A018804(n+1)+A069097(n+1))/2`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A309322

/-- `(A018804(n+1)+A069097(n+1))/2` -/
def P6198726568580367255.Spec : Prop :=
  ∀ n, P6198726568580367255.a n = (A309322 (n + 1) : ℚ)

end A309322

/-! ## A309322.P11799088742385846867

`∑{#}[n, gcd(n+1, #+1)*(gcd(n+1, #+1)+1)/2]`
-/

namespace A309322.P11799088742385846867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.gcd (n + 1) (k + 1) * (Nat.gcd (n + 1) (k + 1) + 1) : ℚ) / 2

end

end A309322.P11799088742385846867

namespace A309322

/-- `∑{#}[n, gcd(n+1, #+1)*(gcd(n+1, #+1)+1)/2]` -/
def P11799088742385846867.Spec : Prop :=
  ∀ n, P11799088742385846867.a n = (A309322 (n + 1) : ℚ)

end A309322

/-! ## A309322.P4136102855064097906

`∑{d}[n+1, #*A007438((n+1)/#)]`
-/

namespace A309322.P4136102855064097906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A007438 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P4136102855064097906

namespace A309322

/-- `∑{d}[n+1, #*A007438((n+1)/#)]` -/
def P4136102855064097906.Spec : Prop :=
  ∀ n, P4136102855064097906.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P6635813976810268342

`∑{d}[n+1, A000010(#)*A000217((n+1)/#)]`
-/

namespace A309322.P6635813976810268342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A000217 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P6635813976810268342

namespace A309322

/-- `∑{d}[n+1, A000010(#)*A000217((n+1)/#)]` -/
def P6635813976810268342.Spec : Prop :=
  ∀ n, P6635813976810268342.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P6695969198330302493

`∑{d}[n+1, A007431(#)*A007437((n+1)/#)]`
-/

namespace A309322.P6695969198330302493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007431 d * A007437 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P6695969198330302493

namespace A309322

/-- `∑{d}[n+1, A007431(#)*A007437((n+1)/#)]` -/
def P6695969198330302493.Spec : Prop :=
  ∀ n, P6695969198330302493.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P8182112407730812543

`∑{d}[n+1, A018804(#)*A023896((n+1)/#)]`
-/

namespace A309322.P8182112407730812543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A018804 d * A023896 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P8182112407730812543

namespace A309322

/-- `∑{d}[n+1, A018804(#)*A023896((n+1)/#)]` -/
def P8182112407730812543.Spec : Prop :=
  ∀ n, P8182112407730812543.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P18364246093774557304

`∑{d}[n+1, A029935(#)*A057661((n+1)/#)]`
-/

namespace A309322.P18364246093774557304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A029935 d * A057661 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P18364246093774557304

namespace A309322

/-- `∑{d}[n+1, A029935(#)*A057661((n+1)/#)]` -/
def P18364246093774557304.Spec : Prop :=
  ∀ n, P18364246093774557304.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P4086713049122277706

`∑{d}[n+1, A008683(#)*A309731((n+1)/#)]`
-/

namespace A309322.P4086713049122277706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A309731 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P4086713049122277706

namespace A309322

/-- `∑{d}[n+1, A008683(#)*A309731((n+1)/#)]` -/
def P4086713049122277706.Spec : Prop :=
  ∀ n, P4086713049122277706.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P11810761368151950007

`∑{d}[n+1, A000203(#)*A326828((n+1)/#)]`
-/

namespace A309322.P11810761368151950007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000203 d * A326828 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P11810761368151950007

namespace A309322

/-- `∑{d}[n+1, A000203(#)*A326828((n+1)/#)]` -/
def P11810761368151950007.Spec : Prop :=
  ∀ n, P11810761368151950007.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P17754052852987035176

`∑{d}[n+1, A007432(#)*A326826((n+1)/#)]`
-/

namespace A309322.P17754052852987035176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007432 d * A326826 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P17754052852987035176

namespace A309322

/-- `∑{d}[n+1, A007432(#)*A326826((n+1)/#)]` -/
def P17754052852987035176.Spec : Prop :=
  ∀ n, P17754052852987035176.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P16208134556531716758

`∑{d}[n+1, A078439(#)*A390808((n+1)/#)]`
-/

namespace A309322.P16208134556531716758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A078439 d * A390808 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P16208134556531716758

namespace A309322

/-- `∑{d}[n+1, A078439(#)*A390808((n+1)/#)]` -/
def P16208134556531716758.Spec : Prop :=
  ∀ n, P16208134556531716758.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P13576520024512230844

`∑{d}[n+1, A162728(#)*A390802((n+1)/#)]`
-/

namespace A309322.P13576520024512230844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A162728 d * A390802 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P13576520024512230844

namespace A309322

/-- `∑{d}[n+1, A162728(#)*A390802((n+1)/#)]` -/
def P13576520024512230844.Spec : Prop :=
  ∀ n, P13576520024512230844.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P15228427206412785251

`∑{d}[n+1, A309732(#)*A328502((n+1)/#)]`
-/

namespace A309322.P15228427206412785251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A309732 d * A328502 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P15228427206412785251

namespace A309322

/-- `∑{d}[n+1, A309732(#)*A328502((n+1)/#)]` -/
def P15228427206412785251.Spec : Prop :=
  ∀ n, P15228427206412785251.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P11883347305532873449

`∑{d}[n+1, A255655(#)*A390804((n+1)/#)]`
-/

namespace A309322.P11883347305532873449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A255655 d * A390804 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P11883347305532873449

namespace A309322

/-- `∑{d}[n+1, A255655(#)*A390804((n+1)/#)]` -/
def P11883347305532873449.Spec : Prop :=
  ∀ n, P11883347305532873449.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P17843757157348756336

`∑{d}[n+1, A326305(#)*A338045((n+1)/#)]`
-/

namespace A309322.P17843757157348756336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A326305 d * A338045 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P17843757157348756336

namespace A309322

/-- `∑{d}[n+1, A326305(#)*A338045((n+1)/#)]` -/
def P17843757157348756336.Spec : Prop :=
  ∀ n, P17843757157348756336.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P3465168323013735404

`∑{d}[n+1, A026741(#)*A195094((n+1)/#)]`
-/

namespace A309322.P3465168323013735404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A026741 d * A195094 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309322.P3465168323013735404

namespace A309322

/-- `∑{d}[n+1, A026741(#)*A195094((n+1)/#)]` -/
def P3465168323013735404.Spec : Prop :=
  ∀ n, P3465168323013735404.a n = A309322 (n + 1)

end A309322

/-! ## A309322.P15634827712164803020

`A343516(∑[n+2])`
-/

namespace A309322.P15634827712164803020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343516 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A309322.P15634827712164803020

namespace A309322

/-- `A343516(∑[n+2])` -/
def P15634827712164803020.Spec : Prop :=
  ∀ n, P15634827712164803020.a n = A309322 (n + 1)

end A309322

/-!
# A309323: Expansion of Sum_{k>=1} phi(k) * x^k/(1 - x^k)^4, where phi = Euler totient function (A000010).

The programs for A309323, the canonical program `A309323.P12173685869625571161` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309323 has offset 1).

The definition of A309323 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309323.P12173685869625571161

`∑{d}[n+1, A000010((n+1)/#)*#*(#+1)*(#+2)/6]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A309323

/-- `∑{d}[n+1, A000010((n+1)/#)*#*(#+1)*(#+2)/6]` -/
def P12173685869625571161.Spec : Prop :=
  ∀ n, P12173685869625571161.a n = (A309323 (n + 1) : ℚ)

end A309323

/-! ## A309323.P12128213157849117651

`∑{d}[n+1, #*A117108((n+1)/#)]`
-/

namespace A309323.P12128213157849117651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A117108 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309323.P12128213157849117651

namespace A309323

/-- `∑{d}[n+1, #*A117108((n+1)/#)]` -/
def P12128213157849117651.Spec : Prop :=
  ∀ n, P12128213157849117651.a n = A309323 (n + 1)

end A309323

/-! ## A309323.P14092040516226953677

`∑{d}[n+1, A000010(#)*A000292((n+1)/#)]`
-/

namespace A309323.P14092040516226953677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A000292 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309323.P14092040516226953677

namespace A309323

/-- `∑{d}[n+1, A000010(#)*A000292((n+1)/#)]` -/
def P14092040516226953677.Spec : Prop :=
  ∀ n, P14092040516226953677.a n = A309323 (n + 1)

end A309323

/-! ## A309323.P8776272094004517676

`∑{d}[n+1, A008683(#)*A343544((n+1)/#)]`
-/

namespace A309323.P8776272094004517676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A343544 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309323.P8776272094004517676

namespace A309323

/-- `∑{d}[n+1, A008683(#)*A343544((n+1)/#)]` -/
def P8776272094004517676.Spec : Prop :=
  ∀ n, P8776272094004517676.a n = A309323 (n + 1)

end A309323

/-! ## A309323.P3606878548026257926

`∑{d}[n+1, A326305(#)*A338046((n+1)/#)]`
-/

namespace A309323.P3606878548026257926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A326305 d * A338046 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309323.P3606878548026257926

namespace A309323

/-- `∑{d}[n+1, A326305(#)*A338046((n+1)/#)]` -/
def P3606878548026257926.Spec : Prop :=
  ∀ n, P3606878548026257926.a n = A309323 (n + 1)

end A309323

/-! ## A309323.P8719603912449774835

`∑{d}[n+1, A007431(#)*A059358((n+1)/#)]`
-/

namespace A309323.P8719603912449774835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007431 d * A059358 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309323.P8719603912449774835

namespace A309323

/-- `∑{d}[n+1, A007431(#)*A059358((n+1)/#)]` -/
def P8719603912449774835.Spec : Prop :=
  ∀ n, P8719603912449774835.a n = A309323 (n + 1)

end A309323

/-! ## A309323.P2484406038197025225

`A343516(∑[n+3]+1)`
-/

namespace A309323.P2484406038197025225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343516 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A309323.P2484406038197025225

namespace A309323

/-- `A343516(∑[n+3]+1)` -/
def P2484406038197025225.Spec : Prop :=
  ∀ n, P2484406038197025225.a n = A309323 (n + 1)

end A309323

/-!
# A309324: Expansion of Sum_{k>=1} psi(k) * x^k/(1 + x^k), where psi = Dedekind psi function (A001615).

The programs for A309324, the canonical program `A309324.P14830018965304251691` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309324 has offset 1).

The definition of A309324 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309324.P265525348415257902

`A040001(n+1)*A035109(n+1)`
-/

namespace A309324.P265525348415257902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 1) * A035109 (n + 1)

end

end A309324.P265525348415257902

namespace A309324

/-- `A040001(n+1)*A035109(n+1)` -/
def P265525348415257902.Spec : Prop :=
  ∀ n, P265525348415257902.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P14830018965304251691

`∑{d}[n+1, A008683((n+1)/#)²*A000593(#)]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A309324

/-- `∑{d}[n+1, A008683((n+1)/#)²*A000593(#)]` -/
def P14830018965304251691.Spec : Prop :=
  ∀ n, P14830018965304251691.a n = A309324 (n + 1)

theorem P14830018965304251691.correct : P14830018965304251691.Spec := by
  intro n
  simp only [A309324, Nat.add_sub_cancel]

end A309324

/-! ## A309324.P6933028300242643003

`∑{d}[n+1, #*A317528((n+1)/#)]`
-/

namespace A309324.P6933028300242643003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A317528 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P6933028300242643003

namespace A309324

/-- `∑{d}[n+1, #*A317528((n+1)/#)]` -/
def P6933028300242643003.Spec : Prop :=
  ∀ n, P6933028300242643003.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P5035342898563111931

`A000034(n)*A035109(n+1)`
-/

namespace A309324.P5035342898563111931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A035109 (n + 1)

end

end A309324.P5035342898563111931

namespace A309324

/-- `A000034(n)*A035109(n+1)` -/
def P5035342898563111931.Spec : Prop :=
  ∀ n, P5035342898563111931.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P12646254055754593164

`gcd(n-1, A131738(n))*A035109(n+1)`
-/

namespace A309324.P12646254055754593164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd ((n : ℤ) - 1) (A131738 n) : ℤ) * A035109 (n + 1)

end

end A309324.P12646254055754593164

namespace A309324

/-- `gcd(n-1, A131738(n))*A035109(n+1)` -/
def P12646254055754593164.Spec : Prop :=
  ∀ n, P12646254055754593164.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P14075277571749937067

`∑{d}[n+1, A000593(#)*A008966((n+1)/#)]`
-/

namespace A309324.P14075277571749937067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000593 d * A008966 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P14075277571749937067

namespace A309324

/-- `∑{d}[n+1, A000593(#)*A008966((n+1)/#)]` -/
def P14075277571749937067.Spec : Prop :=
  ∀ n, P14075277571749937067.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P8076538058184156280

`∑{d}[n+1, A048272(#)*A063659((n+1)/#)]`
-/

namespace A309324.P8076538058184156280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A048272 d * A063659 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P8076538058184156280

namespace A309324

/-- `∑{d}[n+1, A048272(#)*A063659((n+1)/#)]` -/
def P8076538058184156280.Spec : Prop :=
  ∀ n, P8076538058184156280.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P10938598790787077642

`∑{d}[n+1, A034444(#)*A193356((n+1)/#)]`
-/

namespace A309324.P10938598790787077642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034444 d * A193356 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P10938598790787077642

namespace A309324

/-- `∑{d}[n+1, A034444(#)*A193356((n+1)/#)]` -/
def P10938598790787077642.Spec : Prop :=
  ∀ n, P10938598790787077642.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P16286715606766154395

`∑{d}[n+1, A008833(#)*A300894((n+1)/#)]`
-/

namespace A309324.P16286715606766154395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008833 d * A300894 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P16286715606766154395

namespace A309324

/-- `∑{d}[n+1, A008833(#)*A300894((n+1)/#)]` -/
def P16286715606766154395.Spec : Prop :=
  ∀ n, P16286715606766154395.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P7852277550775184768

`∑{d}[n+1, A048691(#)*A319997((n+1)/#)]`
-/

namespace A309324.P7852277550775184768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A048691 d * A319997 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P7852277550775184768

namespace A309324

/-- `∑{d}[n+1, A048691(#)*A319997((n+1)/#)]` -/
def P7852277550775184768.Spec : Prop :=
  ∀ n, P7852277550775184768.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P15426376102740745167

`∑{d}[n+1, A130107(#)*A288571((n+1)/#)]`
-/

namespace A309324.P15426376102740745167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A130107 d * A288571 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P15426376102740745167

namespace A309324

/-- `∑{d}[n+1, A130107(#)*A288571((n+1)/#)]` -/
def P15426376102740745167.Spec : Prop :=
  ∀ n, P15426376102740745167.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P17690493415805227075

`∑{d}[n+1, A060724(#)*A361019((n+1)/#)]`
-/

namespace A309324.P17690493415805227075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A060724 d * A361019 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P17690493415805227075

namespace A309324

/-- `∑{d}[n+1, A060724(#)*A361019((n+1)/#)]` -/
def P17690493415805227075.Spec : Prop :=
  ∀ n, P17690493415805227075.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P15190395956580460529

`∑{d}[n+1, A109386(#)*A328729((n+1)/#)]`
-/

namespace A309324.P15190395956580460529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A109386 d * A328729 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P15190395956580460529

namespace A309324

/-- `∑{d}[n+1, A109386(#)*A328729((n+1)/#)]` -/
def P15190395956580460529.Spec : Prop :=
  ∀ n, P15190395956580460529.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P15557564204130599006

`∑{d}[n+1, A117212(#)*A327251((n+1)/#)]`
-/

namespace A309324.P15557564204130599006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A117212 d * A327251 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P15557564204130599006

namespace A309324

/-- `∑{d}[n+1, A117212(#)*A327251((n+1)/#)]` -/
def P15557564204130599006.Spec : Prop :=
  ∀ n, P15557564204130599006.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P280560197027309929

`∑{d}[n+1, A271102(#)*A288417((n+1)/#)]`
-/

namespace A309324.P280560197027309929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A271102 d * A288417 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P280560197027309929

namespace A309324

/-- `∑{d}[n+1, A271102(#)*A288417((n+1)/#)]` -/
def P280560197027309929.Spec : Prop :=
  ∀ n, P280560197027309929.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P14349121349066512287

`∑{d}[n+1, A307445(#)*A318845((n+1)/#)]`
-/

namespace A309324.P14349121349066512287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A307445 d * A318845 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A309324.P14349121349066512287

namespace A309324

/-- `∑{d}[n+1, A307445(#)*A318845((n+1)/#)]` -/
def P14349121349066512287.Spec : Prop :=
  ∀ n, P14349121349066512287.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P6691593101737730328

`∑{d}[n+1, A001615(#)*A033999((n+1)/#-1)]`
-/

namespace A309324.P6691593101737730328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001615 d * A033999 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A309324.P6691593101737730328

namespace A309324

/-- `∑{d}[n+1, A001615(#)*A033999((n+1)/#-1)]` -/
def P6691593101737730328.Spec : Prop :=
  ∀ n, P6691593101737730328.a n = A309324 (n + 1)

end A309324

/-! ## A309324.P3877946557636103479

`gcd(A060648(2*(n+1)), A060648(n+1))`
-/

namespace A309324.P3877946557636103479
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060648 (2 * (n + 1))) (A060648 (n + 1))

end

end A309324.P3877946557636103479

namespace A309324

/-- `gcd(A060648(2*(n+1)), A060648(n+1))` -/
def P3877946557636103479.Spec : Prop :=
  ∀ n, (P3877946557636103479.a n : ℤ) = A309324 (n + 1)

end A309324

/-!
# A309325: Numbers that are the sum of two successive palindromes.

The programs for A309325, there is no canonical definition to state claims against.
-/

/-! ## A309325.P5455127895845279477

`A002113(n+1)+A002113(n+2)`
-/

namespace A309325.P5455127895845279477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1) + A002113 (n + 2)

end

end A309325.P5455127895845279477

/-! ## A309325.P7975740272355605667

`∑[A086862(n+1)]+sqrt(A014186(1+n))`
-/

namespace A309325.P7975740272355605667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086862 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ) + Real.sqrt (A014186 (1 + n) : ℝ)

end

end A309325.P7975740272355605667

/-! ## A309325.P10333418846360255712

`∑[A086862(n+1)]+A014187(n)^(1/3)`
-/

namespace A309325.P10333418846360255712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086862 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ) + (A014187 n : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A309325.P10333418846360255712

/-! ## A309325.P8636781941723831676

`A086862(n+1)+2*(∑[A086862(abs(1-n)+1)]-1)`
-/

namespace A309325.P8636781941723831676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086862 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086862 (n + 1) + 2 * (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A309325.P8636781941723831676

/-! ## A309325.P1040357158406056758

`Δ[A014186(n+1)]/A086862(n+1)`
-/

namespace A309325.P1040357158406056758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014186 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A086862 (n + 1) : ℚ)

end

end A309325.P1040357158406056758

/-! ## A309325.P16186714575358277625

`A086862(n+1)+A056964(sqrt(A014186(n+1)))`
-/

namespace A309325.P16186714575358277625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086862 (n + 1) + A056964 (SequenceMachineLib.roundAway (Real.sqrt (A014186 (n + 1) : ℝ))).toNat

end

end A309325.P16186714575358277625

/-! ## A309325.P591345913296757461

`A086862(n+1)+A056964(A014187(n)^(1/3))`
-/

namespace A309325.P591345913296757461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086862 (n + 1) + A056964 (SequenceMachineLib.roundAway ((A014187 n : ℝ) ^ ((1 : ℚ) / 3 : ℝ))).toNat

end

end A309325.P591345913296757461

/-! ## A309325.P15972867016807127533

`record[A262038(a(n-1)+1)]+A014187(n)^(1/3)` with `a(0)=1, a(1)=0`
-/

namespace A309325.P15972867016807127533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  A262038 (f1 (n - 1) + 1).toNat

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ) + (A014187 n : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A309325.P15972867016807127533

/-! ## A309325.P10755122454039744575

`record[A261423(n)+A093030(n+1)]`
-/

namespace A309325.P10755122454039744575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261423 n + A093030 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309325.P10755122454039744575

/-! ## A309325.P12210493434919600689

`record[A093030(n+1)]+record[A047813(n)]`
-/

namespace A309325.P12210493434919600689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093030 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A309325.P12210493434919600689

/-!
# A309326: BII-numbers of minimal covers.

The programs for A309326, there is no canonical definition to state claims against.
-/

/-! ## A309326.P7515080387905166201

`∩[A326704(n+1), A334966(n+1)]`
-/

namespace A309326.P7515080387905166201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326704 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309326.P7515080387905166201

/-!
# A309327: a(n) = Product_{k=1..n-1} (4^k + 1).

The programs for A309327, there is no canonical definition to state claims against.
-/

/-! ## A309327.P3394310920107846235

`or(1, 4^(n-1))*a(n-1)` with `a(0)=1`
-/

namespace A309327.P3394310920107846235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 (SequenceMachineLib.roundAway ((4 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) * a (n - 1)

end

end A309327.P3394310920107846235

/-! ## A309327.P17267933162791768228

`(1+4^(n-1))*a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A309327.P17267933162791768228
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (1 + (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)) * a (n - 1)

end

end A309327.P17267933162791768228

/-! ## A309327.P12554950534537551623

`a(n-1)+lcm(4^(n-1), a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A309327.P12554950534537551623
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + Int.lcm (SequenceMachineLib.roundAway ((4 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) (a (n - 1) : ℤ)

end

end A309327.P12554950534537551623

/-! ## A309327.P2934824926492881919

`∏[A092896(n)]`
-/

namespace A309327.P2934824926492881919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A309327.P2934824926492881919

/-! ## A309327.P7590623990548921966

`∏[∑[A092898(n)]]`
-/

namespace A309327.P7590623990548921966
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092898 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A309327.P7590623990548921966

/-!
# A309329: Median of primes with n decimal digits.

The programs for A309329, there is no canonical definition to state claims against.
-/

/-! ## A309329.P6794829406321682228

`(A000040(A006880(n)+ceil(A006879(n+1)/2))+A000040(A006880(n)+floor(A006879(n+1)/2)+1))/2`
-/

namespace A309329.P6794829406321682228
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (A006880 n + ⌈(A006879 (n + 1) : ℚ) / 2⌉).toNat + A000040 (A006880 n + ⌊(A006879 (n + 1) : ℚ) / 2⌋ + 1).toNat : ℚ) / 2

end

end A309329.P6794829406321682228

/-!
# A309330: Numbers k such that 10*k^2 + 40 is a square.

The programs for A309330, the canonical program `A309330.P7656736337276590875` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309330 has offset 1).

The definition of A309330 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309330.P14933063511817286261

`ogf((6+6x)/(1-38x+x^2))`
-/

namespace A309330.P14933063511817286261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 6] [1, -38, 1] n

end

end A309330.P14933063511817286261

namespace A309330

/-- `ogf((6+6x)/(1-38x+x^2))` -/
def P14933063511817286261.Spec : Prop :=
  ∀ n, P14933063511817286261.a n = A309330 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14933063511817286261.correct : P14933063511817286261.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A309330, Nat.add_sub_cancel, A309330.P14933063511817286261.a, A309330.P7656736337276590875.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A309330

/-! ## A309330.P7656736337276590875

`38*a(n-1)-a(n-2)` with `a(0)=6, a(1)=234`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309330

/-- `38*a(n-1)-a(n-2)` -/
def P7656736337276590875.Spec : Prop :=
  ∀ n, P7656736337276590875.a n = A309330 (n + 1)

theorem P7656736337276590875.correct : P7656736337276590875.Spec := by
  intro n
  simp only [A309330, Nat.add_sub_cancel]

end A309330

/-! ## A309330.P2321807041921999863

`(3-sqrt(10))*(19-6*sqrt(10))^n+(3+sqrt(10))*(19+6*sqrt(10))^n`
-/

namespace A309330.P2321807041921999863
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 - Real.sqrt (10 : ℝ)) * (19 - 6 * Real.sqrt (10 : ℝ)) ^ n + (3 + Real.sqrt (10 : ℝ)) * (19 + 6 * Real.sqrt (10 : ℝ)) ^ n

end

end A309330.P2321807041921999863

namespace A309330

/-- `(3-sqrt(10))*(19-6*sqrt(10))^n+(3+sqrt(10))*(19+6*sqrt(10))^n` -/
def P2321807041921999863.Spec : Prop :=
  ∀ n, P2321807041921999863.a n = (A309330 (n + 1) : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2321807041921999863.correct : P2321807041921999863.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A309330, Nat.add_sub_cancel, A309330.P2321807041921999863.a, A309330.P7656736337276590875.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A309330, Nat.add_sub_cancel, A309330.P2321807041921999863.a, A309330.P7656736337276590875.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A309330

/-! ## A309330.P10621359666654950459

`6*A097314(n)`
-/

namespace A309330.P10621359666654950459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A097314 n

end

end A309330.P10621359666654950459

namespace A309330

/-- `6*A097314(n)` -/
def P10621359666654950459.Spec : Prop :=
  ∀ n, P10621359666654950459.a n = A309330 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10621359666654950459.correct : P10621359666654950459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309330] [A309330.P10621359666654950459.a, A309330.P7656736337276590875.a] [A097314, A097314.P3365433738890162706.a]

end A309330

/-! ## A309330.P8608684499822590541

`2*sqrt(10*A097315(n)²-1)`
-/

namespace A309330.P8608684499822590541
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * Real.sqrt (10 * A097315 n ^ 2 - 1 : ℝ)

end

end A309330.P8608684499822590541

namespace A309330

/-- `2*sqrt(10*A097315(n)²-1)` -/
def P8608684499822590541.Spec : Prop :=
  ∀ n, P8608684499822590541.a n = (A309330 (n + 1) : ℝ)

end A309330

/-! ## A309330.P66753901611649259

`A041066(2*n)`
-/

namespace A309330.P66753901611649259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041066 (2 * n)

end

end A309330.P66753901611649259

namespace A309330

/-- `A041066(2*n)` -/
def P66753901611649259.Spec : Prop :=
  ∀ n, P66753901611649259.a n = A309330 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P66753901611649259.correct : P66753901611649259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309330] [A309330.P66753901611649259.a, A309330.P7656736337276590875.a] [A041066, A041066.P14944031272010521145.a]

end A309330

/-! ## A309330.P6190752021498264707

`A085447(Δ[n²])`
-/

namespace A309330.P6190752021498264707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085447 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A309330.P6190752021498264707

namespace A309330

/-- `A085447(Δ[n²])` -/
def P6190752021498264707.Spec : Prop :=
  ∀ n, P6190752021498264707.a n = A309330 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6190752021498264707.correct : P6190752021498264707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309330] [A309330.P6190752021498264707.f1, A309330.P6190752021498264707.a, A309330.P7656736337276590875.a] [A085447, A085447.P768985586061421838.a]

end A309330

/-! ## A309330.P13701416123233482970

`Δ[A078986(n)/3]`
-/

namespace A309330.P13701416123233482970
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078986 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309330.P13701416123233482970

namespace A309330

/-- `Δ[A078986(n)/3]` -/
def P13701416123233482970.Spec : Prop :=
  ∀ n, P13701416123233482970.a n = (A309330 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13701416123233482970.correct : P13701416123233482970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309330] [A309330.P13701416123233482970.f1, A309330.P13701416123233482970.a, A309330.P7656736337276590875.a] [A078986, A078986.P15021320357365892867.a]

end A309330

/-! ## A309330.P18098442585387175983

`2*A173127(n+1)`
-/

namespace A309330.P18098442585387175983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A173127 (n + 1)

end

end A309330.P18098442585387175983

namespace A309330

/-- `2*A173127(n+1)` -/
def P18098442585387175983.Spec : Prop :=
  ∀ n, P18098442585387175983.a n = A309330 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18098442585387175983.correct : P18098442585387175983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309330] [A309330.P18098442585387175983.a, A309330.P7656736337276590875.a] [A173127, A173127.P10476436443359846859.a]

end A309330

/-! ## A309330.P9903485474386272740

`A041682(2*n)/3`
-/

namespace A309330.P9903485474386272740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041682 (2 * n) : ℚ) / 3

end

end A309330.P9903485474386272740

namespace A309330

/-- `A041682(2*n)/3` -/
def P9903485474386272740.Spec : Prop :=
  ∀ n, P9903485474386272740.a n = (A309330 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9903485474386272740.correct : P9903485474386272740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309330] [A309330.P9903485474386272740.a, A309330.P7656736337276590875.a] [A041682, A041682.P14367405580450472513.a]

end A309330

/-!
# A309331: Expansion of (x+x^3+x^5)/(1-x-3*x^3-x^5).

The programs for A309331, the canonical program `A309331.P12708035432749475106` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309331 has offset 0).

The definition of A309331 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+x^3+x^5)/(1-x-3x^3-x^5))` (program `A309331.P12708035432749475106`, by `A309331.P12708035432749475106.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A309331.P12708035432749475106

`ogf((x+x^3+x^5)/(1-x-3x^3-x^5))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309331

/-- `ogf((x+x^3+x^5)/(1-x-3x^3-x^5))` -/
def P12708035432749475106.Spec : Prop :=
  ∀ n, P12708035432749475106.a n = A309331 n

theorem P12708035432749475106.correct : P12708035432749475106.Spec := by
  intro n
  simp only [A309331]

end A309331

/-! ## A309331.P14698554644428446247

`A003056(A014137(n)-A324612(n))`
-/

namespace A309331.P14698554644428446247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A014137 n - A324612 n).toNat

end

end A309331.P14698554644428446247

namespace A309331

/-- `A003056(A014137(n)-A324612(n))` -/
def P14698554644428446247.Spec : Prop :=
  ∀ n, P14698554644428446247.a n = A309331 n

end A309331

/-! ## A309331.P9023692714131392832

`A257639(A088218(n))-A318380(n)`
-/

namespace A309331.P9023692714131392832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257639 (A088218 n).toNat - A318380 n

end

end A309331.P9023692714131392832

namespace A309331

/-- `A257639(A088218(n))-A318380(n)` -/
def P9023692714131392832.Spec : Prop :=
  ∀ n, P9023692714131392832.a n = A309331 n

end A309331

/-! ## A309331.P9971744939680609350

`Δ[A000267(A148166(n))]`
-/

namespace A309331.P9971744939680609350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A148166 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309331.P9971744939680609350

namespace A309331

/-- `Δ[A000267(A148166(n))]` -/
def P9971744939680609350.Spec : Prop :=
  ∀ n, P9971744939680609350.a n = A309331 n

end A309331

/-! ## A309331.P6576377377479086082

`Δ[A003056(A148589(n))]`
-/

namespace A309331.P6576377377479086082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A148589 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309331.P6576377377479086082

namespace A309331

/-- `Δ[A003056(A148589(n))]` -/
def P6576377377479086082.Spec : Prop :=
  ∀ n, P6576377377479086082.a n = A309331 n

end A309331

/-!
# A309332: Number of ways the n-th triangular number T(n) = A000217(n) can be written as the sum of two positive triangular numbers.

The programs for A309332, the canonical program `A309332.P8696043785207923791` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309332 has offset 1).

The definition of A309332 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A309332.P8696043785207923791

`A110654(A160651(1+n))-1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A309332

/-- `A110654(A160651(1+n))-1` -/
def P8696043785207923791.Spec : Prop :=
  ∀ n, P8696043785207923791.a n = A309332 (n + 1)

theorem P8696043785207923791.correct : P8696043785207923791.Spec := by
  intro n
  simp only [A309332, Nat.add_sub_cancel]

end A309332

/-! ## A309332.P12759363293798862474

`A038548(A278244(1+n))-1`
-/

namespace A309332.P12759363293798862474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (A278244 (1 + n)).toNat - 1

end

end A309332.P12759363293798862474

namespace A309332

/-- `A038548(A278244(1+n))-1` -/
def P12759363293798862474.Spec : Prop :=
  ∀ n, P12759363293798862474.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P916485483875041559

`floor(A193583(2*n+3)/4)`
-/

namespace A309332.P916485483875041559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A193583 (2 * n + 3) : ℚ) / 4⌋

end

end A309332.P916485483875041559

namespace A309332

/-- `floor(A193583(2*n+3)/4)` -/
def P916485483875041559.Spec : Prop :=
  ∀ n, P916485483875041559.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P16543622987368601030

`floor(A147809(2*n+3)/2)`
-/

namespace A309332.P16543622987368601030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A147809 (2 * n + 3) : ℚ) / 2⌋

end

end A309332.P16543622987368601030

namespace A309332

/-- `floor(A147809(2*n+3)/2)` -/
def P16543622987368601030.Spec : Prop :=
  ∀ n, P16543622987368601030.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P7842764305559286711

`A002265(A193432(Δ[(n+1)*(n+1)])-1)`
-/

namespace A309332.P7842764305559286711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A193432 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1).toNat

end

end A309332.P7842764305559286711

namespace A309332

/-- `A002265(A193432(Δ[(n+1)*(n+1)])-1)` -/
def P7842764305559286711.Spec : Prop :=
  ∀ n, P7842764305559286711.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P11343738352085240239

`floor(∑{d}[A001844(n+1), (2%#)!]/4)`
-/

namespace A309332.P11343738352085240239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ d ∈ Nat.divisors (f1 n).natAbs, Nat.factorial (2 % d) : ℕ) : ℚ) / 4⌋

end

end A309332.P11343738352085240239

namespace A309332

/-- `floor(∑{d}[A001844(n+1), (2%#)!]/4)` -/
def P11343738352085240239.Spec : Prop :=
  ∀ n, P11343738352085240239.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P1407251893899665642

`round(A000005(∑[4*(n+1)]+1)/2)-1`
-/

namespace A309332.P1407251893899665642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000005 (∑ j ∈ Finset.range (n + 1), f1 j + 1) : ℚ) / 2) - 1

end

end A309332.P1407251893899665642

namespace A309332

/-- `round(A000005(∑[4*(n+1)]+1)/2)-1` -/
def P1407251893899665642.Spec : Prop :=
  ∀ n, P1407251893899665642.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P14773305354959604660

`floor((A000005(A001844(n+1))-1)/2)`
-/

namespace A309332.P14773305354959604660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000005 (A001844 (n + 1)).toNat - 1 : ℚ) / 2⌋

end

end A309332.P14773305354959604660

namespace A309332

/-- `floor((A000005(A001844(n+1))-1)/2)` -/
def P14773305354959604660.Spec : Prop :=
  ∀ n, P14773305354959604660.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P10267564709850418396

`A004526(A000005(∑[4*(n+1)]+1)-1)`
-/

namespace A309332.P10267564709850418396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A000005 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - 1).toNat

end

end A309332.P10267564709850418396

namespace A309332

/-- `A004526(A000005(∑[4*(n+1)]+1)-1)` -/
def P10267564709850418396.Spec : Prop :=
  ∀ n, P10267564709850418396.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P10337890498242756204

`A123108(A000005(∑[4*(n+1)]+1)-1)`
-/

namespace A309332.P10337890498242756204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A000005 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - 1).toNat

end

end A309332.P10337890498242756204

namespace A309332

/-- `A123108(A000005(∑[4*(n+1)]+1)-1)` -/
def P10337890498242756204.Spec : Prop :=
  ∀ n, P10337890498242756204.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P1780051912909396580

`ceil(A000005(4*A000217(n+1)+1)/2)-1`
-/

namespace A309332.P1780051912909396580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000005 (4 * A000217 (n + 1) + 1).toNat : ℚ) / 2⌉ - 1

end

end A309332.P1780051912909396580

namespace A309332

/-- `ceil(A000005(4*A000217(n+1)+1)/2)-1` -/
def P1780051912909396580.Spec : Prop :=
  ∀ n, P1780051912909396580.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P12143485002293926635

`A102563(A000005(2*((n+1)²+n+1)+1))`
-/

namespace A309332.P12143485002293926635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102563 (A000005 (2 * ((n + 1) ^ 2 + (n + 1)) + 1)).toNat

end

end A309332.P12143485002293926635

namespace A309332

/-- `A102563(A000005(2*((n+1)²+n+1)+1))` -/
def P12143485002293926635.Spec : Prop :=
  ∀ n, P12143485002293926635.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P13758151813734464403

`A059169(A000005((2*n+3)²+1))`
-/

namespace A309332.P13758151813734464403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059169 (A000005 ((2 * n + 3) ^ 2 + 1)).toNat

end

end A309332.P13758151813734464403

namespace A309332

/-- `A059169(A000005((2*n+3)²+1))` -/
def P13758151813734464403.Spec : Prop :=
  ∀ n, P13758151813734464403.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P14914764460116989374

`A052344(∑[n+1])`
-/

namespace A309332.P14914764460116989374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052344 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A309332.P14914764460116989374

namespace A309332

/-- `A052344(∑[n+1])` -/
def P14914764460116989374.Spec : Prop :=
  ∀ n, P14914764460116989374.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P3762151416190062522

`A052343(∑[n+1])-1`
-/

namespace A309332.P3762151416190062522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052343 (∑ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A309332.P3762151416190062522

namespace A309332

/-- `A052343(∑[n+1])-1` -/
def P3762151416190062522.Spec : Prop :=
  ∀ n, P3762151416190062522.a n = A309332 (n + 1)

end A309332

/-! ## A309332.P8141797039815354410

`A053603(A000217(n+1))-A307597(A000217(n+1))`
-/

namespace A309332.P8141797039815354410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053603 (A000217 (n + 1)).toNat - A307597 (A000217 (n + 1)).toNat

end

end A309332.P8141797039815354410

namespace A309332

/-- `A053603(A000217(n+1))-A307597(A000217(n+1))` -/
def P8141797039815354410.Spec : Prop :=
  ∀ n, P8141797039815354410.a n = A309332 (n + 1)

end A309332

/-!
# A309333: The number of primes between two consecutive lucky primes, bounds excluded.

The programs for A309333, there is no canonical definition to state claims against.
-/

/-! ## A309333.P14268448451037647673

`Δ[A000720(A031157(1+n))]-1`
-/

namespace A309333.P14268448451037647673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A031157 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A309333.P14268448451037647673

/-! ## A309333.P1979767734265525050

`Δ[A061395(A031157(n+1))]-1`
-/

namespace A309333.P1979767734265525050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A031157 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A309333.P1979767734265525050

/-! ## A309333.P7269593050293165739

`Δ[A000720(p?[A000959(n+1)])]-1`
-/

namespace A309333.P7269593050293165739
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A309333.P7269593050293165739

/-! ## A309333.P5781378229434015660

`Δ[A000720(p?[A118643(n+1)])]-1`
-/

namespace A309333.P5781378229434015660
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118643 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A309333.P5781378229434015660

/-! ## A309333.P15895393906872244699

`A023443(Δ[A061395(A031157(n+1))])`
-/

namespace A309333.P15895393906872244699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A031157 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (f1 (n + 1) - f1 n).toNat

end

end A309333.P15895393906872244699

/-! ## A309333.P17893849993973279706

`A136602(Δ[A061395(A031157(n+1))])`
-/

namespace A309333.P17893849993973279706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A031157 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136602 (f1 (n + 1) - f1 n).toNat

end

end A309333.P17893849993973279706

/-! ## A309333.P6409990941761688947

`A258071(Δ[A000720(A031157(n+1))])`
-/

namespace A309333.P6409990941761688947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A031157 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258071 (f1 (n + 1) - f1 n).toNat

end

end A309333.P6409990941761688947

/-! ## A309333.P9096055420680439296

`Δ[A001489(n)+A000720(A031157(n+1))]`
-/

namespace A309333.P9096055420680439296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + A000720 (A031157 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309333.P9096055420680439296

/-! ## A309333.P13292731792643764535

`Δ[A024000(n)+A000720(A031157(n+1))]`
-/

namespace A309333.P13292731792643764535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 n + A000720 (A031157 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309333.P13292731792643764535

/-!
# A309334: Lucky prime gaps: differences between consecutive lucky primes.

The programs for A309334, there is no canonical definition to state claims against.
-/

/-! ## A309334.P2610569550082696396

`A031157(n+2)-A031157(n+1)`
-/

namespace A309334.P2610569550082696396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (n + 2) - A031157 (n + 1)

end

end A309334.P2610569550082696396

/-! ## A309334.P10191021102057749165

`Δ[A031157(1+n)]`
-/

namespace A309334.P10191021102057749165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309334.P10191021102057749165

/-! ## A309334.P6323318355135913003

`Δ[p?[A000959(n+1)]]`
-/

namespace A309334.P6323318355135913003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309334.P6323318355135913003

/-! ## A309334.P2319354686444221945

`Δ[p?[A043772(n+1)]]`
-/

namespace A309334.P2319354686444221945
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043772 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309334.P2319354686444221945

/-! ## A309334.P8813021177796259120

`Δ[p?[A118643(n+1)]]`
-/

namespace A309334.P8813021177796259120
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118643 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309334.P8813021177796259120

/-! ## A309334.P15773052333517031463

`Δ[p?[A031883(n)+a(n-1)]]` with `a(0)=1`
-/

namespace A309334.P15773052333517031463
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A031883 n + f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309334.P15773052333517031463

/-! ## A309334.P12150640668067582765

`Δ[p?[Δ[A046279(n+1)]]]`
-/

namespace A309334.P12150640668067582765
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046279 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309334.P12150640668067582765

/-! ## A309334.P5776740410739963303

`Δ[p?[A377775(n)]]`
-/

namespace A309334.P5776740410739963303
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377775 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309334.P5776740410739963303

/-! ## A309334.P9784653068512274395

`Δ[p?[eq[1, A264940(n+1)+1]+1]]`
-/

namespace A309334.P9784653068512274395
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264940 (n + 1) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A309334.P9784653068512274395

/-! ## A309334.P7159896734030031544

`Δ[record[A014963(A000959(n+2))]]`
-/

namespace A309334.P7159896734030031544
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A000959 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309334.P7159896734030031544

/-!
# A309335: a(n) = n^3 if n odd, 7*n^3/8 if n even.

The programs for A309335, the canonical program `A309335.P3967101549305934957` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309335 has offset 0).

The definition of A309335 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309335.P18045616831320231083

`n^3*(15-(-1)^n)/16`
-/

namespace A309335.P18045616831320231083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 3 : ℤ) * (15 - (-1) ^ n) : ℚ) / 16

end

end A309335.P18045616831320231083

namespace A309335

/-- `n^3*(15-(-1)^n)/16` -/
def P18045616831320231083.Spec : Prop :=
  ∀ n, P18045616831320231083.a n = (A309335 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18045616831320231083.correct : P18045616831320231083.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A309335, Nat.add_sub_cancel, A309335.P18045616831320231083.a, A309335.P3967101549305934957.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A309335

/-! ## A309335.P3967101549305934957

`ogf((x+7x^2+23x^3+28x^4+23x^5+7x^6+x^7)/(1-4x^2+6x^4-4x^6+x^8))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309335

/-- `ogf((x+7x^2+23x^3+28x^4+23x^5+7x^6+x^7)/(1-4x^2+6x^4-4x^6+x^8))` -/
def P3967101549305934957.Spec : Prop :=
  ∀ n, P3967101549305934957.a n = A309335 n

theorem P3967101549305934957.correct : P3967101549305934957.Spec := by
  intro n
  simp only [A309335]

end A309335

/-! ## A309335.P1548235387679804717

`A168077(n)*A195159(n)`
-/

namespace A309335.P1548235387679804717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168077 n * A195159 n

end

end A309335.P1548235387679804717

namespace A309335

/-- `A168077(n)*A195159(n)` -/
def P1548235387679804717.Spec : Prop :=
  ∀ n, P1548235387679804717.a n = A309335 n

end A309335

/-! ## A309335.P761125977818138778

`A026741(n)²*A195159(n)`
-/

namespace A309335.P761125977818138778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n ^ 2 * A195159 n

end

end A309335.P761125977818138778

namespace A309335

/-- `A026741(n)²*A195159(n)` -/
def P761125977818138778.Spec : Prop :=
  ∀ n, P761125977818138778.a n = A309335 n

end A309335

/-! ## A309335.P1002931173548137176

`A176447(n)²*A195159(n)`
-/

namespace A309335.P1002931173548137176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176447 n ^ 2 * A195159 n

end

end A309335.P1002931173548137176

namespace A309335

/-- `A176447(n)²*A195159(n)` -/
def P1002931173548137176.Spec : Prop :=
  ∀ n, P1002931173548137176.a n = A309335 n

end A309335

/-! ## A309335.P11833265291680605942

`n^3-A000578(A142150(n))`
-/

namespace A309335.P11833265291680605942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) - A000578 (A142150 n).toNat

end

end A309335.P11833265291680605942

namespace A309335

/-- `n^3-A000578(A142150(n))` -/
def P11833265291680605942.Spec : Prop :=
  ∀ n, P11833265291680605942.a n = A309335 n

end A309335

/-! ## A309335.P14977644236656177766

`A000578(n)-A000578(n-gcd(n, ∑[n]))`
-/

namespace A309335.P14977644236656177766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n - A000578 (n - Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A309335.P14977644236656177766

namespace A309335

/-- `A000578(n)-A000578(n-gcd(n, ∑[n]))` -/
def P14977644236656177766.Spec : Prop :=
  ∀ n, P14977644236656177766.a n = A309335 n

end A309335

/-! ## A309335.P4703079298771978167

`A000578(n)-A000578(n-A026741(n))`
-/

namespace A309335.P4703079298771978167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n - A000578 ((n : ℤ) - A026741 n).toNat

end

end A309335.P4703079298771978167

namespace A309335

/-- `A000578(n)-A000578(n-A026741(n))` -/
def P4703079298771978167.Spec : Prop :=
  ∀ n, P4703079298771978167.a n = A309335 n

end A309335

/-! ## A309335.P4121579365761984262

`A129194(n)/A129204(n)*A309338(n)`
-/

namespace A309335.P4121579365761984262
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129194 n : ℚ) / (A129204 n : ℚ) * (A309338 n : ℚ)

end

end A309335.P4121579365761984262

namespace A309335

/-- `A129194(n)/A129204(n)*A309338(n)` -/
def P4121579365761984262.Spec : Prop :=
  ∀ n, P4121579365761984262.a n = (A309335 n : ℚ)

end A309335

/-! ## A309335.P854528284570987141

`A303383(n+1)-A303383(A004277(n)-n)`
-/

namespace A309335.P854528284570987141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303383 (n + 1) - A303383 (A004277 n - (n : ℤ)).toNat

end

end A309335.P854528284570987141

namespace A309335

/-- `A303383(n+1)-A303383(A004277(n)-n)` -/
def P854528284570987141.Spec : Prop :=
  ∀ n, P854528284570987141.a n = A309335 n

end A309335

/-! ## A309335.P15067850821077595343

`A000578(n)-A000578((n+1)%A110654(n+1))`
-/

namespace A309335.P15067850821077595343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n - A000578 (Int.tmod (n + 1 : ℤ) (A110654 (n + 1))).toNat

end

end A309335.P15067850821077595343

namespace A309335

/-- `A000578(n)-A000578((n+1)%A110654(n+1))` -/
def P15067850821077595343.Spec : Prop :=
  ∀ n, P15067850821077595343.a n = A309335 n

end A309335

/-! ## A309335.P5851932637158456327

`A257238(n*A008619(n))`
-/

namespace A309335.P5851932637158456327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257238 ((n : ℤ) * A008619 n).toNat

end

end A309335.P5851932637158456327

namespace A309335

/-- `A257238(n*A008619(n))` -/
def P5851932637158456327.Spec : Prop :=
  ∀ n, P5851932637158456327.a n = A309335 n

end A309335

/-!
# A309336: a(n) = n^4 if n odd, 15*n^4/16 if n even.

The programs for A309336, the canonical program `A309336.P10661657135560417128` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309336 has offset 0).

The definition of A309336 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309336.P13572723945232360290

`n^4*(31-(-1)^n)/32`
-/

namespace A309336.P13572723945232360290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 4 : ℤ) * (31 - (-1) ^ n) : ℚ) / 32

end

end A309336.P13572723945232360290

namespace A309336

/-- `n^4*(31-(-1)^n)/32` -/
def P13572723945232360290.Spec : Prop :=
  ∀ n, P13572723945232360290.a n = (A309336 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13572723945232360290.correct : P13572723945232360290.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A309336, Nat.add_sub_cancel, A309336.P13572723945232360290.a, A309336.P10661657135560417128.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A309336

/-! ## A309336.P10661657135560417128

`ogf((x+15x^2+76x^3+165x^4+230x^5+165x^6+76x^7+15x^8+x^9)/(1-5x^2+10x^4-10x^6+5x^8-x^10))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309336

/-- `ogf((x+15x^2+76x^3+165x^4+230x^5+165x^6+76x^7+15x^8+x^9)/(1-5x^2+10x^4-10x^6+5x^8-x^10))` -/
def P10661657135560417128.Spec : Prop :=
  ∀ n, P10661657135560417128.a n = A309336 n

theorem P10661657135560417128.correct : P10661657135560417128.Spec := by
  intro n
  simp only [A309336]

end A309336

/-! ## A309336.P1067602539419481236

`n^4-A142150(n)^4`
-/

namespace A309336.P1067602539419481236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 4 : ℤ) - A142150 n ^ 4

end

end A309336.P1067602539419481236

namespace A309336

/-- `n^4-A142150(n)^4` -/
def P1067602539419481236.Spec : Prop :=
  ∀ n, P1067602539419481236.a n = A309336 n

end A309336

/-! ## A309336.P9737442136750766157

`A000290(n)²-A142150(n)²²`
-/

namespace A309336.P9737442136750766157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n ^ 2 - (A142150 n ^ 2) ^ 2

end

end A309336.P9737442136750766157

namespace A309336

/-- `A000290(n)²-A142150(n)²²` -/
def P9737442136750766157.Spec : Prop :=
  ∀ n, P9737442136750766157.a n = A309336 n

end A309336

/-! ## A309336.P17722975117470921147

`A000583(n)-A000583(A237420(n)/2)`
-/

namespace A309336.P17722975117470921147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 n - A000583 (SequenceMachineLib.roundAway ((A237420 n : ℚ) / 2)).toNat

end

end A309336.P17722975117470921147

namespace A309336

/-- `A000583(n)-A000583(A237420(n)/2)` -/
def P17722975117470921147.Spec : Prop :=
  ∀ n, P17722975117470921147.a n = A309336 n

end A309336

/-! ## A309336.P12560615306131034751

`A000583(n)-A000583(n-A026741(n))`
-/

namespace A309336.P12560615306131034751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 n - A000583 ((n : ℤ) - A026741 n).toNat

end

end A309336.P12560615306131034751

namespace A309336

/-- `A000583(n)-A000583(n-A026741(n))` -/
def P12560615306131034751.Spec : Prop :=
  ∀ n, P12560615306131034751.a n = A309336 n

end A309336

/-! ## A309336.P7934233808643289805

`A001105(n)*A129194(n)-A168077(n)²`
-/

namespace A309336.P7934233808643289805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 n * A129194 n - A168077 n ^ 2

end

end A309336.P7934233808643289805

namespace A309336

/-- `A001105(n)*A129194(n)-A168077(n)²` -/
def P7934233808643289805.Spec : Prop :=
  ∀ n, P7934233808643289805.a n = A309336 n

end A309336

/-! ## A309336.P656264075011838033

`A000583(n)-A000583(A191903(n)%(n+1))`
-/

namespace A309336.P656264075011838033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 n - A000583 (Int.tmod (A191903 n) (n + 1 : ℤ)).toNat

end

end A309336.P656264075011838033

namespace A309336

/-- `A000583(n)-A000583(A191903(n)%(n+1))` -/
def P656264075011838033.Spec : Prop :=
  ∀ n, P656264075011838033.a n = A309336 n

end A309336

/-! ## A309336.P9605699228026515221

`n²²-A000035(n+1)*A008233(2*n)`
-/

namespace A309336.P9605699228026515221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) - A000035 (n + 1) * A008233 (2 * n)

end

end A309336.P9605699228026515221

namespace A309336

/-- `n²²-A000035(n+1)*A008233(2*n)` -/
def P9605699228026515221.Spec : Prop :=
  ∀ n, P9605699228026515221.a n = A309336 n

end A309336

/-! ## A309336.P10999027947007267193

`2*A129194(n²)-A168077(n)²`
-/

namespace A309336.P10999027947007267193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A129194 (n ^ 2) - A168077 n ^ 2

end

end A309336.P10999027947007267193

namespace A309336

/-- `2*A129194(n²)-A168077(n)²` -/
def P10999027947007267193.Spec : Prop :=
  ∀ n, P10999027947007267193.a n = A309336 n

end A309336

/-!
# A309337: a(n) = n^3 if n odd, 3*n^3/4 if n even.

The programs for A309337, the canonical program `A309337.P12746655607023251710` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309337 has offset 0).

The definition of A309337 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309337.P6593496850143868786

`n^3*(7-(-1)^n)/8`
-/

namespace A309337.P6593496850143868786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 3 : ℤ) * (7 - (-1) ^ n) : ℚ) / 8

end

end A309337.P6593496850143868786

namespace A309337

/-- `n^3*(7-(-1)^n)/8` -/
def P6593496850143868786.Spec : Prop :=
  ∀ n, P6593496850143868786.a n = (A309337 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6593496850143868786.correct : P6593496850143868786.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A309337, Nat.add_sub_cancel, A309337.P6593496850143868786.a, A309337.P12746655607023251710.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A309337

/-! ## A309337.P12746655607023251710

`ogf((x+6x^2+23x^3+24x^4+23x^5+6x^6+x^7)/(1-4x^2+6x^4-4x^6+x^8))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309337

/-- `ogf((x+6x^2+23x^3+24x^4+23x^5+6x^6+x^7)/(1-4x^2+6x^4-4x^6+x^8))` -/
def P12746655607023251710.Spec : Prop :=
  ∀ n, P12746655607023251710.a n = A309337 n

theorem P12746655607023251710.correct : P12746655607023251710.Spec := by
  intro n
  simp only [A309337]

end A309337

/-! ## A309337.P3837891913774020623

`3/(gcd(2, n)+2)*n^3`
-/

namespace A309337.P3837891913774020623
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 / (Nat.gcd 2 n + 2 : ℚ) * (n ^ 3 : ℚ)

end

end A309337.P3837891913774020623

namespace A309337

/-- `3/(gcd(2, n)+2)*n^3` -/
def P3837891913774020623.Spec : Prop :=
  ∀ n, P3837891913774020623.a n = (A309337 n : ℚ)

end A309337

/-! ## A309337.P8809013412724576816

`n*(n%2+3)*(n/2)²`
-/

namespace A309337.P8809013412724576816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (((n % 2 + 3 : ℕ) : ℚ) * ((n : ℚ) / 2) ^ 2)

end

end A309337.P8809013412724576816

namespace A309337

/-- `n*(n%2+3)*(n/2)²` -/
def P8809013412724576816.Spec : Prop :=
  ∀ n, P8809013412724576816.a n = (A309337 n : ℚ)

end A309337

/-! ## A309337.P5743222101258290271

`3*n/(4-and(1, n))*n²`
-/

namespace A309337.P5743222101258290271
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * n : ℚ) / (4 - (Nat.land 1 n : ℤ) : ℚ) * (n ^ 2 : ℚ)

end

end A309337.P5743222101258290271

namespace A309337

/-- `3*n/(4-and(1, n))*n²` -/
def P5743222101258290271.Spec : Prop :=
  ∀ n, P5743222101258290271.a n = (A309337 n : ℚ)

end A309337

/-! ## A309337.P2679135924028360680

`n*(∑[and(n, -2)]+ceil(lcm(2, n²)/4))`
-/

namespace A309337.P2679135924028360680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j + ⌈(Nat.lcm 2 (n ^ 2) : ℚ) / 4⌉)

end

end A309337.P2679135924028360680

namespace A309337

/-- `n*(∑[and(n, -2)]+ceil(lcm(2, n²)/4))` -/
def P2679135924028360680.Spec : Prop :=
  ∀ n, P2679135924028360680.a n = A309337 n

end A309337

/-! ## A309337.P7372241180909387309

`n*A308422(n)`
-/

namespace A309337.P7372241180909387309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A308422 n

end

end A309337.P7372241180909387309

namespace A309337

/-- `n*A308422(n)` -/
def P7372241180909387309.Spec : Prop :=
  ∀ n, P7372241180909387309.a n = A309337 n

end A309337

/-! ## A309337.P1289275912603946826

`A129194(n)*A257143(n)`
-/

namespace A309337.P1289275912603946826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129194 n * A257143 n

end

end A309337.P1289275912603946826

namespace A309337

/-- `A129194(n)*A257143(n)` -/
def P1289275912603946826.Spec : Prop :=
  ∀ n, P1289275912603946826.a n = A309337 n

end A309337

/-! ## A309337.P6442645141098436664

`2*A309335(n)-A000578(n)`
-/

namespace A309337.P6442645141098436664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A309335 n - A000578 n

end

end A309337.P6442645141098436664

namespace A309337

/-- `2*A309335(n)-A000578(n)` -/
def P6442645141098436664.Spec : Prop :=
  ∀ n, P6442645141098436664.a n = A309337 n

end A309337

/-! ## A309337.P3287205873773691716

`A000578(n)-n*A142150(n)²`
-/

namespace A309337.P3287205873773691716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n - (n : ℤ) * A142150 n ^ 2

end

end A309337.P3287205873773691716

namespace A309337

/-- `A000578(n)-n*A142150(n)²` -/
def P3287205873773691716.Spec : Prop :=
  ∀ n, P3287205873773691716.a n = A309337 n

end A309337

/-! ## A309337.P11561422392603603303

`n*A129370(n+1)-A000217(2*n)`
-/

namespace A309337.P11561422392603603303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A129370 (n + 1) - A000217 (2 * n)

end

end A309337.P11561422392603603303

namespace A309337

/-- `n*A129370(n+1)-A000217(2*n)` -/
def P11561422392603603303.Spec : Prop :=
  ∀ n, P11561422392603603303.a n = A309337 n

end A309337

/-! ## A309337.P16229408269120256384

`∑{#}[n-1, n*((#-floor(n/2))*floor(n/2)+n)]`
-/

namespace A309337.P16229408269120256384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (n : ℤ) * (((k : ℤ) - ⌊(n : ℚ) / 2⌋) * ⌊(n : ℚ) / 2⌋ + (n : ℤ))

end

end A309337.P16229408269120256384

namespace A309337

/-- `∑{#}[n-1, n*((#-floor(n/2))*floor(n/2)+n)]` -/
def P16229408269120256384.Spec : Prop :=
  ∀ n, P16229408269120256384.a n = A309337 n

end A309337

/-! ## A309337.P4362137186418008509

`n*A257143(A129194(n))`
-/

namespace A309337.P4362137186418008509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A257143 (A129194 n).toNat

end

end A309337.P4362137186418008509

namespace A309337

/-- `n*A257143(A129194(n))` -/
def P4362137186418008509.Spec : Prop :=
  ∀ n, P4362137186418008509.a n = A309337 n

end A309337

/-! ## A309337.P2595350919371984967

`abs(n*A255563(n²))`
-/

namespace A309337.P2595350919371984967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) * A255563 (n ^ 2)|

end

end A309337.P2595350919371984967

namespace A309337

/-- `abs(n*A255563(n²))` -/
def P2595350919371984967.Spec : Prop :=
  ∀ n, P2595350919371984967.a n = A309337 n

end A309337

/-!
# A309338: a(n) = n^4 if n odd, 7*n^4/8 if n even.

The programs for A309338, the canonical program `A309338.P14127818073328871008` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309338 has offset 0).

The definition of A309338 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309338.P13305955387962741097

`n^4*(15-(-1)^n)/16`
-/

namespace A309338.P13305955387962741097
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 4 : ℤ) * (15 - (-1) ^ n) : ℚ) / 16

end

end A309338.P13305955387962741097

namespace A309338

/-- `n^4*(15-(-1)^n)/16` -/
def P13305955387962741097.Spec : Prop :=
  ∀ n, P13305955387962741097.a n = (A309338 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13305955387962741097.correct : P13305955387962741097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A309338, Nat.add_sub_cancel, A309338.P13305955387962741097.a, A309338.P14127818073328871008.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A309338

/-! ## A309338.P14127818073328871008

`ogf((x+14x^2+76x^3+154x^4+230x^5+154x^6+76x^7+14x^8+x^9)/(1-5x^2+10x^4-10x^6+5x^8-x^10))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309338

/-- `ogf((x+14x^2+76x^3+154x^4+230x^5+154x^6+76x^7+14x^8+x^9)/(1-5x^2+10x^4-10x^6+5x^8-x^10))` -/
def P14127818073328871008.Spec : Prop :=
  ∀ n, P14127818073328871008.a n = A309338 n

theorem P14127818073328871008.correct : P14127818073328871008.Spec := by
  intro n
  simp only [A309338]

end A309338

/-! ## A309338.P8034539304213525816

`n*A309335(n)`
-/

namespace A309338.P8034539304213525816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A309335 n

end

end A309338.P8034539304213525816

namespace A309338

/-- `n*A309335(n)` -/
def P8034539304213525816.Spec : Prop :=
  ∀ n, P8034539304213525816.a n = A309338 n

end A309338

/-! ## A309338.P14403181248846318452

`2*A309336(n)-A000583(n)`
-/

namespace A309338.P14403181248846318452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A309336 n - A000583 n

end

end A309338.P14403181248846318452

namespace A309338

/-- `2*A309336(n)-A000583(n)` -/
def P14403181248846318452.Spec : Prop :=
  ∀ n, P14403181248846318452.a n = A309338 n

end A309338

/-! ## A309338.P1289512959255685805

`n*A168077(n)*A195159(n)`
-/

namespace A309338.P1289512959255685805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A168077 n * A195159 n)

end

end A309338.P1289512959255685805

namespace A309338

/-- `n*A168077(n)*A195159(n)` -/
def P1289512959255685805.Spec : Prop :=
  ∀ n, P1289512959255685805.a n = A309338 n

end A309338

/-! ## A309338.P4788996935359193078

`n*A257238(n*A008619(n))`
-/

namespace A309338.P4788996935359193078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A257238 ((n : ℤ) * A008619 n).toNat

end

end A309338.P4788996935359193078

namespace A309338

/-- `n*A257238(n*A008619(n))` -/
def P4788996935359193078.Spec : Prop :=
  ∀ n, P4788996935359193078.a n = A309338 n

end A309338

/-! ## A309338.P17399337816018328366

`A001105(n)*A129194(n)-A129194(A129194(n))`
-/

namespace A309338.P17399337816018328366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 n * A129194 n - A129194 (A129194 n).toNat

end

end A309338.P17399337816018328366

namespace A309338

/-- `A001105(n)*A129194(n)-A129194(A129194(n))` -/
def P17399337816018328366.Spec : Prop :=
  ∀ n, P17399337816018328366.a n = A309338 n

end A309338

/-! ## A309338.P3344171866833344308

`2*A129194(n²)-A129194(A129194(n))`
-/

namespace A309338.P3344171866833344308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A129194 (n ^ 2) - A129194 (A129194 n).toNat

end

end A309338.P3344171866833344308

namespace A309338

/-- `2*A129194(n²)-A129194(A129194(n))` -/
def P3344171866833344308.Spec : Prop :=
  ∀ n, P3344171866833344308.a n = A309338 n

end A309338

/-!
# A309340: a(n) is the least nonnegative number whose binary digits do not appear in order (not necessarily consecutively) in the concatenation of the binary representations of all previous terms.

The programs for A309340, there is no canonical definition to state claims against.
-/

/-! ## A309340.P5528057153528418472

`floor(A018547(A018550(n+1))/2)`
-/

namespace A309340.P5528057153528418472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A018547 (A018550 (n + 1)).toNat : ℚ) / 2⌋

end

end A309340.P5528057153528418472

/-! ## A309340.P10031423752691002480

`A230980(A146058(2*(n+1))+n)`
-/

namespace A309340.P10031423752691002480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A146058 (2 * (n + 1)) + (n : ℤ)).toNat

end

end A309340.P10031423752691002480

/-! ## A309340.P12221645854499642847

`lcm(A329316(2^n-1), A329356(n))`
-/

namespace A309340.P12221645854499642847
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A329316 (2 ^ n - 1)) (A329356 n)

end

end A309340.P12221645854499642847

/-!
# A309341: a(n) = Sum_{j=1..n*(n-1)} (n*j mod (n+j)).

The programs for A309341, there is no canonical definition to state claims against.
-/

/-! ## A309341.P10407051987889900828

`A111338(or(∑[∑[(1-n)²]]+n², 2^n))`
-/

namespace A309341.P10407051987889900828
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111338 (Int.lor (∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)) (2 ^ n : ℤ)).toNat

end

end A309341.P10407051987889900828

/-!
# A309342: a(1) = 0, and for n >= 1, a(n+1) is the number of times the binary representation of a(n) appears in the concatenation of the binary representations of a(1), ..., a(n-1).

The programs for A309342, there is no canonical definition to state claims against.
-/

/-! ## A309342.P16899695154355482739

`A025334(A000577(n+1))%A000010(n+1)`
-/

namespace A309342.P16899695154355482739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025334 (A000577 (n + 1)).toNat) (A000010 (n + 1))

end

end A309342.P16899695154355482739

/-! ## A309342.P6175637042247843924

`A195819(A001373(n))%(∏{p}[n+1, #-1]*∏{e}[n+1, #])`
-/

namespace A309342.P6175637042247843924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A195819 (A001373 n).toNat) ((∏ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1)) * ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ))

end

end A309342.P6175637042247843924

/-! ## A309342.P9357096250499988798

`A046660(A000019(n+1)*A286969(n))`
-/

namespace A309342.P9357096250499988798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (A000019 (n + 1) * A286969 n).toNat

end

end A309342.P9357096250499988798

/-! ## A309342.P17811902891765615337

`A013631(A000583(n))%A399977(n+1)`
-/

namespace A309342.P17811902891765615337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A013631 (A000583 n).toNat) (A399977 (n + 1))

end

end A309342.P17811902891765615337

/-! ## A309342.P13022017572654293126

`A353852(A359670(n))%A000010(n+1)`
-/

namespace A309342.P13022017572654293126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A353852 (A359670 n).toNat) (A000010 (n + 1))

end

end A309342.P13022017572654293126

/-!
# A309343: Position of start of first occurrence of palindromic prime(n) after the decimal point in expansion of Pi.

The programs for A309343, there is no canonical definition to state claims against.
-/

/-! ## A309343.P7607233106516827675

`A037024(A075807(n+1))`
-/

namespace A309343.P7607233106516827675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037024 (A075807 (n + 1)).toNat

end

end A309343.P7607233106516827675

/-! ## A309343.P15999805460643101185

`A014777(A002385(n+1))`
-/

namespace A309343.P15999805460643101185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014777 (A002385 (n + 1)).toNat

end

end A309343.P15999805460643101185

/-!
# A309346: Sums of two refactorable numbers.

The programs for A309346, there is no canonical definition to state claims against.
-/

/-! ## A309346.P573743233301126830

`comp[A309102(n+1)]`
-/

namespace A309346.P573743233301126830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309102 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A309346.P573743233301126830

/-! ## A309346.P14700427126599254212

`lt[0, A172398(n+1)]+1`
-/

namespace A309346.P14700427126599254212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172398 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A309346.P14700427126599254212

/-! ## A309346.P3050814543987792675

`lt[0, A368821(1+n)]+1`
-/

namespace A309346.P3050814543987792675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368821 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A309346.P3050814543987792675

/-! ## A309346.P7736663123296265810

`lt[(1-A172398(n^floor(atan(n)))/10)², 1]`
-/

namespace A309346.P7736663123296265810
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - (A172398 (SequenceMachineLib.roundAway ((n : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ))).toNat : ℚ) / 10) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A309346.P7736663123296265810

/-! ## A309346.P8655141699431786941

`lt[0, A172398(A028310(n))]`
-/

namespace A309346.P8655141699431786941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172398 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A309346.P8655141699431786941

/-! ## A309346.P11508878056513110314

`comp[record[A309102(A286589(n))]]`
-/

namespace A309346.P11508878056513110314
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309102 (A286589 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A309346.P11508878056513110314

/-! ## A309346.P3260366562805383466

`comp[eq[0, A172398(A065033(2*n))]]`
-/

namespace A309346.P3260366562805383466
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172398 (A065033 (2 * n)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A309346.P3260366562805383466

/-! ## A309346.P15995699434302979330

`comp[eq[0, A172398(A123108(2*n))]]`
-/

namespace A309346.P15995699434302979330
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172398 (A123108 (2 * n)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A309346.P15995699434302979330

/-! ## A309346.P12605929512407238783

`eq[0, A008683((A172398(n+1)+3)!)]+1`
-/

namespace A309346.P12605929512407238783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (Nat.factorial (A172398 (n + 1) + 3).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A309346.P12605929512407238783

/-! ## A309346.P5547799091020811593

`eq[0, val(A000040(A172398(n+1)+1), 2)]+1`
-/

namespace A309346.P5547799091020811593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000040 (A172398 (n + 1) + 1).toNat).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A309346.P5547799091020811593

/-!
# A309347: Sums of two refactorable numbers whose difference is refactorable.

The programs for A309347, there is no canonical definition to state claims against.
-/

/-! ## A309347.P9998041626072950730

`comp[A308065(1+n)]`
-/

namespace A309347.P9998041626072950730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308065 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A309347.P9998041626072950730

/-!
# A309348: Sums of two refactorable numbers whose product is refactorable.

The programs for A309348, there is no canonical definition to state claims against.
-/

/-! ## A309348.P5472427723975313809

`∪[A087004(n+1), A309349(n+1)]`
-/

namespace A309348.P5472427723975313809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309349 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A309348.P5472427723975313809

/-! ## A309348.P4076349843550411026

`∪[A192858(n+1), A309349(n+1)]`
-/

namespace A309348.P4076349843550411026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192858 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309349 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A309348.P4076349843550411026

/-! ## A309348.P13877932050394887494

`∪[A309349(n+1), A309350(n+1)]`
-/

namespace A309348.P13877932050394887494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309350 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A309348.P13877932050394887494

/-! ## A309348.P306025006607440052

`∪[A309349(n+1), A351447(n+1)]`
-/

namespace A309348.P306025006607440052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351447 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A309348.P306025006607440052

/-! ## A309348.P581069887522329369

`∪[A309349(n+1), A354770(n+1)]`
-/

namespace A309348.P581069887522329369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354770 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A309348.P581069887522329369

/-! ## A309348.P2301259083404084203

`∪[A309349(n+1), A087004(A005408(n))]`
-/

namespace A309348.P2301259083404084203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087004 (A005408 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A309348.P2301259083404084203

/-!
# A309349: Sums of two distinct refactorable numbers whose product is refactorable.

The programs for A309349, there is no canonical definition to state claims against.
-/

/-! ## A309349.P11944685920178420986

`A309348(comp[A192458(n)²])`
-/

namespace A309349.P11944685920178420986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192458 n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309348 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A309349.P11944685920178420986

/-! ## A309349.P2096885856305266888

`∩[A063992(n+1), A309348(n+1)]`
-/

namespace A309349.P2096885856305266888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063992 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309348 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309349.P2096885856305266888

/-! ## A309349.P15049053857794891111

`∩[A308421(n+1), A309348(n+1)]`
-/

namespace A309349.P15049053857794891111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308421 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309348 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309349.P15049053857794891111

/-! ## A309349.P3650576147791789074

`∩[A103202(n+1), A309348(n+1)]`
-/

namespace A309349.P3650576147791789074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103202 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309348 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309349.P3650576147791789074

/-! ## A309349.P7975028338783960525

`A309348(A090110(n+2))`
-/

namespace A309349.P7975028338783960525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309348 (A090110 (n + 2)).toNat

end

end A309349.P7975028338783960525

/-!
# A309351: Sums of two distinct refactorable numbers whose product and difference are refactorable.

The programs for A309351, there is no canonical definition to state claims against.
-/

/-! ## A309351.P14793596028461311450

`∩[A309349(n+1), A309350(n+1)]`
-/

namespace A309351.P14793596028461311450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309350 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309351.P14793596028461311450

/-! ## A309351.P5783672409938910276

`A309350(A249157(n+2)+1)`
-/

namespace A309351.P5783672409938910276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309350 (A249157 (n + 2) + 1).toNat

end

end A309351.P5783672409938910276

/-! ## A309351.P12702564417793705451

`A309350(A002998(n)+2)`
-/

namespace A309351.P12702564417793705451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309350 (A002998 n + 2).toNat

end

end A309351.P12702564417793705451

/-! ## A309351.P10849001657804650332

`∩[A174681(n+1), A309350(n+1)]`
-/

namespace A309351.P10849001657804650332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174681 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309350 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309351.P10849001657804650332

/-! ## A309351.P2137308540513808341

`∩[A184427(n+1), A309350(n+1)]`
-/

namespace A309351.P2137308540513808341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184427 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309350 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309351.P2137308540513808341

/-!
# A309352: Number of free trees of n vertices whose automorphisms are a 2-group.

The programs for A309352, there is no canonical definition to state claims against.
-/

/-! ## A309352.P5491748428528422678

`A102800(ceil(A000740(n+1)/20))`
-/

namespace A309352.P5491748428528422678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102800 ⌈(A000740 (n + 1) : ℚ) / 20⌉.toNat

end

end A309352.P5491748428528422678

/-! ## A309352.P15616185150867174680

`ceil(A319765(n)/A351062(n+1))`
-/

namespace A309352.P15616185150867174680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A319765 n : ℚ) / (A351062 (n + 1) : ℚ)⌉

end

end A309352.P15616185150867174680

/-!
# A309353: Let d(1), d(2), ..., d(q) be the q divisors of a number m. The sequence lists the numbers m such that {phi(d(1)), phi(d(2)), ..., phi(d(q))} is the set of the divisors of a number k, where phi is the Euler totient function.

The programs for A309353, there is no canonical definition to state claims against.
-/

/-! ## A309353.P4385470736276008631

`∩[A003401(n+1), A260653(n+1)]`
-/

namespace A309353.P4385470736276008631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260653 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309353.P4385470736276008631

/-! ## A309353.P11619513259115594215

`∩[A003401(n+1), A336506(n+1)]`
-/

namespace A309353.P11619513259115594215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336506 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309353.P11619513259115594215

/-! ## A309353.P18008739251580975179

`filter[A260653(n+1), A336477(#)]`
-/

namespace A309353.P18008739251580975179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A309353.P18008739251580975179

/-! ## A309353.P11235120682456476084

`filter[A336506(n+1), A336477(#)]`
-/

namespace A309353.P11235120682456476084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336506 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A309353.P11235120682456476084

/-! ## A309353.P6223777009044102582

`filter[A336504(n+1), A336477(#)]`
-/

namespace A309353.P6223777009044102582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336504 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336477 (f1 j).toNat = 1) n)

end

end A309353.P6223777009044102582

/-! ## A309353.P1754266913979900016

`∩[A003401(n+1), A336504(n+1)]`
-/

namespace A309353.P1754266913979900016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336504 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309353.P1754266913979900016

/-!
# A309354: Primes of the form p+q+r where p < q < r = p+6 are consecutive primes.

The programs for A309354, there is no canonical definition to state claims against.
-/

/-! ## A309354.P2164110786615916746

`∪[A376013(n+1), A377406(n+1)]`
-/

namespace A309354.P2164110786615916746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376013 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377406 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A309354.P2164110786615916746

/-! ## A309354.P8356745454042192596

`p?[A026284(A031131(n+1))*A034961(n+1)]`
-/

namespace A309354.P8356745454042192596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026284 (A031131 (n + 1)).toNat * A034961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A309354.P8356745454042192596

/-! ## A309354.P11151415481899310887

`A007310(A290130(n+1)+2)`
-/

namespace A309354.P11151415481899310887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (A290130 (n + 1) + 2).toNat

end

end A309354.P11151415481899310887

/-! ## A309354.P13084803769132955077

`2*A032766(A290130(n+1)+2)-1`
-/

namespace A309354.P13084803769132955077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032766 (A290130 (n + 1) + 2).toNat - 1

end

end A309354.P13084803769132955077

/-! ## A309354.P8433754535901117997

`A151800(A016789(A290130(n+1)))`
-/

namespace A309354.P8433754535901117997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A016789 (A290130 (n + 1)).toNat).toNat

end

end A309354.P8433754535901117997

/-!
# A309355: Even numbers k such that k! is divisible by k*(k+1)/2.

The programs for A309355, the canonical program `A309355.P9345418795961828822` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309355 has offset 1).

The definition of A309355 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071904, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A309355.P9345418795961828822

`A071904(n+1)-1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A309355

/-- `A071904(n+1)-1` -/
def P9345418795961828822.Spec : Prop :=
  ∀ n, P9345418795961828822.a n = A309355 (n + 1)

theorem P9345418795961828822.correct : P9345418795961828822.Spec := by
  intro n
  simp only [A309355, Nat.add_sub_cancel]

end A309355

/-! ## A309355.P10937228830612708495

`∑[A067970(1+n)]`
-/

namespace A309355.P10937228830612708495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067970 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A309355.P10937228830612708495

namespace A309355

/-- `∑[A067970(1+n)]` -/
def P10937228830612708495.Spec : Prop :=
  ∀ n, P10937228830612708495.a n = A309355 (n + 1)

end A309355

/-! ## A309355.P16559365145475933244

`comp[n-A370482(n)]`
-/

namespace A309355.P16559365145475933244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A370482 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A309355.P16559365145475933244

namespace A309355

/-- `comp[n-A370482(n)]` -/
def P16559365145475933244.Spec : Prop :=
  ∀ n, (P16559365145475933244.a n : ℤ) = A309355 (n + 1)

end A309355

/-! ## A309355.P5058507258403279269

`A007921(1+n)+1`
-/

namespace A309355.P5058507258403279269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007921 (1 + n) + 1

end

end A309355.P5058507258403279269

namespace A309355

/-- `A007921(1+n)+1` -/
def P5058507258403279269.Spec : Prop :=
  ∀ n, P5058507258403279269.a n = A309355 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5058507258403279269.correct : P5058507258403279269.Spec := by
  intro n
  simp only [A309355, Nat.add_sub_cancel, A309355.P5058507258403279269.a, A309355.P9345418795961828822.a, A007921, A007921.P16764861685057926871.f1, A007921.P16764861685057926871.f2, A007921.P16764861685057926871.a, A071904, A071904.P5856362877947548596.a, A325937, A325937.P7515168000438611485.a, A048272, A048272.P6639145440777643207.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A183063, A183063.P14549643650991336837.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A309355

/-! ## A309355.P10500704563854555514

`A146538(n+1)+2`
-/

namespace A309355.P10500704563854555514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146538 (n + 1) + 2

end

end A309355.P10500704563854555514

namespace A309355

/-- `A146538(n+1)+2` -/
def P10500704563854555514.Spec : Prop :=
  ∀ n, P10500704563854555514.a n = A309355 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10500704563854555514.correct : P10500704563854555514.Spec := by
  intro n
  simp only [A309355, Nat.add_sub_cancel, A309355.P10500704563854555514.a, A309355.P9345418795961828822.a, A071904, A071904.P5856362877947548596.a, A146538, A146538.P12198701133024198961.a, A007921, A007921.P16764861685057926871.f1, A007921.P16764861685057926871.f2, A007921.P16764861685057926871.a, A325937, A325937.P7515168000438611485.a, A048272, A048272.P6639145440777643207.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A309355

/-! ## A309355.P2216610038660184007

`eq[1, A107393(n+1)]`
-/

namespace A309355.P2216610038660184007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A309355.P2216610038660184007

namespace A309355

/-- `eq[1, A107393(n+1)]` -/
def P2216610038660184007.Spec : Prop :=
  ∀ n, (P2216610038660184007.a n : ℤ) = A309355 (n + 1)

end A309355

/-! ## A309355.P8329485475413725097

`eq[1, A107393(n)]-1`
-/

namespace A309355.P8329485475413725097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A309355.P8329485475413725097

namespace A309355

/-- `eq[1, A107393(n)]-1` -/
def P8329485475413725097.Spec : Prop :=
  ∀ n, P8329485475413725097.a n = A309355 (n + 1)

end A309355

/-! ## A309355.P9070816929017111325

`lt[1, A325937(n+1)]`
-/

namespace A309355.P9070816929017111325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325937 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A309355.P9070816929017111325

namespace A309355

/-- `lt[1, A325937(n+1)]` -/
def P9070816929017111325.Spec : Prop :=
  ∀ n, (P9070816929017111325.a n : ℤ) = A309355 (n + 1)

end A309355

/-! ## A309355.P6653446083141310611

`lt[1, A325960(n+1)]`
-/

namespace A309355.P6653446083141310611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325960 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A309355.P6653446083141310611

namespace A309355

/-- `lt[1, A325960(n+1)]` -/
def P6653446083141310611.Spec : Prop :=
  ∀ n, (P6653446083141310611.a n : ℤ) = A309355 (n + 1)

end A309355

/-! ## A309355.P13410935093439704215

`2*lt[1, A340101(n)]`
-/

namespace A309355.P13410935093439704215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340101 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A309355.P13410935093439704215

namespace A309355

/-- `2*lt[1, A340101(n)]` -/
def P13410935093439704215.Spec : Prop :=
  ∀ n, (P13410935093439704215.a n : ℤ) = A309355 (n + 1)

end A309355

/-! ## A309355.P1322199716404770829

`2*lt[1, A352063(n)]`
-/

namespace A309355.P1322199716404770829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352063 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A309355.P1322199716404770829

namespace A309355

/-- `2*lt[1, A352063(n)]` -/
def P1322199716404770829.Spec : Prop :=
  ∀ n, (P1322199716404770829.a n : ℤ) = A309355 (n + 1)

end A309355

/-! ## A309355.P18110356704523532181

`∑[2*A196274(n+1)]`
-/

namespace A309355.P18110356704523532181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A196274 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A309355.P18110356704523532181

namespace A309355

/-- `∑[2*A196274(n+1)]` -/
def P18110356704523532181.Spec : Prop :=
  ∀ n, P18110356704523532181.a n = A309355 (n + 1)

end A309355

/-! ## A309355.P12383869750363695946

`2*(A153238(n+1)+1)`
-/

namespace A309355.P12383869750363695946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A153238 (n + 1) + 1)

end

end A309355.P12383869750363695946

namespace A309355

/-- `2*(A153238(n+1)+1)` -/
def P12383869750363695946.Spec : Prop :=
  ∀ n, P12383869750363695946.a n = A309355 (n + 1)

end A309355

/-! ## A309355.P13098500730772302187

`2*(A053726(n+1)-1)`
-/

namespace A309355.P13098500730772302187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A053726 (n + 1) - 1)

end

end A309355.P13098500730772302187

namespace A309355

/-- `2*(A053726(n+1)-1)` -/
def P13098500730772302187.Spec : Prop :=
  ∀ n, P13098500730772302187.a n = A309355 (n + 1)

end A309355

/-! ## A309355.P14376129976221299299

`2*(A153052(n+1)+2)`
-/

namespace A309355.P14376129976221299299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A153052 (n + 1) + 2)

end

end A309355.P14376129976221299299

namespace A309355

/-- `2*(A153052(n+1)+2)` -/
def P14376129976221299299.Spec : Prop :=
  ∀ n, P14376129976221299299.a n = A309355 (n + 1)

end A309355

/-! ## A309355.P3410997838420879763

`2*(A153053(n+1)+3)`
-/

namespace A309355.P3410997838420879763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A153053 (n + 1) + 3)

end

end A309355.P3410997838420879763

namespace A309355

/-- `2*(A153053(n+1)+3)` -/
def P3410997838420879763.Spec : Prop :=
  ∀ n, P3410997838420879763.a n = A309355 (n + 1)

end A309355

/-! ## A309355.P10232749698279039827

`2*(A155723(n+1)+4)`
-/

namespace A309355.P10232749698279039827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A155723 (n + 1) + 4)

end

end A309355.P10232749698279039827

namespace A309355

/-- `2*(A155723(n+1)+4)` -/
def P10232749698279039827.Spec : Prop :=
  ∀ n, P10232749698279039827.a n = A309355 (n + 1)

end A309355

/-! ## A309355.P1681444124868577172

`2*lt[1, A001222(2*n+1)]`
-/

namespace A309355.P1681444124868577172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A309355.P1681444124868577172

namespace A309355

/-- `2*lt[1, A001222(2*n+1)]` -/
def P1681444124868577172.Spec : Prop :=
  ∀ n, (P1681444124868577172.a n : ℤ) = A309355 (n + 1)

end A309355

/-! ## A309355.P8940391174600484406

`2*lt[2, A000005(2*n+1)]`
-/

namespace A309355.P8940391174600484406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A309355.P8940391174600484406

namespace A309355

/-- `2*lt[2, A000005(2*n+1)]` -/
def P8940391174600484406.Spec : Prop :=
  ∀ n, (P8940391174600484406.a n : ℤ) = A309355 (n + 1)

end A309355

/-! ## A309355.P16919033182874787655

`2*(A008508(n+1)+n+1)`
-/

namespace A309355.P16919033182874787655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008508 (n + 1) + (n + 1 : ℤ))

end

end A309355.P16919033182874787655

namespace A309355

/-- `2*(A008508(n+1)+n+1)` -/
def P16919033182874787655.Spec : Prop :=
  ∀ n, P16919033182874787655.a n = A309355 (n + 1)

end A309355

/-! ## A309355.P8881066879109900796

`2*lt[1, ∑{e}[2*n+1, #]]`
-/

namespace A309355.P8881066879109900796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A309355.P8881066879109900796

namespace A309355

/-- `2*lt[1, ∑{e}[2*n+1, #]]` -/
def P8881066879109900796.Spec : Prop :=
  ∀ n, (P8881066879109900796.a n : ℤ) = A309355 (n + 1)

end A309355

/-!
# A309356: MM-numbers of labeled simple covering graphs.

The programs for A309356, there is no canonical definition to state claims against.
-/

/-! ## A309356.P9966903915610637900

`record[A000026(A339113(n+1))]`
-/

namespace A309356.P9966903915610637900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000026 (A339113 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309356.P9966903915610637900

/-! ## A309356.P17240971054906959242

`filter[A339113(n+1), A003557(#)]`
-/

namespace A309356.P17240971054906959242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A003557 (f1 j).toNat = 1) n)

end

end A309356.P17240971054906959242

/-! ## A309356.P2307392477715519440

`filter[A339113(n+1), A008966(#)]`
-/

namespace A309356.P2307392477715519440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A309356.P2307392477715519440

/-! ## A309356.P10168742448438543113

`filter[A339113(1+n), A132350(#)]`
-/

namespace A309356.P10168742448438543113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339113 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A132350 (f1 j).toNat = 1) n)

end

end A309356.P10168742448438543113

/-! ## A309356.P15250364330871655778

`filter[A339113(n+1), A181183(#)]`
-/

namespace A309356.P15250364330871655778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A181183 (f1 j).toNat = 1) n)

end

end A309356.P15250364330871655778

/-! ## A309356.P8130307849976513066

`filter[A339113(n+1), A295316(#)]`
-/

namespace A309356.P8130307849976513066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295316 (f1 j).toNat = 1) n)

end

end A309356.P8130307849976513066

/-! ## A309356.P16658538901086481367

`filter[A339113(n+1), A297086(#)]`
-/

namespace A309356.P16658538901086481367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A297086 (f1 j).toNat = 1) n)

end

end A309356.P16658538901086481367

/-! ## A309356.P12152912483807507933

`filter[A339113(n+1), A307421(#)]`
-/

namespace A309356.P12152912483807507933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A307421 (f1 j).toNat = 1) n)

end

end A309356.P12152912483807507933

/-! ## A309356.P412314019825298670

`filter[A339113(n+1), A323154(#)]`
-/

namespace A309356.P412314019825298670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323154 (f1 j).toNat = 1) n)

end

end A309356.P412314019825298670

/-! ## A309356.P9879819183640771984

`filter[A339113(n+1), A323239(#)]`
-/

namespace A309356.P9879819183640771984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323239 (f1 j).toNat = 1) n)

end

end A309356.P9879819183640771984

/-!
# A309358: Numbers k such that 10^k + 1 is a semiprime.

The programs for A309358, there is no canonical definition to state claims against.
-/

/-! ## A309358.P65190950302877703

`eq[2, A119704(n)]`
-/

namespace A309358.P65190950302877703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119704 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A309358.P65190950302877703

/-! ## A309358.P522489058682902852

`eq[4, A344897(n)]`
-/

namespace A309358.P522489058682902852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344897 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A309358.P522489058682902852

/-! ## A309358.P14788853630760711697

`eq[2, A057934(n+1)]+1`
-/

namespace A309358.P14788853630760711697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057934 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A309358.P14788853630760711697

/-! ## A309358.P16498111840022732856

`eq[2, A057934(A028310(n))]`
-/

namespace A309358.P16498111840022732856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057934 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A309358.P16498111840022732856

/-! ## A309358.P13632746558290135073

`A020725(eq[2, A057934(n+1)])`
-/

namespace A309358.P13632746558290135073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057934 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A309358.P13632746558290135073

/-!
# A309359: Median of the primes p with 2^(n-1) < p < 2^n.

The programs for A309359, there is no canonical definition to state claims against.
-/

/-! ## A309359.P12070827038684763332

`A011585(A219107((n+1)²))+6*2^n`
-/

namespace A309359.P12070827038684763332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011585 (A219107 ((n + 1) ^ 2)).toNat + (6 * 2 ^ n : ℤ)

end

end A309359.P12070827038684763332

/-! ## A309359.P609186149408677217

`A052955(2*n+3)+A035179(A005867(n))`
-/

namespace A309359.P609186149408677217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (2 * n + 3) + A035179 (A005867 n).toNat

end

end A309359.P609186149408677217

/-! ## A309359.P1160840718720240126

`A052955(2*n+3)+A002324(A299926(n+1))`
-/

namespace A309359.P1160840718720240126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (2 * n + 3) + A002324 (A299926 (n + 1)).toNat

end

end A309359.P1160840718720240126

/-!
# A309360: Numbers n such that the number of interior intersection points A091908(n) of the n-intersected triangle decreases when the subdivision of the triangle is refined from n-1 to n cutting line segments.

The programs for A309360, there is no canonical definition to state claims against.
-/

/-! ## A309360.P16863971468670841307

`lt[A091908(n+1), A091908(A028310(n))]`
-/

namespace A309360.P16863971468670841307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A309360.P16863971468670841307

/-! ## A309360.P15638559997317474559

`lt[A091908(n+1), A091908(A093178(n))]`
-/

namespace A309360.P15638559997317474559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (A093178 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A309360.P15638559997317474559

/-! ## A309360.P17168260384011832128

`lt[A331782(n+1), A331782(A028310(n))]`
-/

namespace A309360.P17168260384011832128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331782 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331782 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A309360.P17168260384011832128

/-! ## A309360.P4050480404645053249

`lt[A331782(n+1), A331782(A093178(n))]`
-/

namespace A309360.P4050480404645053249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331782 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331782 (A093178 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A309360.P4050480404645053249

/-! ## A309360.P12984749817823387030

`A004442(lt[A091908(n+2), A091908(n+1)])`
-/

namespace A309360.P12984749817823387030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A309360.P12984749817823387030

/-!
# A309361: Numbers n such that the number of interior intersection points A091908(n) of the n-intersected triangle increases exactly by 1 when the subdivision of the triangle is refined from n-1 to n cutting line segments.

The programs for A309361, there is no canonical definition to state claims against.
-/

/-! ## A309361.P12195816914804346195

`eq[1, Δ[A091908(n+1)]]+1`
-/

namespace A309361.P12195816914804346195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A309361.P12195816914804346195

/-! ## A309361.P10845943050897208462

`A004442(eq[1, Δ[A091908(n+1)]])`
-/

namespace A309361.P10845943050897208462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A309361.P10845943050897208462

/-! ## A309361.P6530223265996800724

`record[A004442(n)/Δ[A091908(n+1)]]`
-/

namespace A309361.P6530223265996800724
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004442 n : ℚ) / (f2 (n + 1) - f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309361.P6530223265996800724

/-! ## A309361.P6872609725062279943

`record[A193356(n+1)/Δ[A091908(n+1)]]`
-/

namespace A309361.P6872609725062279943
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193356 (n + 1) : ℚ) / (f2 (n + 1) - f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309361.P6872609725062279943

/-! ## A309361.P74126075072888025

`record[(n+1)/(A091908(n+2)-A091908(n+1))]`
-/

namespace A309361.P74126075072888025
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A091908 (n + 2) - A091908 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309361.P74126075072888025

/-! ## A309361.P16549102700099460208

`eq[A091908(A028310(n))+1, A091908(n+1)]`
-/

namespace A309361.P16549102700099460208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (A028310 n).toNat + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A309361.P16549102700099460208

/-! ## A309361.P3637209995803123983

`eq[A091908(A004442(n)+1)+1, A091908(n+1)]`
-/

namespace A309361.P3637209995803123983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (A004442 n + 1).toNat + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091908 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A309361.P3637209995803123983

/-!
# A309362: Positions of 0's in A326764 (interpreted as a flat sequence).

The programs for A309362, there is no canonical definition to state claims against.
-/

/-! ## A309362.P10815814545616382970

`eq[0, A326764(n)]`
-/

namespace A309362.P10815814545616382970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326764 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A309362.P10815814545616382970

/-! ## A309362.P13842319761860640012

`record[(n+1)*(1-A326764(n+1))]`
-/

namespace A309362.P13842319761860640012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (1 - A326764 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309362.P13842319761860640012

/-! ## A309362.P18119975596395072683

`record[n-A275895(n)*A326764(n)]`
-/

namespace A309362.P18119975596395072683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A275895 n * A326764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309362.P18119975596395072683

/-! ## A309362.P17750296744264973818

`record[n-A000201(n+1)*A326764(n)]`
-/

namespace A309362.P17750296744264973818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A000201 (n + 1) * A326764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309362.P17750296744264973818

/-! ## A309362.P3041347786281754697

`record[n-A001950(n+1)*A326764(n)]`
-/

namespace A309362.P3041347786281754697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A001950 (n + 1) * A326764 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309362.P3041347786281754697

/-! ## A309362.P12029657292568642299

`record[n-A326764(n)*A326766(n)]`
-/

namespace A309362.P12029657292568642299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A326764 n * A326766 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309362.P12029657292568642299

/-!
# A309363: Van Eck's sequence (cf. A181391), but outputting 2 for a new number, not 0.

The programs for A309363, there is no canonical definition to state claims against.
-/

/-! ## A309363.P10454894449330392857

`A328294(round(acot(n)+n))%A175041(n)`
-/

namespace A309363.P10454894449330392857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328294 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat) (A175041 n)

end

end A309363.P10454894449330392857

/-! ## A309363.P8877111505668017068

`A328294(A233583(n+1))%A175041(n)`
-/

namespace A309363.P8877111505668017068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328294 (A233583 (n + 1)).toNat) (A175041 n)

end

end A309363.P8877111505668017068

/-! ## A309363.P11183012355976568590

`A160383(60*n²)`
-/

namespace A309363.P11183012355976568590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160383 (60 * n ^ 2)

end

end A309363.P11183012355976568590

/-! ## A309363.P2699882142269974525

`∑{p}[A022571(n), A051731(#)]`
-/

namespace A309363.P2699882142269974525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022571 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A051731 p

end

end A309363.P2699882142269974525

/-! ## A309363.P8431328864442086473

`A031346(A125050(n+1)+A000118(n+1))`
-/

namespace A309363.P8431328864442086473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 (A125050 (n + 1) + A000118 (n + 1)).toNat

end

end A309363.P8431328864442086473

/-!
# A309365: The number of primes between two consecutive lucky numbers, bounds excluded.

The programs for A309365, there is no canonical definition to state claims against.
-/

/-! ## A309365.P3509718330573887444

`A022307(A196020(n+2)%A097371(n+1))`
-/

namespace A309365.P3509718330573887444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022307 (Int.tmod (A196020 (n + 2)) (A097371 (n + 1))).toNat

end

end A309365.P3509718330573887444

/-! ## A309365.P10100830995254651909

`A245714(A362079(3*n+2)+A175969(n+1))`
-/

namespace A309365.P10100830995254651909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245714 (A362079 (3 * n + 2) + A175969 (n + 1)).toNat

end

end A309365.P10100830995254651909

/-! ## A309365.P3728686427580401117

`A158971(A211006(n+1)+1)`
-/

namespace A309365.P3728686427580401117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158971 (A211006 (n + 1) + 1).toNat

end

end A309365.P3728686427580401117

/-! ## A309365.P8963343233146441240

`A172250(A172249(n)+A028240(n))`
-/

namespace A309365.P8963343233146441240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172250 (A172249 n + A028240 n).toNat

end

end A309365.P8963343233146441240

/-! ## A309365.P13217534029432326223

`A124765(∑{#}[A288580(n), #]²)`
-/

namespace A309365.P13217534029432326223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288580 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124765 ((∑ k ∈ Finset.range (f1 n + 1).toNat, k) ^ 2)

end

end A309365.P13217534029432326223

/-!
# A309367: The number of lucky numbers between two consecutive primes, bounds excluded.

The programs for A309367, there is no canonical definition to state claims against.
-/

/-! ## A309367.P8162145877531350928

`A052509(A018058(n))%A285189(A001223(n+1))`
-/

namespace A309367.P8162145877531350928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A052509 (A018058 n).toNat) (A285189 (A001223 (n + 1)).toNat)

end

end A309367.P8162145877531350928

/-! ## A309367.P7344751944048727945

`A180074(A121805(n+1))%A001222(A089557(n+1))`
-/

namespace A309367.P7344751944048727945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A180074 (A121805 (n + 1)).toNat) (A001222 (A089557 (n + 1)).toNat)

end

end A309367.P7344751944048727945

/-! ## A309367.P8634014464908699827

`A125005(A312607(n)+1)`
-/

namespace A309367.P8634014464908699827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125005 (A312607 n + 1).toNat

end

end A309367.P8634014464908699827

/-! ## A309367.P13724136095149848905

`val(A351583(A351596(n+3)), 3)`
-/

namespace A309367.P13724136095149848905
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A351583 (A351596 (n + 3)).toNat).toNat 3

end

end A309367.P13724136095149848905

/-! ## A309367.P5044279185691688078

`A316864(A332816(n+1)+A161712(n))`
-/

namespace A309367.P5044279185691688078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316864 (A332816 (n + 1) + A161712 n).toNat

end

end A309367.P5044279185691688078

/-!
# A309368: a(n) = Sum_{d|n} prime(n/d)^d.

The programs for A309368, the canonical program `A309368.P4501545708741556862` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309368 has offset 1).

The definition of A309368 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, A000040((n+1)/#)^#]` (program `A309368.P4501545708741556862`, by `A309368.P4501545708741556862.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A309368.P4501545708741556862

`∑{d}[n+1, A000040((n+1)/#)^#]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A309368

/-- `∑{d}[n+1, A000040((n+1)/#)^#]` -/
def P4501545708741556862.Spec : Prop :=
  ∀ n, P4501545708741556862.a n = A309368 (n + 1)

theorem P4501545708741556862.correct : P4501545708741556862.Spec := by
  intro n
  simp only [A309368, Nat.add_sub_cancel]

end A309368

/-! ## A309368.P13727662573892995140

`∑{d}[n+1, root(A000040(#), #/(n+1))]`
-/

namespace A309368.P13727662573892995140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000040 d : ℝ) ^ (1 / ((d : ℚ) / (n + 1 : ℚ) : ℝ))

end

end A309368.P13727662573892995140

namespace A309368

/-- `∑{d}[n+1, root(A000040(#), #/(n+1))]` -/
def P13727662573892995140.Spec : Prop :=
  ∀ n, P13727662573892995140.a n = (A309368 (n + 1) : ℝ)

end A309368

/-! ## A309368.P10114832437984040459

`∑{d}[n+1, A008578((n+1)/#+1)^#]`
-/

namespace A309368.P10114832437984040459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008578 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) + 1)).toNat ^ d

end

end A309368.P10114832437984040459

namespace A309368

/-- `∑{d}[n+1, A008578((n+1)/#+1)^#]` -/
def P10114832437984040459.Spec : Prop :=
  ∀ n, P10114832437984040459.a n = A309368 (n + 1)

end A309368

/-!
# A309369: a(n) = Sum_{d|n} phi(n/d)^d, where phi = Euler totient function (A000010).

The programs for A309369, the canonical program `A309369.P13434162935675506423` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309369 has offset 1).

The definition of A309369 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, A000010((n+1)/#)^#]` (program `A309369.P13434162935675506423`, by `A309369.P13434162935675506423.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A309369.P13434162935675506423

`∑{d}[n+1, A000010((n+1)/#)^#]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A309369

/-- `∑{d}[n+1, A000010((n+1)/#)^#]` -/
def P13434162935675506423.Spec : Prop :=
  ∀ n, P13434162935675506423.a n = A309369 (n + 1)

theorem P13434162935675506423.correct : P13434162935675506423.Spec := by
  intro n
  simp only [A309369, Nat.add_sub_cancel]

end A309369

/-! ## A309369.P3898144213676050978

`∑{#}[n, A000010((n+1)/gcd(#+1, n+1))^(gcd(#+1, n+1)-1)]`
-/

namespace A309369.P3898144213676050978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A000010 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Nat.gcd (k + 1) (n + 1) : ℚ))).toNat : ℚ) ^ ((Nat.gcd (k + 1) (n + 1) : ℤ) - 1 : ℤ)

end

end A309369.P3898144213676050978

namespace A309369

/-- `∑{#}[n, A000010((n+1)/gcd(#+1, n+1))^(gcd(#+1, n+1)-1)]` -/
def P3898144213676050978.Spec : Prop :=
  ∀ n, P3898144213676050978.a n = (A309369 (n + 1) : ℚ)

end A309369

/-! ## A309369.P16282531909621681289

`∑{d}[n+1, root(A000010(#), #/(n+1))]`
-/

namespace A309369.P16282531909621681289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d : ℝ) ^ (1 / ((d : ℚ) / (n + 1 : ℚ) : ℝ))

end

end A309369.P16282531909621681289

namespace A309369

/-- `∑{d}[n+1, root(A000010(#), #/(n+1))]` -/
def P16282531909621681289.Spec : Prop :=
  ∀ n, P16282531909621681289.a n = (A309369 (n + 1) : ℝ)

end A309369

/-!
# A309371: a(n) = Sum_{k=1..n} k * A088370(n,k).

The programs for A309371, there is no canonical definition to state claims against.
-/

/-! ## A309371.P12271507995938193601

`∑{#}[n-1, (#+1)*A088370(C(n, 2)+#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A309371.P12271507995938193601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1 : ℤ) * A088370 (Nat.choose n 2 + (k + 1))

end

end A309371.P12271507995938193601

/-!
# A309372: a(n) = n^2 - n^3 + n^4.

The programs for A309372, the canonical program `A309372.P14598993035271615198` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309372 has offset 0).

The definition of A309372 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²-n^3+n^4` (program `A309372.P14598993035271615198`, by `A309372.P14598993035271615198.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A309372.P512022512539943308

`n²*((n-1)*n+1)`
-/

namespace A309372.P512022512539943308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * (((n : ℤ) - 1) * (n : ℤ) + 1)

end

end A309372.P512022512539943308

namespace A309372

/-- `n²*((n-1)*n+1)` -/
def P512022512539943308.Spec : Prop :=
  ∀ n, P512022512539943308.a n = A309372 n

/-- Found by the tactic `unfold_ring`. -/
theorem P512022512539943308.correct : P512022512539943308.Spec := by
  intro n
  simp only [A309372, Nat.add_sub_cancel, A309372.P512022512539943308.a, A309372.P14598993035271615198.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A309372

/-! ## A309372.P14598993035271615198

`n²-n^3+n^4`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309372

/-- `n²-n^3+n^4` -/
def P14598993035271615198.Spec : Prop :=
  ∀ n, P14598993035271615198.a n = A309372 n

theorem P14598993035271615198.correct : P14598993035271615198.Spec := by
  intro n
  simp only [A309372]

end A309372

/-! ## A309372.P15211033834480498698

`ogf((x+7x^2+13x^3+3x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A309372.P15211033834480498698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 7, 13, 3] [1, -5, 10, -10, 5, -1] n

end

end A309372.P15211033834480498698

namespace A309372

/-- `ogf((x+7x^2+13x^3+3x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P15211033834480498698.Spec : Prop :=
  ∀ n, P15211033834480498698.a n = A309372 n

/-- Found by the tactic `generating_function`. -/
theorem P15211033834480498698.correct : P15211033834480498698.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A309372, Nat.add_sub_cancel, A309372.P15211033834480498698.a, A309372.P14598993035271615198.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A309372

/-! ## A309372.P18326770097014225285

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=12, a(3)=63, a(4)=208`
-/

namespace A309372.P18326770097014225285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 12, 63, 208] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A309372.P18326770097014225285

namespace A309372

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P18326770097014225285.Spec : Prop :=
  ∀ n, P18326770097014225285.a n = A309372 n

/-- Found by the tactic `recursion_induction`. -/
theorem P18326770097014225285.correct : P18326770097014225285.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A309372, Nat.add_sub_cancel, A309372.P18326770097014225285.a, A309372.P14598993035271615198.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A309372, Nat.add_sub_cancel, A309372.P18326770097014225285.a, A309372.P14598993035271615198.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A309372

/-! ## A309372.P5701929980389405895

`lcm((1-n)²+n, n²)`
-/

namespace A309372.P5701929980389405895
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((1 - (n : ℤ)) ^ 2 + (n : ℤ)) (n ^ 2 : ℤ)

end

end A309372.P5701929980389405895

namespace A309372

/-- `lcm((1-n)²+n, n²)` -/
def P5701929980389405895.Spec : Prop :=
  ∀ n, (P5701929980389405895.a n : ℤ) = A309372 n

end A309372

/-! ## A309372.P15052721463940195170

`n²*or(1, n²-n)`
-/

namespace A309372.P15052721463940195170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * Int.lor 1 ((n ^ 2 : ℤ) - (n : ℤ))

end

end A309372.P15052721463940195170

namespace A309372

/-- `n²*or(1, n²-n)` -/
def P15052721463940195170.Spec : Prop :=
  ∀ n, P15052721463940195170.a n = A309372 n

end A309372

/-! ## A309372.P9620149324545236404

`n²*xor(1, n²-n)`
-/

namespace A309372.P9620149324545236404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * Int.xor 1 ((n ^ 2 : ℤ) - (n : ℤ))

end

end A309372.P9620149324545236404

namespace A309372

/-- `n²*xor(1, n²-n)` -/
def P9620149324545236404.Spec : Prop :=
  ∀ n, P9620149324545236404.a n = A309372 n

end A309372

/-! ## A309372.P5152059038524492028

`(3-∑[a(n-1)-2])*n²` with `a(0)=2`
-/

namespace A309372.P5152059038524492028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 - ∑ j ∈ Finset.range (n + 1), f1 j) * (n ^ 2 : ℤ)

end

end A309372.P5152059038524492028

namespace A309372

/-- `(3-∑[a(n-1)-2])*n²` -/
def P5152059038524492028.Spec : Prop :=
  ∀ n, P5152059038524492028.a n = A309372 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5152059038524492028.correct : P5152059038524492028.Spec := by
  sequence_tactic Tactics.keepers_merged [A309372] [A309372.P5152059038524492028.f1, A309372.P5152059038524492028.a, A309372.P14598993035271615198.a] []

end A309372

/-! ## A309372.P16707465065034560576

`n²*A051890(n)/2`
-/

namespace A309372.P16707465065034560576
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) * A051890 n : ℚ) / 2

end

end A309372.P16707465065034560576

namespace A309372

/-- `n²*A051890(n)/2` -/
def P16707465065034560576.Spec : Prop :=
  ∀ n, P16707465065034560576.a n = (A309372 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16707465065034560576.correct : P16707465065034560576.Spec := by
  intro n
  simp only [A309372, Nat.add_sub_cancel, A309372.P16707465065034560576.a, A309372.P14598993035271615198.a, A051890, A051890.P17202989188408252135.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A309372

/-! ## A309372.P9486868681493105845

`2*A101378(n)/(n+1)`
-/

namespace A309372.P9486868681493105845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A101378 n : ℚ) / (n + 1 : ℚ)

end

end A309372.P9486868681493105845

namespace A309372

/-- `2*A101378(n)/(n+1)` -/
def P9486868681493105845.Spec : Prop :=
  ∀ n, P9486868681493105845.a n = (A309372 n : ℚ)

end A309372

/-! ## A309372.P15764058349800106015

`n*A091940(n+1)/(n+1)`
-/

namespace A309372.P15764058349800106015
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A091940 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A309372.P15764058349800106015

namespace A309372

/-- `n*A091940(n+1)/(n+1)` -/
def P15764058349800106015.Spec : Prop :=
  ∀ n, P15764058349800106015.a n = (A309372 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15764058349800106015.correct : P15764058349800106015.Spec := by
  intro n
  simp only [A309372, Nat.add_sub_cancel, A309372.P15764058349800106015.a, A309372.P14598993035271615198.a, A091940, A091940.P5886628268545826088.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A309372

/-! ## A309372.P4602866040083854209

`A060888(n)%A053699(n)`
-/

namespace A309372.P4602866040083854209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060888 n) (A053699 n)

end

end A309372.P4602866040083854209

namespace A309372

/-- `A060888(n)%A053699(n)` -/
def P4602866040083854209.Spec : Prop :=
  ∀ n, P4602866040083854209.a n = A309372 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4602866040083854209.correct : P4602866040083854209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309372] [A309372.P4602866040083854209.a, A309372.P14598993035271615198.a] [A053699, A053699.P12401549741545410249.a, A060888, A060888.P13267519967057820847.a]

end A309372

/-! ## A309372.P12046368833721185284

`A059830(n)%A060883(n)`
-/

namespace A309372.P12046368833721185284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A059830 n) (A060883 n)

end

end A309372.P12046368833721185284

namespace A309372

/-- `A059830(n)%A060883(n)` -/
def P12046368833721185284.Spec : Prop :=
  ∀ n, P12046368833721185284.a n = A309372 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12046368833721185284.correct : P12046368833721185284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309372] [A309372.P12046368833721185284.a, A309372.P14598993035271615198.a] [A059830, A059830.P6751440411654911174.a, A060883, A060883.P9775535391316657163.a]

end A309372

/-! ## A309372.P1541881475151211728

`A152031(n)%A082044(n)`
-/

namespace A309372.P1541881475151211728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152031 n) (A082044 n)

end

end A309372.P1541881475151211728

namespace A309372

/-- `A152031(n)%A082044(n)` -/
def P1541881475151211728.Spec : Prop :=
  ∀ n, P1541881475151211728.a n = A309372 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1541881475151211728.correct : P1541881475151211728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A309372] [A309372.P1541881475151211728.a, A309372.P14598993035271615198.a] [A082044, A082044.P12148917754316249360.a, A152031, A152031.P4813536305443447541.a]

end A309372

/-! ## A309372.P8375196492144097398

`A271208(n)%A059826(n)`
-/

namespace A309372.P8375196492144097398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A271208 n) (A059826 n)

end

end A309372.P8375196492144097398

namespace A309372

/-- `A271208(n)%A059826(n)` -/
def P8375196492144097398.Spec : Prop :=
  ∀ n, P8375196492144097398.a n = A309372 n

end A309372

/-! ## A309372.P12383005633475673456

`A060891(n)%A128091(n+1)`
-/

namespace A309372.P12383005633475673456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060891 n) (A128091 (n + 1))

end

end A309372.P12383005633475673456

namespace A309372

/-- `A060891(n)%A128091(n+1)` -/
def P12383005633475673456.Spec : Prop :=
  ∀ n, P12383005633475673456.a n = A309372 n

end A309372

/-! ## A309372.P7194679682487414718

`∑{#}[n-1, n*(#*2*n+1)]`
-/

namespace A309372.P7194679682487414718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, n * (k * (2 * n) + 1)

end

end A309372.P7194679682487414718

namespace A309372

/-- `∑{#}[n-1, n*(#*2*n+1)]` -/
def P7194679682487414718.Spec : Prop :=
  ∀ n, (P7194679682487414718.a n : ℤ) = A309372 n

end A309372

/-! ## A309372.P12216130764146811375

`(fp[sqrt(n)]-n)*n²`
-/

namespace A309372.P12216130764146811375
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℤ) - (n : ℤ)) * (n ^ 2 : ℤ)

end

end A309372.P12216130764146811375

namespace A309372

/-- `(fp[sqrt(n)]-n)*n²` -/
def P12216130764146811375.Spec : Prop :=
  ∀ n, P12216130764146811375.a n = A309372 n

end A309372

/-!
# A309373: a(n) is the smallest divisor of F(n+1) not already in the sequence (where F denotes the Fibonacci numbers A000045).

The programs for A309373, there is no canonical definition to state claims against.
-/

/-! ## A309373.P7463143535561961686

`Δ[∑[A131401(n+1)]%A095223(n)]`
-/

namespace A309373.P7463143535561961686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131401 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f2 j) (A095223 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309373.P7463143535561961686

/-! ## A309373.P9645037410852294419

`A131401(n+2)+A000035(A000079(n))`
-/

namespace A309373.P9645037410852294419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131401 (n + 2) + A000035 (A000079 n).toNat

end

end A309373.P9645037410852294419

/-! ## A309373.P5289307120256563556

`A131401(n+2)-A163805(A273972(n))`
-/

namespace A309373.P5289307120256563556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131401 (n + 2) - A163805 (A273972 n).toNat

end

end A309373.P5289307120256563556

/-! ## A309373.P10829741581470785492

`A131401(n+2)+A010051(A209971(n+1))`
-/

namespace A309373.P10829741581470785492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131401 (n + 2) + A010051 (A209971 (n + 1)).toNat

end

end A309373.P10829741581470785492

/-! ## A309373.P3275356436100280367

`A131401(n+2)-A163805(A299289(3*n))`
-/

namespace A309373.P3275356436100280367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131401 (n + 2) - A163805 (A299289 (3 * n)).toNat

end

end A309373.P3275356436100280367

/-!
# A309375: Unlucky palindromic primes.

The programs for A309375, there is no canonical definition to state claims against.
-/

/-! ## A309375.P17638111317058122176

`∩[A002113(n+1), A166744(n+1)]`
-/

namespace A309375.P17638111317058122176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309375.P17638111317058122176

/-! ## A309375.P14325040896415586565

`∩[A002385(n+1), A166744(n+1)]`
-/

namespace A309375.P14325040896415586565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309375.P14325040896415586565

/-! ## A309375.P10771648114748375721

`∩[A033620(n+1), A166744(n+1)]`
-/

namespace A309375.P10771648114748375721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309375.P10771648114748375721

/-! ## A309375.P13551497410592009693

`∩[A061917(n+1), A166744(n+1)]`
-/

namespace A309375.P13551497410592009693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309375.P13551497410592009693

/-! ## A309375.P2952369508620026516

`∩[A062687(n+1), A166744(n+1)]`
-/

namespace A309375.P2952369508620026516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309375.P2952369508620026516

/-! ## A309375.P5338639803979685926

`∩[A069217(n+1), A166744(n+1)]`
-/

namespace A309375.P5338639803979685926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309375.P5338639803979685926

/-! ## A309375.P16516330340129219041

`∩[A071251(n+1), A166744(n+1)]`
-/

namespace A309375.P16516330340129219041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309375.P16516330340129219041

/-! ## A309375.P17163756841862840223

`∩[A072299(n+1), A166744(n+1)]`
-/

namespace A309375.P17163756841862840223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072299 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309375.P17163756841862840223

/-! ## A309375.P8791397935284194531

`∩[A073328(n+1), A166744(n+1)]`
-/

namespace A309375.P8791397935284194531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309375.P8791397935284194531

/-! ## A309375.P7799909470749780314

`∩[A075800(n+1), A166744(n+1)]`
-/

namespace A309375.P7799909470749780314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309375.P7799909470749780314

/-!
# A309376: a(n) appears in the congruences modulo 4 or 32 of Markoff numbers m(n) = A002559(n) for odd or even m(n).

The programs for A309376, there is no canonical definition to state claims against.
-/

/-! ## A309376.P10512477558796242946

`gcd(A129760(A002559(n+1)), A327344(n+1))`
-/

namespace A309376.P10512477558796242946
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A129760 (A002559 (n + 1)).toNat) (A327344 (n + 1))

end

end A309376.P10512477558796242946

/-!
# A309377: a(n) is the product of the divisors of n^n (A000312).

The programs for A309377, there is no canonical definition to state claims against.
-/

/-! ## A309377.P10316800317088605113

`∏{d}[n^n, #]`
-/

namespace A309377.P10316800317088605113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), d

end

end A309377.P10316800317088605113

/-!
# A309379: Number of unordered pairs of 4-colorings of an n-wheel that differ in the coloring of exactly one vertex.

The programs for A309379, the canonical program `A309379.P10813294730726558001` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309379 has offset 3).

The definition of A309379 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309379.P10813294730726558001

`ogf((36-108x+72x^2+48x^3-24x^4)/(1-3x-x^2+7x^3-4x^5))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309379

/-- `ogf((36-108x+72x^2+48x^3-24x^4)/(1-3x-x^2+7x^3-4x^5))` -/
def P10813294730726558001.Spec : Prop :=
  ∀ n, P10813294730726558001.a n = A309379 (n + 3)

theorem P10813294730726558001.correct : P10813294730726558001.Spec := by
  intro n
  simp only [A309379, Nat.add_sub_cancel]

end A309379

/-!
# A309380: Number of unordered pairs of 5-colorings of an n-wheel that differ in the coloring of exactly one vertex.

The programs for A309380, the canonical program `A309380.P13176076022766124097` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309380 has offset 3).

The definition of A309380 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309380.P13176076022766124097

`10*(2^(n+2)-2*(-1)^(n+3)+(n+2)*(3^(n+1)-3*(-1)^(n+3)))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A309380

/-- `10*(2^(n+2)-2*(-1)^(n+3)+(n+2)*(3^(n+1)-3*(-1)^(n+3)))` -/
def P13176076022766124097.Spec : Prop :=
  ∀ n, P13176076022766124097.a n = A309380 (n + 3)

theorem P13176076022766124097.correct : P13176076022766124097.Spec := by
  intro n
  simp only [A309380, Nat.add_sub_cancel]

end A309380

/-!
# A309381: Lucky primes k such that k+6 is also a lucky prime.

The programs for A309381, there is no canonical definition to state claims against.
-/

/-! ## A309381.P14706050522116520059

`∩[A031157(n+1)-6, A031157(n+1)]`
-/

namespace A309381.P14706050522116520059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (n + 1) - 6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A309381.P14706050522116520059

/-! ## A309381.P4216984070159084874

`A031157(eq[6, A031157(n+2)-A031157(n+1)]+1)`
-/

namespace A309381.P4216984070159084874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (n + 2) - A031157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031157 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A309381.P4216984070159084874

/-!
# A309383: a(n) is the smallest b > 1 such that when c is equal to any of the first n composites the congruence b^(c-1) == 1 (mod c) is satisfied, i.e., smallest b larger than 1 such that any member of the set of smallest n composites is a base-b Fermat pseudoprime.

The programs for A309383, there is no canonical definition to state claims against.
-/

/-! ## A309383.P11533727840232937380

`1+A025543(n+1)`
-/

namespace A309383.P11533727840232937380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A025543 (n + 1)

end

end A309383.P11533727840232937380

/-! ## A309383.P7799551731939765027

`xor(1, A025543(Δ[n²]-n))`
-/

namespace A309383.P7799551731939765027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A025543 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat)

end

end A309383.P7799551731939765027

/-! ## A309383.P16303389260659225294

`or(1, A025543(A348553(n)))`
-/

namespace A309383.P16303389260659225294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A025543 (A348553 n).toNat)

end

end A309383.P16303389260659225294

/-! ## A309383.P10015395913620430748

`A064354(A025544(n+1))+1`
-/

namespace A309383.P10015395913620430748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064354 (A025544 (n + 1)).toNat + 1

end

end A309383.P10015395913620430748

/-! ## A309383.P15683376607738225162

`or(1, A025543(A008619(2*n)))`
-/

namespace A309383.P15683376607738225162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A025543 (A008619 (2 * n)).toNat)

end

end A309383.P15683376607738225162

/-!
# A309384: Number of black squares after n moves of a variant of Langton's ant with turns of 45 degrees.

The programs for A309384, there is no canonical definition to state claims against.
-/

/-! ## A309384.P9736552973671173111

`A309166(n+1)-A059841(A056995(n+2))`
-/

namespace A309384.P9736552973671173111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309166 (n + 1) - A059841 (A056995 (n + 2)).toNat

end

end A309384.P9736552973671173111

/-!
# A309386: Square array A(n,k), n>=0, k>=0, read by antidiagonals, where A(n,k) = Sum_{j=0..n} (-k)^(n-j)*Stirling2(n,j).

The programs for A309386, there is no canonical definition to state claims against.
-/

/-! ## A309386.P5726173915112588390

`or(A330551(A254106(n+1)), A336727(n))`
-/

namespace A309386.P5726173915112588390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A330551 (A254106 (n + 1)).toNat) (A336727 n)

end

end A309386.P5726173915112588390

/-! ## A309386.P4807590849737246417

`A336727(n)^A003137(A251072(2*(n+1)))`
-/

namespace A309386.P4807590849737246417
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336727 n : ℚ) ^ (A003137 (A251072 (2 * (n + 1))).toNat : ℤ)

end

end A309386.P4807590849737246417

/-! ## A309386.P15871421929890967975

`A336727(n)^A299202(A083529(2*n+1))`
-/

namespace A309386.P15871421929890967975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336727 n : ℚ) ^ (A299202 (A083529 (2 * n + 1)).toNat : ℤ)

end

end A309386.P15871421929890967975

/-!
# A309388: Numbers y such that x*(x+1) + y*(y+1) = z*(z+1) does not have a solution in positive integers x, z with x <= y.

The programs for A309388, there is no canonical definition to state claims against.
-/

/-! ## A309388.P1543560809230010806

`record[A056699(n+1)%A082183(n+2)]`
-/

namespace A309388.P1543560809230010806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A056699 (n + 1)) (A082183 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309388.P1543560809230010806

/-! ## A309388.P4200378271121105060

`record[A065475(n+1)%A082183(n+2)]`
-/

namespace A309388.P4200378271121105060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065475 (n + 1)) (A082183 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309388.P4200378271121105060

/-! ## A309388.P2749619134948457522

`record[(A040000(n)+n)%A082183(n+2)]`
-/

namespace A309388.P2749619134948457522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A040000 n + (n : ℤ)) (A082183 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309388.P2749619134948457522

/-! ## A309388.P3411137500792410570

`record[(2-A000007(n)+n)%A082183(n+2)]`
-/

namespace A309388.P3411137500792410570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 - A000007 n + (n : ℤ)) (A082183 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309388.P3411137500792410570

/-! ## A309388.P9638514415227987212

`record[A028242(A051755(n+2))%A082183(n+2)]`
-/

namespace A309388.P9638514415227987212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028242 (A051755 (n + 2)).toNat) (A082183 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A309388.P9638514415227987212

/-! ## A309388.P14375055028911015694

`A080098(A318894(n+1))`
-/

namespace A309388.P14375055028911015694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080098 (A318894 (n + 1)).toNat

end

end A309388.P14375055028911015694

/-! ## A309388.P766446371108106664

`eq[2, A205007(A000217(n+1))]+1`
-/

namespace A309388.P766446371108106664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205007 (A000217 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A309388.P766446371108106664

/-! ## A309388.P2750124384367468387

`eq[n²+n, A205006(A179865(n+1))]`
-/

namespace A309388.P2750124384367468387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205006 (A179865 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A309388.P2750124384367468387

/-! ## A309388.P9320824020992249127

`A011772(A318894(n+1))`
-/

namespace A309388.P9320824020992249127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011772 (A318894 (n + 1)).toNat

end

end A309388.P9320824020992249127

/-!
# A309390: Set a(1)=10. Thereafter a(n) is the smallest positive number not yet in the sequence that contains exactly one even digit and one odd digit from a(n-1).

The programs for A309390, there is no canonical definition to state claims against.
-/

/-! ## A309390.P2376256087730554628

`A289826(A048335(A002113(A010785(n+2))))`
-/

namespace A309390.P2376256087730554628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289826 (A048335 (A002113 (A010785 (n + 2)).toNat).toNat).toNat

end

end A309390.P2376256087730554628

/-!
# A309391: a(n) = gcd(n, A064169(n-2)) for n > 2.

The programs for A309391, the canonical program `A309391.P8425997874176840933` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309391 has offset 3).

The definition of A309391 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309391.P8425997874176840933

`gcd(n+3, A064169(n+1))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A309391

/-- `gcd(n+3, A064169(n+1))` -/
def P8425997874176840933.Spec : Prop :=
  ∀ n, (P8425997874176840933.a n : ℤ) = A309391 (n + 3)

theorem P8425997874176840933.correct : P8425997874176840933.Spec := by
  intro n
  simp only [A309391, Nat.add_sub_cancel]

end A309391

/-! ## A309391.P10377812250726862655

`gcd(2*(n+3), A096617(n+2))`
-/

namespace A309391.P10377812250726862655
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * (n + 3) : ℤ) (A096617 (n + 2))

end

end A309391.P10377812250726862655

namespace A309391

/-- `gcd(2*(n+3), A096617(n+2))` -/
def P10377812250726862655.Spec : Prop :=
  ∀ n, (P10377812250726862655.a n : ℤ) = A309391 (n + 3)

end A309391

/-! ## A309391.P11570158823296730803

`gcd(A000096(n), A001008(n+2))`
-/

namespace A309391.P11570158823296730803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000096 n) (A001008 (n + 2))

end

end A309391.P11570158823296730803

namespace A309391

/-- `gcd(A000096(n), A001008(n+2))` -/
def P11570158823296730803.Spec : Prop :=
  ∀ n, (P11570158823296730803.a n : ℤ) = A309391 (n + 3)

end A309391

/-! ## A309391.P5518691855012072641

`A001008(n+2)/A002547(n+2)`
-/

namespace A309391.P5518691855012072641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001008 (n + 2) : ℚ) / (A002547 (n + 2) : ℚ)

end

end A309391.P5518691855012072641

namespace A309391

/-- `A001008(n+2)/A002547(n+2)` -/
def P5518691855012072641.Spec : Prop :=
  ∀ n, P5518691855012072641.a n = (A309391 (n + 3) : ℚ)

end A309391

/-! ## A309391.P13153993266487332535

`A001008(n+2)/(A002548(n+3)-A093762(n+2))`
-/

namespace A309391.P13153993266487332535
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001008 (n + 2) : ℚ) / (A002548 (n + 3) - A093762 (n + 2) : ℚ)

end

end A309391.P13153993266487332535

namespace A309391

/-- `A001008(n+2)/(A002548(n+3)-A093762(n+2))` -/
def P13153993266487332535.Spec : Prop :=
  ∀ n, P13153993266487332535.a n = (A309391 (n + 3) : ℚ)

end A309391

/-! ## A309391.P2994822536396811305

`gcd(A001008(n+2)*A181318(n+1), A145979(n+1))`
-/

namespace A309391.P2994822536396811305
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001008 (n + 2) * A181318 (n + 1)) (A145979 (n + 1))

end

end A309391.P2994822536396811305

namespace A309391

/-- `gcd(A001008(n+2)*A181318(n+1), A145979(n+1))` -/
def P2994822536396811305.Spec : Prop :=
  ∀ n, (P2994822536396811305.a n : ℤ) = A309391 (n + 3)

end A309391

/-! ## A309391.P1681533051968974131

`gcd(A069782(n+2)+1, A175441(n+2))`
-/

namespace A309391.P1681533051968974131
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A069782 (n + 2) + 1) (A175441 (n + 2))

end

end A309391.P1681533051968974131

namespace A309391

/-- `gcd(A069782(n+2)+1, A175441(n+2))` -/
def P1681533051968974131.Spec : Prop :=
  ∀ n, (P1681533051968974131.a n : ℤ) = A309391 (n + 3)

end A309391

/-! ## A309391.P4643041349888833947

`lcm(A002547(n+2), A175441(n+2))/A002547(n+2)`
-/

namespace A309391.P4643041349888833947
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A002547 (n + 2)) (A175441 (n + 2)) : ℚ) / (A002547 (n + 2) : ℚ)

end

end A309391.P4643041349888833947

namespace A309391

/-- `lcm(A002547(n+2), A175441(n+2))/A002547(n+2)` -/
def P4643041349888833947.Spec : Prop :=
  ∀ n, P4643041349888833947.a n = (A309391 (n + 3) : ℚ)

end A309391

/-! ## A309391.P13398644979614817005

`gcd(A000337(n), A103332(n+4))`
-/

namespace A309391.P13398644979614817005
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000337 n) (A103332 (n + 4))

end

end A309391.P13398644979614817005

namespace A309391

/-- `gcd(A000337(n), A103332(n+4))` -/
def P13398644979614817005.Spec : Prop :=
  ∀ n, (P13398644979614817005.a n : ℤ) = A309391 (n + 3)

end A309391

/-! ## A309391.P14576273658682547533

`A014963(A309397(A259445(n+1)+2))`
-/

namespace A309391.P14576273658682547533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A309397 (A259445 (n + 1) + 2).toNat).toNat

end

end A309391.P14576273658682547533

namespace A309391

/-- `A014963(A309397(A259445(n+1)+2))` -/
def P14576273658682547533.Spec : Prop :=
  ∀ n, P14576273658682547533.a n = A309391 (n + 3)

end A309391

/-!
# A309392: Square array read by downward antidiagonals: A(n, k) is the k-th prime p such that p + 2*n is also prime, or 0 if that prime does not exist.

The programs for A309392, there is no canonical definition to state claims against.
-/

/-! ## A309392.P7295838942617515604

`A231608(∑[char[∑[n]]]²-n)`
-/

namespace A309392.P7295838942617515604
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231608 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A309392.P7295838942617515604

/-!
# A309393: Let f(n) be equal to n + S(n) + S(S(n)) ... + S(S(S..(n))), where the last term is less than 10 and S(n) is the sum of digits. This is the sequence of numbers k such that the equation f(x) = k has a record number of solutions.

The programs for A309393, there is no canonical definition to state claims against.
-/

/-! ## A309393.P4796801207020761952

`A088141(A093397(2*(n+1)))*A248499(n+1)`
-/

namespace A309393.P4796801207020761952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088141 (A093397 (2 * (n + 1))).toNat * A248499 (n + 1)

end

end A309393.P4796801207020761952

/-!
# A309394: Perimeters of integer-sided triangles whose side lengths are square numbers.

The programs for A309394, there is no canonical definition to state claims against.
-/

/-! ## A309394.P10198925704373032183

`lt[0, A308064(1+n)]+1`
-/

namespace A309394.P10198925704373032183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308064 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A309394.P10198925704373032183

/-! ## A309394.P5539888100483509750

`lt[0, A308064(A028310(n))]`
-/

namespace A309394.P5539888100483509750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308064 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A309394.P5539888100483509750

/-! ## A309394.P15361194767285235991

`A114637(lt[0, A308064(1+n)])`
-/

namespace A309394.P15361194767285235991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308064 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A309394.P15361194767285235991

/-! ## A309394.P9822955838809608429

`lt[0, A308064(A123108(2*n))]`
-/

namespace A309394.P9822955838809608429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308064 (A123108 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A309394.P9822955838809608429

/-! ## A309394.P15661201183544105911

`lt[0, A308275(n+1)]+1`
-/

namespace A309394.P15661201183544105911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308275 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A309394.P15661201183544105911

/-! ## A309394.P7842794306023407609

`lt[0, A308064(A233583(n+1))]`
-/

namespace A309394.P7842794306023407609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308064 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A309394.P7842794306023407609

/-!
# A309395: Number of integer-sided triangles with sides a,b,c, max(a,b) < c, a + c = n that are right triangles.

The programs for A309395, the canonical program `A309395.P9707816084324438001` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309395 has offset 1).

The definition of A309395 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A309395.P17345505397961972074

`A070139(2*(1+n))`
-/

namespace A309395.P17345505397961972074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070139 (2 * (1 + n))

end

end A309395.P17345505397961972074

namespace A309395

/-- `A070139(2*(1+n))` -/
def P17345505397961972074.Spec : Prop :=
  ∀ n, P17345505397961972074.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P15557713248574859823

`A337101(n+1)-n%2`
-/

namespace A309395.P15557713248574859823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337101 (n + 1) - ((n % 2 : ℕ) : ℤ)

end

end A309395.P15557713248574859823

namespace A309395

/-- `A337101(n+1)-n%2` -/
def P15557713248574859823.Spec : Prop :=
  ∀ n, P15557713248574859823.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P12159272675935742364

`floor(A057918(2*(1+n))/2)`
-/

namespace A309395.P12159272675935742364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A057918 (2 * (1 + n)) : ℚ) / 2⌋

end

end A309395.P12159272675935742364

namespace A309395

/-- `floor(A057918(2*(1+n))/2)` -/
def P12159272675935742364.Spec : Prop :=
  ∀ n, P12159272675935742364.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P11477340397904597662

`floor(n/2)-A337102(n+1)`
-/

namespace A309395.P11477340397904597662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ - A337102 (n + 1)

end

end A309395.P11477340397904597662

namespace A309395

/-- `floor(n/2)-A337102(n+1)` -/
def P11477340397904597662.Spec : Prop :=
  ∀ n, P11477340397904597662.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P4299580891333129828

`floor(n/A019554(2*(n+1)))`
-/

namespace A309395.P4299580891333129828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A019554 (2 * (n + 1)) : ℚ)⌋

end

end A309395.P4299580891333129828

namespace A309395

/-- `floor(n/A019554(2*(n+1)))` -/
def P4299580891333129828.Spec : Prop :=
  ∀ n, P4299580891333129828.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P1525196249353333860

`floor(sqrt(A336642(2*(n+1)))/2)`
-/

namespace A309395.P1525196249353333860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (A336642 (2 * (n + 1)) : ℝ) / 2⌋

end

end A309395.P1525196249353333860

namespace A309395

/-- `floor(sqrt(A336642(2*(n+1)))/2)` -/
def P1525196249353333860.Spec : Prop :=
  ∀ n, P1525196249353333860.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P7485978481136378709

`floor(sqrt(A336644(2*(n+1)))/2)`
-/

namespace A309395.P7485978481136378709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (A336644 (2 * (n + 1)) : ℝ) / 2⌋

end

end A309395.P7485978481136378709

namespace A309395

/-- `floor(sqrt(A336644(2*(n+1)))/2)` -/
def P7485978481136378709.Spec : Prop :=
  ∀ n, P7485978481136378709.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P9707816084324438001

`ceil((n+1)/A193800(n+1))-1`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A309395

/-- `ceil((n+1)/A193800(n+1))-1` -/
def P9707816084324438001.Spec : Prop :=
  ∀ n, P9707816084324438001.a n = A309395 (n + 1)

theorem P9707816084324438001.correct : P9707816084324438001.Spec := by
  intro n
  simp only [A309395, Nat.add_sub_cancel]

end A309395

/-! ## A309395.P4014854464583687307

`A004526(A057918(2*(n+1)))`
-/

namespace A309395.P4014854464583687307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A057918 (2 * (n + 1))).toNat

end

end A309395.P4014854464583687307

namespace A309395

/-- `A004526(A057918(2*(n+1)))` -/
def P4014854464583687307.Spec : Prop :=
  ∀ n, P4014854464583687307.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P5227474211020260444

`A337101(n+1)-A000035(n)`
-/

namespace A309395.P5227474211020260444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337101 (n + 1) - A000035 n

end

end A309395.P5227474211020260444

namespace A309395

/-- `A337101(n+1)-A000035(n)` -/
def P5227474211020260444.Spec : Prop :=
  ∀ n, P5227474211020260444.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P8488365424033847346

`n-(A337102(n+1)+A110654(n))`
-/

namespace A309395.P8488365424033847346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A337102 (n + 1) + A110654 n)

end

end A309395.P8488365424033847346

namespace A309395

/-- `n-(A337102(n+1)+A110654(n))` -/
def P8488365424033847346.Spec : Prop :=
  ∀ n, P8488365424033847346.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P12057697518986233847

`A051516(2*(n+1))-A024153(2*(n+1))`
-/

namespace A309395.P12057697518986233847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051516 (2 * (n + 1)) - A024153 (2 * (n + 1))

end

end A309395.P12057697518986233847

namespace A309395

/-- `A051516(2*(n+1))-A024153(2*(n+1))` -/
def P12057697518986233847.Spec : Prop :=
  ∀ n, P12057697518986233847.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P3628122671128368602

`A337101(n+1)+A004526(n)-A004526(n+1)`
-/

namespace A309395.P3628122671128368602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337101 (n + 1) + (A004526 n - A004526 (n + 1))

end

end A309395.P3628122671128368602

namespace A309395

/-- `A337101(n+1)+A004526(n)-A004526(n+1)` -/
def P3628122671128368602.Spec : Prop :=
  ∀ n, P3628122671128368602.a n = A309395 (n + 1)

end A309395

/-! ## A309395.P16857863555056438291

`A337101(n+1)-A183063(n+1)/A320111(n+1)`
-/

namespace A309395.P16857863555056438291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337101 (n + 1) : ℚ) - (A183063 (n + 1) : ℚ) / (A320111 (n + 1) : ℚ)

end

end A309395.P16857863555056438291

namespace A309395

/-- `A337101(n+1)-A183063(n+1)/A320111(n+1)` -/
def P16857863555056438291.Spec : Prop :=
  ∀ n, P16857863555056438291.a n = (A309395 (n + 1) : ℚ)

end A309395

/-! ## A309395.P3520026945552512885

`A070204(2*A355264(n+1))`
-/

namespace A309395.P3520026945552512885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070204 (2 * A355264 (n + 1)).toNat

end

end A309395.P3520026945552512885

namespace A309395

/-- `A070204(2*A355264(n+1))` -/
def P3520026945552512885.Spec : Prop :=
  ∀ n, P3520026945552512885.a n = A309395 (n + 1)

end A309395

/-!
# A309396: Number of lucky numbers <= n!.

The programs for A309396, there is no canonical definition to state claims against.
-/

/-! ## A309396.P13319514832251077453

`A109497(n!-1)`
-/

namespace A309396.P13319514832251077453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109497 (Nat.factorial n - 1)

end

end A309396.P13319514832251077453

/-! ## A309396.P4386393902609953283

`A255724(A389131(n))`
-/

namespace A309396.P4386393902609953283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255724 (A389131 n).toNat

end

end A309396.P4386393902609953283

/-! ## A309396.P16197811341685995085

`A177849(A355152(n+1))`
-/

namespace A309396.P16197811341685995085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177849 (A355152 (n + 1)).toNat

end

end A309396.P16197811341685995085

/-!
# A309397: a(n) = gcd(n^2, A001008(n-1)) for n > 1.

The programs for A309397, the canonical program `A309397.P18176966871018856013` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309397 has offset 2).

The definition of A309397 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A309397.P18176966871018856013

`gcd((n+2)², A001008(n+1))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A309397

/-- `gcd((n+2)², A001008(n+1))` -/
def P18176966871018856013.Spec : Prop :=
  ∀ n, (P18176966871018856013.a n : ℤ) = A309397 (n + 2)

theorem P18176966871018856013.correct : P18176966871018856013.Spec := by
  intro n
  simp only [A309397, Nat.add_sub_cancel]

end A309397

/-! ## A309397.P17967046620955596682

`gcd((2*(n+2))², A096617(n+1))`
-/

namespace A309397.P17967046620955596682
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((2 * (n + 2)) ^ 2 : ℤ) (A096617 (n + 1))

end

end A309397.P17967046620955596682

namespace A309397

/-- `gcd((2*(n+2))², A096617(n+1))` -/
def P17967046620955596682.Spec : Prop :=
  ∀ n, (P17967046620955596682.a n : ℤ) = A309397 (n + 2)

end A309397

/-! ## A309397.P5156376128915369316

`gcd(A004282(n), A175441(n+1))`
-/

namespace A309397.P5156376128915369316
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004282 n) (A175441 (n + 1))

end

end A309397.P5156376128915369316

namespace A309397

/-- `gcd(A004282(n), A175441(n+1))` -/
def P5156376128915369316.Spec : Prop :=
  ∀ n, (P5156376128915369316.a n : ℤ) = A309397 (n + 2)

end A309397

/-! ## A309397.P16237389063765246928

`gcd(A096617(n+1), A288572(n+1))`
-/

namespace A309397.P16237389063765246928
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A096617 (n + 1)) (A288572 (n + 1))

end

end A309397.P16237389063765246928

namespace A309397

/-- `gcd(A096617(n+1), A288572(n+1))` -/
def P16237389063765246928.Spec : Prop :=
  ∀ n, (P16237389063765246928.a n : ℤ) = A309397 (n + 2)

end A309397

/-! ## A309397.P4446843764571289639

`gcd(A316346(n+1), A368373(n+1))`
-/

namespace A309397.P4446843764571289639
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A316346 (n + 1)) (A368373 (n + 1))

end

end A309397.P4446843764571289639

namespace A309397

/-- `gcd(A316346(n+1), A368373(n+1))` -/
def P4446843764571289639.Spec : Prop :=
  ∀ n, (P4446843764571289639.a n : ℤ) = A309397 (n + 2)

end A309397

/-! ## A309397.P1698416366959220728

`gcd(A103517(n+1)², A035048(2*(n+1)))`
-/

namespace A309397.P1698416366959220728
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A103517 (n + 1) ^ 2) (A035048 (2 * (n + 1)))

end

end A309397.P1698416366959220728

namespace A309397

/-- `gcd(A103517(n+1)², A035048(2*(n+1)))` -/
def P1698416366959220728.Spec : Prop :=
  ∀ n, (P1698416366959220728.a n : ℤ) = A309397 (n + 2)

end A309397

/-! ## A309397.P16470819974440383361

`gcd(∑[1/(n+1)]*A002805(n+1), A055998(n+2)²)`
-/

namespace A309397.P16470819974440383361
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((∑ j ∈ Finset.range (n + 1), f1 j) * (A002805 (n + 1) : ℚ))) (A055998 (n + 2) ^ 2)

end

end A309397.P16470819974440383361

namespace A309397

/-- `gcd(∑[1/(n+1)]*A002805(n+1), A055998(n+2)²)` -/
def P16470819974440383361.Spec : Prop :=
  ∀ n, (P16470819974440383361.a n : ℤ) = A309397 (n + 2)

end A309397

/-! ## A309397.P16884592904922212453

`gcd(A035048(A103517(n)), A045661(n+1))`
-/

namespace A309397.P16884592904922212453
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035048 (A103517 n).toNat) (A045661 (n + 1))

end

end A309397.P16884592904922212453

namespace A309397

/-- `gcd(A035048(A103517(n)), A045661(n+1))` -/
def P16884592904922212453.Spec : Prop :=
  ∀ n, (P16884592904922212453.a n : ℤ) = A309397 (n + 2)

end A309397

/-! ## A309397.P15501939546142094824

`gcd(A059977(n), A175441(A069782(n+1)))`
-/

namespace A309397.P15501939546142094824
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A059977 n) (A175441 (A069782 (n + 1)).toNat)

end

end A309397.P15501939546142094824

namespace A309397

/-- `gcd(A059977(n), A175441(A069782(n+1)))` -/
def P15501939546142094824.Spec : Prop :=
  ∀ n, (P15501939546142094824.a n : ℤ) = A309397 (n + 2)

end A309397

/-! ## A309397.P4553937224131085243

`gcd(A001008(n+1), A181318(A145979(n)))`
-/

namespace A309397.P4553937224131085243
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001008 (n + 1)) (A181318 (A145979 n).toNat)

end

end A309397.P4553937224131085243

namespace A309397

/-- `gcd(A001008(n+1), A181318(A145979(n)))` -/
def P4553937224131085243.Spec : Prop :=
  ∀ n, (P4553937224131085243.a n : ℤ) = A309397 (n + 2)

end A309397

/-!
# A309398: a(n) is the nearest integer to log(log(10^n)).

The programs for A309398, the canonical program `A309398.P9325976622887262783` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A309398 has offset 1).

The definition of A309398 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A309398.P6139891681248776544

`floor(log(A281007(n+1)+A337050(n+1)))+1`
-/

namespace A309398.P6139891681248776544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A281007 (n + 1) + A337050 (n + 1) : ℝ)⌋ + 1

end

end A309398.P6139891681248776544

namespace A309398

/-- `floor(log(A281007(n+1)+A337050(n+1)))+1` -/
def P6139891681248776544.Spec : Prop :=
  ∀ n, P6139891681248776544.a n = A309398 (n + 1)

end A309398

/-! ## A309398.P14583431809647486093

`A000195(A276583(n+2)+A124769(n))`
-/

namespace A309398.P14583431809647486093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000195 (A276583 (n + 2) + A124769 n).toNat

end

end A309398.P14583431809647486093

namespace A309398

/-- `A000195(A276583(n+2)+A124769(n))` -/
def P14583431809647486093.Spec : Prop :=
  ∀ n, P14583431809647486093.a n = A309398 (n + 1)

end A309398

/-! ## A309398.P5926681436462234637

`fp[log2(A324141(2*n))]`
-/

namespace A309398.P5926681436462234637
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A324141 (2 * n) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A309398.P5926681436462234637

namespace A309398

/-- `fp[log2(A324141(2*n))]` -/
def P5926681436462234637.Spec : Prop :=
  ∀ n, (P5926681436462234637.a n : ℤ) = A309398 (n + 1)

end A309398

/-! ## A309398.P9325976622887262783

`∑[A281814(n²)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A309398

/-- `∑[A281814(n²)]` -/
def P9325976622887262783.Spec : Prop :=
  ∀ n, P9325976622887262783.a n = A309398 (n + 1)

theorem P9325976622887262783.correct : P9325976622887262783.Spec := by
  intro n
  simp only [A309398, Nat.add_sub_cancel]

end A309398

/-! ## A309398.P8736325747647605239

`comp[A328982(A034691(n))-1]+1-n`
-/

namespace A309398.P8736325747647605239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328982 (A034691 n).toNat - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1 : ℤ) - (n : ℤ)

end

end A309398.P8736325747647605239

namespace A309398

/-- `comp[A328982(A034691(n))-1]+1-n` -/
def P8736325747647605239.Spec : Prop :=
  ∀ n, P8736325747647605239.a n = A309398 (n + 1)

end A309398

/-! ## A309398.P13730623826426775892

`A000193(eq[A078650(n+3), A123594(3*n+4)])`
-/

namespace A309398.P13730623826426775892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078650 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123594 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000193 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A309398.P13730623826426775892

namespace A309398

/-- `A000193(eq[A078650(n+3), A123594(3*n+4)])` -/
def P13730623826426775892.Spec : Prop :=
  ∀ n, P13730623826426775892.a n = A309398 (n + 1)

end A309398

/-! ## A309398.P12522317071830327934

`A111972(A356227(n+1)+A066192(n+1))`
-/

namespace A309398.P12522317071830327934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111972 (A356227 (n + 1) + A066192 (n + 1)).toNat

end

end A309398.P12522317071830327934

namespace A309398

/-- `A111972(A356227(n+1)+A066192(n+1))` -/
def P12522317071830327934.Spec : Prop :=
  ∀ n, P12522317071830327934.a n = A309398 (n + 1)

end A309398

/-! ## A309398.P3011748788557979693

`A390765(∑[3*(n+1)])`
-/

namespace A309398.P3011748788557979693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390765 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A309398.P3011748788557979693

namespace A309398

/-- `A390765(∑[3*(n+1)])` -/
def P3011748788557979693.Spec : Prop :=
  ∀ n, P3011748788557979693.a n = A309398 (n + 1)

end A309398

/-! ## A309398.P4118853601086499897

`ceil(log(A112233(n+1)))`
-/

namespace A309398.P4118853601086499897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A112233 (n + 1) : ℝ)⌉

end

end A309398.P4118853601086499897

namespace A309398

/-- `ceil(log(A112233(n+1)))` -/
def P4118853601086499897.Spec : Prop :=
  ∀ n, P4118853601086499897.a n = A309398 (n + 1)

end A309398

/-! ## A309398.P2032715245685806768

`ceil(log(A028803(n+1)))`
-/

namespace A309398.P2032715245685806768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A028803 (n + 1) : ℝ)⌉

end

end A309398.P2032715245685806768

namespace A309398

/-- `ceil(log(A028803(n+1)))` -/
def P2032715245685806768.Spec : Prop :=
  ∀ n, P2032715245685806768.a n = A309398 (n + 1)

end A309398

/-!
# A309399: Number of lucky numbers l between powers of 2, 2^n < l <= 2^(n+1).

The programs for A309399, there is no canonical definition to state claims against.
-/

/-! ## A309399.P6638501158879358910

`Δ[A109497(2^n-1)]`
-/

namespace A309399.P6638501158879358910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109497 (2 ^ n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309399.P6638501158879358910

/-! ## A309399.P8076888722836202102

`or(A024327(A054357(n+2)), A064911(3*n+5))`
-/

namespace A309399.P8076888722836202102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A024327 (A054357 (n + 2)).toNat) (A064911 (3 * n + 5))

end

end A309399.P8076888722836202102

/-! ## A309399.P15212991799646404220

`Δ[A090240(A225394(n))]`
-/

namespace A309399.P15212991799646404220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090240 (A225394 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A309399.P15212991799646404220

