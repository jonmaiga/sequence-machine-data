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
import Seq.B000.C024
import Seq.B000.C025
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
import Seq.B000.C036
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C047
import Seq.B000.C048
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
import Seq.B001.C010
import Seq.B001.C012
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
import Seq.B003.C006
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
import Seq.B007.C000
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
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A108201: Numbers of the form (5^i)*(12^j), with i, j >= 0.

The programs for A108201, there is no canonical definition to state claims against.
-/

/-! ## A108201.P3572498955214044852

`record[A061391(A016921(n))]`
-/

namespace A108201.P3572498955214044852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061391 (A016921 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108201.P3572498955214044852

/-! ## A108201.P7329902801017530132

`record[A061391(A017533(n))]`
-/

namespace A108201.P7329902801017530132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061391 (A017533 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108201.P7329902801017530132

/-! ## A108201.P11639412155748318281

`A061391(A343734(n+1))`
-/

namespace A108201.P11639412155748318281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061391 (A343734 (n + 1)).toNat

end

end A108201.P11639412155748318281

/-!
# A108202: a(2n) = A007376(n); a(2n+1) = a(n).

The programs for A108202, there is no canonical definition to state claims against.
-/

/-! ## A108202.P7335738206999401982

`A007376(A025480(n))`
-/

namespace A108202.P7335738206999401982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 (A025480 n).toNat

end

end A108202.P7335738206999401982

/-! ## A108202.P10388977654357197922

`A007376(floor(n/(xor(n, n+1)+1)))`
-/

namespace A108202.P10388977654357197922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋.toNat

end

end A108202.P10388977654357197922

/-!
# A108203: Numbers n put into lexicographical order which are the concatenation of k and the sum of the digits of k.

The programs for A108203, there is no canonical definition to state claims against.
-/

/-! ## A108203.P14029048750219929158

`A108773(A298359(1+n))`
-/

namespace A108203.P14029048750219929158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108773 (A298359 (1 + n)).toNat

end

end A108203.P14029048750219929158

/-! ## A108203.P764177846210562321

`A062028(10*A298359(n+1))`
-/

namespace A108203.P764177846210562321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062028 (10 * A298359 (n + 1)).toNat

end

end A108203.P764177846210562321

/-! ## A108203.P2734503734401280790

`A064806(10*A298359(n+1))`
-/

namespace A108203.P2734503734401280790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064806 (10 * A298359 (n + 1)).toNat

end

end A108203.P2734503734401280790

/-! ## A108203.P8817138740111983334

`∩[A083967(n+1), A131058(n+1)]`
-/

namespace A108203.P8817138740111983334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131058 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108203.P8817138740111983334

/-! ## A108203.P16558708860688193605

`∪[A056524(n+1), A214527(n+1)]`
-/

namespace A108203.P16558708860688193605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214527 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A108203.P16558708860688193605

/-! ## A108203.P1843433272876332910

`∪[A056524(n+1), A398649(n+1)]`
-/

namespace A108203.P1843433272876332910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A108203.P1843433272876332910

/-!
# A108204: a(n) = 2*(n-1)*a(n-1) -(n-1)*a(n-2) with a(0)=0, a(1)=1.

The programs for A108204, the canonical program `A108204.P7955510046656429427` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108204 has offset 0).

The definition of A108204 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n-1)*a(n-1)-(n-1)*a(n-2)` (program `A108204.P7955510046656429427`, by `A108204.P7955510046656429427.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108204.P7955510046656429427

`2*(n-1)*a(n-1)-(n-1)*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108204

/-- `2*(n-1)*a(n-1)-(n-1)*a(n-2)` -/
def P7955510046656429427.Spec : Prop :=
  ∀ n, P7955510046656429427.a n = A108204 n

theorem P7955510046656429427.correct : P7955510046656429427.Spec := by
  intro n
  simp only [A108204]

end A108204

/-! ## A108204.P11814639959779015827

`(1-n)*(a(n-2)-2*a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A108204.P11814639959779015827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (1 - (n : ℤ)) * (a (n - 2) - 2 * a (n - 1))

end

end A108204.P11814639959779015827

namespace A108204

/-- `(1-n)*(a(n-2)-2*a(n-1))` -/
def P11814639959779015827.Spec : Prop :=
  ∀ n, P11814639959779015827.a n = A108204 n

end A108204

/-! ## A108204.P409574386996560483

`(2*a(n-1)-a(n-2))*A023443(n)` with `a(0)=0, a(1)=1`
-/

namespace A108204.P409574386996560483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (2 * a (n - 1) - a (n - 2)) * A023443 n

end

end A108204.P409574386996560483

namespace A108204

/-- `(2*a(n-1)-a(n-2))*A023443(n)` -/
def P409574386996560483.Spec : Prop :=
  ∀ n, P409574386996560483.a n = A108204 n

end A108204

/-!
# A108205: a(n) = 2*(n-1)*a(n-1)+(n-1)*a(n-2) with a(0)=0, a(1)=1.

The programs for A108205, the canonical program `A108205.P783094445079593483` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108205 has offset 0).

The definition of A108205 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n-1)*a(n-1)+(n-1)*a(n-2)` (program `A108205.P783094445079593483`, by `A108205.P783094445079593483.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108205.P783094445079593483

`2*(n-1)*a(n-1)+(n-1)*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108205

/-- `2*(n-1)*a(n-1)+(n-1)*a(n-2)` -/
def P783094445079593483.Spec : Prop :=
  ∀ n, P783094445079593483.a n = A108205 n

theorem P783094445079593483.correct : P783094445079593483.Spec := by
  intro n
  simp only [A108205]

end A108205

/-! ## A108205.P839725240632955247

`(n-1)*(2*a(n-1)+a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A108205.P839725240632955247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((n : ℤ) - 1) * (2 * a (n - 1) + a (n - 2))

end

end A108205.P839725240632955247

namespace A108205

/-- `(n-1)*(2*a(n-1)+a(n-2))` -/
def P839725240632955247.Spec : Prop :=
  ∀ n, P839725240632955247.a n = A108205 n

/-- Found by the tactic `unfold_ring`. -/
theorem P839725240632955247.correct : P839725240632955247.Spec := by
  intro n
  simp only [A108205, Nat.add_sub_cancel, A108205.P839725240632955247.a, A108205.P783094445079593483.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108205

/-! ## A108205.P1579124933692408091

`(n-1)*(a(n-2)-a(n-1)/(1/2-1))` with `a(0)=0, a(1)=1`
-/

namespace A108205.P1579124933692408091
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((n : ℤ) - 1 : ℚ) * (a (n - 2) - a (n - 1) / ((1 : ℚ) / 2 - 1))

end

end A108205.P1579124933692408091

namespace A108205

/-- `(n-1)*(a(n-2)-a(n-1)/(1/2-1))` -/
def P1579124933692408091.Spec : Prop :=
  ∀ n, P1579124933692408091.a n = (A108205 n : ℚ)

end A108205

/-! ## A108205.P8488619189930414950

`(4*n-3)*a(n-1)-((2*n-1)*a(n-1)-(n-1)*a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A108205.P8488619189930414950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((4 * n : ℤ) - 3) * a (n - 1) - (((2 * n : ℤ) - 1) * a (n - 1) - ((n : ℤ) - 1) * a (n - 2))

end

end A108205.P8488619189930414950

namespace A108205

/-- `(4*n-3)*a(n-1)-((2*n-1)*a(n-1)-(n-1)*a(n-2))` -/
def P8488619189930414950.Spec : Prop :=
  ∀ n, P8488619189930414950.a n = A108205 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8488619189930414950.correct : P8488619189930414950.Spec := by
  intro n
  simp only [A108205, Nat.add_sub_cancel, A108205.P8488619189930414950.a, A108205.P783094445079593483.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108205

/-!
# A108206: a(n)= 3*(n-1)*a(n-1) +(n-1)*a(n-2), with a(0)=1, a(1)=1.

The programs for A108206, the canonical program `A108206.P7120017766962471610` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108206 has offset 0).

The definition of A108206 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*(n-1)*a(n-1)+(n-1)*a(n-2)` (program `A108206.P7120017766962471610`, by `A108206.P7120017766962471610.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108206.P7120017766962471610

`3*(n-1)*a(n-1)+(n-1)*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108206

/-- `3*(n-1)*a(n-1)+(n-1)*a(n-2)` -/
def P7120017766962471610.Spec : Prop :=
  ∀ n, P7120017766962471610.a n = A108206 n

theorem P7120017766962471610.correct : P7120017766962471610.Spec := by
  intro n
  simp only [A108206]

end A108206

/-! ## A108206.P13901548977256497389

`(n-1)*(3*a(n-1)+a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A108206.P13901548977256497389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((n : ℤ) - 1) * (3 * a (n - 1) + a (n - 2))

end

end A108206.P13901548977256497389

namespace A108206

/-- `(n-1)*(3*a(n-1)+a(n-2))` -/
def P13901548977256497389.Spec : Prop :=
  ∀ n, P13901548977256497389.a n = A108206 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13901548977256497389.correct : P13901548977256497389.Spec := by
  intro n
  simp only [A108206, Nat.add_sub_cancel, A108206.P13901548977256497389.a, A108206.P7120017766962471610.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108206

/-! ## A108206.P1689341033819768467

`(3-(3*(1-a(n-1))-a(n-2)))*(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A108206.P1689341033819768467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (3 - (3 * (1 - a (n - 1)) - a (n - 2))) * ((n : ℤ) - 1)

end

end A108206.P1689341033819768467

namespace A108206

/-- `(3-(3*(1-a(n-1))-a(n-2)))*(n-1)` -/
def P1689341033819768467.Spec : Prop :=
  ∀ n, P1689341033819768467.a n = A108206 n

end A108206

/-!
# A108207: a(n)= 5*(n-1)*a(n-1) -(n-1)*a(n-2), with a(0)=0, a(1)=1.

The programs for A108207, the canonical program `A108207.P815893530879546544` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108207 has offset 0).

The definition of A108207 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*(n-1)*a(n-1)-(n-1)*a(n-2)` (program `A108207.P815893530879546544`, by `A108207.P815893530879546544.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108207.P815893530879546544

`5*(n-1)*a(n-1)-(n-1)*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108207

/-- `5*(n-1)*a(n-1)-(n-1)*a(n-2)` -/
def P815893530879546544.Spec : Prop :=
  ∀ n, P815893530879546544.a n = A108207 n

theorem P815893530879546544.correct : P815893530879546544.Spec := by
  intro n
  simp only [A108207]

end A108207

/-! ## A108207.P15905820096483566281

`(5*a(n-1)-a(n-2))*(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A108207.P15905820096483566281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (5 * a (n - 1) - a (n - 2)) * ((n : ℤ) - 1)

end

end A108207.P15905820096483566281

namespace A108207

/-- `(5*a(n-1)-a(n-2))*(n-1)` -/
def P15905820096483566281.Spec : Prop :=
  ∀ n, P15905820096483566281.a n = A108207 n

end A108207

/-!
# A108208: a(n) = 4*(n-1)*a(n-1) -2*(n-1)*a(n-2), with a(0)=0, a(1)=2.

The programs for A108208, the canonical program `A108208.P17964606794569423479` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108208 has offset 0).

The definition of A108208 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*(n-1)*a(n-1)-2*(n-1)*a(n-2)` (program `A108208.P17964606794569423479`, by `A108208.P17964606794569423479.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108208.P17964606794569423479

`4*(n-1)*a(n-1)-2*(n-1)*a(n-2)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108208

/-- `4*(n-1)*a(n-1)-2*(n-1)*a(n-2)` -/
def P17964606794569423479.Spec : Prop :=
  ∀ n, P17964606794569423479.a n = A108208 n

theorem P17964606794569423479.correct : P17964606794569423479.Spec := by
  intro n
  simp only [A108208]

end A108208

/-! ## A108208.P18434715860624514550

`(n-1)*2*(2*a(n-1)-a(n-2))` with `a(0)=0, a(1)=2`
-/

namespace A108208.P18434715860624514550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  ((n : ℤ) - 1) * (2 * (2 * a (n - 1) - a (n - 2)))

end

end A108208.P18434715860624514550

namespace A108208

/-- `(n-1)*2*(2*a(n-1)-a(n-2))` -/
def P18434715860624514550.Spec : Prop :=
  ∀ n, P18434715860624514550.a n = A108208 n

/-- Found by the tactic `unfold_ring`. -/
theorem P18434715860624514550.correct : P18434715860624514550.Spec := by
  intro n
  simp only [A108208, Nat.add_sub_cancel, A108208.P18434715860624514550.a, A108208.P17964606794569423479.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108208

/-!
# A108209: a(n) = 5*(n-1)*a(n-1) -2*(n-1)*a(n-2) with a(0)=0, a(1)=2.

The programs for A108209, the canonical program `A108209.P17270216526019280535` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108209 has offset 0).

The definition of A108209 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*(n-1)*a(n-1)-2*(n-1)*a(n-2)` (program `A108209.P17270216526019280535`, by `A108209.P17270216526019280535.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108209.P17270216526019280535

`5*(n-1)*a(n-1)-2*(n-1)*a(n-2)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108209

/-- `5*(n-1)*a(n-1)-2*(n-1)*a(n-2)` -/
def P17270216526019280535.Spec : Prop :=
  ∀ n, P17270216526019280535.a n = A108209 n

theorem P17270216526019280535.correct : P17270216526019280535.Spec := by
  intro n
  simp only [A108209]

end A108209

/-! ## A108209.P16737780548753058002

`(5*a(n-1)-2%n*a(n-2))*(n-1)` with `a(0)=0, a(1)=2`
-/

namespace A108209.P16737780548753058002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (5 * a (n - 1) - ((2 % n : ℕ) : ℤ) * a (n - 2)) * ((n : ℤ) - 1)

end

end A108209.P16737780548753058002

namespace A108209

/-- `(5*a(n-1)-2%n*a(n-2))*(n-1)` -/
def P16737780548753058002.Spec : Prop :=
  ∀ n, P16737780548753058002.a n = A108209 n

end A108209

/-!
# A108210: Let M[n] be the 2 X 2 matrix {{0, -3}, {(n - 1), 5*(n - 1)}} and let v[1] = {0, 1}', v[n] = M[n]*v[n - 1]'. Then a[n] is the first entry of v[n].

The programs for A108210, there is no canonical definition to state claims against.
-/

/-! ## A108210.P16428994515791803128

`(5*a(n-1)-3*a(n-2))*(n-1)` with `a(0)=0, a(1)=3`
-/

namespace A108210.P16428994515791803128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  (5 * a (n - 1) - 3 * a (n - 2)) * ((n : ℤ) - 1)

end

end A108210.P16428994515791803128

/-!
# A108211: a(n) = 16*n^2 + 1.

The programs for A108211, the canonical program `A108211.P17641433821935710279` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108211 has offset 1).

The definition of A108211 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `16*(n+1)²+1` (program `A108211.P17641433821935710279`, by `A108211.P17641433821935710279.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108211.P17641433821935710279

`16*(n+1)²+1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108211

/-- `16*(n+1)²+1` -/
def P17641433821935710279.Spec : Prop :=
  ∀ n, (P17641433821935710279.a n : ℤ) = A108211 (n + 1)

theorem P17641433821935710279.correct : P17641433821935710279.Spec := by
  intro n
  simp only [A108211, Nat.add_sub_cancel]

end A108211

/-! ## A108211.P12009395683064402940

`ogf((17+14x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A108211.P12009395683064402940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [17, 14, 1] [1, -3, 3, -1] n

end

end A108211.P12009395683064402940

namespace A108211

/-- `ogf((17+14x+x^2)/(1-3x+3x^2-x^3))` -/
def P12009395683064402940.Spec : Prop :=
  ∀ n, P12009395683064402940.a n = A108211 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12009395683064402940.correct : P12009395683064402940.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108211, Nat.add_sub_cancel, A108211.P12009395683064402940.a, A108211.P17641433821935710279.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A108211

/-! ## A108211.P15920401881716591432

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=17, a(1)=65, a(2)=145`
-/

namespace A108211.P15920401881716591432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [17, 65, 145] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A108211.P15920401881716591432

namespace A108211

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P15920401881716591432.Spec : Prop :=
  ∀ n, P15920401881716591432.a n = A108211 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P15920401881716591432.correct : P15920401881716591432.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A108211, Nat.add_sub_cancel, A108211.P15920401881716591432.a, A108211.P17641433821935710279.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A108211, Nat.add_sub_cancel, A108211.P15920401881716591432.a, A108211.P17641433821935710279.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A108211

/-! ## A108211.P694587411656955751

`A053755(2*(n+1))`
-/

namespace A108211.P694587411656955751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053755 (2 * (n + 1))

end

end A108211.P694587411656955751

namespace A108211

/-- `A053755(2*(n+1))` -/
def P694587411656955751.Spec : Prop :=
  ∀ n, P694587411656955751.a n = A108211 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P694587411656955751.correct : P694587411656955751.Spec := by
  intro n
  simp only [A108211, Nat.add_sub_cancel, A108211.P694587411656955751.a, A108211.P17641433821935710279.a, A053755, A053755.P11748163540145338459.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108211

/-! ## A108211.P6341056985667818648

`A002522(4*(n+1))`
-/

namespace A108211.P6341056985667818648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (4 * (n + 1))

end

end A108211.P6341056985667818648

namespace A108211

/-- `A002522(4*(n+1))` -/
def P6341056985667818648.Spec : Prop :=
  ∀ n, P6341056985667818648.a n = A108211 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6341056985667818648.correct : P6341056985667818648.Spec := by
  intro n
  simp only [A108211, Nat.add_sub_cancel, A108211.P6341056985667818648.a, A108211.P17641433821935710279.a, A002522, A002522.P3778392011853271743.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108211

/-! ## A108211.P9909457851667580484

`record[xor(n, -4)²+1]`
-/

namespace A108211.P9909457851667580484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-4) ^ 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108211.P9909457851667580484

namespace A108211

/-- `record[xor(n, -4)²+1]` -/
def P9909457851667580484.Spec : Prop :=
  ∀ n, P9909457851667580484.a n = A108211 (n + 1)

end A108211

/-! ## A108211.P9988586613025475833

`∑[a(n-1)+32]` with `a(0)=17, a(1)=48`
-/

namespace A108211.P9988586613025475833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [17, 48] fun n f1 =>
  f1 (n - 1) + 32

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108211.P9988586613025475833

namespace A108211

/-- `∑[a(n-1)+32]` -/
def P9988586613025475833.Spec : Prop :=
  ∀ n, (P9988586613025475833.a n : ℤ) = A108211 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9988586613025475833.correct : P9988586613025475833.Spec := by
  sequence_tactic Tactics.keepers_merged [A108211] [A108211.P9988586613025475833.f1, A108211.P9988586613025475833.a, A108211.P17641433821935710279.a] []

end A108211

/-! ## A108211.P7192711236504868359

`record[or(1, (4*(1-n))²)]`
-/

namespace A108211.P7192711236504868359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((4 * (1 - (n : ℤ))) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108211.P7192711236504868359

namespace A108211

/-- `record[or(1, (4*(1-n))²)]` -/
def P7192711236504868359.Spec : Prop :=
  ∀ n, P7192711236504868359.a n = A108211 (n + 1)

end A108211

/-! ## A108211.P16401582791958939356

`record[xor(1, (4*(1-n))²)]`
-/

namespace A108211.P16401582791958939356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((4 * (1 - (n : ℤ))) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108211.P16401582791958939356

namespace A108211

/-- `record[xor(1, (4*(1-n))²)]` -/
def P16401582791958939356.Spec : Prop :=
  ∀ n, P16401582791958939356.a n = A108211 (n + 1)

end A108211

/-! ## A108211.P3405678554237446125

`or(1, (2*sqrt(n+1))^4)`
-/

namespace A108211.P3405678554237446125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (SequenceMachineLib.roundAway ((2 * Real.sqrt (n + 1 : ℝ)) ^ 4))

end

end A108211.P3405678554237446125

namespace A108211

/-- `or(1, (2*sqrt(n+1))^4)` -/
def P3405678554237446125.Spec : Prop :=
  ∀ n, P3405678554237446125.a n = A108211 (n + 1)

end A108211

/-! ## A108211.P3806977780294743307

`xor(1, (2*sqrt(n+1))^4)`
-/

namespace A108211.P3806977780294743307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (SequenceMachineLib.roundAway ((2 * Real.sqrt (n + 1 : ℝ)) ^ 4))

end

end A108211.P3806977780294743307

namespace A108211

/-- `xor(1, (2*sqrt(n+1))^4)` -/
def P3806977780294743307.Spec : Prop :=
  ∀ n, P3806977780294743307.a n = A108211 (n + 1)

end A108211

/-! ## A108211.P15523000908353521822

`Δ[C(4*n+3, 3)]/2`
-/

namespace A108211.P15523000908353521822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 * n + 3) 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / 2

end

end A108211.P15523000908353521822

namespace A108211

/-- `Δ[C(4*n+3, 3)]/2` -/
def P15523000908353521822.Spec : Prop :=
  ∀ n, P15523000908353521822.a n = (A108211 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15523000908353521822.correct : P15523000908353521822.Spec := by
  intro n
  simp only [A108211, Nat.add_sub_cancel, A108211.P15523000908353521822.f1, A108211.P15523000908353521822.a, A108211.P17641433821935710279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A108211

/-! ## A108211.P14600392363373305943

`filter[(n+1)²+1, and(5, #)]`
-/

namespace A108211.P14600392363373305943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.land 5 (f1 j) = 1) n)

end

end A108211.P14600392363373305943

namespace A108211

/-- `filter[(n+1)²+1, and(5, #)]` -/
def P14600392363373305943.Spec : Prop :=
  ∀ n, (P14600392363373305943.a n : ℤ) = A108211 (n + 1)

end A108211

/-! ## A108211.P15723338107412349216

`record[and(n-1, -4)²+1]`
-/

namespace A108211.P15723338107412349216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((n : ℤ) - 1) (-4) ^ 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108211.P15723338107412349216

namespace A108211

/-- `record[and(n-1, -4)²+1]` -/
def P15723338107412349216.Spec : Prop :=
  ∀ n, P15723338107412349216.a n = A108211 (n + 1)

end A108211

/-! ## A108211.P11660695880055688022

`record[lcm(4, (n+1)*(n+3))+5]`
-/

namespace A108211.P11660695880055688022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 ((n + 1) * (n + 3)) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108211.P11660695880055688022

namespace A108211

/-- `record[lcm(4, (n+1)*(n+3))+5]` -/
def P11660695880055688022.Spec : Prop :=
  ∀ n, (P11660695880055688022.a n : ℤ) = A108211 (n + 1)

end A108211

/-! ## A108211.P4837425857634809929

`Δ[A015219(n)/2]`
-/

namespace A108211.P4837425857634809929
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015219 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108211.P4837425857634809929

namespace A108211

/-- `Δ[A015219(n)/2]` -/
def P4837425857634809929.Spec : Prop :=
  ∀ n, P4837425857634809929.a n = (A108211 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4837425857634809929.correct : P4837425857634809929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108211] [A108211.P4837425857634809929.f1, A108211.P4837425857634809929.a, A108211.P17641433821935710279.a] [A015219, A015219.P6521829125013466642.a]

end A108211

/-! ## A108211.P9947549796351118825

`ceil(A158575(n+1)/2)`
-/

namespace A108211.P9947549796351118825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A158575 (n + 1) : ℚ) / 2⌉

end

end A108211.P9947549796351118825

namespace A108211

/-- `ceil(A158575(n+1)/2)` -/
def P9947549796351118825.Spec : Prop :=
  ∀ n, P9947549796351118825.a n = A108211 (n + 1)

end A108211

/-! ## A108211.P4424066400802362766

`ceil(A158638(n+1)/3)`
-/

namespace A108211.P4424066400802362766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A158638 (n + 1) : ℚ) / 3⌉

end

end A108211.P4424066400802362766

namespace A108211

/-- `ceil(A158638(n+1)/3)` -/
def P4424066400802362766.Spec : Prop :=
  ∀ n, P4424066400802362766.a n = A108211 (n + 1)

end A108211

/-! ## A108211.P18331829575947463169

`(A158563(n+1)+3)/2`
-/

namespace A108211.P18331829575947463169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158563 (n + 1) + 3 : ℚ) / 2

end

end A108211.P18331829575947463169

namespace A108211

/-- `(A158563(n+1)+3)/2` -/
def P18331829575947463169.Spec : Prop :=
  ∀ n, P18331829575947463169.a n = (A108211 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18331829575947463169.correct : P18331829575947463169.Spec := by
  intro n
  simp only [A108211, Nat.add_sub_cancel, A108211.P18331829575947463169.a, A108211.P17641433821935710279.a, A158563, A158563.P13902014769167631248.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108211

/-! ## A108211.P6632019848998735171

`(A158684(n+1)+5)/4`
-/

namespace A108211.P6632019848998735171
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158684 (n + 1) + 5 : ℚ) / 4

end

end A108211.P6632019848998735171

namespace A108211

/-- `(A158684(n+1)+5)/4` -/
def P6632019848998735171.Spec : Prop :=
  ∀ n, P6632019848998735171.a n = (A108211 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6632019848998735171.correct : P6632019848998735171.Spec := by
  intro n
  simp only [A108211, Nat.add_sub_cancel, A108211.P6632019848998735171.a, A108211.P17641433821935710279.a, A158684, A158684.P12772694682750737315.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108211

/-!
# A108213: a(0)=44; if n odd, a(n) = a(n-1)/2, otherwise a(n) = 4*a(n-1).

The programs for A108213, the canonical program `A108213.P11585684891601501796` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108213 has offset 0).

The definition of A108213 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108213.P11585684891601501796

`2*a(n-2)` with `a(0)=44, a(1)=22`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108213

/-- `2*a(n-2)` -/
def P11585684891601501796.Spec : Prop :=
  ∀ n, (P11585684891601501796.a n : ℤ) = A108213 n

theorem P11585684891601501796.correct : P11585684891601501796.Spec := by
  intro n
  simp only [A108213]

end A108213

/-! ## A108213.P9220667799734460505

`22*2^A028242(n)`
-/

namespace A108213.P9220667799734460505
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  22 * (2 : ℚ) ^ (A028242 n : ℤ)

end

end A108213.P9220667799734460505

namespace A108213

/-- `22*2^A028242(n)` -/
def P9220667799734460505.Spec : Prop :=
  ∀ n, P9220667799734460505.a n = (A108213 n : ℚ)

end A108213

/-! ## A108213.P6809875647248317272

`ogf((44+22x)/(1-2x^2))`
-/

namespace A108213.P6809875647248317272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [44, 22] [1, 0, -2] n

end

end A108213.P6809875647248317272

namespace A108213

/-- `ogf((44+22x)/(1-2x^2))` -/
def P6809875647248317272.Spec : Prop :=
  ∀ n, P6809875647248317272.a n = A108213 n

/-- Found by the tactic `generating_function`. -/
theorem P6809875647248317272.correct : P6809875647248317272.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108213, Nat.add_sub_cancel, A108213.P6809875647248317272.a, A108213.P11585684891601501796.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A108213

/-! ## A108213.P17830460553094869774

`a(n-2)+a(n-2)` with `a(0)=44, a(1)=22`
-/

namespace A108213.P17830460553094869774
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [44, 22] fun n a =>
  a (n - 2) + a (n - 2)

end

end A108213.P17830460553094869774

namespace A108213

/-- `a(n-2)+a(n-2)` -/
def P17830460553094869774.Spec : Prop :=
  ∀ n, (P17830460553094869774.a n : ℤ) = A108213 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17830460553094869774.correct : P17830460553094869774.Spec := by
  intro n
  simp only [A108213, Nat.add_sub_cancel, A108213.P17830460553094869774.a, A108213.P11585684891601501796.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108213

/-! ## A108213.P5371361769333356061

`A108732(n+2)`
-/

namespace A108213.P5371361769333356061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108732 (n + 2)

end

end A108213.P5371361769333356061

namespace A108213

/-- `A108732(n+2)` -/
def P5371361769333356061.Spec : Prop :=
  ∀ n, P5371361769333356061.a n = A108213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5371361769333356061.correct : P5371361769333356061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108213] [A108213.P5371361769333356061.a, A108213.P11585684891601501796.a] [A108732, A108732.P14442113377196548861.a]

end A108213

/-! ## A108213.P14579136402628578816

`2*A108732(n)`
-/

namespace A108213.P14579136402628578816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108732 n

end

end A108213.P14579136402628578816

namespace A108213

/-- `2*A108732(n)` -/
def P14579136402628578816.Spec : Prop :=
  ∀ n, P14579136402628578816.a n = A108213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14579136402628578816.correct : P14579136402628578816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108213] [A108213.P14579136402628578816.a, A108213.P11585684891601501796.a] [A108732, A108732.P14442113377196548861.a]

end A108213

/-! ## A108213.P12662407648198190764

`22*A135530(n)`
-/

namespace A108213.P12662407648198190764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  22 * A135530 n

end

end A108213.P12662407648198190764

namespace A108213

/-- `22*A135530(n)` -/
def P12662407648198190764.Spec : Prop :=
  ∀ n, P12662407648198190764.a n = A108213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12662407648198190764.correct : P12662407648198190764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108213] [A108213.P12662407648198190764.a, A108213.P11585684891601501796.a] [A135530, A135530.P18265954216865428694.a]

end A108213

/-! ## A108213.P8374389351090096434

`11*Δ[A079360(n)]`
-/

namespace A108213.P8374389351090096434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079360 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * (f1 (n + 1) - f1 n)

end

end A108213.P8374389351090096434

namespace A108213

/-- `11*Δ[A079360(n)]` -/
def P8374389351090096434.Spec : Prop :=
  ∀ n, P8374389351090096434.a n = A108213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8374389351090096434.correct : P8374389351090096434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108213] [A108213.P8374389351090096434.f1, A108213.P8374389351090096434.a, A108213.P11585684891601501796.a] [A079360, A079360.P8254351751828332288.a]

end A108213

/-! ## A108213.P16706587090103649760

`11*A143095(n+1)`
-/

namespace A108213.P16706587090103649760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A143095 (n + 1)

end

end A108213.P16706587090103649760

namespace A108213

/-- `11*A143095(n+1)` -/
def P16706587090103649760.Spec : Prop :=
  ∀ n, P16706587090103649760.a n = A108213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16706587090103649760.correct : P16706587090103649760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108213] [A108213.P16706587090103649760.a, A108213.P11585684891601501796.a] [A143095, A143095.P12742843081317708221.a]

end A108213

/-! ## A108213.P6727396322856160697

`11*A060546(xor(1, n+2))`
-/

namespace A108213.P6727396322856160697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A060546 (Nat.xor 1 (n + 2))

end

end A108213.P6727396322856160697

namespace A108213

/-- `11*A060546(xor(1, n+2))` -/
def P6727396322856160697.Spec : Prop :=
  ∀ n, P6727396322856160697.a n = A108213 n

end A108213

/-! ## A108213.P796216930870610081

`A005015(A028242(n)+1)`
-/

namespace A108213.P796216930870610081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005015 (A028242 n + 1).toNat

end

end A108213.P796216930870610081

namespace A108213

/-- `A005015(A028242(n)+1)` -/
def P796216930870610081.Spec : Prop :=
  ∀ n, P796216930870610081.a n = A108213 n

end A108213

/-! ## A108213.P8879239760200613811

`A123760(A142954(n+2))`
-/

namespace A108213.P8879239760200613811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123760 (A142954 (n + 2)).toNat

end

end A108213.P8879239760200613811

namespace A108213

/-- `A123760(A142954(n+2))` -/
def P8879239760200613811.Spec : Prop :=
  ∀ n, P8879239760200613811.a n = A108213 n

end A108213

/-! ## A108213.P15646090558510563117

`lcm(A040111(n), A135530(n+2))`
-/

namespace A108213.P15646090558510563117
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A040111 n) (A135530 (n + 2))

end

end A108213.P15646090558510563117

namespace A108213

/-- `lcm(A040111(n), A135530(n+2))` -/
def P15646090558510563117.Spec : Prop :=
  ∀ n, (P15646090558510563117.a n : ℤ) = A108213 n

end A108213

/-! ## A108213.P6385003282178755590

`2*A005015(A110657(2*n+1))`
-/

namespace A108213.P6385003282178755590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005015 (A110657 (2 * n + 1)).toNat

end

end A108213.P6385003282178755590

namespace A108213

/-- `2*A005015(A110657(2*n+1))` -/
def P6385003282178755590.Spec : Prop :=
  ∀ n, P6385003282178755590.a n = A108213 n

end A108213

/-! ## A108213.P16530492248801844318

`A147675(n+1)+A110287(n+1)/A135530(n+1)`
-/

namespace A108213.P16530492248801844318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A147675 (n + 1) : ℚ) + (A110287 (n + 1) : ℚ) / (A135530 (n + 1) : ℚ)

end

end A108213.P16530492248801844318

namespace A108213

/-- `A147675(n+1)+A110287(n+1)/A135530(n+1)` -/
def P16530492248801844318.Spec : Prop :=
  ∀ n, P16530492248801844318.a n = (A108213 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16530492248801844318.correct : P16530492248801844318.Spec := by
  sequence_tactic Tactics.window7_closers_references [A108213] [A108213.P16530492248801844318.a, A108213.P11585684891601501796.a] [A110287, A110287.P14797459151793831721.a, A135530, A135530.P18265954216865428694.a, A147675, A147675.P9559477392111750733.a]

end A108213

/-! ## A108213.P487496607874396209

`(A110287(n+1)+A020714(n+1))/A135530(n+1)`
-/

namespace A108213.P487496607874396209
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110287 (n + 1) + A020714 (n + 1) : ℚ) / (A135530 (n + 1) : ℚ)

end

end A108213.P487496607874396209

namespace A108213

/-- `(A110287(n+1)+A020714(n+1))/A135530(n+1)` -/
def P487496607874396209.Spec : Prop :=
  ∀ n, P487496607874396209.a n = (A108213 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P487496607874396209.correct : P487496607874396209.Spec := by
  sequence_tactic Tactics.window7_closers_references [A108213] [A108213.P487496607874396209.a, A108213.P11585684891601501796.a] [A020714, A020714.P4672987561035728998.a, A110287, A110287.P14797459151793831721.a, A135530, A135530.P18265954216865428694.a]

end A108213

/-!
# A108214: Denominator of the O(x^2) term in the Maclaurin series of the square of the Jacobi polynomial P^{a,b}_n(z) about z=1-x for real positive x.

The programs for A108214, the canonical program `A108214.P15719124206228036184` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108214 has offset 2).

The definition of A108214 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108214.P15719124206228036184

`4*(n+1)!*(n+2)!`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108214

/-- `4*(n+1)!*(n+2)!` -/
def P15719124206228036184.Spec : Prop :=
  ∀ n, (P15719124206228036184.a n : ℤ) = A108214 (n + 2)

theorem P15719124206228036184.correct : P15719124206228036184.Spec := by
  intro n
  simp only [A108214, Nat.add_sub_cancel]

end A108214

/-! ## A108214.P14905957970353431511

`4*∏[∑[2*(n+1)]]`
-/

namespace A108214.P14905957970353431511
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A108214.P14905957970353431511

namespace A108214

/-- `4*∏[∑[2*(n+1)]]` -/
def P14905957970353431511.Spec : Prop :=
  ∀ n, (P14905957970353431511.a n : ℤ) = A108214 (n + 2)

end A108214

/-! ## A108214.P13495372894905241839

`record[2*(n+1)*T(n-1,k-1)]` with `a(0)=8`
-/

namespace A108214.P13495372894905241839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8] fun n f1 =>
  2 * (n + 1) * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108214.P13495372894905241839

namespace A108214

/-- `record[2*(n+1)*T(n-1,k-1)]` -/
def P13495372894905241839.Spec : Prop :=
  ∀ n, (P13495372894905241839.a n : ℤ) = A108214 (n + 2)

end A108214

/-! ## A108214.P10593432913813785828

`(2*(n+2)!)²/(n+2)`
-/

namespace A108214.P10593432913813785828
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * Nat.factorial (n + 2)) ^ 2 : ℚ) / (n + 2 : ℚ)

end

end A108214.P10593432913813785828

namespace A108214

/-- `(2*(n+2)!)²/(n+2)` -/
def P10593432913813785828.Spec : Prop :=
  ∀ n, P10593432913813785828.a n = (A108214 (n + 2) : ℚ)

end A108214

/-! ## A108214.P16674921198813355156

`lcm(2, 4*∏[(n+1)*(n+2)])`
-/

namespace A108214.P16674921198813355156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (4 * (∏ j ∈ Finset.range (n + 1), f1 j))

end

end A108214.P16674921198813355156

namespace A108214

/-- `lcm(2, 4*∏[(n+1)*(n+2)])` -/
def P16674921198813355156.Spec : Prop :=
  ∀ n, (P16674921198813355156.a n : ℤ) = A108214 (n + 2)

end A108214

/-!
# A108215: 4-almost primes equal to the product of two successive semiprimes.

The programs for A108215, the canonical program `A108215.P414681337936929340` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108215 has offset 1).

The definition of A108215 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108215.P6181267947826332280

`Δ[A110208(n)]*A001358(n+2)`
-/

namespace A108215.P6181267947826332280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110208 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001358 (n + 2)

end

end A108215.P6181267947826332280

namespace A108215

/-- `Δ[A110208(n)]*A001358(n+2)` -/
def P6181267947826332280.Spec : Prop :=
  ∀ n, P6181267947826332280.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P18213955641528854319

`Δ[A110208(n)]*A176540(n+3)`
-/

namespace A108215.P18213955641528854319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110208 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A176540 (n + 3)

end

end A108215.P18213955641528854319

namespace A108215

/-- `Δ[A110208(n)]*A176540(n+3)` -/
def P18213955641528854319.Spec : Prop :=
  ∀ n, P18213955641528854319.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P11325104618995694129

`A001358(1+n)*A001358(n+2)`
-/

namespace A108215.P11325104618995694129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (1 + n) * A001358 (n + 2)

end

end A108215.P11325104618995694129

namespace A108215

/-- `A001358(1+n)*A001358(n+2)` -/
def P11325104618995694129.Spec : Prop :=
  ∀ n, P11325104618995694129.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P17168698106638994146

`A176540(2+n)*A176540(n+3)`
-/

namespace A108215.P17168698106638994146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (2 + n) * A176540 (n + 3)

end

end A108215.P17168698106638994146

namespace A108215

/-- `A176540(2+n)*A176540(n+3)` -/
def P17168698106638994146.Spec : Prop :=
  ∀ n, P17168698106638994146.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P414681337936929340

`sqrt(A074985(n+1)*A074985(n+2))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A108215

/-- `sqrt(A074985(n+1)*A074985(n+2))` -/
def P414681337936929340.Spec : Prop :=
  ∀ n, P414681337936929340.a n = (A108215 (n + 1) : ℝ)

end A108215

/-! ## A108215.P3586326041417861656

`(A186621(n+2)+1)*lt[1, A105700(n)]`
-/

namespace A108215.P3586326041417861656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A186621 (n + 2) + 1) * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ)

end

end A108215.P3586326041417861656

namespace A108215

/-- `(A186621(n+2)+1)*lt[1, A105700(n)]` -/
def P3586326041417861656.Spec : Prop :=
  ∀ n, P3586326041417861656.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P3115871056362418459

`(A186621(n+2)+1)*eq[2, A226378(n)]`
-/

namespace A108215.P3115871056362418459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A186621 (n + 2) + 1) * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A108215.P3115871056362418459

namespace A108215

/-- `(A186621(n+2)+1)*eq[2, A226378(n)]` -/
def P3115871056362418459.Spec : Prop :=
  ∀ n, P3115871056362418459.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P521025868694747846

`(A088707(n+2)-1)*eq[2, A226378(n)]`
-/

namespace A108215.P521025868694747846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A088707 (n + 2) - 1) * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A108215.P521025868694747846

namespace A108215

/-- `(A088707(n+2)-1)*eq[2, A226378(n)]` -/
def P521025868694747846.Spec : Prop :=
  ∀ n, P521025868694747846.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P8846068578528380059

`(A088707(n+2)-1)*A075818(n+1)/2`
-/

namespace A108215.P8846068578528380059
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A088707 (n + 2) - 1 : ℚ) * ((A075818 (n + 1) : ℚ) / 2)

end

end A108215.P8846068578528380059

namespace A108215

/-- `(A088707(n+2)-1)*A075818(n+1)/2` -/
def P8846068578528380059.Spec : Prop :=
  ∀ n, P8846068578528380059.a n = (A108215 (n + 1) : ℚ)

end A108215

/-! ## A108215.P2496994076267481932

`A129767(2*(n+1))*A129767(2*(n+2))`
-/

namespace A108215.P2496994076267481932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129767 (2 * (n + 1)) * A129767 (2 * (n + 2))

end

end A108215.P2496994076267481932

namespace A108215

/-- `A129767(2*(n+1))*A129767(2*(n+2))` -/
def P2496994076267481932.Spec : Prop :=
  ∀ n, P2496994076267481932.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P5033855378184777899

`(A088707(n+2)-1)*A207790(4*n+3)`
-/

namespace A108215.P5033855378184777899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A088707 (n + 2) - 1) * A207790 (4 * n + 3)

end

end A108215.P5033855378184777899

namespace A108215

/-- `(A088707(n+2)-1)*A207790(4*n+3)` -/
def P5033855378184777899.Spec : Prop :=
  ∀ n, P5033855378184777899.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P13791297068317222699

`eq[2, A226378(n)]*A032742(A075818(n+2))`
-/

namespace A108215.P13791297068317222699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) * A032742 (A075818 (n + 2)).toNat

end

end A108215.P13791297068317222699

namespace A108215

/-- `eq[2, A226378(n)]*A032742(A075818(n+2))` -/
def P13791297068317222699.Spec : Prop :=
  ∀ n, P13791297068317222699.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P10184937934105882208

`eq[2, A284289(n)]*A032742(A075818(n+2))`
-/

namespace A108215.P10184937934105882208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284289 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) * A032742 (A075818 (n + 2)).toNat

end

end A108215.P10184937934105882208

namespace A108215

/-- `eq[2, A284289(n)]*A032742(A075818(n+2))` -/
def P10184937934105882208.Spec : Prop :=
  ∀ n, P10184937934105882208.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P11064126444138058684

`∏{d}[A000040(n+1), A001358(A000005(#)+n)]`
-/

namespace A108215.P11064126444138058684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A001358 (A000005 d + (n : ℤ)).toNat

end

end A108215.P11064126444138058684

namespace A108215

/-- `∏{d}[A000040(n+1), A001358(A000005(#)+n)]` -/
def P11064126444138058684.Spec : Prop :=
  ∀ n, P11064126444138058684.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P5232888448941399075

`(A088707(n+1)-1)*A032742(A075818(n+2))`
-/

namespace A108215.P5232888448941399075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A088707 (n + 1) - 1) * A032742 (A075818 (n + 2)).toNat

end

end A108215.P5232888448941399075

namespace A108215

/-- `(A088707(n+1)-1)*A032742(A075818(n+2))` -/
def P5232888448941399075.Spec : Prop :=
  ∀ n, P5232888448941399075.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P17196874831105820062

`A075818(n+1)/2*A032742(A075818(n+2))`
-/

namespace A108215.P17196874831105820062
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075818 (n + 1) : ℚ) / 2 * (A032742 (A075818 (n + 2)).toNat : ℚ)

end

end A108215.P17196874831105820062

namespace A108215

/-- `A075818(n+1)/2*A032742(A075818(n+2))` -/
def P17196874831105820062.Spec : Prop :=
  ∀ n, P17196874831105820062.a n = (A108215 (n + 1) : ℚ)

end A108215

/-! ## A108215.P16979972904194051369

`∏{d}[A000040(n+1), A001358(A001221(#)+n+1)]`
-/

namespace A108215.P16979972904194051369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A001358 (A001221 d + (n + 1 : ℤ)).toNat

end

end A108215.P16979972904194051369

namespace A108215

/-- `∏{d}[A000040(n+1), A001358(A001221(#)+n+1)]` -/
def P16979972904194051369.Spec : Prop :=
  ∀ n, P16979972904194051369.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P17163721065217322829

`(eq[1, A064911(n+1)]+1)*A032742(A075818(n+2))`
-/

namespace A108215.P17163721065217322829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064911 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℤ) * A032742 (A075818 (n + 2)).toNat

end

end A108215.P17163721065217322829

namespace A108215

/-- `(eq[1, A064911(n+1)]+1)*A032742(A075818(n+2))` -/
def P17163721065217322829.Spec : Prop :=
  ∀ n, P17163721065217322829.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P8663335470670539682

`(eq[2, A001055(n+1)]+1)*A032742(A075818(n+2))`
-/

namespace A108215.P8663335470670539682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1 : ℤ) * A032742 (A075818 (n + 2)).toNat

end

end A108215.P8663335470670539682

namespace A108215

/-- `(eq[2, A001055(n+1)]+1)*A032742(A075818(n+2))` -/
def P8663335470670539682.Spec : Prop :=
  ∀ n, P8663335470670539682.a n = A108215 (n + 1)

end A108215

/-! ## A108215.P14327395703613341182

`(A088707(n+2)-1)*eq[2, A001222(A065033(2*n))]`
-/

namespace A108215.P14327395703613341182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A065033 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A088707 (n + 2) - 1) * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A108215.P14327395703613341182

namespace A108215

/-- `(A088707(n+2)-1)*eq[2, A001222(A065033(2*n))]` -/
def P14327395703613341182.Spec : Prop :=
  ∀ n, P14327395703613341182.a n = A108215 (n + 1)

end A108215

/-!
# A108216: Number of semiprimes between 10n and 10n + 9.

The programs for A108216, the canonical program `A108216.P14909083276844098734` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108216 has offset 0).

The definition of A108216 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108216.P1692698306584182516

`Δ[A072000(A313236(2*n))]`
-/

namespace A108216.P1692698306584182516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (A313236 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108216.P1692698306584182516

namespace A108216

/-- `Δ[A072000(A313236(2*n))]` -/
def P1692698306584182516.Spec : Prop :=
  ∀ n, P1692698306584182516.a n = A108216 n

end A108216

/-! ## A108216.P14909083276844098734

`Δ[A072000(record[A093178(5*n+4)])]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A108216

/-- `Δ[A072000(record[A093178(5*n+4)])]` -/
def P14909083276844098734.Spec : Prop :=
  ∀ n, P14909083276844098734.a n = A108216 n

theorem P14909083276844098734.correct : P14909083276844098734.Spec := by
  intro n
  simp only [A108216]

end A108216

/-! ## A108216.P4761576073375339722

`Δ[A072000(A004273(A008706(n)))]`
-/

namespace A108216.P4761576073375339722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (A004273 (A008706 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108216.P4761576073375339722

namespace A108216

/-- `Δ[A072000(A004273(A008706(n)))]` -/
def P4761576073375339722.Spec : Prop :=
  ∀ n, P4761576073375339722.a n = A108216 n

end A108216

/-! ## A108216.P6366255065651461361

`Δ[A072000(A004280(A016861(n)))]`
-/

namespace A108216.P6366255065651461361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (A004280 (A016861 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108216.P6366255065651461361

namespace A108216

/-- `Δ[A072000(A004280(A016861(n)))]` -/
def P6366255065651461361.Spec : Prop :=
  ∀ n, P6366255065651461361.a n = A108216 n

end A108216

/-! ## A108216.P488701595382870192

`Δ[A072000(A032793(A008458(n)))]`
-/

namespace A108216.P488701595382870192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (A032793 (A008458 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108216.P488701595382870192

namespace A108216

/-- `Δ[A072000(A032793(A008458(n)))]` -/
def P488701595382870192.Spec : Prop :=
  ∀ n, P488701595382870192.a n = A108216 n

end A108216

/-! ## A108216.P3270405625127263928

`Δ[A072000(A090771(A004277(n)))]`
-/

namespace A108216.P3270405625127263928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (A090771 (A004277 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108216.P3270405625127263928

namespace A108216

/-- `Δ[A072000(A090771(A004277(n)))]` -/
def P3270405625127263928.Spec : Prop :=
  ∀ n, P3270405625127263928.a n = A108216 n

end A108216

/-!
# A108217: a(0) = 1, a(1) = 1, a(n) = n! + (n-2)! for n >= 2.

The programs for A108217, there is no canonical definition to state claims against.
-/

/-! ## A108217.P12917324902433313787

`((1-n)²+n)*floor(n-atan(n))!`
-/

namespace A108217.P12917324902433313787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 - (n : ℤ)) ^ 2 + (n : ℤ)) * (Nat.factorial ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat : ℤ)

end

end A108217.P12917324902433313787

/-! ## A108217.P4266644833870082273

`floor(n-atan(n))!*A002061(n)`
-/

namespace A108217.P4266644833870082273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat : ℤ) * A002061 n

end

end A108217.P4266644833870082273

/-! ## A108217.P15757948998444060521

`A289207(n)!*A002061(n)`
-/

namespace A108217.P15757948998444060521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A289207 n).toNat : ℤ) * A002061 n

end

end A108217.P15757948998444060521

/-! ## A108217.P14060723096895071402

`A000142(n)+Δ[A003422(A289207(n))]`
-/

namespace A108217.P14060723096895071402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 (A289207 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n + (f1 (n + 1) - f1 n)

end

end A108217.P14060723096895071402

/-! ## A108217.P10313460193545524310

`Δ[A003422(n)+A003422(A289207(n))]`
-/

namespace A108217.P10313460193545524310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n + A003422 (A289207 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A108217.P10313460193545524310

/-! ## A108217.P672122495081371618

`A104150(A004442(n))+A104150(A014681(n))`
-/

namespace A108217.P672122495081371618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104150 (A004442 n).toNat + A104150 (A014681 n).toNat

end

end A108217.P672122495081371618

/-!
# A108218: Numbers of the form (11^i)*(12^j), with i, j >= 0.

The programs for A108218, the canonical program `A108218.P5732197991282048912` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108218 has offset 1).

The definition of A108218 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108218.P5732197991282048912

`A001021(A002262(n))*A033047(A130321(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108218

/-- `A001021(A002262(n))*A033047(A130321(n))` -/
def P5732197991282048912.Spec : Prop :=
  ∀ n, P5732197991282048912.a n = A108218 (n + 1)

theorem P5732197991282048912.correct : P5732197991282048912.Spec := by
  intro n
  simp only [A108218, Nat.add_sub_cancel]

end A108218

/-! ## A108218.P12538122696648843958

`A033047(A130321(n))*A038328(A112367(n))`
-/

namespace A108218.P12538122696648843958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033047 (A130321 n).toNat * A038328 (A112367 n).toNat

end

end A108218.P12538122696648843958

namespace A108218

/-- `A033047(A130321(n))*A038328(A112367(n))` -/
def P12538122696648843958.Spec : Prop :=
  ∀ n, P12538122696648843958.a n = A108218 (n + 1)

end A108218

/-! ## A108218.P1318115793036708153

`A165832(A130321(n))*A166671(A059268(n))`
-/

namespace A108218.P1318115793036708153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165832 (A130321 n).toNat * A166671 (A059268 n).toNat

end

end A108218.P1318115793036708153

namespace A108218

/-- `A165832(A130321(n))*A166671(A059268(n))` -/
def P1318115793036708153.Spec : Prop :=
  ∀ n, P1318115793036708153.a n = A108218 (n + 1)

end A108218

/-! ## A108218.P383819357775062268

`A038326(n)/A056926(A008459(n))`
-/

namespace A108218.P383819357775062268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038326 n : ℚ) / (A056926 (A008459 n).toNat : ℚ)

end

end A108218.P383819357775062268

namespace A108218

/-- `A038326(n)/A056926(A008459(n))` -/
def P383819357775062268.Spec : Prop :=
  ∀ n, P383819357775062268.a n = (A108218 (n + 1) : ℚ)

end A108218

/-! ## A108218.P10032117882439793649

`abs(A038326(n)/A118433(n))`
-/

namespace A108218.P10032117882439793649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A038326 n : ℚ) / (A118433 n : ℚ)|

end

end A108218.P10032117882439793649

namespace A108218

/-- `abs(A038326(n)/A118433(n))` -/
def P10032117882439793649.Spec : Prop :=
  ∀ n, P10032117882439793649.a n = (A108218 (n + 1) : ℚ)

end A108218

/-! ## A108218.P10162575677761114776

`A038326(n)/gcd(A000038(n), A118433(n))`
-/

namespace A108218.P10162575677761114776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038326 n : ℚ) / (Int.gcd (A000038 n) (A118433 n) : ℚ)

end

end A108218.P10162575677761114776

namespace A108218

/-- `A038326(n)/gcd(A000038(n), A118433(n))` -/
def P10162575677761114776.Spec : Prop :=
  ∀ n, P10162575677761114776.a n = (A108218 (n + 1) : ℚ)

end A108218

/-!
# A108219: Numbers n such that A001414(n) is a golden semiprime, where A001414 is the sum of primes dividing n (with repetition).

The programs for A108219, there is no canonical definition to state claims against.
-/

/-! ## A108219.P1354653503254863049

`eq[2, A029219(A107463(n))]`
-/

namespace A108219.P1354653503254863049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029219 (A107463 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108219.P1354653503254863049

/-! ## A108219.P3573926705176111564

`eq[6, A352792(A001414(n+1)+1)]+1`
-/

namespace A108219.P3573926705176111564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352792 (A001414 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A108219.P3573926705176111564

/-!
# A108221: Primes of the form ceiling(sqrt(prime(n))).

The programs for A108221, the canonical program `A108221.P9472332214346116562` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108221 has offset 1).

The definition of A108221 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A108222, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A108221.P9472332214346116562

`ceil(sqrt(A108222(n+1)))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A108221

/-- `ceil(sqrt(A108222(n+1)))` -/
def P9472332214346116562.Spec : Prop :=
  ∀ n, P9472332214346116562.a n = A108221 (n + 1)

theorem P9472332214346116562.correct : P9472332214346116562.Spec := by
  intro n
  simp only [A108221, Nat.add_sub_cancel]

end A108221

/-! ## A108221.P16055844854137469367

`p?[A104103(n+1)]`
-/

namespace A108221.P16055844854137469367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104103 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108221.P16055844854137469367

namespace A108221

/-- `p?[A104103(n+1)]` -/
def P16055844854137469367.Spec : Prop :=
  ∀ n, P16055844854137469367.a n = A108221 (n + 1)

end A108221

/-! ## A108221.P5871461146394915256

`p?[A000006(n+1)+1]`
-/

namespace A108221.P5871461146394915256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108221.P5871461146394915256

namespace A108221

/-- `p?[A000006(n+1)+1]` -/
def P5871461146394915256.Spec : Prop :=
  ∀ n, P5871461146394915256.a n = A108221 (n + 1)

end A108221

/-! ## A108221.P6435212701582101444

`p?[A161188(n+1)-n]`
-/

namespace A108221.P6435212701582101444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161188 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108221.P6435212701582101444

namespace A108221

/-- `p?[A161188(n+1)-n]` -/
def P6435212701582101444.Spec : Prop :=
  ∀ n, P6435212701582101444.a n = A108221 (n + 1)

end A108221

/-! ## A108221.P827614016611967515

`p?[ceil(sqrt(A000040(n+1)))]`
-/

namespace A108221.P827614016611967515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A000040 (n + 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108221.P827614016611967515

namespace A108221

/-- `p?[ceil(sqrt(A000040(n+1)))]` -/
def P827614016611967515.Spec : Prop :=
  ∀ n, P827614016611967515.a n = A108221 (n + 1)

end A108221

/-! ## A108221.P333446277992100280

`p?[round(sqrt(A000040(n)+a(n-1)))]` with `a(0)=1`
-/

namespace A108221.P333446277992100280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.roundAway (Real.sqrt (A000040 n + f1 (n - 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108221.P333446277992100280

namespace A108221

/-- `p?[round(sqrt(A000040(n)+a(n-1)))]` -/
def P333446277992100280.Spec : Prop :=
  ∀ n, P333446277992100280.a n = A108221 (n + 1)

end A108221

/-! ## A108221.P9562390967241742074

`p?[floor(sqrt(A000040(2*n+1-n)))+1]`
-/

namespace A108221.P9562390967241742074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A000040 ((2 * n : ℤ) + (1 - (n : ℤ))).toNat) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108221.P9562390967241742074

namespace A108221

/-- `p?[floor(sqrt(A000040(2*n+1-n)))+1]` -/
def P9562390967241742074.Spec : Prop :=
  ∀ n, P9562390967241742074.a n = A108221 (n + 1)

end A108221

/-! ## A108221.P7910690391535246621

`filter[A104103(n+1), A010051(#)]`
-/

namespace A108221.P7910690391535246621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104103 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A108221.P7910690391535246621

namespace A108221

/-- `filter[A104103(n+1), A010051(#)]` -/
def P7910690391535246621.Spec : Prop :=
  ∀ n, P7910690391535246621.a n = A108221 (n + 1)

end A108221

/-! ## A108221.P4857912958954428926

`filter[A104103(n+1), A080339(#)]`
-/

namespace A108221.P4857912958954428926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104103 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A108221.P4857912958954428926

namespace A108221

/-- `filter[A104103(n+1), A080339(#)]` -/
def P4857912958954428926.Spec : Prop :=
  ∀ n, P4857912958954428926.a n = A108221 (n + 1)

end A108221

/-! ## A108221.P4686009093748930843

`p?[A020639(n+1)-(n-floor(sqrt(n)))]`
-/

namespace A108221.P4686009093748930843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) - ((n : ℤ) - (Nat.sqrt n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108221.P4686009093748930843

namespace A108221

/-- `p?[A020639(n+1)-(n-floor(sqrt(n)))]` -/
def P4686009093748930843.Spec : Prop :=
  ∀ n, P4686009093748930843.a n = A108221 (n + 1)

end A108221

/-! ## A108221.P13335842123326105131

`p?[ceil(sqrt(A349826(n)))]`
-/

namespace A108221.P13335842123326105131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A349826 n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108221.P13335842123326105131

namespace A108221

/-- `p?[ceil(sqrt(A349826(n)))]` -/
def P13335842123326105131.Spec : Prop :=
  ∀ n, P13335842123326105131.a n = A108221 (n + 1)

end A108221

/-! ## A108221.P6359330255649004449

`A003059(A108222(n+1))`
-/

namespace A108221.P6359330255649004449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (A108222 (n + 1)).toNat

end

end A108221.P6359330255649004449

namespace A108221

/-- `A003059(A108222(n+1))` -/
def P6359330255649004449.Spec : Prop :=
  ∀ n, P6359330255649004449.a n = A108221 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6359330255649004449.correct : P6359330255649004449.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108221] [A108221.P6359330255649004449.a, A108221.P9472332214346116562.a] [A003059, A003059.P1258737259570017328.a, A108222, A108222.P17402844413063193059.f1, A108222.P17402844413063193059.f2, A108222.P17402844413063193059.a, A005171, A005171.P15860856746370777121.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A075119, A075119.P17054687099876462793.a, A000196, A000196.P15434771586934192083.a, A067815, A067815.P4190552477698997636.a]

end A108221

/-! ## A108221.P3691289450861433394

`p?[A003059(A000040(n+1))]`
-/

namespace A108221.P3691289450861433394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108221.P3691289450861433394

namespace A108221

/-- `p?[A003059(A000040(n+1))]` -/
def P3691289450861433394.Spec : Prop :=
  ∀ n, P3691289450861433394.a n = A108221 (n + 1)

end A108221

/-!
# A108222: Primes p such that ceiling(sqrt(p)) = prime.

The programs for A108222, the canonical program `A108222.P17402844413063193059` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108222 has offset 1).

The definition of A108222 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 270 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108222.P1610300842075930069

`eq[A002033(A000196(n)), A003415(n)]`
-/

namespace A108222.P1610300842075930069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (A000196 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108222.P1610300842075930069

namespace A108222

/-- `eq[A002033(A000196(n)), A003415(n)]` -/
def P1610300842075930069.Spec : Prop :=
  ∀ n, (P1610300842075930069.a n : ℤ) = A108222 (n + 1)

end A108222

/-! ## A108222.P6549956543163493492

`filter[A000040(n+1), A002033(A000196(#))]`
-/

namespace A108222.P6549956543163493492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A002033 (A000196 (f1 j).toNat).toNat = 1) n)

end

end A108222.P6549956543163493492

namespace A108222

/-- `filter[A000040(n+1), A002033(A000196(#))]` -/
def P6549956543163493492.Spec : Prop :=
  ∀ n, P6549956543163493492.a n = A108222 (n + 1)

end A108222

/-! ## A108222.P8568483144106450394

`eq[A001055(A003059(n+1)), A003415(n)]`
-/

namespace A108222.P8568483144106450394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (A003059 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108222.P8568483144106450394

namespace A108222

/-- `eq[A001055(A003059(n+1)), A003415(n)]` -/
def P8568483144106450394.Spec : Prop :=
  ∀ n, (P8568483144106450394.a n : ℤ) = A108222 (n + 1)

end A108222

/-! ## A108222.P14801638353162953541

`eq[A001055(A003059(n+1)), A018783(n)]`
-/

namespace A108222.P14801638353162953541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (A003059 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108222.P14801638353162953541

namespace A108222

/-- `eq[A001055(A003059(n+1)), A018783(n)]` -/
def P14801638353162953541.Spec : Prop :=
  ∀ n, (P14801638353162953541.a n : ℤ) = A108222 (n + 1)

end A108222

/-! ## A108222.P17402844413063193059

`eq[A005171(n+1)+1, A010051(A075119(n+1)+1)]+1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108222

/-- `eq[A005171(n+1)+1, A010051(A075119(n+1)+1)]+1` -/
def P17402844413063193059.Spec : Prop :=
  ∀ n, (P17402844413063193059.a n : ℤ) = A108222 (n + 1)

theorem P17402844413063193059.correct : P17402844413063193059.Spec := by
  intro n
  simp only [A108222, Nat.add_sub_cancel]

end A108222

/-!
# A108225: a(0) = 0, a(1) = 2; for n >= 2, a(n) = (a(n-1) + a(n-2))*(a(n-1) - a(n-2) + 1)/2.

The programs for A108225, the canonical program `A108225.P4355543073646989111` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108225 has offset 0).

The definition of A108225 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108225.P3715724545664102251

`(a(n-1)+a(n-2))*(a(n-1)-a(n-2)+1)/2` with `a(0)=0, a(1)=2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A108225.P3715724545664102251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 2] fun n a =>
  (a (n - 1) + a (n - 2)) * (a (n - 1) - a (n - 2) + 1) / 2

end

end A108225.P3715724545664102251

namespace A108225

/-- `(a(n-1)+a(n-2))*(a(n-1)-a(n-2)+1)/2` -/
def P3715724545664102251.Spec : Prop :=
  ∀ n, P3715724545664102251.a n = (A108225 n : ℚ)

end A108225

/-! ## A108225.P4355543073646989111

`A002658(n-1)+a(n-1)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108225

/-- `A002658(n-1)+a(n-1)` -/
def P4355543073646989111.Spec : Prop :=
  ∀ n, P4355543073646989111.a n = A108225 n

theorem P4355543073646989111.correct : P4355543073646989111.Spec := by
  intro n
  simp only [A108225]

end A108225

/-! ## A108225.P8505517784164374892

`record[C(T(n-1,k), 2)+2]` with `a(0)=0, a(1)=0`
-/

namespace A108225.P8505517784164374892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  Nat.choose (SequenceMachineLib.triUp f1 n) 2 + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108225.P8505517784164374892

namespace A108225

/-- `record[C(T(n-1,k), 2)+2]` -/
def P8505517784164374892.Spec : Prop :=
  ∀ n, (P8505517784164374892.a n : ℤ) = A108225 n

end A108225

/-! ## A108225.P13404475661522075390

`2+C(a(n-1), 2)` with `a(0)=0`
-/

namespace A108225.P13404475661522075390
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  2 + Nat.choose (a (n - 1)) 2

end

end A108225.P13404475661522075390

namespace A108225

/-- `2+C(a(n-1), 2)` -/
def P13404475661522075390.Spec : Prop :=
  ∀ n, (P13404475661522075390.a n : ℤ) = A108225 n

end A108225

/-! ## A108225.P8815974388624025922

`(a(n-1)²-a(n-1))/2+2` with `a(0)=0`
-/

namespace A108225.P8815974388624025922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (a (n - 1) ^ 2 - a (n - 1)) / 2 + 2

end

end A108225.P8815974388624025922

namespace A108225

/-- `(a(n-1)²-a(n-1))/2+2` -/
def P8815974388624025922.Spec : Prop :=
  ∀ n, P8815974388624025922.a n = (A108225 n : ℚ)

end A108225

/-!
# A108226: Primes p such that p + 8^k is composite for all k >= 0.

The programs for A108226, there is no canonical definition to state claims against.
-/

/-! ## A108226.P12235424040858950484

`∪[A045473(n+1), A132255(n+1)]`
-/

namespace A108226.P12235424040858950484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132255 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A108226.P12235424040858950484

/-! ## A108226.P16272656196467661001

`p?[eq[1, A018789(A263323(n+1))]]`
-/

namespace A108226.P16272656196467661001
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018789 (A263323 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A108226.P16272656196467661001

/-! ## A108226.P4758764519679468960

`eq[A018789(A263323(n+1)), A166974(n)]`
-/

namespace A108226.P4758764519679468960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018789 (A263323 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166974 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108226.P4758764519679468960

/-!
# A108227: a(n) is the least number of prime factors for any abundant number with p_n (the n-th prime) as its least factor.

The programs for A108227, there is no canonical definition to state claims against.
-/

/-! ## A108227.P7494056411202980318

`A107705(1+n)+A000007(n)`
-/

namespace A108227.P7494056411202980318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (1 + n) + A000007 n

end

end A108227.P7494056411202980318

/-! ## A108227.P2567161039915126056

`A107705(n+1)+char[A332180(n)]`
-/

namespace A108227.P2567161039915126056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332180 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A108227.P2567161039915126056

/-! ## A108227.P7189592514049455104

`A107705(n+1)+A028310(n)-n`
-/

namespace A108227.P7189592514049455104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + (A028310 n - (n : ℤ))

end

end A108227.P7189592514049455104

/-! ## A108227.P6269911519681223581

`A107705(n+1)+char[A137737(n+5)]`
-/

namespace A108227.P6269911519681223581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137737 (n + 5)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A108227.P6269911519681223581

/-! ## A108227.P10958427965583336919

`A107705(n+1)+A010051(2*(n+1))`
-/

namespace A108227.P10958427965583336919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + A010051 (2 * (n + 1))

end

end A108227.P10958427965583336919

/-! ## A108227.P2871427116038531510

`A107705(n+1)+A007814(A008574(n)+1)`
-/

namespace A108227.P2871427116038531510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + A007814 (A008574 n + 1).toNat

end

end A108227.P2871427116038531510

/-! ## A108227.P6913670212424312482

`A107705(n+1)+A015899(A080588(n)-n)`
-/

namespace A108227.P6913670212424312482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + A015899 (A080588 n - (n : ℤ)).toNat

end

end A108227.P6913670212424312482

/-! ## A108227.P15159869788633991822

`A107705(n+1)+A015899(A008574(n)-(n+1))`
-/

namespace A108227.P15159869788633991822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + A015899 (A008574 n - (n + 1 : ℤ)).toNat

end

end A108227.P15159869788633991822

/-! ## A108227.P12152338033771132118

`A007707(n+1)+A107705(n+1)-A007684(n+1)`
-/

namespace A108227.P12152338033771132118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007707 (n + 1) + (A107705 (n + 1) - A007684 (n + 1))

end

end A108227.P12152338033771132118

/-! ## A108227.P17618468893477123518

`A107705(n+1)+val(A069782(n+2), A107705(n+1))`
-/

namespace A108227.P17618468893477123518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + (SequenceMachineLib.valuation (A069782 (n + 2)).toNat (A107705 (n + 1)).toNat : ℤ)

end

end A108227.P17618468893477123518

/-! ## A108227.P2233811474521849814

`A107705(n+1)+A008683(A001597(n+1))`
-/

namespace A108227.P2233811474521849814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + A008683 (A001597 (n + 1)).toNat

end

end A108227.P2233811474521849814

/-! ## A108227.P17612941984621884004

`A107705(n+1)+A015899(A080588(3*n))`
-/

namespace A108227.P17612941984621884004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + A015899 (A080588 (3 * n)).toNat

end

end A108227.P17612941984621884004

/-! ## A108227.P9339956562575822682

`A107705(n+1)+A008683((n+1)²)`
-/

namespace A108227.P9339956562575822682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107705 (n + 1) + A008683 ((n + 1) ^ 2)

end

end A108227.P9339956562575822682

/-!
# A108228: a(n) = (A003961(n) - 1)/2, a permutation of the nonnegative integers.

The programs for A108228, the canonical program `A108228.P1519769312143049482` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108228 has offset 1).

The definition of A108228 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108228.P1519769312143049482

`(A003961(n+1)-1)/2`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108228

/-- `(A003961(n+1)-1)/2` -/
def P1519769312143049482.Spec : Prop :=
  ∀ n, P1519769312143049482.a n = (A108228 (n + 1) : ℚ)

end A108228

/-! ## A108228.P4147412845193198738

`A253885(n)/2`
-/

namespace A108228.P4147412845193198738
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253885 n : ℚ) / 2

end

end A108228.P4147412845193198738

namespace A108228

/-- `A253885(n)/2` -/
def P4147412845193198738.Spec : Prop :=
  ∀ n, P4147412845193198738.a n = (A108228 (n + 1) : ℚ)

end A108228

/-! ## A108228.P767648293411227435

`A048673(1+n)-1`
-/

namespace A108228.P767648293411227435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048673 (1 + n) - 1

end

end A108228.P767648293411227435

namespace A108228

/-- `A048673(1+n)-1` -/
def P767648293411227435.Spec : Prop :=
  ∀ n, P767648293411227435.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P8507479329258662148

`A349573(1+n)+n`
-/

namespace A108228.P8507479329258662148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349573 (1 + n) + (n : ℤ)

end

end A108228.P8507479329258662148

namespace A108228

/-- `A349573(1+n)+n` -/
def P8507479329258662148.Spec : Prop :=
  ∀ n, P8507479329258662148.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P11849291578755202111

`floor(A003961(1+n)/2)`
-/

namespace A108228.P11849291578755202111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A003961 (1 + n) : ℚ) / 2⌋

end

end A108228.P11849291578755202111

namespace A108228

/-- `floor(A003961(1+n)/2)` -/
def P11849291578755202111.Spec : Prop :=
  ∀ n, P11849291578755202111.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P9983728374331558043

`floor(A249734(n+1)/6)`
-/

namespace A108228.P9983728374331558043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A249734 (n + 1) : ℚ) / 6⌋

end

end A108228.P9983728374331558043

namespace A108228

/-- `floor(A249734(n+1)/6)` -/
def P9983728374331558043.Spec : Prop :=
  ∀ n, P9983728374331558043.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P6487205171451942853

`floor(sinh(log(A045965(n+1))))`
-/

namespace A108228.P6487205171451942853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh (Real.log (A045965 (n + 1) : ℝ))⌋

end

end A108228.P6487205171451942853

namespace A108228

/-- `floor(sinh(log(A045965(n+1))))` -/
def P6487205171451942853.Spec : Prop :=
  ∀ n, P6487205171451942853.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P3295987007701057675

`A243501(n+1)/2-1`
-/

namespace A108228.P3295987007701057675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A243501 (n + 1) : ℚ) / 2 - 1

end

end A108228.P3295987007701057675

namespace A108228

/-- `A243501(n+1)/2-1` -/
def P3295987007701057675.Spec : Prop :=
  ∀ n, P3295987007701057675.a n = (A108228 (n + 1) : ℚ)

end A108228

/-! ## A108228.P10957116438057839486

`(A336853(n+1)+n)/2`
-/

namespace A108228.P10957116438057839486
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A336853 (n + 1) + (n : ℤ) : ℚ) / 2

end

end A108228.P10957116438057839486

namespace A108228

/-- `(A336853(n+1)+n)/2` -/
def P10957116438057839486.Spec : Prop :=
  ∀ n, P10957116438057839486.a n = (A108228 (n + 1) : ℚ)

end A108228

/-! ## A108228.P6109137973208182153

`A378751(n+1)+A286385(n+1)`
-/

namespace A108228.P6109137973208182153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378751 (n + 1) + A286385 (n + 1)

end

end A108228.P6109137973208182153

namespace A108228

/-- `A378751(n+1)+A286385(n+1)` -/
def P6109137973208182153.Spec : Prop :=
  ∀ n, P6109137973208182153.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P12074301375917396338

`A003961(n+1)%A048673(n+1)`
-/

namespace A108228.P12074301375917396338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003961 (n + 1)) (A048673 (n + 1))

end

end A108228.P12074301375917396338

namespace A108228

/-- `A003961(n+1)%A048673(n+1)` -/
def P12074301375917396338.Spec : Prop :=
  ∀ n, P12074301375917396338.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P9719394077833067678

`A045965(n+1)%A048673(n+1)`
-/

namespace A108228.P9719394077833067678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045965 (n + 1)) (A048673 (n + 1))

end

end A108228.P9719394077833067678

namespace A108228

/-- `A045965(n+1)%A048673(n+1)` -/
def P9719394077833067678.Spec : Prop :=
  ∀ n, P9719394077833067678.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P2326913953651116852

`∑{d}[n+1, A336854(#)*A346234((n+1)/#)]`
-/

namespace A108228.P2326913953651116852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A336854 d * A346234 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A108228.P2326913953651116852

namespace A108228

/-- `∑{d}[n+1, A336854(#)*A346234((n+1)/#)]` -/
def P2326913953651116852.Spec : Prop :=
  ∀ n, P2326913953651116852.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P9925750938757549587

`A245447(A064216(n+1))-1`
-/

namespace A108228.P9925750938757549587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245447 (A064216 (n + 1)).toNat - 1

end

end A108228.P9925750938757549587

namespace A108228

/-- `A245447(A064216(n+1))-1` -/
def P9925750938757549587.Spec : Prop :=
  ∀ n, P9925750938757549587.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P14512285304224345768

`A245447(A064989(2*n+1))-1`
-/

namespace A108228.P14512285304224345768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245447 (A064989 (2 * n + 1)).toNat - 1

end

end A108228.P14512285304224345768

namespace A108228

/-- `A245447(A064989(2*n+1))-1` -/
def P14512285304224345768.Spec : Prop :=
  ∀ n, P14512285304224345768.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P6328924072449589901

`A249810(2*(n+1))-1`
-/

namespace A108228.P6328924072449589901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249810 (2 * (n + 1)) - 1

end

end A108228.P6328924072449589901

namespace A108228

/-- `A249810(2*(n+1))-1` -/
def P6328924072449589901.Spec : Prop :=
  ∀ n, P6328924072449589901.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P6852845076543517043

`A249820(2*(n+1))+n`
-/

namespace A108228.P6852845076543517043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249820 (2 * (n + 1)) + (n : ℤ)

end

end A108228.P6852845076543517043

namespace A108228

/-- `A249820(2*(n+1))+n` -/
def P6852845076543517043.Spec : Prop :=
  ∀ n, P6852845076543517043.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P15718308681362601677

`A283464(2*(n+1))-1`
-/

namespace A108228.P15718308681362601677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283464 (2 * (n + 1)) - 1

end

end A108228.P15718308681362601677

namespace A108228

/-- `A283464(2*(n+1))-1` -/
def P15718308681362601677.Spec : Prop :=
  ∀ n, P15718308681362601677.a n = A108228 (n + 1)

end A108228

/-! ## A108228.P14931139367188546087

`fo[A064216(n+1)-1]`
-/

namespace A108228.P14931139367188546087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064216 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A108228.P14931139367188546087

namespace A108228

/-- `fo[A064216(n+1)-1]` -/
def P14931139367188546087.Spec : Prop :=
  ∀ n, (P14931139367188546087.a n : ℤ) = A108228 (n + 1)

end A108228

/-! ## A108228.P17196398466749037660

`A023443(A048673(n+1))`
-/

namespace A108228.P17196398466749037660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A048673 (n + 1)).toNat

end

end A108228.P17196398466749037660

namespace A108228

/-- `A023443(A048673(n+1))` -/
def P17196398466749037660.Spec : Prop :=
  ∀ n, P17196398466749037660.a n = A108228 (n + 1)

end A108228

/-!
# A108229: n occurs Lucas number L(n) times (A000204).

The programs for A108229, the canonical program `A108229.P10840528410335483622` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108229 has offset 1).

The definition of A108229 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108229.P3438326043898037207

`fp[∑[ϕ^n]-2]`
-/

namespace A108229.P3438326043898037207
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio ^ n

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A108229.P3438326043898037207

namespace A108229

/-- `fp[∑[ϕ^n]-2]` -/
def P3438326043898037207.Spec : Prop :=
  ∀ n, (P3438326043898037207.a n : ℤ) = A108229 (n + 1)

end A108229

/-! ## A108229.P10840528410335483622

`∑[char[round(ϕ^n)-3]]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108229

/-- `∑[char[round(ϕ^n)-3]]` -/
def P10840528410335483622.Spec : Prop :=
  ∀ n, (P10840528410335483622.a n : ℤ) = A108229 (n + 1)

theorem P10840528410335483622.correct : P10840528410335483622.Spec := by
  intro n
  simp only [A108229, Nat.add_sub_cancel]

end A108229

/-! ## A108229.P1349153274167946442

`a(ceil((n-3)/ϕ))+1` with `a(0)=1, a(1)=2`
-/

namespace A108229.P1349153274167946442
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a ⌈((n : ℤ) - 3 : ℝ) / Real.goldenRatio⌉.toNat + 1

end

end A108229.P1349153274167946442

namespace A108229

/-- `a(ceil((n-3)/ϕ))+1` -/
def P1349153274167946442.Spec : Prop :=
  ∀ n, (P1349153274167946442.a n : ℤ) = A108229 (n + 1)

end A108229

/-! ## A108229.P16567372918856334179

`A130245(3+n)-2`
-/

namespace A108229.P16567372918856334179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130245 (3 + n) - 2

end

end A108229.P16567372918856334179

namespace A108229

/-- `A130245(3+n)-2` -/
def P16567372918856334179.Spec : Prop :=
  ∀ n, P16567372918856334179.a n = A108229 (n + 1)

end A108229

/-! ## A108229.P6811364962230927197

`fp[A027961(n+1)]+1`
-/

namespace A108229.P6811364962230927197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027961 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A108229.P6811364962230927197

namespace A108229

/-- `fp[A027961(n+1)]+1` -/
def P6811364962230927197.Spec : Prop :=
  ∀ n, (P6811364962230927197.a n : ℤ) = A108229 (n + 1)

end A108229

/-! ## A108229.P14479835818729454051

`fp[A206417(n+1)+1]+1`
-/

namespace A108229.P14479835818729454051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206417 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A108229.P14479835818729454051

namespace A108229

/-- `fp[A206417(n+1)+1]+1` -/
def P14479835818729454051.Spec : Prop :=
  ∀ n, (P14479835818729454051.a n : ℤ) = A108229 (n + 1)

end A108229

/-! ## A108229.P565340828722497943

`A130241(3+n)-1`
-/

namespace A108229.P565340828722497943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130241 (3 + n) - 1

end

end A108229.P565340828722497943

namespace A108229

/-- `A130241(3+n)-1` -/
def P565340828722497943.Spec : Prop :=
  ∀ n, P565340828722497943.a n = A108229 (n + 1)

end A108229

/-! ## A108229.P9219176451451675703

`A130247(n+3)-1`
-/

namespace A108229.P9219176451451675703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130247 (n + 3) - 1

end

end A108229.P9219176451451675703

namespace A108229

/-- `A130247(n+3)-1` -/
def P9219176451451675703.Spec : Prop :=
  ∀ n, P9219176451451675703.a n = A108229 (n + 1)

end A108229

/-! ## A108229.P1705649048448721354

`A130248(n+3)-A130243(n+2)`
-/

namespace A108229.P1705649048448721354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130248 (n + 3) - A130243 (n + 2)

end

end A108229.P1705649048448721354

namespace A108229

/-- `A130248(n+3)-A130243(n+2)` -/
def P1705649048448721354.Spec : Prop :=
  ∀ n, P1705649048448721354.a n = A108229 (n + 1)

end A108229

/-! ## A108229.P15346167865805406574

`A084558(A008581(n+1))`
-/

namespace A108229.P15346167865805406574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084558 (A008581 (n + 1)).toNat

end

end A108229.P15346167865805406574

namespace A108229

/-- `A084558(A008581(n+1))` -/
def P15346167865805406574.Spec : Prop :=
  ∀ n, P15346167865805406574.a n = A108229 (n + 1)

end A108229

/-!
# A108230: a(1) = 0, a(n) = prime index of A088387(n).

The programs for A108230, there is no canonical definition to state claims against.
-/

/-! ## A108230.P10301753570251030907

`A000720(A088387(n+1))`
-/

namespace A108230.P10301753570251030907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A088387 (n + 1)).toNat

end

end A108230.P10301753570251030907

/-! ## A108230.P16573094114900987792

`A055396(A034699(1+n))`
-/

namespace A108230.P16573094114900987792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A034699 (1 + n)).toNat

end

end A108230.P16573094114900987792

/-! ## A108230.P9473200941159490221

`A061395(A034699(n+1))`
-/

namespace A108230.P9473200941159490221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A034699 (n + 1)).toNat

end

end A108230.P9473200941159490221

/-! ## A108230.P16126521180069215549

`A066328(A034699((n+1)²))`
-/

namespace A108230.P16126521180069215549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (A034699 ((n + 1) ^ 2)).toNat

end

end A108230.P16126521180069215549

/-! ## A108230.P4236978334228923174

`A381132(A088387((n+1)²))`
-/

namespace A108230.P4236978334228923174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381132 (A088387 ((n + 1) ^ 2)).toNat

end

end A108230.P4236978334228923174

/-! ## A108230.P18085673124296900736

`A289508(A034699(n+1)²)`
-/

namespace A108230.P18085673124296900736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (A034699 (n + 1) ^ 2).toNat

end

end A108230.P18085673124296900736

/-! ## A108230.P512933120266924455

`A363942(A327393(n+1))`
-/

namespace A108230.P512933120266924455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363942 (A327393 (n + 1)).toNat

end

end A108230.P512933120266924455

/-!
# A108232: Numbers n such that 11*n - 7 is prime.

The programs for A108232, the canonical program `A108232.P17544376485331446930` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108232 has offset 1).

The definition of A108232 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108232.P3516768314306811864

`A154607(1+n)+1`
-/

namespace A108232.P3516768314306811864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154607 (1 + n) + 1

end

end A108232.P3516768314306811864

namespace A108232

/-- `A154607(1+n)+1` -/
def P3516768314306811864.Spec : Prop :=
  ∀ n, P3516768314306811864.a n = A108232 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3516768314306811864.correct : P3516768314306811864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108232] [A108232.P3516768314306811864.a, A108232.P17544376485331446930.a] [A141851, A141851.P13840469523401039223.f1, A141851.P13840469523401039223.f2, A141851.P13840469523401039223.a, A154607, A154607.P3494488183203879485.a, A142051, A142051.P11565715162518936311.f1, A142051.P11565715162518936311.a, A142064, A142064.P13407911316614423869.f1, A142064.P13407911316614423869.a]

end A108232

/-! ## A108232.P17544376485331446930

`ceil(A141851(1+n)/11)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108232

/-- `ceil(A141851(1+n)/11)` -/
def P17544376485331446930.Spec : Prop :=
  ∀ n, P17544376485331446930.a n = A108232 (n + 1)

theorem P17544376485331446930.correct : P17544376485331446930.Spec := by
  intro n
  simp only [A108232, Nat.add_sub_cancel]

end A108232

/-! ## A108232.P5002440685392425774

`ceil(p?[A017437(n)]/11)`
-/

namespace A108232.P5002440685392425774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017437 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 11⌉

end

end A108232.P5002440685392425774

namespace A108232

/-- `ceil(p?[A017437(n)]/11)` -/
def P5002440685392425774.Spec : Prop :=
  ∀ n, P5002440685392425774.a n = A108232 (n + 1)

end A108232

/-! ## A108232.P8916608090981904900

`A014681(A154607(n+1))`
-/

namespace A108232.P8916608090981904900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A154607 (n + 1)).toNat

end

end A108232.P8916608090981904900

namespace A108232

/-- `A014681(A154607(n+1))` -/
def P8916608090981904900.Spec : Prop :=
  ∀ n, P8916608090981904900.a n = A108232 (n + 1)

end A108232

/-! ## A108232.P17581415317598074694

`lt[A001222(11*n+4), 2]+1`
-/

namespace A108232.P17581415317598074694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (11 * n + 4)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A108232.P17581415317598074694

namespace A108232

/-- `lt[A001222(11*n+4), 2]+1` -/
def P17581415317598074694.Spec : Prop :=
  ∀ n, (P17581415317598074694.a n : ℤ) = A108232 (n + 1)

end A108232

/-! ## A108232.P9230418424673049561

`eq[1, A001222(8*n+4+3*n)]+1`
-/

namespace A108232.P9230418424673049561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (8 * n + 4 + 3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A108232.P9230418424673049561

namespace A108232

/-- `eq[1, A001222(8*n+4+3*n)]+1` -/
def P9230418424673049561.Spec : Prop :=
  ∀ n, (P9230418424673049561.a n : ℤ) = A108232 (n + 1)

end A108232

/-! ## A108232.P9542509613848790033

`lt[A000005(2*(6*n+1)-n+2), 3]+1`
-/

namespace A108232.P9542509613848790033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((2 * (6 * n + 1) : ℤ) - (n : ℤ) + 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A108232.P9542509613848790033

namespace A108232

/-- `lt[A000005(2*(6*n+1)-n+2), 3]+1` -/
def P9542509613848790033.Spec : Prop :=
  ∀ n, (P9542509613848790033.a n : ℤ) = A108232 (n + 1)

end A108232

/-! ## A108232.P3592193225087592657

`eq[2, A000005(A017437(A014681(n)))]`
-/

namespace A108232.P3592193225087592657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A017437 (A014681 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108232.P3592193225087592657

namespace A108232

/-- `eq[2, A000005(A017437(A014681(n)))]` -/
def P3592193225087592657.Spec : Prop :=
  ∀ n, (P3592193225087592657.a n : ℤ) = A108232 (n + 1)

end A108232

/-! ## A108232.P7832431530428108903

`eq[A000203(A017437(n)), A017449(n)]+1`
-/

namespace A108232.P7832431530428108903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A017437 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017449 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A108232.P7832431530428108903

namespace A108232

/-- `eq[A000203(A017437(n)), A017449(n)]+1` -/
def P7832431530428108903.Spec : Prop :=
  ∀ n, (P7832431530428108903.a n : ℤ) = A108232 (n + 1)

end A108232

/-! ## A108232.P6078090582788289618

`lt[A000203(A017437(n)), A017461(n)]+1`
-/

namespace A108232.P6078090582788289618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A017437 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017461 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A108232.P6078090582788289618

namespace A108232

/-- `lt[A000203(A017437(n)), A017461(n)]+1` -/
def P6078090582788289618.Spec : Prop :=
  ∀ n, (P6078090582788289618.a n : ℤ) = A108232 (n + 1)

end A108232

/-! ## A108232.P2820486987532655268

`A194524(A141851(n+1))`
-/

namespace A108232.P2820486987532655268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194524 (A141851 (n + 1)).toNat

end

end A108232.P2820486987532655268

namespace A108232

/-- `A194524(A141851(n+1))` -/
def P2820486987532655268.Spec : Prop :=
  ∀ n, P2820486987532655268.a n = A108232 (n + 1)

end A108232

/-!
# A108233: Numbers n such that 11*n + 5 is prime.

The programs for A108233, the canonical program `A108233.P14032873285470875743` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108233 has offset 1).

The definition of A108233 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7853 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108233.P14032873285470875743

`floor(p?[a(n-1)+11]/11)` with `a(0)=5`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108233

/-- `floor(p?[a(n-1)+11]/11)` -/
def P14032873285470875743.Spec : Prop :=
  ∀ n, P14032873285470875743.a n = A108233 (n + 1)

theorem P14032873285470875743.correct : P14032873285470875743.Spec := by
  intro n
  simp only [A108233, Nat.add_sub_cancel]

end A108233

/-! ## A108233.P16882761945035963632

`round(p?[a(n-1)+11]/11)` with `a(0)=10, a(1)=5`
-/

namespace A108233.P16882761945035963632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [10, 5] fun n f1 =>
  f1 (n - 1) + 11

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 11)

end

end A108233.P16882761945035963632

namespace A108233

/-- `round(p?[a(n-1)+11]/11)` -/
def P16882761945035963632.Spec : Prop :=
  ∀ n, P16882761945035963632.a n = A108233 (n + 1)

end A108233

/-! ## A108233.P10031032932851386601

`ceil(p?[a(n-1)+11]/11)-1` with `a(0)=6, a(1)=5`
-/

namespace A108233.P10031032932851386601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 5] fun n f1 =>
  f1 (n - 1) + 11

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 11⌉ - 1

end

end A108233.P10031032932851386601

namespace A108233

/-- `ceil(p?[a(n-1)+11]/11)-1` -/
def P10031032932851386601.Spec : Prop :=
  ∀ n, P10031032932851386601.a n = A108233 (n + 1)

end A108233

/-! ## A108233.P7205782054712011575

`comp[A153381(n+1)]`
-/

namespace A108233.P7205782054712011575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153381 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A108233.P7205782054712011575

namespace A108233

/-- `comp[A153381(n+1)]` -/
def P7205782054712011575.Spec : Prop :=
  ∀ n, (P7205782054712011575.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P17076912341278206138

`eq[1, A001222(11*n+5)]`
-/

namespace A108233.P17076912341278206138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (11 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108233.P17076912341278206138

namespace A108233

/-- `eq[1, A001222(11*n+5)]` -/
def P17076912341278206138.Spec : Prop :=
  ∀ n, (P17076912341278206138.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P5088180961726232799

`eq[2, A000005(11*n+5)]`
-/

namespace A108233.P5088180961726232799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (11 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108233.P5088180961726232799

namespace A108233

/-- `eq[2, A000005(11*n+5)]` -/
def P5088180961726232799.Spec : Prop :=
  ∀ n, (P5088180961726232799.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P15335758135998662886

`lt[2*n, A020639(11*n+5)]`
-/

namespace A108233.P15335758135998662886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (11 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A108233.P15335758135998662886

namespace A108233

/-- `lt[2*n, A020639(11*n+5)]` -/
def P15335758135998662886.Spec : Prop :=
  ∀ n, (P15335758135998662886.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P2618505464907183274

`eq[A000010(A017449(n)), A017437(n)]`
-/

namespace A108233.P2618505464907183274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A017449 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017437 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108233.P2618505464907183274

namespace A108233

/-- `eq[A000010(A017449(n)), A017437(n)]` -/
def P2618505464907183274.Spec : Prop :=
  ∀ n, (P2618505464907183274.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P2128252607002061579

`eq[A000203(A017449(n)), A017461(n)]`
-/

namespace A108233.P2128252607002061579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A017449 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017461 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108233.P2128252607002061579

namespace A108233

/-- `eq[A000203(A017449(n)), A017461(n)]` -/
def P2128252607002061579.Spec : Prop :=
  ∀ n, (P2128252607002061579.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P10640032314228000029

`lt[A008593(n), A000010(A017449(n))]`
-/

namespace A108233.P10640032314228000029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A017449 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108233.P10640032314228000029

namespace A108233

/-- `lt[A008593(n), A000010(A017449(n))]` -/
def P10640032314228000029.Spec : Prop :=
  ∀ n, (P10640032314228000029.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P12984014705702060413

`lt[A017401(n), A000010(A017449(n))]`
-/

namespace A108233.P12984014705702060413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017401 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A017449 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108233.P12984014705702060413

namespace A108233

/-- `lt[A017401(n), A000010(A017449(n))]` -/
def P12984014705702060413.Spec : Prop :=
  ∀ n, (P12984014705702060413.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P15956964889308343222

`eq[A000010(A017437(n)+1), A017437(n)]`
-/

namespace A108233.P15956964889308343222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A017437 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017437 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108233.P15956964889308343222

namespace A108233

/-- `eq[A000010(A017437(n)+1), A017437(n)]` -/
def P15956964889308343222.Spec : Prop :=
  ∀ n, (P15956964889308343222.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P13511174441736880177

`eq[A000203(A017461(n)-1), A017461(n)]`
-/

namespace A108233.P13511174441736880177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A017461 n - 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017461 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108233.P13511174441736880177

namespace A108233

/-- `eq[A000203(A017461(n)-1), A017461(n)]` -/
def P13511174441736880177.Spec : Prop :=
  ∀ n, (P13511174441736880177.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P11491551510211982592

`lt[A000040(A000005(11*n+5)), A177499(2*(n+1))]`
-/

namespace A108233.P11491551510211982592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000005 (11 * n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177499 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108233.P11491551510211982592

namespace A108233

/-- `lt[A000040(A000005(11*n+5)), A177499(2*(n+1))]` -/
def P11491551510211982592.Spec : Prop :=
  ∀ n, (P11491551510211982592.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P5524331299738826641

`lt[2*n, A014963(11*n+5)]`
-/

namespace A108233.P5524331299738826641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (11 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A108233.P5524331299738826641

namespace A108233

/-- `lt[2*n, A014963(11*n+5)]` -/
def P5524331299738826641.Spec : Prop :=
  ∀ n, (P5524331299738826641.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P6486430215480504769

`A194527(A141852(n+1))`
-/

namespace A108233.P6486430215480504769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194527 (A141852 (n + 1)).toNat

end

end A108233.P6486430215480504769

namespace A108233

/-- `A194527(A141852(n+1))` -/
def P6486430215480504769.Spec : Prop :=
  ∀ n, P6486430215480504769.a n = A108233 (n + 1)

end A108233

/-! ## A108233.P18201370966701199352

`eq[1, A246277(A017437(n)+1)]`
-/

namespace A108233.P18201370966701199352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (A017437 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108233.P18201370966701199352

namespace A108233

/-- `eq[1, A246277(A017437(n)+1)]` -/
def P18201370966701199352.Spec : Prop :=
  ∀ n, (P18201370966701199352.a n : ℤ) = A108233 (n + 1)

end A108233

/-! ## A108233.P17960397756552276014

`eq[1, A053989(A017473(n)-1)]`
-/

namespace A108233.P17960397756552276014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053989 (A017473 n - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108233.P17960397756552276014

namespace A108233

/-- `eq[1, A053989(A017473(n)-1)]` -/
def P17960397756552276014.Spec : Prop :=
  ∀ n, (P17960397756552276014.a n : ℤ) = A108233 (n + 1)

end A108233

/-!
# A108234: Minimum m such that n*2^m+k is prime, for k < 2^m. In other words, assuming you've read n out of a binary stream, a(n) is the minimum number of additional bits (appended to the least significant end of n) you must read before it is possible to obtain a prime.

The programs for A108234, there is no canonical definition to state claims against.
-/

/-! ## A108234.P4599747541105853303

`val(round(A164022(n+1)/(n+1)), 2)`
-/

namespace A108234.P4599747541105853303
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((A164022 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat 2

end

end A108234.P4599747541105853303

/-! ## A108234.P15559226817215472280

`A001222(floor(A164022(n+1)/(n+1)))`
-/

namespace A108234.P15559226817215472280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ⌊(A164022 (n + 1) : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A108234.P15559226817215472280

/-! ## A108234.P14836942924523607280

`A001222(floor(A208241(n+1)/(n+1)))*A005171(n+1)`
-/

namespace A108234.P14836942924523607280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ⌊(A208241 (n + 1) : ℚ) / (n + 1 : ℚ)⌋.toNat * A005171 (n + 1)

end

end A108234.P14836942924523607280

/-! ## A108234.P7932545561761952839

`A000523(round(A208241(n+1)/(n+1)))*A005171(n+1)`
-/

namespace A108234.P7932545561761952839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (SequenceMachineLib.roundAway ((A208241 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat * A005171 (n + 1)

end

end A108234.P7932545561761952839

/-! ## A108234.P14700064592327798934

`A001222(round(A208241(n+1)/(n+1)))*A005171(n+1)`
-/

namespace A108234.P14700064592327798934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A208241 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat * A005171 (n + 1)

end

end A108234.P14700064592327798934

/-! ## A108234.P2227756433141265109

`A000523(A164022(n+1))-A000523(n+1)`
-/

namespace A108234.P2227756433141265109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A164022 (n + 1)).toNat - A000523 (n + 1)

end

end A108234.P2227756433141265109

/-! ## A108234.P11476532135755116691

`(A000523(A208241(n+1))-A000523(n+1))*A005171(n+1)`
-/

namespace A108234.P11476532135755116691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000523 (A208241 (n + 1)).toNat - A000523 (n + 1)) * A005171 (n + 1)

end

end A108234.P11476532135755116691

/-! ## A108234.P13547339145393228926

`A000523(A262365(∑[n]+1))-A000523(n+1)`
-/

namespace A108234.P13547339145393228926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A262365 (∑ j ∈ Finset.range (n + 1), f1 j + 1)).toNat - A000523 (n + 1)

end

end A108234.P13547339145393228926

/-! ## A108234.P1655721261042144350

`A005171(n+1)*A338884(n+1)`
-/

namespace A108234.P1655721261042144350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (n + 1) * A338884 (n + 1)

end

end A108234.P1655721261042144350

/-! ## A108234.P135758836689613198

`floor(A338884(n+1)/A089026(n+1))`
-/

namespace A108234.P135758836689613198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A338884 (n + 1) : ℚ) / (A089026 (n + 1) : ℚ)⌋

end

end A108234.P135758836689613198

/-!
# A108235: Number of partitions of {1,2,...,3n} into n triples (X,Y,Z) each satisfying X+Y=Z.

The programs for A108235, there is no canonical definition to state claims against.
-/

/-! ## A108235.P12608810561932917898

`A002849(A008486(n))*A133872(n)`
-/

namespace A108235.P12608810561932917898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002849 (A008486 n).toNat * A133872 n

end

end A108235.P12608810561932917898

/-! ## A108235.P15627144226379572502

`A002849(A028310(3*n))*A133872(n)`
-/

namespace A108235.P15627144226379572502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002849 (A028310 (3 * n)).toNat * A133872 n

end

end A108235.P15627144226379572502

/-! ## A108235.P159325058454216241

`A133872(n)*A234944(A133263(n))`
-/

namespace A108235.P159325058454216241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 n * A234944 (A133263 n).toNat

end

end A108235.P159325058454216241

/-! ## A108235.P10886963308492660909

`A137676(n)*A234944(A133263(n))`
-/

namespace A108235.P10886963308492660909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137676 n * A234944 (A133263 n).toNat

end

end A108235.P10886963308492660909

/-!
# A108237: Erase the odd-indexed digits of the sequence and concatenate what is left. The result is the concatenation of all integers of the sequence.

The programs for A108237, there is no canonical definition to state claims against.
-/

/-! ## A108237.P3742249800585902701

`A279769(lt[A349151(n+1), A349130(n+1)])`
-/

namespace A108237.P3742249800585902701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349151 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349130 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279769 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A108237.P3742249800585902701

/-!
# A108238: Numbers of the form (7^i)*(12^j), with i, j >= 0.

The programs for A108238, there is no canonical definition to state claims against.
-/

/-! ## A108238.P4666897009812247657

`A005843(A038278(n))/A028326(n)`
-/

namespace A108238.P4666897009812247657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005843 (A038278 n).toNat : ℚ) / (A028326 n : ℚ)

end

end A108238.P4666897009812247657

/-! ## A108238.P4009989519877082312

`A003962(A108218(n+1))`
-/

namespace A108238.P4009989519877082312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003962 (A108218 (n + 1)).toNat

end

end A108238.P4009989519877082312

/-!
# A108239: Number of triangulated surfaces with n vertices.

The programs for A108239, there is no canonical definition to state claims against.
-/

/-! ## A108239.P3504968167772534284

`A047241(A165903(n)+floor(n/2))`
-/

namespace A108239.P3504968167772534284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047241 (A165903 n + ⌊(n : ℚ) / 2⌋).toNat

end

end A108239.P3504968167772534284

/-! ## A108239.P15238881511212892993

`A139374(ceil((A110501(n+1)+1)/3))`
-/

namespace A108239.P15238881511212892993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139374 ⌈(A110501 (n + 1) + 1 : ℚ) / 3⌉.toNat

end

end A108239.P15238881511212892993

/-!
# A108241: Numbers n such that concatenating n and the sum of factorials of the digits of n produces a triangular number.

The programs for A108241, there is no canonical definition to state claims against.
-/

/-! ## A108241.P3357674891760505831

`A336291(n)+A000720(A336242(n+1))`
-/

namespace A108241.P3357674891760505831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336291 n + A000720 (A336242 (n + 1)).toNat

end

end A108241.P3357674891760505831

/-!
# A108242: a(n) is the number of coverings of 1..n by cyclic words of length 3, such that each value from 1 to n appears precisely 3 times. That is, the union of all the letters in all of the words of a given covering is the multiset {1,1,1,2,2,2,...,n,n,n}. Repeats of words are allowed in a given covering.

The programs for A108242, there is no canonical definition to state claims against.
-/

/-! ## A108242.P9697660611384896048

`and(A127276(n), A304491(A055555(n)))`
-/

namespace A108242.P9697660611384896048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127276 n) (A304491 (A055555 n).toNat)

end

end A108242.P9697660611384896048

/-! ## A108242.P4254429753019268139

`and(A000010(A360344(n)), A037151(2*(n+1)))`
-/

namespace A108242.P4254429753019268139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000010 (A360344 n).toNat) (A037151 (2 * (n + 1)))

end

end A108242.P4254429753019268139

/-!
# A108243: a(n) = number of 3-regular (trivalent) multi-graphs without loops on 2n vertices; a(n) = number of symmetric 2n X 2n matrices with {0,1,2,3}-entries with row sum equal to 3 for each row and trace 0.

The programs for A108243, there is no canonical definition to state claims against.
-/

/-! ## A108243.P7446859499638720871

`A333351(A181510(n+1)-n)`
-/

namespace A108243.P7446859499638720871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333351 (A181510 (n + 1) - (n : ℤ)).toNat

end

end A108243.P7446859499638720871

/-!
# A108244: Triangle read by rows: row n gives list of all compositions of n ordered first by decreasing length, then by reverse colexicographical order.

The programs for A108244, there is no canonical definition to state claims against.
-/

/-! ## A108244.P444330200569850004

`A296772(n+1)+A296773(n+1)-A337260(n+1)`
-/

namespace A108244.P444330200569850004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296772 (n + 1) + (A296773 (n + 1) - A337260 (n + 1))

end

end A108244.P444330200569850004

/-! ## A108244.P5909559457129645078

`A272269(A296773(n+1)+A262079(n+1))`
-/

namespace A108244.P5909559457129645078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272269 (A296773 (n + 1) + A262079 (n + 1)).toNat

end

end A108244.P5909559457129645078

/-! ## A108244.P14741554094615235852

`A296773(n+1)+A057979(A262079(n+1)!)`
-/

namespace A108244.P14741554094615235852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296773 (n + 1) + A057979 (Nat.factorial (A262079 (n + 1)).toNat)

end

end A108244.P14741554094615235852

/-!
# A108245: If n-th prime is 4m - 1, then a(n) = 4m + 1. If n-th prime is 4m + 1, then a(n) = 4m - 1.

The programs for A108245, the canonical program `A108245.P15949807087332557583` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108245 has offset 2).

The definition of A108245 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108245.P15949807087332557583

`A000040(n+2)+2*(A000040(n+2)%4-2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A108245

/-- `A000040(n+2)+2*(A000040(n+2)%4-2)` -/
def P15949807087332557583.Spec : Prop :=
  ∀ n, P15949807087332557583.a n = A108245 (n + 2)

theorem P15949807087332557583.correct : P15949807087332557583.Spec := by
  intro n
  simp only [A108245, Nat.add_sub_cancel]

end A108245

/-! ## A108245.P6884030969046323755

`xor(2, p?[2*n+1]+1)-1`
-/

namespace A108245.P6884030969046323755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 1) : ℤ) - 1

end

end A108245.P6884030969046323755

namespace A108245

/-- `xor(2, p?[2*n+1]+1)-1` -/
def P6884030969046323755.Spec : Prop :=
  ∀ n, P6884030969046323755.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P18118314240032591239

`xor(2, A055670(n+2))-1`
-/

namespace A108245.P18118314240032591239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A055670 (n + 2)) - 1

end

end A108245.P18118314240032591239

namespace A108245

/-- `xor(2, A055670(n+2))-1` -/
def P18118314240032591239.Spec : Prop :=
  ∀ n, P18118314240032591239.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P4126696893715534359

`xor(2, A065091(n+1)+1)-1`
-/

namespace A108245.P4126696893715534359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A065091 (n + 1) + 1) - 1

end

end A108245.P4126696893715534359

namespace A108245

/-- `xor(2, A065091(n+1)+1)-1` -/
def P4126696893715534359.Spec : Prop :=
  ∀ n, P4126696893715534359.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P2237439838558002149

`A065091(n+1)+2*A212159(n+2)`
-/

namespace A108245.P2237439838558002149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) + 2 * A212159 (n + 2)

end

end A108245.P2237439838558002149

namespace A108245

/-- `A065091(n+1)+2*A212159(n+2)` -/
def P2237439838558002149.Spec : Prop :=
  ∀ n, P2237439838558002149.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P2729087166547364018

`abs(2-A073579(n+2))`
-/

namespace A108245.P2729087166547364018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A073579 (n + 2)|

end

end A108245.P2729087166547364018

namespace A108245

/-- `abs(2-A073579(n+2))` -/
def P2729087166547364018.Spec : Prop :=
  ∀ n, P2729087166547364018.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P10061172559096876105

`xor(2, A008864(n+2))-1`
-/

namespace A108245.P10061172559096876105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A008864 (n + 2)) - 1

end

end A108245.P10061172559096876105

namespace A108245

/-- `xor(2, A008864(n+2))-1` -/
def P10061172559096876105.Spec : Prop :=
  ∀ n, P10061172559096876105.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P3679446503764910076

`xor(2, A040976(n+2))+2`
-/

namespace A108245.P3679446503764910076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A040976 (n + 2)) + 2

end

end A108245.P3679446503764910076

namespace A108245

/-- `xor(2, A040976(n+2))+2` -/
def P3679446503764910076.Spec : Prop :=
  ∀ n, P3679446503764910076.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P16214338335838032601

`xor(2, A175216(n+2))-1`
-/

namespace A108245.P16214338335838032601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A175216 (n + 2)) - 1

end

end A108245.P16214338335838032601

namespace A108245

/-- `xor(2, A175216(n+2))-1` -/
def P16214338335838032601.Spec : Prop :=
  ∀ n, P16214338335838032601.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P417804732182972949

`xor(2, A052147(n+2))-2`
-/

namespace A108245.P417804732182972949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A052147 (n + 2)) - 2

end

end A108245.P417804732182972949

namespace A108245

/-- `xor(2, A052147(n+2))-2` -/
def P417804732182972949.Spec : Prop :=
  ∀ n, P417804732182972949.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P16797603787757196187

`xor(2, A000040(n+2)+1)-1`
-/

namespace A108245.P16797603787757196187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A000040 (n + 2) + 1) - 1

end

end A108245.P16797603787757196187

namespace A108245

/-- `xor(2, A000040(n+2)+1)-1` -/
def P16797603787757196187.Spec : Prop :=
  ∀ n, P16797603787757196187.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P17272978815889298706

`A076342(n+2)-A070750(n+2)`
-/

namespace A108245.P17272978815889298706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076342 (n + 2) - A070750 (n + 2)

end

end A108245.P17272978815889298706

namespace A108245

/-- `A076342(n+2)-A070750(n+2)` -/
def P17272978815889298706.Spec : Prop :=
  ∀ n, P17272978815889298706.a n = A108245 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P17272978815889298706.correct : P17272978815889298706.Spec := by
  intro n
  simp only [A108245, Nat.add_sub_cancel, A108245.P17272978815889298706.a, A108245.P15949807087332557583.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A070750, A070750.P13196581040963341553.a, A076342, A076342.P17182392044292318344.a, A039702, A039702.P9525350324369181383.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108245

/-! ## A108245.P14270812880813450307

`A039702(n+2)+A076342(n+2)-2`
-/

namespace A108245.P14270812880813450307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039702 (n + 2) + (A076342 (n + 2) - 2)

end

end A108245.P14270812880813450307

namespace A108245

/-- `A039702(n+2)+A076342(n+2)-2` -/
def P14270812880813450307.Spec : Prop :=
  ∀ n, P14270812880813450307.a n = A108245 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P14270812880813450307.correct : P14270812880813450307.Spec := by
  intro n
  simp only [A108245, Nat.add_sub_cancel, A108245.P14270812880813450307.a, A108245.P15949807087332557583.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A039702, A039702.P9525350324369181383.a, A076342, A076342.P17182392044292318344.a, A070750, A070750.P13196581040963341553.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108245

/-! ## A108245.P14644341170524897054

`A000040(n+2)-2*A070750(n+2)`
-/

namespace A108245.P14644341170524897054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) - 2 * A070750 (n + 2)

end

end A108245.P14644341170524897054

namespace A108245

/-- `A000040(n+2)-2*A070750(n+2)` -/
def P14644341170524897054.Spec : Prop :=
  ∀ n, P14644341170524897054.a n = A108245 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P14644341170524897054.correct : P14644341170524897054.Spec := by
  intro n
  simp only [A108245, Nat.add_sub_cancel, A108245.P14644341170524897054.a, A108245.P15949807087332557583.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A070750, A070750.P13196581040963341553.a, A039702, A039702.P9525350324369181383.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108245

/-! ## A108245.P14946081692328087167

`2*A076342(n+2)-A000040(n+2)`
-/

namespace A108245.P14946081692328087167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A076342 (n + 2) - A000040 (n + 2)

end

end A108245.P14946081692328087167

namespace A108245

/-- `2*A076342(n+2)-A000040(n+2)` -/
def P14946081692328087167.Spec : Prop :=
  ∀ n, P14946081692328087167.a n = A108245 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P14946081692328087167.correct : P14946081692328087167.Spec := by
  intro n
  simp only [A108245, Nat.add_sub_cancel, A108245.P14946081692328087167.a, A108245.P15949807087332557583.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A076342, A076342.P17182392044292318344.a, A070750, A070750.P13196581040963341553.a, A039702, A039702.P9525350324369181383.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108245

/-! ## A108245.P4231462212937640784

`A006005(n+2)-2*A070750(n+2)`
-/

namespace A108245.P4231462212937640784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 2) - 2 * A070750 (n + 2)

end

end A108245.P4231462212937640784

namespace A108245

/-- `A006005(n+2)-2*A070750(n+2)` -/
def P4231462212937640784.Spec : Prop :=
  ∀ n, P4231462212937640784.a n = A108245 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P4231462212937640784.correct : P4231462212937640784.Spec := by
  intro n
  simp only [A108245, Nat.add_sub_cancel, A108245.P4231462212937640784.a, A108245.P15949807087332557583.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006005, A006005.P1228063357782503489.a, A070750, A070750.P13196581040963341553.a, A000007, A000007.P6599383543502402472.a, A039702, A039702.P9525350324369181383.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108245

/-! ## A108245.P4597448559971052629

`(A073579(n+2)-2)*A070750(n+2)`
-/

namespace A108245.P4597448559971052629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A073579 (n + 2) - 2) * A070750 (n + 2)

end

end A108245.P4597448559971052629

namespace A108245

/-- `(A073579(n+2)-2)*A070750(n+2)` -/
def P4597448559971052629.Spec : Prop :=
  ∀ n, P4597448559971052629.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P12715366079319092440

`A076342(n+2)+A076342(n+2)-A065091(n+1)`
-/

namespace A108245.P12715366079319092440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076342 (n + 2) + (A076342 (n + 2) - A065091 (n + 1))

end

end A108245.P12715366079319092440

namespace A108245

/-- `A076342(n+2)+A076342(n+2)-A065091(n+1)` -/
def P12715366079319092440.Spec : Prop :=
  ∀ n, P12715366079319092440.a n = A108245 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P12715366079319092440.correct : P12715366079319092440.Spec := by
  intro n
  simp only [A108245, Nat.add_sub_cancel, A108245.P12715366079319092440.a, A108245.P15949807087332557583.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A065091, A065091.P6971844946592549357.a, A076342, A076342.P17182392044292318344.a, A070750, A070750.P13196581040963341553.a, A039702, A039702.P9525350324369181383.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108245

/-! ## A108245.P2208266477111582923

`A000040(n+2)+A212159(n+2)+A212159(n+2)`
-/

namespace A108245.P2208266477111582923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2) + (A212159 (n + 2) + A212159 (n + 2))

end

end A108245.P2208266477111582923

namespace A108245

/-- `A000040(n+2)+A212159(n+2)+A212159(n+2)` -/
def P2208266477111582923.Spec : Prop :=
  ∀ n, P2208266477111582923.a n = A108245 (n + 2)

end A108245

/-! ## A108245.P17326805446775642393

`A086970(A005097(n+1))`
-/

namespace A108245.P17326805446775642393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086970 (A005097 (n + 1)).toNat

end

end A108245.P17326805446775642393

namespace A108245

/-- `A086970(A005097(n+1))` -/
def P17326805446775642393.Spec : Prop :=
  ∀ n, P17326805446775642393.a n = A108245 (n + 2)

end A108245

/-!
# A108246: Number of labeled 2-regular graphs with no multiple edges, but loops are allowed (i.e., each vertex is endpoint of two (usual) edges or one loop).

The programs for A108246, there is no canonical definition to state claims against.
-/

/-! ## A108246.P11004269984520080663

`∑{#}[n, C(n, #)*A001205(#)]`
-/

namespace A108246.P11004269984520080663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A001205 k

end

end A108246.P11004269984520080663

/-! ## A108246.P7021574328350138075

`A333158(∑[n+1])`
-/

namespace A108246.P7021574328350138075
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333158 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108246.P7021574328350138075

/-! ## A108246.P4807674287413038834

`A262978(abs(n-1)!)`
-/

namespace A108246.P4807674287413038834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262978 (Nat.factorial |(n : ℤ) - 1|.toNat)

end

end A108246.P4807674287413038834

/-!
# A108248: a(n) = ceiling(n/24) + ceiling((n+1)/24).

The programs for A108248, the canonical program `A108248.P1267347502384203964` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108248 has offset 0).

The definition of A108248 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(n/24)+ceil((n+1)/24)` (program `A108248.P1267347502384203964`, by `A108248.P1267347502384203964.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A108248.P1267347502384203964

`ceil(n/24)+ceil((n+1)/24)`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108248

/-- `ceil(n/24)+ceil((n+1)/24)` -/
def P1267347502384203964.Spec : Prop :=
  ∀ n, P1267347502384203964.a n = A108248 n

theorem P1267347502384203964.correct : P1267347502384203964.Spec := by
  intro n
  simp only [A108248]

end A108248

/-! ## A108248.P15561384298502525139

`ogf((1-x^2)/(1-2x+x^2-x^24+2x^25-x^26))`
-/

namespace A108248.P15561384298502525139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1] [1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1] n

end

end A108248.P15561384298502525139

namespace A108248

/-- `ogf((1-x^2)/(1-2x+x^2-x^24+2x^25-x^26))` -/
def P15561384298502525139.Spec : Prop :=
  ∀ n, P15561384298502525139.a n = A108248 n

end A108248

/-! ## A108248.P13832722870430203219

`∑[C(2, (2*n)%48)]`
-/

namespace A108248.P13832722870430203219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (2 * n % 48)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108248.P13832722870430203219

namespace A108248

/-- `∑[C(2, (2*n)%48)]` -/
def P13832722870430203219.Spec : Prop :=
  ∀ n, (P13832722870430203219.a n : ℤ) = A108248 n

end A108248

/-! ## A108248.P5210876674195495145

`∑[round(cot(1)^(n%24))]`
-/

namespace A108248.P5210876674195495145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cot (1 : ℝ) ^ (n % 24))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108248.P5210876674195495145

namespace A108248

/-- `∑[round(cot(1)^(n%24))]` -/
def P5210876674195495145.Spec : Prop :=
  ∀ n, P5210876674195495145.a n = A108248 n

end A108248

/-! ## A108248.P5502066109348185579

`∑[char[a(n-2)+24]]` with `a(0)=1, a(1)=0`
-/

namespace A108248.P5502066109348185579
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  f2 (n - 2) + 24

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108248.P5502066109348185579

namespace A108248

/-- `∑[char[a(n-2)+24]]` -/
def P5502066109348185579.Spec : Prop :=
  ∀ n, (P5502066109348185579.a n : ℤ) = A108248 n

end A108248

/-! ## A108248.P7266681739666958104

`∑[1-A168185(A004526(n))]`
-/

namespace A108248.P7266681739666958104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A168185 (A004526 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108248.P7266681739666958104

namespace A108248

/-- `∑[1-A168185(A004526(n))]` -/
def P7266681739666958104.Spec : Prop :=
  ∀ n, P7266681739666958104.a n = A108248 n

end A108248

/-! ## A108248.P647977882359172426

`A099480(A004525(A004525(n)))`
-/

namespace A108248.P647977882359172426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099480 (A004525 (A004525 n).toNat).toNat

end

end A108248.P647977882359172426

namespace A108248

/-- `A099480(A004525(A004525(n)))` -/
def P647977882359172426.Spec : Prop :=
  ∀ n, P647977882359172426.a n = A108248 n

end A108248

/-! ## A108248.P12126689550094121000

`∑[val(A322411(n), 12)]`
-/

namespace A108248.P12126689550094121000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A322411 n).toNat 12

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108248.P12126689550094121000

namespace A108248

/-- `∑[val(A322411(n), 12)]` -/
def P12126689550094121000.Spec : Prop :=
  ∀ n, (P12126689550094121000.a n : ℤ) = A108248 n

end A108248

/-!
# A108249: Consider primes p and q such that p = 3^k + 20 and q = 3^(k+1) + 20 for some k; sequence gives values of p.

The programs for A108249, there is no canonical definition to state claims against.
-/

/-! ## A108249.P6337078903162449404

`3*p?[3^n+4]+8`
-/

namespace A108249.P6337078903162449404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 8

end

end A108249.P6337078903162449404

/-!
# A108250: Primes p such that p + googol is prime.

The programs for A108250, there is no canonical definition to state claims against.
-/

/-! ## A108250.P11575694454970959164

`p?[A049014(n+1)]`
-/

namespace A108250.P11575694454970959164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049014 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108250.P11575694454970959164

/-! ## A108250.P6897991723501176187

`p?[record[A049014(A126759(n))]]`
-/

namespace A108250.P6897991723501176187
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049014 (A126759 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108250.P6897991723501176187

/-! ## A108250.P907925770097968871

`p?[record[A049014(A133310(n))]]`
-/

namespace A108250.P907925770097968871
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049014 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108250.P907925770097968871

/-! ## A108250.P16557160499641518167

`p?[record[A049014(A152271(n))]]`
-/

namespace A108250.P16557160499641518167
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049014 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108250.P16557160499641518167

/-! ## A108250.P17200016736621611514

`p?[record[A049014(A141256(n))]]`
-/

namespace A108250.P17200016736621611514
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049014 (A141256 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108250.P17200016736621611514

/-! ## A108250.P8912772370924477402

`filter[A049014(n+1), A010051(#)]`
-/

namespace A108250.P8912772370924477402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049014 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A108250.P8912772370924477402

/-! ## A108250.P16607208646003569435

`filter[A049014(n+1), A365716(#)]`
-/

namespace A108250.P16607208646003569435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049014 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A108250.P16607208646003569435

/-! ## A108250.P14289025572429267218

`filter[A049014(n+1), A379969(#)]`
-/

namespace A108250.P14289025572429267218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049014 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379969 (f1 j).toNat = 1) n)

end

end A108250.P14289025572429267218

/-! ## A108250.P507081440650646328

`filter[A049014(n+1), A380467(#)]`
-/

namespace A108250.P507081440650646328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049014 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380467 (f1 j).toNat = 1) n)

end

end A108250.P507081440650646328

/-!
# A108252: Primes p such that googol - p is prime.

The programs for A108252, there is no canonical definition to state claims against.
-/

/-! ## A108252.P5712143245268382860

`p?[A108251(n+1)]`
-/

namespace A108252.P5712143245268382860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108252.P5712143245268382860

/-! ## A108252.P5001143812875398390

`p?[record[A108251(A133310(n))]]`
-/

namespace A108252.P5001143812875398390
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108251 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108252.P5001143812875398390

/-! ## A108252.P16846019610459918117

`filter[A108251(1+n), A001221(#)]`
-/

namespace A108252.P16846019610459918117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108251 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001221 (f1 j).toNat = 1) n)

end

end A108252.P16846019610459918117

/-! ## A108252.P3258811356620792967

`filter[A108251(n+1), A010051(#)]`
-/

namespace A108252.P3258811356620792967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A108252.P3258811356620792967

/-! ## A108252.P1580206312751700666

`filter[A108251(n+1), A069513(#)]`
-/

namespace A108252.P1580206312751700666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A108252.P1580206312751700666

/-! ## A108252.P2699879034445165773

`filter[A108251(n+1), A324290(#)]`
-/

namespace A108252.P2699879034445165773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324290 (f1 j).toNat = 1) n)

end

end A108252.P2699879034445165773

/-! ## A108252.P11798781672416630058

`filter[A108251(n+1), A354923(#)]`
-/

namespace A108252.P11798781672416630058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354923 (f1 j).toNat = 1) n)

end

end A108252.P11798781672416630058

/-! ## A108252.P6207186486126088541

`filter[A108251(n+1), A354924(#)]`
-/

namespace A108252.P6207186486126088541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354924 (f1 j).toNat = 1) n)

end

end A108252.P6207186486126088541

/-! ## A108252.P1147204784372854994

`filter[A108251(n+1), A355937(#)]`
-/

namespace A108252.P1147204784372854994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355937 (f1 j).toNat = 1) n)

end

end A108252.P1147204784372854994

/-! ## A108252.P6397965051836661234

`filter[A108251(n+1), A365716(#)]`
-/

namespace A108252.P6397965051836661234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A108252.P6397965051836661234

/-!
# A108255: Primes p such that little googol + p is prime.

The programs for A108255, there is no canonical definition to state claims against.
-/

/-! ## A108255.P14324209753947187829

`p?[A108253(n+1)]`
-/

namespace A108255.P14324209753947187829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108255.P14324209753947187829

/-! ## A108255.P14732236535264639320

`∩[A002476(n+1), A108253(n+1)]`
-/

namespace A108255.P14732236535264639320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002476 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P14732236535264639320

/-! ## A108255.P1635987581386105744

`∩[A007645(n+1), A108253(n+1)]`
-/

namespace A108255.P1635987581386105744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007645 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P1635987581386105744

/-! ## A108255.P10213665341518433979

`∩[A045331(n+1), A108253(n+1)]`
-/

namespace A108255.P10213665341518433979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045331 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P10213665341518433979

/-! ## A108255.P3099153024184072296

`∩[A045375(n+1), A108253(n+1)]`
-/

namespace A108255.P3099153024184072296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P3099153024184072296

/-! ## A108255.P16163797373802463825

`∩[A108253(n+1), A123365(n+1)]`
-/

namespace A108255.P16163797373802463825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123365 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P16163797373802463825

/-! ## A108255.P18181881014424448988

`∩[A108253(n+1), A279815(n+1)]`
-/

namespace A108255.P18181881014424448988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279815 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P18181881014424448988

/-! ## A108255.P2846994324893952850

`∩[A040116(n+1), A108253(n+1)]`
-/

namespace A108255.P2846994324893952850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P2846994324893952850

/-! ## A108255.P6679256083519911996

`∩[A042986(n+1), A108253(n+1)]`
-/

namespace A108255.P6679256083519911996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042986 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P6679256083519911996

/-! ## A108255.P13026012761030367372

`∩[A045321(n+1), A108253(n+1)]`
-/

namespace A108255.P13026012761030367372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045321 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P13026012761030367372

/-! ## A108255.P8310509918006934379

`∩[A108253(n+1), A325143(n+1)]`
-/

namespace A108255.P8310509918006934379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P8310509918006934379

/-! ## A108255.P2486337954830466049

`∩[A059500(n+1), A108253(n+1)]`
-/

namespace A108255.P2486337954830466049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059500 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P2486337954830466049

/-! ## A108255.P3754756036885944074

`∩[A045320(n+1), A108253(n+1)]`
-/

namespace A108255.P3754756036885944074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045320 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P3754756036885944074

/-! ## A108255.P4890132926006328767

`∩[A045334(n+1), A108253(n+1)]`
-/

namespace A108255.P4890132926006328767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045334 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P4890132926006328767

/-! ## A108255.P16001520359169709801

`∩[A058501(n+1), A108253(n+1)]`
-/

namespace A108255.P16001520359169709801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058501 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P16001520359169709801

/-! ## A108255.P12276563435474374086

`∩[A108253(n+1), A167464(n+1)]`
-/

namespace A108255.P12276563435474374086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167464 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P12276563435474374086

/-! ## A108255.P13881742211887720866

`∩[A049591(n+1), A108253(n+1)]`
-/

namespace A108255.P13881742211887720866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P13881742211887720866

/-! ## A108255.P34401286185302925

`∩[A067774(n+1), A108253(n+1)]`
-/

namespace A108255.P34401286185302925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P34401286185302925

/-! ## A108255.P8406856000040333283

`∩[A067833(n+1), A108253(n+1)]`
-/

namespace A108255.P8406856000040333283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067833 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P8406856000040333283

/-! ## A108255.P14281477220980051249

`∩[A053176(n+1), A108253(n+1)]`
-/

namespace A108255.P14281477220980051249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053176 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108255.P14281477220980051249

/-!
# A108256: Primes p such that little googol - p is prime.

The programs for A108256, there is no canonical definition to state claims against.
-/

/-! ## A108256.P14509611156556626025

`p?[A108254(n+1)]`
-/

namespace A108256.P14509611156556626025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108256.P14509611156556626025

/-! ## A108256.P2669339908269894295

`p?[record[A108254(A331743(n))]]`
-/

namespace A108256.P2669339908269894295
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (A331743 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108256.P2669339908269894295

/-! ## A108256.P4257318013614048245

`p?[record[A108254(A052938(n))]]`
-/

namespace A108256.P4257318013614048245
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (A052938 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108256.P4257318013614048245

/-! ## A108256.P9770641994292519142

`∩[A003627(n+1), A108254(n+1)]`
-/

namespace A108256.P9770641994292519142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003627 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108256.P9770641994292519142

/-! ## A108256.P8742006062286736078

`∩[A007528(n+1), A108254(n+1)]`
-/

namespace A108256.P8742006062286736078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007528 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108256.P8742006062286736078

/-! ## A108256.P15987099257902756733

`∩[A045309(n+1), A108254(n+1)]`
-/

namespace A108256.P15987099257902756733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045309 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108256.P15987099257902756733

/-! ## A108256.P18284333604907195835

`∩[A045410(n+1), A108254(n+1)]`
-/

namespace A108256.P18284333604907195835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045410 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108256.P18284333604907195835

/-! ## A108256.P14683094036331234532

`∩[A056955(n+1), A108254(n+1)]`
-/

namespace A108256.P14683094036331234532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056955 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108256.P14683094036331234532

/-! ## A108256.P16358857766407316270

`∩[A049577(n+1), A108254(n+1)]`
-/

namespace A108256.P16358857766407316270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108256.P16358857766407316270

/-! ## A108256.P7292206874296430021

`record[A020639(A108254(n+8))]`
-/

namespace A108256.P7292206874296430021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A108254 (n + 8)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108256.P7292206874296430021

/-! ## A108256.P12455890338904106652

`filter[A108254(n+1), A010051(#)]`
-/

namespace A108256.P12455890338904106652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A108256.P12455890338904106652

/-! ## A108256.P488296986500891755

`filter[A108254(n+1), A069513(#)]`
-/

namespace A108256.P488296986500891755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A108256.P488296986500891755

/-! ## A108256.P13782962644863231259

`filter[A108254(n+1), A354923(#)]`
-/

namespace A108256.P13782962644863231259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354923 (f1 j).toNat = 1) n)

end

end A108256.P13782962644863231259

/-! ## A108256.P14262453577322606260

`filter[A108254(n+1), A354924(#)]`
-/

namespace A108256.P14262453577322606260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354924 (f1 j).toNat = 1) n)

end

end A108256.P14262453577322606260

/-! ## A108256.P724422413775072649

`filter[A108254(n+1), A355937(#)]`
-/

namespace A108256.P724422413775072649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355937 (f1 j).toNat = 1) n)

end

end A108256.P724422413775072649

/-! ## A108256.P33599374207519404

`filter[A108254(n+1), A365716(#)]`
-/

namespace A108256.P33599374207519404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A365716 (f1 j).toNat = 1) n)

end

end A108256.P33599374207519404

/-! ## A108256.P9074937492772973678

`filter[A108254(n+1), A174897(#)]`
-/

namespace A108256.P9074937492772973678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A108256.P9074937492772973678

/-! ## A108256.P10228021835793421337

`filter[A108254(n+1), A211487(#)]`
-/

namespace A108256.P10228021835793421337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211487 (f1 j).toNat = 1) n)

end

end A108256.P10228021835793421337

/-! ## A108256.P10883925465022297486

`filter[A108254(n+1), A302777(#)]`
-/

namespace A108256.P10883925465022297486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108254 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302777 (f1 j).toNat = 1) n)

end

end A108256.P10883925465022297486

/-!
# A108258: Consider primes p and q such that p = 3^k + 20 and q = 3^(k+1) + 20 for some k; sequence gives values of q.

The programs for A108258, there is no canonical definition to state claims against.
-/

/-! ## A108258.P4520138261722591534

`3^A186041(n+1)+20`
-/

namespace A108258.P4520138261722591534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A186041 (n + 1) : ℤ) + 20

end

end A108258.P4520138261722591534

/-!
# A108259: Consider primes p and q such that p = 3^k + 2 and q = 3^(k+1) + 2 for some k; sequence gives values of p.

The programs for A108259, there is no canonical definition to state claims against.
-/

/-! ## A108259.P5629722944354925852

`3^A212112(n)+2`
-/

namespace A108259.P5629722944354925852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A212112 n : ℤ) + 2

end

end A108259.P5629722944354925852

/-!
# A108261: 2nd order recursive series having the property that the product of any two adjacent terms is a triangular number, T(b) = b(b+1)/2 where b equals term a(n) of related series A108262.

The programs for A108261, the canonical program `A108261.P12236067375405267424` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108261 has offset 0).

The definition of A108261 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108261.P6950177614466878611

`ogf((2-11x+5x^2)/(1-7x+7x^2-x^3))`
-/

namespace A108261.P6950177614466878611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -11, 5] [1, -7, 7, -1] n

end

end A108261.P6950177614466878611

namespace A108261

/-- `ogf((2-11x+5x^2)/(1-7x+7x^2-x^3))` -/
def P6950177614466878611.Spec : Prop :=
  ∀ n, P6950177614466878611.a n = A108261 n

/-- Found by the tactic `generating_function`. -/
theorem P6950177614466878611.correct : P6950177614466878611.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108261, Nat.add_sub_cancel, A108261.P6950177614466878611.a, A108261.P12236067375405267424.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108261

/-! ## A108261.P12236067375405267424

`6*a(n-1)-a(n-2)-4` with `a(0)=2, a(1)=3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108261

/-- `6*a(n-1)-a(n-2)-4` -/
def P12236067375405267424.Spec : Prop :=
  ∀ n, P12236067375405267424.a n = A108261 n

theorem P12236067375405267424.correct : P12236067375405267424.Spec := by
  intro n
  simp only [A108261]

end A108261

/-! ## A108261.P2257444925296469896

`A038725(n)+1`
-/

namespace A108261.P2257444925296469896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038725 n + 1

end

end A108261.P2257444925296469896

namespace A108261

/-- `A038725(n)+1` -/
def P2257444925296469896.Spec : Prop :=
  ∀ n, P2257444925296469896.a n = A108261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2257444925296469896.correct : P2257444925296469896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P2257444925296469896.a, A108261.P12236067375405267424.a] [A038725, A038725.P11328021704514278055.a]

end A108261

/-! ## A108261.P695149386024006235

`6*a(n-1)-(a(n-2)+4)` with `a(0)=2, a(1)=3`
-/

namespace A108261.P695149386024006235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  6 * a (n - 1) - (a (n - 2) + 4)

end

end A108261.P695149386024006235

namespace A108261

/-- `6*a(n-1)-(a(n-2)+4)` -/
def P695149386024006235.Spec : Prop :=
  ∀ n, P695149386024006235.a n = A108261 n

/-- Found by the tactic `unfold_ring`. -/
theorem P695149386024006235.correct : P695149386024006235.Spec := by
  intro n
  simp only [A108261, Nat.add_sub_cancel, A108261.P695149386024006235.a, A108261.P12236067375405267424.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108261

/-! ## A108261.P15914876202550949587

`A006452(2*n)+1`
-/

namespace A108261.P15914876202550949587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006452 (2 * n) + 1

end

end A108261.P15914876202550949587

namespace A108261

/-- `A006452(2*n)+1` -/
def P15914876202550949587.Spec : Prop :=
  ∀ n, P15914876202550949587.a n = A108261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15914876202550949587.correct : P15914876202550949587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P15914876202550949587.a, A108261.P12236067375405267424.a] [A006452, A006452.P10442096349668342578.a]

end A108261

/-! ## A108261.P3981170887603445976

`A216162(4*n)+1`
-/

namespace A108261.P3981170887603445976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216162 (4 * n) + 1

end

end A108261.P3981170887603445976

namespace A108261

/-- `A216162(4*n)+1` -/
def P3981170887603445976.Spec : Prop :=
  ∀ n, P3981170887603445976.a n = A108261 n

end A108261

/-! ## A108261.P8189993210298940830

`A038761(n-1)+a(n-1)` with `a(0)=2`
-/

namespace A108261.P8189993210298940830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A038761 (n - 1) + a (n - 1)

end

end A108261.P8189993210298940830

namespace A108261

/-- `A038761(n-1)+a(n-1)` -/
def P8189993210298940830.Spec : Prop :=
  ∀ n, P8189993210298940830.a n = A108261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8189993210298940830.correct : P8189993210298940830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P8189993210298940830.a, A108261.P12236067375405267424.a] [A038761, A038761.P8696052964661000947.a]

end A108261

/-! ## A108261.P14361443614141734220

`A117719(A004273(n))+1`
-/

namespace A108261.P14361443614141734220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117719 (A004273 n).toNat + 1

end

end A108261.P14361443614141734220

namespace A108261

/-- `A117719(A004273(n))+1` -/
def P14361443614141734220.Spec : Prop :=
  ∀ n, P14361443614141734220.a n = A108261 n

end A108261

/-! ## A108261.P7330801671052482035

`A001541(n)+1-A001109(n)`
-/

namespace A108261.P7330801671052482035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 n + (1 - A001109 n)

end

end A108261.P7330801671052482035

namespace A108261

/-- `A001541(n)+1-A001109(n)` -/
def P7330801671052482035.Spec : Prop :=
  ∀ n, P7330801671052482035.a n = A108261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7330801671052482035.correct : P7330801671052482035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P7330801671052482035.a, A108261.P12236067375405267424.a] [A001109, A001109.P14455961844001046772.a, A001541, A001541.P3730671586373433410.a]

end A108261

/-! ## A108261.P4911349816790394261

`A099938(n+1)-A001109(n)`
-/

namespace A108261.P4911349816790394261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099938 (n + 1) - A001109 n

end

end A108261.P4911349816790394261

namespace A108261

/-- `A099938(n+1)-A001109(n)` -/
def P4911349816790394261.Spec : Prop :=
  ∀ n, P4911349816790394261.a n = A108261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4911349816790394261.correct : P4911349816790394261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P4911349816790394261.a, A108261.P12236067375405267424.a] [A001109, A001109.P14455961844001046772.a, A099938, A099938.P1452447152184168499.a]

end A108261

/-! ## A108261.P14740512824211096054

`A011900(n)+1-A182435(n)`
-/

namespace A108261.P14740512824211096054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011900 n + (1 - A182435 n)

end

end A108261.P14740512824211096054

namespace A108261

/-- `A011900(n)+1-A182435(n)` -/
def P14740512824211096054.Spec : Prop :=
  ∀ n, P14740512824211096054.a n = A108261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14740512824211096054.correct : P14740512824211096054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P14740512824211096054.a, A108261.P12236067375405267424.a] [A011900, A011900.P4302392934725593623.a, A182435, A182435.P17348302907344370827.a]

end A108261

/-! ## A108261.P7374162413674953354

`A053141(n)+2-A182435(n)`
-/

namespace A108261.P7374162413674953354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053141 n + (2 - A182435 n)

end

end A108261.P7374162413674953354

namespace A108261

/-- `A053141(n)+2-A182435(n)` -/
def P7374162413674953354.Spec : Prop :=
  ∀ n, P7374162413674953354.a n = A108261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7374162413674953354.correct : P7374162413674953354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P7374162413674953354.a, A108261.P12236067375405267424.a] [A053141, A053141.P8046980471257932056.a, A182435, A182435.P17348302907344370827.a]

end A108261

/-! ## A108261.P9244880652407125479

`A082639(n+1)+2-A001109(n)`
-/

namespace A108261.P9244880652407125479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082639 (n + 1) + (2 - A001109 n)

end

end A108261.P9244880652407125479

namespace A108261

/-- `A082639(n+1)+2-A001109(n)` -/
def P9244880652407125479.Spec : Prop :=
  ∀ n, P9244880652407125479.a n = A108261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9244880652407125479.correct : P9244880652407125479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P9244880652407125479.a, A108261.P12236067375405267424.a] [A001109, A001109.P14455961844001046772.a, A082639, A082639.P935877402528510727.a]

end A108261

/-! ## A108261.P9372782189758465526

`A099938(n+1)-A001542(n)/2`
-/

namespace A108261.P9372782189758465526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099938 (n + 1) : ℚ) - (A001542 n : ℚ) / 2

end

end A108261.P9372782189758465526

namespace A108261

/-- `A099938(n+1)-A001542(n)/2` -/
def P9372782189758465526.Spec : Prop :=
  ∀ n, P9372782189758465526.a n = (A108261 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9372782189758465526.correct : P9372782189758465526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P9372782189758465526.a, A108261.P12236067375405267424.a] [A001542, A001542.P12377176778292333708.a, A099938, A099938.P1452447152184168499.a]

end A108261

/-! ## A108261.P17677226667745750933

`A001333(2*n)+∑[A176981(2*n)]`
-/

namespace A108261.P17677226667745750933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176981 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108261.P17677226667745750933

namespace A108261

/-- `A001333(2*n)+∑[A176981(2*n)]` -/
def P17677226667745750933.Spec : Prop :=
  ∀ n, P17677226667745750933.a n = A108261 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P17677226667745750933.correct : P17677226667745750933.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A108261] [A108261.P17677226667745750933.f1, A108261.P17677226667745750933.a, A108261.P12236067375405267424.a] [A001333, A001333.P7655660048620087713.a, A176981, A176981.P6976193817335462170.a]

end A108261

/-! ## A108261.P16358903731720047893

`A099938(n+1)-A000129(2*n)/2`
-/

namespace A108261.P16358903731720047893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099938 (n + 1) : ℚ) - (A000129 (2 * n) : ℚ) / 2

end

end A108261.P16358903731720047893

namespace A108261

/-- `A099938(n+1)-A000129(2*n)/2` -/
def P16358903731720047893.Spec : Prop :=
  ∀ n, P16358903731720047893.a n = (A108261 n : ℚ)

end A108261

/-! ## A108261.P11568616591392297594

`A099938(n+1)-(1-∑[A176981(2*n)])`
-/

namespace A108261.P11568616591392297594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176981 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099938 (n + 1) - (1 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108261.P11568616591392297594

namespace A108261

/-- `A099938(n+1)-(1-∑[A176981(2*n)])` -/
def P11568616591392297594.Spec : Prop :=
  ∀ n, P11568616591392297594.a n = A108261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11568616591392297594.correct : P11568616591392297594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P11568616591392297594.f1, A108261.P11568616591392297594.a, A108261.P12236067375405267424.a] [A099938, A099938.P1452447152184168499.a, A176981, A176981.P6976193817335462170.a]

end A108261

/-! ## A108261.P15660597552320827700

`A215936(2*n+1)+∑[A215936(2*n+1)]`
-/

namespace A108261.P15660597552320827700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215936 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215936 (2 * n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108261.P15660597552320827700

namespace A108261

/-- `A215936(2*n+1)+∑[A215936(2*n+1)]` -/
def P15660597552320827700.Spec : Prop :=
  ∀ n, P15660597552320827700.a n = A108261 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15660597552320827700.correct : P15660597552320827700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P15660597552320827700.f1, A108261.P15660597552320827700.a, A108261.P12236067375405267424.a] [A215936, A215936.P2239609118540211987.a]

end A108261

/-! ## A108261.P4206748447035819005

`A204514(2*(n+1))+1-A204512(2*(n+1))`
-/

namespace A108261.P4206748447035819005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204514 (2 * (n + 1)) + (1 - A204512 (2 * (n + 1)))

end

end A108261.P4206748447035819005

namespace A108261

/-- `A204514(2*(n+1))+1-A204512(2*(n+1))` -/
def P4206748447035819005.Spec : Prop :=
  ∀ n, P4206748447035819005.a n = A108261 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4206748447035819005.correct : P4206748447035819005.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A108261] [A108261.P4206748447035819005.a, A108261.P12236067375405267424.a] [A204512, A204512.P17278535945258633689.a, A204514, A204514.P14950219136531246543.a]

end A108261

/-! ## A108261.P17648121258485008330

`(A182193(n)+5)/2`
-/

namespace A108261.P17648121258485008330
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182193 n + 5 : ℚ) / 2

end

end A108261.P17648121258485008330

namespace A108261

/-- `(A182193(n)+5)/2` -/
def P17648121258485008330.Spec : Prop :=
  ∀ n, P17648121258485008330.a n = (A108261 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17648121258485008330.correct : P17648121258485008330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108261] [A108261.P17648121258485008330.a, A108261.P12236067375405267424.a] [A182193, A182193.P2947870397431300376.a]

end A108261

/-!
# A108262: Second order recursive series having the property that the product of any two adjacent terms equals 4 times a triangular number. That is a(n)*a(n+1)= 4*T(c) = 2c(c+1), where c = the term a(n+1) of related series A108261.

The programs for A108262, the canonical program `A108262.P8542918929825115705` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108262 has offset 0).

The definition of A108262 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108262.P18440081047619168530

`ogf((3-13x+4x^2)/(1-7x+7x^2-x^3))`
-/

namespace A108262.P18440081047619168530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -13, 4] [1, -7, 7, -1] n

end

end A108262.P18440081047619168530

namespace A108262

/-- `ogf((3-13x+4x^2)/(1-7x+7x^2-x^3))` -/
def P18440081047619168530.Spec : Prop :=
  ∀ n, P18440081047619168530.a n = A108262 n

/-- Found by the tactic `generating_function`. -/
theorem P18440081047619168530.correct : P18440081047619168530.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108262, Nat.add_sub_cancel, A108262.P18440081047619168530.a, A108262.P8542918929825115705.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108262

/-! ## A108262.P8542918929825115705

`6*a(n-1)-a(n-2)-6` with `a(0)=3, a(1)=8`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108262

/-- `6*a(n-1)-a(n-2)-6` -/
def P8542918929825115705.Spec : Prop :=
  ∀ n, P8542918929825115705.a n = A108262 n

theorem P8542918929825115705.correct : P8542918929825115705.Spec := by
  intro n
  simp only [A108262]

end A108262

/-! ## A108262.P4910558245483906687

`6*(a(n-1)-1)-a(n-2)` with `a(0)=3, a(1)=8`
-/

namespace A108262.P4910558245483906687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 8] fun n a =>
  6 * (a (n - 1) - 1) - a (n - 2)

end

end A108262.P4910558245483906687

namespace A108262

/-- `6*(a(n-1)-1)-a(n-2)` -/
def P4910558245483906687.Spec : Prop :=
  ∀ n, P4910558245483906687.a n = A108262 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4910558245483906687.correct : P4910558245483906687.Spec := by
  intro n
  simp only [A108262, Nat.add_sub_cancel, A108262.P4910558245483906687.a, A108262.P8542918929825115705.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A108262

/-! ## A108262.P5057624004932577057

`A212329(n+1)+3`
-/

namespace A108262.P5057624004932577057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212329 (n + 1) + 3

end

end A108262.P5057624004932577057

namespace A108262

/-- `A212329(n+1)+3` -/
def P5057624004932577057.Spec : Prop :=
  ∀ n, P5057624004932577057.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5057624004932577057.correct : P5057624004932577057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P5057624004932577057.a, A108262.P8542918929825115705.a] [A212329, A212329.P8497582968568519910.a]

end A108262

/-! ## A108262.P2749175136827083358

`A098790(2*n)+2`
-/

namespace A108262.P2749175136827083358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098790 (2 * n) + 2

end

end A108262.P2749175136827083358

namespace A108262

/-- `A098790(2*n)+2` -/
def P2749175136827083358.Spec : Prop :=
  ∀ n, P2749175136827083358.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2749175136827083358.correct : P2749175136827083358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P2749175136827083358.a, A108262.P8542918929825115705.a] [A098790, A098790.P1980326544701463307.a]

end A108262

/-! ## A108262.P8272683254969280065

`A375726(2*n)+2`
-/

namespace A108262.P8272683254969280065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375726 (2 * n) + 2

end

end A108262.P8272683254969280065

namespace A108262

/-- `A375726(2*n)+2` -/
def P8272683254969280065.Spec : Prop :=
  ∀ n, P8272683254969280065.a n = A108262 n

end A108262

/-! ## A108262.P14132085678230400946

`(A038762(n)+3)/2`
-/

namespace A108262.P14132085678230400946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038762 n + 3 : ℚ) / 2

end

end A108262.P14132085678230400946

namespace A108262

/-- `(A038762(n)+3)/2` -/
def P14132085678230400946.Spec : Prop :=
  ∀ n, P14132085678230400946.a n = (A108262 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14132085678230400946.correct : P14132085678230400946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P14132085678230400946.a, A108262.P8542918929825115705.a] [A038762, A038762.P13220051109249100831.a]

end A108262

/-! ## A108262.P6836195753579859393

`A353580(Δ[n²])+1`
-/

namespace A108262.P6836195753579859393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353580 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A108262.P6836195753579859393

namespace A108262

/-- `A353580(Δ[n²])+1` -/
def P6836195753579859393.Spec : Prop :=
  ∀ n, P6836195753579859393.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6836195753579859393.correct : P6836195753579859393.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P6836195753579859393.f1, A108262.P6836195753579859393.a, A108262.P8542918929825115705.a] [A353580, A353580.P13641134155897178737.a]

end A108262

/-! ## A108262.P2991202395374182995

`A124124(Δ[n²])+2`
-/

namespace A108262.P2991202395374182995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124124 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 2

end

end A108262.P2991202395374182995

namespace A108262

/-- `A124124(Δ[n²])+2` -/
def P2991202395374182995.Spec : Prop :=
  ∀ n, P2991202395374182995.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2991202395374182995.correct : P2991202395374182995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P2991202395374182995.f1, A108262.P2991202395374182995.a, A108262.P8542918929825115705.a] [A124124, A124124.P2045263938805169186.a]

end A108262

/-! ## A108262.P13552645023546165830

`2+A124124(2*n+1)`
-/

namespace A108262.P13552645023546165830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A124124 (2 * n + 1)

end

end A108262.P13552645023546165830

namespace A108262

/-- `2+A124124(2*n+1)` -/
def P13552645023546165830.Spec : Prop :=
  ∀ n, P13552645023546165830.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13552645023546165830.correct : P13552645023546165830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P13552645023546165830.a, A108262.P8542918929825115705.a] [A124124, A124124.P2045263938805169186.a]

end A108262

/-! ## A108262.P14348041089017629079

`∑[abs(A135532(2*n))]+2`
-/

namespace A108262.P14348041089017629079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A135532 (2 * n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A108262.P14348041089017629079

namespace A108262

/-- `∑[abs(A135532(2*n))]+2` -/
def P14348041089017629079.Spec : Prop :=
  ∀ n, P14348041089017629079.a n = A108262 n

end A108262

/-! ## A108262.P10788526198249136438

`∑[A266505(2*A004277(n))]`
-/

namespace A108262.P10788526198249136438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266505 (2 * A004277 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108262.P10788526198249136438

namespace A108262

/-- `∑[A266505(2*A004277(n))]` -/
def P10788526198249136438.Spec : Prop :=
  ∀ n, P10788526198249136438.a n = A108262 n

end A108262

/-! ## A108262.P2365426425623330480

`A001541(n)+A046090(n)+1`
-/

namespace A108262.P2365426425623330480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 n + (A046090 n + 1)

end

end A108262.P2365426425623330480

namespace A108262

/-- `A001541(n)+A046090(n)+1` -/
def P2365426425623330480.Spec : Prop :=
  ∀ n, P2365426425623330480.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2365426425623330480.correct : P2365426425623330480.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P2365426425623330480.a, A108262.P8542918929825115705.a] [A001541, A001541.P3730671586373433410.a, A046090, A046090.P5392901098654976716.a]

end A108262

/-! ## A108262.P7086650483094734174

`A011900(n)+A038723(n)+1`
-/

namespace A108262.P7086650483094734174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011900 n + (A038723 n + 1)

end

end A108262.P7086650483094734174

namespace A108262

/-- `A011900(n)+A038723(n)+1` -/
def P7086650483094734174.Spec : Prop :=
  ∀ n, P7086650483094734174.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7086650483094734174.correct : P7086650483094734174.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P7086650483094734174.a, A108262.P8542918929825115705.a] [A011900, A011900.P4302392934725593623.a, A038723, A038723.P8027908001074795467.a]

end A108262

/-! ## A108262.P5415912174719490206

`A001541(n)+A001652(n)+2`
-/

namespace A108262.P5415912174719490206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001541 n + (A001652 n + 2)

end

end A108262.P5415912174719490206

namespace A108262

/-- `A001541(n)+A001652(n)+2` -/
def P5415912174719490206.Spec : Prop :=
  ∀ n, P5415912174719490206.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5415912174719490206.correct : P5415912174719490206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P5415912174719490206.a, A108262.P8542918929825115705.a] [A001541, A001541.P3730671586373433410.a, A001652, A001652.P6132989287930925608.a]

end A108262

/-! ## A108262.P2424341500682333165

`A038723(n)+A053141(n)+2`
-/

namespace A108262.P2424341500682333165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038723 n + (A053141 n + 2)

end

end A108262.P2424341500682333165

namespace A108262

/-- `A038723(n)+A053141(n)+2` -/
def P2424341500682333165.Spec : Prop :=
  ∀ n, P2424341500682333165.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2424341500682333165.correct : P2424341500682333165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P2424341500682333165.a, A108262.P8542918929825115705.a] [A038723, A038723.P8027908001074795467.a, A053141, A053141.P8046980471257932056.a]

end A108262

/-! ## A108262.P3227327336470504411

`A002315(n)+2-A182435(n)`
-/

namespace A108262.P3227327336470504411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 n + (2 - A182435 n)

end

end A108262.P3227327336470504411

namespace A108262

/-- `A002315(n)+2-A182435(n)` -/
def P3227327336470504411.Spec : Prop :=
  ∀ n, P3227327336470504411.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3227327336470504411.correct : P3227327336470504411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P3227327336470504411.a, A108262.P8542918929825115705.a] [A002315, A002315.P5084403563182278193.a, A182435, A182435.P17348302907344370827.a]

end A108262

/-! ## A108262.P10923457290279753277

`A001108(n)+Δ[A001109(n)]+2`
-/

namespace A108262.P10923457290279753277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001109 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001108 n + (f1 (n + 1) - f1 n + 2)

end

end A108262.P10923457290279753277

namespace A108262

/-- `A001108(n)+Δ[A001109(n)]+2` -/
def P10923457290279753277.Spec : Prop :=
  ∀ n, P10923457290279753277.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10923457290279753277.correct : P10923457290279753277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P10923457290279753277.f1, A108262.P10923457290279753277.a, A108262.P8542918929825115705.a] [A001108, A001108.P10275645002028030722.a, A001109, A001109.P14455961844001046772.a]

end A108262

/-! ## A108262.P10985683910840609742

`Δ[A001542(n)]+1-A001652(n)`
-/

namespace A108262.P10985683910840609742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (1 - A001652 n)

end

end A108262.P10985683910840609742

namespace A108262

/-- `Δ[A001542(n)]+1-A001652(n)` -/
def P10985683910840609742.Spec : Prop :=
  ∀ n, P10985683910840609742.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10985683910840609742.correct : P10985683910840609742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P10985683910840609742.f1, A108262.P10985683910840609742.a, A108262.P8542918929825115705.a] [A001542, A001542.P12377176778292333708.a, A001652, A001652.P6132989287930925608.a]

end A108262

/-! ## A108262.P8457184227614683059

`Δ[A182189(n)]+1-A001652(n)`
-/

namespace A108262.P8457184227614683059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (1 - A001652 n)

end

end A108262.P8457184227614683059

namespace A108262

/-- `Δ[A182189(n)]+1-A001652(n)` -/
def P8457184227614683059.Spec : Prop :=
  ∀ n, P8457184227614683059.a n = A108262 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8457184227614683059.correct : P8457184227614683059.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108262] [A108262.P8457184227614683059.f1, A108262.P8457184227614683059.a, A108262.P8542918929825115705.a] [A001652, A001652.P6132989287930925608.a, A182189, A182189.P11996278113594985545.a]

end A108262

/-!
# A108263: Triangle read by rows: T(n,k) is the number of short bushes with n edges and k branchnodes (i.e., nodes of outdegree at least two). A short bush is an ordered tree with no nodes of outdegree 1.

The programs for A108263, the canonical program `A108263.P18378031101420940815` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108263 has offset 0).

The definition of A108263 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2652 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108263.P18378031101420940815

`A086810(A091018(n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A108263

/-- `A086810(A091018(n))` -/
def P18378031101420940815.Spec : Prop :=
  ∀ n, P18378031101420940815.a n = A108263 n

theorem P18378031101420940815.correct : P18378031101420940815.Spec := by
  intro n
  simp only [A108263]

end A108263

/-! ## A108263.P10405494911883895488

`A209082(A352607(n)+1)-1`
-/

namespace A108263.P10405494911883895488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209082 (A352607 n + 1).toNat - 1

end

end A108263.P10405494911883895488

namespace A108263

/-- `A209082(A352607(n)+1)-1` -/
def P10405494911883895488.Spec : Prop :=
  ∀ n, P10405494911883895488.a n = A108263 n

end A108263

/-! ## A108263.P2326395304805706097

`A363945(A036662(n))`
-/

namespace A108263.P2326395304805706097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363945 (A036662 n).toNat

end

end A108263.P2326395304805706097

namespace A108263

/-- `A363945(A036662(n))` -/
def P2326395304805706097.Spec : Prop :=
  ∀ n, P2326395304805706097.a n = A108263 n

end A108263

/-! ## A108263.P4860207261182167007

`A321201(A285929(n+2))`
-/

namespace A108263.P4860207261182167007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321201 (A285929 (n + 2)).toNat

end

end A108263.P4860207261182167007

namespace A108263

/-- `A321201(A285929(n+2))` -/
def P4860207261182167007.Spec : Prop :=
  ∀ n, P4860207261182167007.a n = A108263 n

end A108263

/-!
# A108264: Consider primes p and q such that p = 2^k + 9 and q = 2^(k+1) + 9 for some k; sequence gives values of p.

The programs for A108264, there is no canonical definition to state claims against.
-/

/-! ## A108264.P7293349235407980819

`p?[and(2, -n)^n+9]`
-/

namespace A108264.P7293349235407980819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (-(n : ℤ)) ^ n + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108264.P7293349235407980819

/-!
# A108265: Consider primes p and q such that p = 2^k + 9 and q = 2^(k+1) + 9 for some k; sequence gives values of q.

The programs for A108265, there is no canonical definition to state claims against.
-/

/-! ## A108265.P16238332139244935486

`record[2^xor(2, n)]+9`
-/

namespace A108265.P16238332139244935486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ Nat.xor 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 9

end

end A108265.P16238332139244935486

/-!
# A108266: Consider primes p and q such that p = 2^k + 15 and q = 2^(k+1) + 15 for some k; sequence gives values of p.

The programs for A108266, there is no canonical definition to state claims against.
-/

/-! ## A108266.P9371303345165929863

`(A108271(n+1)+15)/2`
-/

namespace A108266.P9371303345165929863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108271 (n + 1) + 15 : ℚ) / 2

end

end A108266.P9371303345165929863

/-! ## A108266.P911414116202597564

`A144487(comp[A001400(n+4)]+1)`
-/

namespace A108266.P911414116202597564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001400 (n + 4)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144487 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A108266.P911414116202597564

/-!
# A108267: Triangle read by rows, T(n, k) = [x^k] (1-x)^(n+1)*Sum_{j=0..n} binomial(n + n*j + j, n*j + j)*x^j.

The programs for A108267, there is no canonical definition to state claims against.
-/

/-! ## A108267.P2258571074449777719

`A001650(A022179(n))`
-/

namespace A108267.P2258571074449777719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001650 (A022179 n).toNat

end

end A108267.P2258571074449777719

/-! ## A108267.P3550286431353687091

`A080595(A022177(n))`
-/

namespace A108267.P3550286431353687091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080595 (A022177 n).toNat

end

end A108267.P3550286431353687091

/-! ## A108267.P17389350707291537753

`A032642(A091378(n))`
-/

namespace A108267.P17389350707291537753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032642 (A091378 n).toNat

end

end A108267.P17389350707291537753

/-! ## A108267.P12755830220049899319

`A161334(A059328(n))`
-/

namespace A108267.P12755830220049899319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161334 (A059328 n).toNat

end

end A108267.P12755830220049899319

/-! ## A108267.P1860712822610802217

`A093413(A176467(n))`
-/

namespace A108267.P1860712822610802217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093413 (A176467 n).toNat

end

end A108267.P1860712822610802217

/-!
# A108268: Column 2 of triangle A108267.

The programs for A108268, there is no canonical definition to state claims against.
-/

/-! ## A108268.P16884056124703899725

`A163181(∑[(n+2)²+n+1])`
-/

namespace A108268.P16884056124703899725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2 + (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163181 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108268.P16884056124703899725

/-! ## A108268.P13382163175615227328

`A108267(∑[3+n])`
-/

namespace A108268.P13382163175615227328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108267 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A108268.P13382163175615227328

/-!
# A108269: Numbers of the form (2*m - 1)*4^k where m >= 1, k >= 1.

The programs for A108269, the canonical program `A108269.P11596501751048516182` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108269 has offset 1).

The definition of A108269 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A036554, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A108269.P11596501751048516182

`2*A036554(n+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108269

/-- `2*A036554(n+1)` -/
def P11596501751048516182.Spec : Prop :=
  ∀ n, P11596501751048516182.a n = A108269 (n + 1)

theorem P11596501751048516182.correct : P11596501751048516182.Spec := by
  intro n
  simp only [A108269, Nat.add_sub_cancel]

end A108269

/-! ## A108269.P14853421982059224862

`4*A003159(n+1)`
-/

namespace A108269.P14853421982059224862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A003159 (n + 1)

end

end A108269.P14853421982059224862

namespace A108269

/-- `4*A003159(n+1)` -/
def P14853421982059224862.Spec : Prop :=
  ∀ n, P14853421982059224862.a n = A108269 (n + 1)

end A108269

/-! ## A108269.P1830043794737804789

`2*comp[n*and(n, -n)]`
-/

namespace A108269.P1830043794737804789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.land (n : ℤ) (-(n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A108269.P1830043794737804789

namespace A108269

/-- `2*comp[n*and(n, -n)]` -/
def P1830043794737804789.Spec : Prop :=
  ∀ n, (P1830043794737804789.a n : ℤ) = A108269 (n + 1)

end A108269

/-! ## A108269.P9011880967134451514

`2*lt[1, and(n, -n)%3]`
-/

namespace A108269.P9011880967134451514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land (n : ℤ) (-(n : ℤ))) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A108269.P9011880967134451514

namespace A108269

/-- `2*lt[1, and(n, -n)%3]` -/
def P9011880967134451514.Spec : Prop :=
  ∀ n, (P9011880967134451514.a n : ℤ) = A108269 (n + 1)

end A108269

/-! ## A108269.P869180834210598073

`4*comp[2*n*gcd(64, n)]`
-/

namespace A108269.P869180834210598073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n * Nat.gcd 64 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A108269.P869180834210598073

namespace A108269

/-- `4*comp[2*n*gcd(64, n)]` -/
def P869180834210598073.Spec : Prop :=
  ∀ n, (P869180834210598073.a n : ℤ) = A108269 (n + 1)

end A108269

/-! ## A108269.P1899427794385608575

`2*eq[0, xor(n, n-1)%3]`
-/

namespace A108269.P1899427794385608575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.xor (n : ℤ) ((n : ℤ) - 1)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A108269.P1899427794385608575

namespace A108269

/-- `2*eq[0, xor(n, n-1)%3]` -/
def P1899427794385608575.Spec : Prop :=
  ∀ n, (P1899427794385608575.a n : ℤ) = A108269 (n + 1)

end A108269

/-! ## A108269.P820711941031540523

`∑[4*runs[or(n, n+1)%3]]`
-/

namespace A108269.P820711941031540523
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1) % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108269.P820711941031540523

namespace A108269

/-- `∑[4*runs[or(n, n+1)%3]]` -/
def P820711941031540523.Spec : Prop :=
  ∀ n, (P820711941031540523.a n : ℤ) = A108269 (n + 1)

end A108269

/-! ## A108269.P15750575344010964013

`2*(comp[or(n, val(n+2, 2))]+2)`
-/

namespace A108269.P15750575344010964013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (SequenceMachineLib.valuation (n + 2) 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 2)

end

end A108269.P15750575344010964013

namespace A108269

/-- `2*(comp[or(n, val(n+2, 2))]+2)` -/
def P15750575344010964013.Spec : Prop :=
  ∀ n, (P15750575344010964013.a n : ℤ) = A108269 (n + 1)

end A108269

/-! ## A108269.P15560551925883051441

`4*(eq[0, val(n+1, 2)%2]+1)`
-/

namespace A108269.P15560551925883051441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2 % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A108269.P15560551925883051441

namespace A108269

/-- `4*(eq[0, val(n+1, 2)%2]+1)` -/
def P15560551925883051441.Spec : Prop :=
  ∀ n, (P15560551925883051441.a n : ℤ) = A108269 (n + 1)

end A108269

/-! ## A108269.P12049272424342830515

`A131323(n+1)+1`
-/

namespace A108269.P12049272424342830515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131323 (n + 1) + 1

end

end A108269.P12049272424342830515

namespace A108269

/-- `A131323(n+1)+1` -/
def P12049272424342830515.Spec : Prop :=
  ∀ n, P12049272424342830515.a n = A108269 (n + 1)

end A108269

/-! ## A108269.P17532320696946500331

`A249034(n+1)-1`
-/

namespace A108269.P17532320696946500331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249034 (n + 1) - 1

end

end A108269.P17532320696946500331

namespace A108269

/-- `A249034(n+1)-1` -/
def P17532320696946500331.Spec : Prop :=
  ∀ n, P17532320696946500331.a n = A108269 (n + 1)

end A108269

/-! ## A108269.P6983675006300553819

`∑[4*A026465(n+1)]`
-/

namespace A108269.P6983675006300553819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A026465 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108269.P6983675006300553819

namespace A108269

/-- `∑[4*A026465(n+1)]` -/
def P6983675006300553819.Spec : Prop :=
  ∀ n, P6983675006300553819.a n = A108269 (n + 1)

end A108269

/-! ## A108269.P687259963793561013

`2*(A079523(n+1)+1)`
-/

namespace A108269.P687259963793561013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A079523 (n + 1) + 1)

end

end A108269.P687259963793561013

namespace A108269

/-- `2*(A079523(n+1)+1)` -/
def P687259963793561013.Spec : Prop :=
  ∀ n, P687259963793561013.a n = A108269 (n + 1)

end A108269

/-! ## A108269.P2469722765465953476

`2*(A072939(n+1)-1)`
-/

namespace A108269.P2469722765465953476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A072939 (n + 1) - 1)

end

end A108269.P2469722765465953476

namespace A108269

/-- `2*(A072939(n+1)-1)` -/
def P2469722765465953476.Spec : Prop :=
  ∀ n, P2469722765465953476.a n = A108269 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2469722765465953476.correct : P2469722765465953476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108269] [A108269.P2469722765465953476.a, A108269.P11596501751048516182.a] [A036554, A036554.P8175060370953883075.a, A072939, A072939.P3298129372781019083.f1, A072939.P3298129372781019083.f2, A072939.P3298129372781019083.a]

end A108269

/-! ## A108269.P12629362234002344056

`2*(A162648(n+1)+2)`
-/

namespace A108269.P12629362234002344056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A162648 (n + 1) + 2)

end

end A108269.P12629362234002344056

namespace A108269

/-- `2*(A162648(n+1)+2)` -/
def P12629362234002344056.Spec : Prop :=
  ∀ n, P12629362234002344056.a n = A108269 (n + 1)

end A108269

/-! ## A108269.P8405535805720091301

`(A225822(n+1)+1)/2`
-/

namespace A108269.P8405535805720091301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A225822 (n + 1) + 1 : ℚ) / 2

end

end A108269.P8405535805720091301

namespace A108269

/-- `(A225822(n+1)+1)/2` -/
def P8405535805720091301.Spec : Prop :=
  ∀ n, P8405535805720091301.a n = (A108269 (n + 1) : ℚ)

end A108269

/-! ## A108269.P4379827500119580703

`4*(A121539(n+1)+1)`
-/

namespace A108269.P4379827500119580703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A121539 (n + 1) + 1)

end

end A108269.P4379827500119580703

namespace A108269

/-- `4*(A121539(n+1)+1)` -/
def P4379827500119580703.Spec : Prop :=
  ∀ n, P4379827500119580703.a n = A108269 (n + 1)

end A108269

/-! ## A108269.P4448569784421972828

`2*(A003158(n+1)-n)`
-/

namespace A108269.P4448569784421972828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A003158 (n + 1) - (n : ℤ))

end

end A108269.P4448569784421972828

namespace A108269

/-- `2*(A003158(n+1)-n)` -/
def P4448569784421972828.Spec : Prop :=
  ∀ n, P4448569784421972828.a n = A108269 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4448569784421972828.correct : P4448569784421972828.Spec := by
  intro n
  simp only [A108269, Nat.add_sub_cancel, A108269.P4448569784421972828.a, A108269.P11596501751048516182.a, A003158, A003158.P15521823830310252341.a, A036554, A036554.P8175060370953883075.a, A003157, A003157.P4569272790691930079.a, A072939, A072939.P3298129372781019083.f1, A072939.P3298129372781019083.f2, A072939.P3298129372781019083.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A108269

/-! ## A108269.P11104319082388646338

`∑[2*(A080426(n+1)+1)]`
-/

namespace A108269.P11104319082388646338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A080426 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108269.P11104319082388646338

namespace A108269

/-- `∑[2*(A080426(n+1)+1)]` -/
def P11104319082388646338.Spec : Prop :=
  ∀ n, P11104319082388646338.a n = A108269 (n + 1)

end A108269

/-!
# A108270: Numbers k such that k*k! + (smallest prime >= k) is prime.

The programs for A108270, there is no canonical definition to state claims against.
-/

/-! ## A108270.P3655970664082176216

`filter[A096986(n+1), A005171(#)]`
-/

namespace A108270.P3655970664082176216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096986 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A108270.P3655970664082176216

/-! ## A108270.P13070950639803753452

`∩[A018252(n+1), A096986(n+1)]`
-/

namespace A108270.P13070950639803753452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108270.P13070950639803753452

/-! ## A108270.P4301205323746140973

`∩[A096986(n+1), A141468(n+1)]`
-/

namespace A108270.P4301205323746140973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096986 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108270.P4301205323746140973

/-!
# A108271: Consider primes p and q such that p = 2^k + 15 and q = 2^(k+1) + 15 for some k; sequence gives values of q.

The programs for A108271, there is no canonical definition to state claims against.
-/

/-! ## A108271.P8050834709707382182

`2*A108266(n+1)-15`
-/

namespace A108271.P8050834709707382182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108266 (n + 1) - 15

end

end A108271.P8050834709707382182

/-! ## A108271.P16898321299979432990

`A144487(eq[A008651(n), A025460(n)]+1)`
-/

namespace A108271.P16898321299979432990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025460 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144487 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A108271.P16898321299979432990

/-! ## A108271.P16071090612557283330

`p?[A006530(A250738(n+1))+2^(n+1)]`
-/

namespace A108271.P16071090612557283330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A250738 (n + 1)).toNat + (2 ^ (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108271.P16071090612557283330

/-!
# A108272: Consider primes p and q such that p = 2^k + 21 and q = 2^(k+1) + 21 for some k; sequence gives values of p.

The programs for A108272, there is no canonical definition to state claims against.
-/

/-! ## A108272.P3561135424008556796

`A156983(A020695(n))`
-/

namespace A108272.P3561135424008556796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156983 (A020695 n).toNat

end

end A108272.P3561135424008556796

/-!
# A108273: Consider primes p and q such that p = 2^k + 21 and q = 2^(k+1) + 21 for some k; sequence gives values of q.

The programs for A108273, there is no canonical definition to state claims against.
-/

/-! ## A108273.P1637324521363312609

`A156983(A020695(n)+1)`
-/

namespace A108273.P1637324521363312609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156983 (A020695 n + 1).toNat

end

end A108273.P1637324521363312609

/-!
# A108275: Number of positive integers <= 10^n that are divisible by no prime exceeding 17.

The programs for A108275, there is no canonical definition to state claims against.
-/

/-! ## A108275.P11900878712074313474

`A253635(eq[6, A193592(n)])`
-/

namespace A108275.P11900878712074313474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253635 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A108275.P11900878712074313474

/-!
# A108276: Number of positive integers <= 10^n that are divisible by no prime exceeding 19.

The programs for A108276, there is no canonical definition to state claims against.
-/

/-! ## A108276.P5470097232999657797

`A080686(10^n)`
-/

namespace A108276.P5470097232999657797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080686 (10 ^ n)

end

end A108276.P5470097232999657797

/-!
# A108277: Number of positive integers <= 10^n that are divisible by no prime exceeding 23.

The programs for A108277, there is no canonical definition to state claims against.
-/

/-! ## A108277.P1975269815538039102

`A253635(A134869(n+8)+n)`
-/

namespace A108277.P1975269815538039102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253635 (A134869 (n + 8) + (n : ℤ)).toNat

end

end A108277.P1975269815538039102

/-!
# A108278: Numbers k such that k^2-1 and k^2+1 are semiprimes.

The programs for A108278, there is no canonical definition to state claims against.
-/

/-! ## A108278.P18394888061339737182

`∩[A014574(n+1), A401147(n+1)]`
-/

namespace A108278.P18394888061339737182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P18394888061339737182

/-! ## A108278.P7927371556715105407

`∩[A217259(n+1), A401147(n+1)]`
-/

namespace A108278.P7927371556715105407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P7927371556715105407

/-! ## A108278.P4060208580954173346

`∩[A056853(n+1), A401147(n+1)]`
-/

namespace A108278.P4060208580954173346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056853 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P4060208580954173346

/-! ## A108278.P3816122788730247327

`∩[A072570(n+1), A401147(n+1)]`
-/

namespace A108278.P3816122788730247327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072570 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P3816122788730247327

/-! ## A108278.P12657708734002855136

`∩[A014574(n+1), A069062(n+1)]`
-/

namespace A108278.P12657708734002855136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069062 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P12657708734002855136

/-! ## A108278.P983660355366235207

`∩[A069062(n+1), A217259(n+1)]`
-/

namespace A108278.P983660355366235207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P983660355366235207

/-! ## A108278.P16036918226389892851

`∩[A069062(n+1), A401147(n+1)]`
-/

namespace A108278.P16036918226389892851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P16036918226389892851

/-! ## A108278.P11334840579615217867

`∩[A072568(n+1), A401147(n+1)]`
-/

namespace A108278.P11334840579615217867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072568 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P11334840579615217867

/-! ## A108278.P8231941230048008482

`∩[A167706(n+1), A401147(n+1)]`
-/

namespace A108278.P8231941230048008482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P8231941230048008482

/-! ## A108278.P17446515793995871724

`∩[A162800(n), A401147(n+1)]`
-/

namespace A108278.P17446515793995871724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P17446515793995871724

/-! ## A108278.P5788569901921743450

`∩[A024675(n+1), A401147(n+1)]`
-/

namespace A108278.P5788569901921743450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024675 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P5788569901921743450

/-! ## A108278.P12017240646492199760

`∩[A162735(n+1), A401147(n+1)]`
-/

namespace A108278.P12017240646492199760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P12017240646492199760

/-! ## A108278.P10920815267240947448

`∩[A280469(n+1), A401147(n+1)]`
-/

namespace A108278.P10920815267240947448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280469 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P10920815267240947448

/-! ## A108278.P3383956600778380364

`∩[A061715(n+1), A401147(n+1)]`
-/

namespace A108278.P3383956600778380364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061715 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P3383956600778380364

/-! ## A108278.P10343558852607415740

`∩[A145025(n+1), A401147(n+1)]`
-/

namespace A108278.P10343558852607415740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P10343558852607415740

/-! ## A108278.P3183670374765636518

`∩[A074998(n+1), A401147(n+1)]`
-/

namespace A108278.P3183670374765636518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P3183670374765636518

/-! ## A108278.P17842234204570106662

`∩[A074997(n+1), A401147(n+1)]`
-/

namespace A108278.P17842234204570106662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074997 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P17842234204570106662

/-! ## A108278.P17994179412580255857

`∩[A174219(n+1), A401147(n+1)]`
-/

namespace A108278.P17994179412580255857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174219 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P17994179412580255857

/-! ## A108278.P9501714137829930446

`∩[A280383(n+1), A401147(n+1)]`
-/

namespace A108278.P9501714137829930446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280383 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P9501714137829930446

/-! ## A108278.P9930979734079154843

`∩[A129297(n+1), A401147(n+1)]`
-/

namespace A108278.P9930979734079154843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129297 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A108278.P9930979734079154843

/-!
# A108279: a(n) = number of squares with corners on an n X n grid, distinct up to congruence.

The programs for A108279, there is no canonical definition to state claims against.
-/

/-! ## A108279.P10543452418990356167

`A189978(n+1)-(A190310(n+1)+A190309(n+1))`
-/

namespace A108279.P10543452418990356167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189978 (n + 1) - (A190310 (n + 1) + A190309 (n + 1))

end

end A108279.P10543452418990356167

/-! ## A108279.P14050708360093764139

`A095861(A084628(3*n+2)-A084628(n))`
-/

namespace A108279.P14050708360093764139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095861 (A084628 (3 * n + 2) - A084628 n).toNat

end

end A108279.P14050708360093764139

/-! ## A108279.P1133352525827571171

`A277903(A232434(n+1))`
-/

namespace A108279.P1133352525827571171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277903 (A232434 (n + 1)).toNat

end

end A108279.P1133352525827571171

/-! ## A108279.P13854153919686442791

`A111660(A024401(n+1))`
-/

namespace A108279.P13854153919686442791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111660 (A024401 (n + 1)).toNat

end

end A108279.P13854153919686442791

/-!
# A108280: Consider primes p and q such that p = 2^k + 27 and q = 2^(k+1) + 27 for some k; sequence gives values of p.

The programs for A108280, there is no canonical definition to state claims against.
-/

/-! ## A108280.P9582675031465123743

`A104071(A312456(n)-A085062(n))`
-/

namespace A108280.P9582675031465123743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104071 (A312456 n - A085062 n).toNat

end

end A108280.P9582675031465123743

/-!
# A108281: Numbers that are both triangular and pentagonal of the second kind.

The programs for A108281, the canonical program `A108281.P11720204674026805301` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108281 has offset 1).

The definition of A108281 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108281.P17794183964228407341

`ogf((15x+x^2)/(1-195x+195x^2-x^3))`
-/

namespace A108281.P17794183964228407341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 15, 1] [1, -195, 195, -1] n

end

end A108281.P17794183964228407341

namespace A108281

/-- `ogf((15x+x^2)/(1-195x+195x^2-x^3))` -/
def P17794183964228407341.Spec : Prop :=
  ∀ n, P17794183964228407341.a n = A108281 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17794183964228407341.correct : P17794183964228407341.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A108281, Nat.add_sub_cancel, A108281.P17794183964228407341.a, A108281.P11720204674026805301.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A108281

/-! ## A108281.P11720204674026805301

`194*a(n-1)-a(n-2)+16` with `a(0)=0, a(1)=15`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108281

/-- `194*a(n-1)-a(n-2)+16` -/
def P11720204674026805301.Spec : Prop :=
  ∀ n, P11720204674026805301.a n = A108281 (n + 1)

theorem P11720204674026805301.correct : P11720204674026805301.Spec := by
  intro n
  simp only [A108281, Nat.add_sub_cancel]

end A108281

/-! ## A108281.P7993269054515963826

`A076139(2*n)`
-/

namespace A108281.P7993269054515963826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076139 (2 * n)

end

end A108281.P7993269054515963826

namespace A108281

/-- `A076139(2*n)` -/
def P7993269054515963826.Spec : Prop :=
  ∀ n, P7993269054515963826.a n = A108281 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7993269054515963826.correct : P7993269054515963826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108281] [A108281.P7993269054515963826.a, A108281.P11720204674026805301.a] [A076139, A076139.P7878364489363524839.a]

end A108281

/-! ## A108281.P7957848147070117890

`A217855(2*n)/2`
-/

namespace A108281.P7957848147070117890
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217855 (2 * n) : ℚ) / 2

end

end A108281.P7957848147070117890

namespace A108281

/-- `A217855(2*n)/2` -/
def P7957848147070117890.Spec : Prop :=
  ∀ n, P7957848147070117890.a n = (A108281 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7957848147070117890.correct : P7957848147070117890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A108281] [A108281.P7957848147070117890.a, A108281.P11720204674026805301.a] [A217855, A217855.P10206570505778016113.a]

end A108281

/-! ## A108281.P14085690186858277931

`record[A076139(n)/(-1)^n]`
-/

namespace A108281.P14085690186858277931
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076139 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A108281.P14085690186858277931

namespace A108281

/-- `record[A076139(n)/(-1)^n]` -/
def P14085690186858277931.Spec : Prop :=
  ∀ n, P14085690186858277931.a n = (A108281 (n + 1) : ℚ)

end A108281

/-!
# A108282: a(n) = k*a(n-1) + a(n-2) where k = A003842(a); a(0) = 1.

The programs for A108282, there is no canonical definition to state claims against.
-/

/-! ## A108282.P6246944237110841648

`A071766(∑[2^A001951(n)])`
-/

namespace A108282.P6246944237110841648
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001951 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071766 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A108282.P6246944237110841648

/-!
# A108283: Triangle read by rows, generated from (..., 3, 2, 1).

The programs for A108283, the canonical program `A108283.P3125279410794842026` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108283 has offset 1).

The definition of A108283 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4560 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A108283.P3125279410794842026

`A059045(A140978(1+n)-n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A108283

/-- `A059045(A140978(1+n)-n)` -/
def P3125279410794842026.Spec : Prop :=
  ∀ n, P3125279410794842026.a n = A108283 (n + 1)

theorem P3125279410794842026.correct : P3125279410794842026.Spec := by
  intro n
  simp only [A108283, Nat.add_sub_cancel]

end A108283

/-! ## A108283.P2072941846805742805

`A269467(n+1)+A219071(A327244(n))-A051128(n+1)`
-/

namespace A108283.P2072941846805742805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269467 (n + 1) + A219071 (A327244 n).toNat - A051128 (n + 1)

end

end A108283.P2072941846805742805

namespace A108283

/-- `A269467(n+1)+A219071(A327244(n))-A051128(n+1)` -/
def P2072941846805742805.Spec : Prop :=
  ∀ n, P2072941846805742805.a n = A108283 (n + 1)

end A108283

/-! ## A108283.P8533693890345015567

`A086369(A336574(n)^A193592(n))`
-/

namespace A108283.P8533693890345015567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086369 (SequenceMachineLib.roundAway ((A336574 n : ℚ) ^ (A193592 n : ℤ))).toNat

end

end A108283.P8533693890345015567

namespace A108283

/-- `A086369(A336574(n)^A193592(n))` -/
def P8533693890345015567.Spec : Prop :=
  ∀ n, P8533693890345015567.a n = A108283 (n + 1)

end A108283

/-!
# A108285: Triangle read by rows, generated from (1, 2, 3, ...).

The programs for A108285, there is no canonical definition to state claims against.
-/

/-! ## A108285.P9975437165559747990

`col(n)+1+(row(n)-col(n)+1)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A108285.P9975437165559747990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) + (1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) * SequenceMachineLib.triUpLeft a n)

end

end A108285.P9975437165559747990

/-! ## A108285.P7651256025571934674

`A126885(comp[∑[n-1]])`
-/

namespace A108285.P7651256025571934674
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126885 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A108285.P7651256025571934674

/-! ## A108285.P5551472112894857654

`A055129(n+1)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A108285.P5551472112894857654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A055129 (n + 1) + SequenceMachineLib.triUpLeft a n

end

end A108285.P5551472112894857654

/-! ## A108285.P13527869113134954149

`A108286(∑[char[∑[n]]]²-n)`
-/

namespace A108285.P13527869113134954149
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108286 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A108285.P13527869113134954149

/-! ## A108285.P239530244216482596

`A089000((n-comp[∑[n]])²-n)`
-/

namespace A108285.P239530244216482596
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089000 (((n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)) ^ 2 - (n : ℤ)).toNat

end

end A108285.P239530244216482596

/-!
# A108286: Triangle read by rows; columns are simple recursive sequences.

The programs for A108286, there is no canonical definition to state claims against.
-/

/-! ## A108286.P2521704796461970672

`T(n-1,k)+(col(n)+1)*(T(n-1,k)-T(n-2,k))+1` with `a(0)=1`
-/

namespace A108286.P2521704796461970672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (SequenceMachineLib.triCol n + 1 : ℤ) * (SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2 a n) + 1

end

end A108286.P2521704796461970672

/-! ## A108286.P5260899551849447523

`row(n)+(col(n)+1)*(T(n-1,k)-1)+2` with `a(0)=1`
-/

namespace A108286.P5260899551849447523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) + (SequenceMachineLib.triCol n + 1 : ℤ) * (SequenceMachineLib.triUp a n - 1) + 2

end

end A108286.P5260899551849447523

/-! ## A108286.P13576686512440159654

`A126885(∑[2*n]%(comp[∑[n]]+1)+1+n)`
-/

namespace A108286.P13576686512440159654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126885 ((∑ j ∈ Finset.range (n + 1), f1 j) % (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1) + 1 + n)

end

end A108286.P13576686512440159654

/-! ## A108286.P2774868668562707216

`A108285(A061579(n))`
-/

namespace A108286.P2774868668562707216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108285 (A061579 n).toNat

end

end A108286.P2774868668562707216

/-!
# A108287: Consider the Diophantine equations x+y=a, x^2+y^2=b, x^3+y^3=c. There are three values of a for each pair b,c with b>0 and c>0. Sequence gives values of b.

The programs for A108287, there is no canonical definition to state claims against.
-/

/-! ## A108287.P13542072246116024373

`lt[A004016(A001107(n+1)), A004016(n)]`
-/

namespace A108287.P13542072246116024373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 (A001107 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108287.P13542072246116024373

/-! ## A108287.P7223659681828194846

`lt[A229351(A007969(n+1)), A004016(n)]`
-/

namespace A108287.P7223659681828194846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229351 (A007969 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108287.P7223659681828194846

/-! ## A108287.P2508411370211823912

`lt[A004016(A035608(2*n+1)), A004016(n)]`
-/

namespace A108287.P2508411370211823912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 (A035608 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108287.P2508411370211823912

/-! ## A108287.P6521810985078486472

`eq[A004016(n), A040030(A117139(n))]`
-/

namespace A108287.P6521810985078486472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040030 (A117139 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A108287.P6521810985078486472

/-! ## A108287.P10917701647192482892

`lt[A000005(A088319(n+3)), A004016(n)]`
-/

namespace A108287.P10917701647192482892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A088319 (n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A108287.P10917701647192482892

/-!
# A108289: Antidiagonal sums of table A060543.

The programs for A108289, the canonical program `A108289.P230127982888484134` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108289 has offset 0).

The definition of A108289 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108289.P230127982888484134

`∑{#}[n, C(n+(n-#)*#, n-#)]`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108289

/-- `∑{#}[n, C(n+(n-#)*#, n-#)]` -/
def P230127982888484134.Spec : Prop :=
  ∀ n, (P230127982888484134.a n : ℤ) = A108289 n

theorem P230127982888484134.correct : P230127982888484134.Spec := by
  intro n
  simp only [A108289]

end A108289

/-! ## A108289.P15633039086565254596

`A341624(A069271(n))+A049774(n+1)`
-/

namespace A108289.P15633039086565254596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341624 (A069271 n).toNat + A049774 (n + 1)

end

end A108289.P15633039086565254596

namespace A108289

/-- `A341624(A069271(n))+A049774(n+1)` -/
def P15633039086565254596.Spec : Prop :=
  ∀ n, P15633039086565254596.a n = A108289 n

end A108289

/-! ## A108289.P1284537204296947792

`A120503(A137540(n+1)+Δ[A152798(n)])`
-/

namespace A108289.P1284537204296947792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152798 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120503 (A137540 (n + 1) + (f1 (n + 1) - f1 n)).toNat

end

end A108289.P1284537204296947792

namespace A108289

/-- `A120503(A137540(n+1)+Δ[A152798(n)])` -/
def P1284537204296947792.Spec : Prop :=
  ∀ n, P1284537204296947792.a n = A108289 n

end A108289

/-!
# A108290: Triangle, read by rows, such that row n equals the inverse binomial transform of row n of table A060543, where A060543(n,k) = C(n+n*k+k, n*k+k).

The programs for A108290, there is no canonical definition to state claims against.
-/

/-! ## A108290.P16722827219921525483

`A259051(n+1)/(1-C(∑[char[∑[n]]], 2)+n)`
-/

namespace A108290.P16722827219921525483
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259051 (n + 1) : ℚ) / (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ) : ℚ)

end

end A108290.P16722827219921525483

/-! ## A108290.P13491917612940718786

`A259051(n+1)/A002260(n+1)`
-/

namespace A108290.P13491917612940718786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259051 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A108290.P13491917612940718786

/-! ## A108290.P8806823713619802962

`A259051(n+1)/(A002262(n)+1)`
-/

namespace A108290.P8806823713619802962
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259051 (n + 1) : ℚ) / (A002262 n + 1 : ℚ)

end

end A108290.P8806823713619802962

/-! ## A108290.P10502298585181597198

`A258371(n+1)/A003506(n+1)`
-/

namespace A108290.P10502298585181597198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258371 (n + 1) : ℚ) / (A003506 (n + 1) : ℚ)

end

end A108290.P10502298585181597198

/-! ## A108290.P579019902361117901

`A259051(n+1)/abs(A140756(n+1))`
-/

namespace A108290.P579019902361117901
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259051 (n + 1) : ℚ) / (|A140756 (n + 1)| : ℚ)

end

end A108290.P579019902361117901

/-!
# A108291: Triangle, read by rows, resulting from the matrix product of triangle A108267 with Pascal's triangle (A007318).

The programs for A108291, there is no canonical definition to state claims against.
-/

/-! ## A108291.P9415617650974381662

`A258371(A038722(n+1))/A003506(n+1)`
-/

namespace A108291.P9415617650974381662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258371 (A038722 (n + 1)).toNat : ℚ) / (A003506 (n + 1) : ℚ)

end

end A108291.P9415617650974381662

/-! ## A108291.P8590479498011807244

`A259051(A038722(n+1))/A004736(n+1)`
-/

namespace A108291.P8590479498011807244
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259051 (A038722 (n + 1)).toNat : ℚ) / (A004736 (n + 1) : ℚ)

end

end A108291.P8590479498011807244

/-! ## A108291.P7286997854300846787

`A259051(A038722(n+1))/(A025581(n)+1)`
-/

namespace A108291.P7286997854300846787
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259051 (A038722 (n + 1)).toNat : ℚ) / (A025581 n + 1 : ℚ)

end

end A108291.P7286997854300846787

/-! ## A108291.P17784696221192618328

`A259051(A038722(n+1))/(2-A055137(n)/A007318(n))`
-/

namespace A108291.P17784696221192618328
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259051 (A038722 (n + 1)).toNat : ℚ) / (2 - (A055137 n : ℚ) / (A007318 n : ℚ))

end

end A108291.P17784696221192618328

/-! ## A108291.P9802824272798965394

`A108290(∑[2*n]%comp[∑[n]])`
-/

namespace A108291.P9802824272798965394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108290 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A108291.P9802824272798965394

/-!
# A108292: Row sums of triangle A108290.

The programs for A108292, there is no canonical definition to state claims against.
-/

/-! ## A108292.P16267494491039442553

`∑{#}[n, A108267(C(n+1, 2)+#)*2^#]`
-/

namespace A108292.P16267494491039442553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A108267 (Nat.choose (n + 1) 2 + k) * (2 ^ k : ℤ)

end

end A108292.P16267494491039442553

/-!
# A108293: Consider primes p and q such that p = 2^k + 27 and q = 2^(k+1) + 27 for some k; sequence gives values of q.

The programs for A108293, there is no canonical definition to state claims against.
-/

/-! ## A108293.P14536530387238881015

`A104071(A001651(n+1)+A000123(n))`
-/

namespace A108293.P14536530387238881015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104071 (A001651 (n + 1) + A000123 n).toNat

end

end A108293.P14536530387238881015

/-!
# A108294: a(n) = the least prime p such that p-6n-3 is a power of 2 and 2p-6n-3 is prime, or -1 if no such prime exists.

The programs for A108294, there is no canonical definition to state claims against.
-/

/-! ## A108294.P3237690192605125879

`p?[a(A064722(n))+n-5]` with `a(0)=6, a(1)=9, a(2)=1`
-/

namespace A108294.P3237690192605125879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6, 9, 1] fun n f1 =>
  f1 (A064722 n).toNat + ((n : ℤ) - 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108294.P3237690192605125879

/-! ## A108294.P61101983368559295

`p?[A049716(n+4)+2*n+3]`
-/

namespace A108294.P61101983368559295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049716 (n + 4) + (2 * n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108294.P61101983368559295

/-! ## A108294.P6203055343365097143

`p?[A002373(n+4)+floor(2/acot(n))]`
-/

namespace A108294.P6203055343365097143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002373 (n + 4) + ⌊2 / SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108294.P6203055343365097143

/-! ## A108294.P4577897558779236547

`p?[A049613(n+4)+floor(2/acot(n))]`
-/

namespace A108294.P4577897558779236547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049613 (n + 4) + ⌊2 / SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108294.P4577897558779236547

/-! ## A108294.P18155724255807578265

`p?[A002373(n+3)+comp[2*(n+2)]+1]`
-/

namespace A108294.P18155724255807578265
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002373 (n + 3) + (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108294.P18155724255807578265

/-!
# A108295: Values of 2p-6n-3 associated with A108294.

The programs for A108295, there is no canonical definition to state claims against.
-/

/-! ## A108295.P9725715815653033841

`p?[A066169(n+2)+(2^n)%9]`
-/

namespace A108295.P9725715815653033841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066169 (n + 2) + ((2 ^ n % 9 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A108295.P9725715815653033841

/-! ## A108295.P6056236707391807585

`A004273(A108294(n)-A016777(n))`
-/

namespace A108295.P6056236707391807585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A108294 n - A016777 n).toNat

end

end A108295.P6056236707391807585

/-! ## A108295.P15690751820318412834

`A004273(A108294(n))-A016933(n)`
-/

namespace A108295.P15690751820318412834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A108294 n).toNat - A016933 n

end

end A108295.P15690751820318412834

/-! ## A108295.P8584240519160733873

`A103517(A108294(n))-A016969(n)`
-/

namespace A108295.P8584240519160733873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (A108294 n).toNat - A016969 n

end

end A108295.P8584240519160733873

/-! ## A108295.P17352194803845385321

`A059843(A167020(n+1)+A016933(n))`
-/

namespace A108295.P17352194803845385321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059843 (A167020 (n + 1) + A016933 n).toNat

end

end A108295.P17352194803845385321

/-!
# A108296: Diagonal sums of the number triangle associated to A086617.

The programs for A108296, there is no canonical definition to state claims against.
-/

/-! ## A108296.P502974112174003001

`∑[A247162(3+n)]`
-/

namespace A108296.P502974112174003001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247162 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A108296.P502974112174003001

/-! ## A108296.P754982809472428656

`a(n-2)+A050253(n)` with `a(0)=1, a(1)=1`
-/

namespace A108296.P754982809472428656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + A050253 n

end

end A108296.P754982809472428656

/-! ## A108296.P4326017293021132409

`A247162(n+3)+a(A140106(2*n))` with `a(0)=1`
-/

namespace A108296.P4326017293021132409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A247162 (n + 3) + a (A140106 (2 * n)).toNat

end

end A108296.P4326017293021132409

/-! ## A108296.P11933104794249375504

`A054404(A224959(n)+A218544(n))`
-/

namespace A108296.P11933104794249375504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054404 (A224959 n + A218544 n).toNat

end

end A108296.P11933104794249375504

/-! ## A108296.P6875651127434775665

`A185283(A356846(n)+A000108(n))`
-/

namespace A108296.P6875651127434775665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185283 (A356846 n + A000108 n).toNat

end

end A108296.P6875651127434775665

/-!
# A108299: Triangle read by rows, 0 <= k <= n: T(n,k) = binomial(n-[(k+1)/2],[k/2])*(-1)^[(k+1)/2].

The programs for A108299, the canonical program `A108299.P2669820168723284648` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A108299 has offset 0).

The definition of A108299 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A108299.P2669820168723284648

`C(row(n)-floor((col(n)+1)/2), floor(col(n)/2))*(-1)^floor((col(n)+1)/2)`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A108299

/-- `C(row(n)-floor((col(n)+1)/2), floor(col(n)/2))*(-1)^floor((col(n)+1)/2)` -/
def P2669820168723284648.Spec : Prop :=
  ∀ n, P2669820168723284648.a n = (A108299 n : ℚ)

end A108299

/-! ## A108299.P4086640136686988375

`T(n-1,k)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=-1`
-/

namespace A108299.P4086640136686988375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, -1] fun n a =>
  SequenceMachineLib.triUp a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A108299.P4086640136686988375

namespace A108299

/-- `T(n-1,k)-T(row(n)-2, col(n)-2)` -/
def P4086640136686988375.Spec : Prop :=
  ∀ n, P4086640136686988375.a n = A108299 n

end A108299

/-! ## A108299.P6776525729618065520

`(-1)^C(col(n)+1, 2)*C(row(n)-ceil(col(n)/2), floor(col(n)/2))`
-/

namespace A108299.P6776525729618065520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ Nat.choose (SequenceMachineLib.triCol n + 1) 2 * (Nat.choose ((SequenceMachineLib.triRow n : ℤ) - ⌈(SequenceMachineLib.triCol n : ℚ) / 2⌉).toNat ⌊(SequenceMachineLib.triCol n : ℚ) / 2⌋.toNat : ℤ)

end

end A108299.P6776525729618065520

namespace A108299

/-- `(-1)^C(col(n)+1, 2)*C(row(n)-ceil(col(n)/2), floor(col(n)/2))` -/
def P6776525729618065520.Spec : Prop :=
  ∀ n, P6776525729618065520.a n = A108299 n

end A108299

/-! ## A108299.P9290780501709437334

`A065941(n)*A087960(A002262(n))`
-/

namespace A108299.P9290780501709437334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065941 n * A087960 (A002262 n).toNat

end

end A108299.P9290780501709437334

namespace A108299

/-- `A065941(n)*A087960(A002262(n))` -/
def P9290780501709437334.Spec : Prop :=
  ∀ n, P9290780501709437334.a n = A108299 n

end A108299

/-! ## A108299.P14675677480598998117

`A057077(A002260(n+1))*A065941(n)`
-/

namespace A108299.P14675677480598998117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (A002260 (n + 1)).toNat * A065941 n

end

end A108299.P14675677480598998117

namespace A108299

/-- `A057077(A002260(n+1))*A065941(n)` -/
def P14675677480598998117.Spec : Prop :=
  ∀ n, P14675677480598998117.a n = A108299 n

end A108299

/-! ## A108299.P10647124241237307706

`A039961(2+n)`
-/

namespace A108299.P10647124241237307706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039961 (2 + n)

end

end A108299.P10647124241237307706

namespace A108299

/-- `A039961(2+n)` -/
def P10647124241237307706.Spec : Prop :=
  ∀ n, P10647124241237307706.a n = A108299 n

end A108299

/-! ## A108299.P4506572455901546380

`A130777(row(n)-2*col(n)+n)`
-/

namespace A108299.P4506572455901546380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130777 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ)).toNat

end

end A108299.P4506572455901546380

namespace A108299

/-- `A130777(row(n)-2*col(n)+n)` -/
def P4506572455901546380.Spec : Prop :=
  ∀ n, P4506572455901546380.a n = A108299 n

end A108299

/-! ## A108299.P8000924456906145396

`A133607(comp[∑[n]])`
-/

namespace A108299.P8000924456906145396
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133607 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A108299.P8000924456906145396

namespace A108299

/-- `A133607(comp[∑[n]])` -/
def P8000924456906145396.Spec : Prop :=
  ∀ n, P8000924456906145396.a n = A108299 n

end A108299

/-! ## A108299.P15660292555357547324

`A033999(A002262(n))*A259875(A004201(n+1))`
-/

namespace A108299.P15660292555357547324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002262 n).toNat * A259875 (A004201 (n + 1)).toNat

end

end A108299.P15660292555357547324

namespace A108299

/-- `A033999(A002262(n))*A259875(A004201(n+1))` -/
def P15660292555357547324.Spec : Prop :=
  ∀ n, P15660292555357547324.a n = A108299 n

end A108299

/-! ## A108299.P12541393842733883182

`A062157(A002260(n+1))*A259875(A004201(n+1))`
-/

namespace A108299.P12541393842733883182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A002260 (n + 1)).toNat * A259875 (A004201 (n + 1)).toNat

end

end A108299.P12541393842733883182

namespace A108299

/-- `A062157(A002260(n+1))*A259875(A004201(n+1))` -/
def P12541393842733883182.Spec : Prop :=
  ∀ n, P12541393842733883182.a n = A108299 n

end A108299

/-! ## A108299.P16521963528768493585

`A033999(A002262(n))*A267482(A061579(n))`
-/

namespace A108299.P16521963528768493585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A002262 n).toNat * A267482 (A061579 n).toNat

end

end A108299.P16521963528768493585

namespace A108299

/-- `A033999(A002262(n))*A267482(A061579(n))` -/
def P16521963528768493585.Spec : Prop :=
  ∀ n, P16521963528768493585.a n = A108299 n

end A108299

/-! ## A108299.P16070526070046114073

`A165591(A059268(n))*A267482(A061579(n))`
-/

namespace A108299.P16070526070046114073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165591 (A059268 n).toNat * A267482 (A061579 n).toNat

end

end A108299.P16070526070046114073

namespace A108299

/-- `A165591(A059268(n))*A267482(A061579(n))` -/
def P16070526070046114073.Spec : Prop :=
  ∀ n, P16070526070046114073.a n = A108299 n

end A108299

