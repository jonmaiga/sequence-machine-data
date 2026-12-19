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
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C004
import Seq.B004.C003
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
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
# A014800: Squares of even pentagonal pyramidal numbers.

The programs for A014800, the canonical program `A014800.P2273199219336145023` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014800 has offset 0).

The definition of A014800 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014800.P2273199219336145023

`A015224(n)²`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014800

/-- `A015224(n)²` -/
def P2273199219336145023.Spec : Prop :=
  ∀ n, P2273199219336145023.a n = A014800 n

theorem P2273199219336145023.correct : P2273199219336145023.Spec := by
  intro n
  simp only [A014800]

end A014800

/-! ## A014800.P9820311088267091448

`(A000217(A004772(n+1))*A004772(n+1))²`
-/

namespace A014800.P9820311088267091448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000217 (A004772 (n + 1)).toNat * A004772 (n + 1)) ^ 2

end

end A014800.P9820311088267091448

namespace A014800

/-- `(A000217(A004772(n+1))*A004772(n+1))²` -/
def P9820311088267091448.Spec : Prop :=
  ∀ n, P9820311088267091448.a n = A014800 n

end A014800

/-! ## A014800.P1045918029159592217

`A015224(n)^A020639(A160411(n+1))`
-/

namespace A014800.P1045918029159592217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015224 n : ℚ) ^ (A020639 (A160411 (n + 1)).toNat : ℤ)

end

end A014800.P1045918029159592217

namespace A014800

/-- `A015224(n)^A020639(A160411(n+1))` -/
def P1045918029159592217.Spec : Prop :=
  ∀ n, P1045918029159592217.a n = (A014800 n : ℚ)

end A014800

/-! ## A014800.P10253951409681290777

`A002411(ceil(4*n/3))²`
-/

namespace A014800.P10253951409681290777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002411 ⌈4 * ((n : ℚ) / 3)⌉.toNat ^ 2

end

end A014800.P10253951409681290777

namespace A014800

/-- `A002411(ceil(4*n/3))²` -/
def P10253951409681290777.Spec : Prop :=
  ∀ n, P10253951409681290777.a n = A014800 n

end A014800

/-! ## A014800.P1750772841142346645

`A002411(A004772(n+1))^2`
-/

namespace A014800.P1750772841142346645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002411 (A004772 (n + 1)).toNat ^ 2

end

end A014800.P1750772841142346645

namespace A014800

/-- `A002411(A004772(n+1))^2` -/
def P1750772841142346645.Spec : Prop :=
  ∀ n, P1750772841142346645.a n = A014800 n

end A014800

/-! ## A014800.P13973237395615503401

`record[lcm(n+1, A000124(n))-A000217(n+1)]²`
-/

namespace A014800.P13973237395615503401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A000124 n) : ℤ) - A000217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A014800.P13973237395615503401

namespace A014800

/-- `record[lcm(n+1, A000124(n))-A000217(n+1)]²` -/
def P13973237395615503401.Spec : Prop :=
  ∀ n, P13973237395615503401.a n = A014800 n

end A014800

/-! ## A014800.P1516895665239854595

`record[(A000217(A080412(n))*A080412(n))²]`
-/

namespace A014800.P1516895665239854595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000217 (A080412 n).toNat * A080412 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014800.P1516895665239854595

namespace A014800

/-- `record[(A000217(A080412(n))*A080412(n))²]` -/
def P1516895665239854595.Spec : Prop :=
  ∀ n, P1516895665239854595.a n = A014800 n

end A014800

/-! ## A014800.P7494421763359108340

`A015224(A004525(2*n))*A015224(n)`
-/

namespace A014800.P7494421763359108340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015224 (A004525 (2 * n)).toNat * A015224 n

end

end A014800.P7494421763359108340

namespace A014800

/-- `A015224(A004525(2*n))*A015224(n)` -/
def P7494421763359108340.Spec : Prop :=
  ∀ n, P7494421763359108340.a n = A014800 n

end A014800

/-! ## A014800.P17374687043433024965

`A015224(A004526(2*n))*A015224(n)`
-/

namespace A014800.P17374687043433024965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015224 (A004526 (2 * n)).toNat * A015224 n

end

end A014800.P17374687043433024965

namespace A014800

/-- `A015224(A004526(2*n))*A015224(n)` -/
def P17374687043433024965.Spec : Prop :=
  ∀ n, P17374687043433024965.a n = A014800 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17374687043433024965.correct : P17374687043433024965.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014800] [A014800.P17374687043433024965.a, A014800.P2273199219336145023.a] [A004526, A004526.P10084182425416171735.a, A015224, A015224.P12564138343036787669.a]

end A014800

/-! ## A014800.P17155171811273721897

`(A000217(A004523(2*n+1))*A004523(2*n+1))²`
-/

namespace A014800.P17155171811273721897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000217 (A004523 (2 * n + 1)).toNat * A004523 (2 * n + 1)) ^ 2

end

end A014800.P17155171811273721897

namespace A014800

/-- `(A000217(A004523(2*n+1))*A004523(2*n+1))²` -/
def P17155171811273721897.Spec : Prop :=
  ∀ n, P17155171811273721897.a n = A014800 n

end A014800

/-! ## A014800.P2877085489335456317

`(A000217(A322042(2*n+1))*A322042(2*n+1))²`
-/

namespace A014800.P2877085489335456317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000217 (A322042 (2 * n + 1)).toNat * A322042 (2 * n + 1)) ^ 2

end

end A014800.P2877085489335456317

namespace A014800

/-- `(A000217(A322042(2*n+1))*A322042(2*n+1))²` -/
def P2877085489335456317.Spec : Prop :=
  ∀ n, P2877085489335456317.a n = A014800 n

end A014800

/-! ## A014800.P6459177032959622590

`A188067(A047407(n+1))²`
-/

namespace A014800.P6459177032959622590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188067 (A047407 (n + 1)).toNat ^ 2

end

end A014800.P6459177032959622590

namespace A014800

/-- `A188067(A047407(n+1))²` -/
def P6459177032959622590.Spec : Prop :=
  ∀ n, P6459177032959622590.a n = A014800 n

end A014800

/-! ## A014800.P9477910502734410944

`A028724(A047395(n+2))²`
-/

namespace A014800.P9477910502734410944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028724 (A047395 (n + 2)).toNat ^ 2

end

end A014800.P9477910502734410944

namespace A014800

/-- `A028724(A047395(n+2))²` -/
def P9477910502734410944.Spec : Prop :=
  ∀ n, P9477910502734410944.a n = A014800 n

end A014800

/-! ## A014800.P10993651976097309112

`(A000217(A285870(4*n))*A285870(4*n))²`
-/

namespace A014800.P10993651976097309112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000217 (A285870 (4 * n)).toNat * A285870 (4 * n)) ^ 2

end

end A014800.P10993651976097309112

namespace A014800

/-- `(A000217(A285870(4*n))*A285870(4*n))²` -/
def P10993651976097309112.Spec : Prop :=
  ∀ n, P10993651976097309112.a n = A014800 n

end A014800

/-!
# A014801: Squares of odd hexagonal pyramidal numbers.

The programs for A014801, the canonical program `A014801.P14746116168998849138` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014801 has offset 0).

The definition of A014801 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A014801.P14746116168998849138

`A015225(n+1)²`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014801

/-- `A015225(n+1)²` -/
def P14746116168998849138.Spec : Prop :=
  ∀ n, P14746116168998849138.a n = A014801 n

theorem P14746116168998849138.correct : P14746116168998849138.Spec := by
  intro n
  simp only [A014801]

end A014801

/-! ## A014801.P1837836078672147585

`A002412(or(1, n)+n)²`
-/

namespace A014801.P1837836078672147585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 (Nat.lor 1 n + n) ^ 2

end

end A014801.P1837836078672147585

namespace A014801

/-- `A002412(or(1, n)+n)²` -/
def P1837836078672147585.Spec : Prop :=
  ∀ n, P1837836078672147585.a n = A014801 n

end A014801

/-! ## A014801.P9113858472751001582

`record[A002412(n)^and(2, n+1)]`
-/

namespace A014801.P9113858472751001582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 n ^ Nat.land 2 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014801.P9113858472751001582

namespace A014801

/-- `record[A002412(n)^and(2, n+1)]` -/
def P9113858472751001582.Spec : Prop :=
  ∀ n, P9113858472751001582.a n = A014801 n

end A014801

/-! ## A014801.P9905124754663481130

`A002412(record[and(2, n)+1+n])²`
-/

namespace A014801.P9905124754663481130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n + 1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) ^ 2

end

end A014801.P9905124754663481130

namespace A014801

/-- `A002412(record[and(2, n)+1+n])²` -/
def P9905124754663481130.Spec : Prop :=
  ∀ n, P9905124754663481130.a n = A014801 n

end A014801

/-! ## A014801.P16361548361109477902

`A002412(∑[(-1)^n]+n+n)²`
-/

namespace A014801.P16361548361109477902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) + (n : ℤ)).toNat ^ 2

end

end A014801.P16361548361109477902

namespace A014801

/-- `A002412(∑[(-1)^n]+n+n)²` -/
def P16361548361109477902.Spec : Prop :=
  ∀ n, P16361548361109477902.a n = A014801 n

end A014801

/-! ## A014801.P15229681353981542756

`A002623(A047467(n+1))²`
-/

namespace A014801.P15229681353981542756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 (A047467 (n + 1)).toNat ^ 2

end

end A014801.P15229681353981542756

namespace A014801

/-- `A002623(A047467(n+1))²` -/
def P15229681353981542756.Spec : Prop :=
  ∀ n, P15229681353981542756.a n = A014801 n

end A014801

/-! ## A014801.P1372191641445605829

`A023855(A047471(n+1))²`
-/

namespace A014801.P1372191641445605829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023855 (A047471 (n + 1)).toNat ^ 2

end

end A014801.P1372191641445605829

namespace A014801

/-- `A023855(A047471(n+1))²` -/
def P1372191641445605829.Spec : Prop :=
  ∀ n, P1372191641445605829.a n = A014801 n

end A014801

/-! ## A014801.P11939742740303303130

`A173196(A047463(n+1))²`
-/

namespace A014801.P11939742740303303130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 (A047463 (n + 1)).toNat ^ 2

end

end A014801.P11939742740303303130

namespace A014801

/-- `A173196(A047463(n+1))²` -/
def P11939742740303303130.Spec : Prop :=
  ∀ n, P11939742740303303130.a n = A014801 n

end A014801

/-! ## A014801.P9913190900019105913

`A173196(2*A042963(n+1))²`
-/

namespace A014801.P9913190900019105913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 (2 * A042963 (n + 1)).toNat ^ 2

end

end A014801.P9913190900019105913

namespace A014801

/-- `A173196(2*A042963(n+1))²` -/
def P9913190900019105913.Spec : Prop :=
  ∀ n, P9913190900019105913.a n = A014801 n

end A014801

/-! ## A014801.P8434953383974862596

`A002623(8*n+6-A047406(n+2))²`
-/

namespace A014801.P8434953383974862596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 ((8 * n + 6 : ℤ) - A047406 (n + 2)).toNat ^ 2

end

end A014801.P8434953383974862596

namespace A014801

/-- `A002623(8*n+6-A047406(n+2))²` -/
def P8434953383974862596.Spec : Prop :=
  ∀ n, P8434953383974862596.a n = A014801 n

end A014801

/-!
# A014802: Inverse of 793rd cyclotomic polynomial.

The programs for A014802, there is no canonical definition to state claims against.
-/

/-! ## A014802.P15001664104226382119

`(xor(1, n)-n)*A015595(n)`
-/

namespace A014802.P15001664104226382119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.xor 1 n : ℤ) - (n : ℤ)) * A015595 n

end

end A014802.P15001664104226382119

/-! ## A014802.P12580410886122298488

`(A004442(n)-n)*A015595(n)`
-/

namespace A014802.P12580410886122298488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004442 n - (n : ℤ)) * A015595 n

end

end A014802.P12580410886122298488

/-! ## A014802.P2877093432062209224

`A015700(∪[A343064(2*(n+1)), A343108(n+1)]+1)`
-/

namespace A014802.P2877093432062209224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343064 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343108 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015700 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n + 1)

end

end A014802.P2877093432062209224

/-! ## A014802.P7367332348102551285

`A014958(a(n-1)-1+A335467(n+1))` with `a(0)=1`
-/

namespace A014802.P7367332348102551285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A014958 (a (n - 1) - 1 + A335467 (n + 1)).toNat

end

end A014802.P7367332348102551285

/-!
# A014803: Squares of even hexagonal pyramidal numbers.

The programs for A014803, the canonical program `A014803.P6482634091243957279` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014803 has offset 0).

The definition of A014803 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A015226, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A014803.P6482634091243957279

`A015226(n)²`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A014803

/-- `A015226(n)²` -/
def P6482634091243957279.Spec : Prop :=
  ∀ n, P6482634091243957279.a n = A014803 n

theorem P6482634091243957279.correct : P6482634091243957279.Spec := by
  intro n
  simp only [A014803]

end A014803

/-! ## A014803.P4261093097658122398

`A015226(2*n-n)^2`
-/

namespace A014803.P4261093097658122398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015226 (2 * n - n) ^ 2

end

end A014803.P4261093097658122398

namespace A014803

/-- `A015226(2*n-n)^2` -/
def P4261093097658122398.Spec : Prop :=
  ∀ n, P4261093097658122398.a n = A014803 n

end A014803

/-! ## A014803.P3705715457141186940

`A002412(record[or(2, n)+1])²`
-/

namespace A014803.P3705715457141186940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) ^ 2

end

end A014803.P3705715457141186940

namespace A014803

/-- `A002412(record[or(2, n)+1])²` -/
def P3705715457141186940.Spec : Prop :=
  ∀ n, P3705715457141186940.a n = A014803 n

/-- Found by the tactic `unfold_references`. -/
theorem P3705715457141186940.correct : P3705715457141186940.Spec := by
  intro n
  simp only [A014803, Nat.add_sub_cancel, A014803.P3705715457141186940.f1, A014803.P3705715457141186940.a, A014803.P6482634091243957279.a, A002412, A002412.P686406262473725018.a, A015226, A015226.P15515667176513301738.f1, A015226.P15515667176513301738.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A014803

/-! ## A014803.P16351365841709800137

`A002412(∑[A176040(n)])²`
-/

namespace A014803.P16351365841709800137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 (∑ j ∈ Finset.range (n + 1), f1 j).toNat ^ 2

end

end A014803.P16351365841709800137

namespace A014803

/-- `A002412(∑[A176040(n)])²` -/
def P16351365841709800137.Spec : Prop :=
  ∀ n, P16351365841709800137.a n = A014803 n

end A014803

/-! ## A014803.P16461699492390303880

`A002412(A014601(n+1))²`
-/

namespace A014803.P16461699492390303880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 (A014601 (n + 1)).toNat ^ 2

end

end A014803.P16461699492390303880

namespace A014803

/-- `A002412(A014601(n+1))²` -/
def P16461699492390303880.Spec : Prop :=
  ∀ n, P16461699492390303880.a n = A014803 n

end A014803

/-! ## A014803.P3513906324376343254

`A002412(A154708(n+1))²`
-/

namespace A014803.P3513906324376343254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 (A154708 (n + 1)).toNat ^ 2

end

end A014803.P3513906324376343254

namespace A014803

/-- `A002412(A154708(n+1))²` -/
def P3513906324376343254.Spec : Prop :=
  ∀ n, P3513906324376343254.a n = A014803 n

end A014803

/-! ## A014803.P9839404618508917418

`A002412(A042963(n+1)+2)²`
-/

namespace A014803.P9839404618508917418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002412 (A042963 (n + 1) + 2).toNat ^ 2

end

end A014803.P9839404618508917418

namespace A014803

/-- `A002412(A042963(n+1)+2)²` -/
def P9839404618508917418.Spec : Prop :=
  ∀ n, P9839404618508917418.a n = A014803 n

end A014803

/-! ## A014803.P1038497767063016459

`A002623(A047406(n+1))²`
-/

namespace A014803.P1038497767063016459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 (A047406 (n + 1)).toNat ^ 2

end

end A014803.P1038497767063016459

namespace A014803

/-- `A002623(A047406(n+1))²` -/
def P1038497767063016459.Spec : Prop :=
  ∀ n, P1038497767063016459.a n = A014803 n

end A014803

/-! ## A014803.P9708654244506507434

`A023855(A047550(n+1))²`
-/

namespace A014803.P9708654244506507434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023855 (A047550 (n + 1)).toNat ^ 2

end

end A014803.P9708654244506507434

namespace A014803

/-- `A023855(A047550(n+1))²` -/
def P9708654244506507434.Spec : Prop :=
  ∀ n, P9708654244506507434.a n = A014803 n

end A014803

/-! ## A014803.P12535294924164241676

`A173196(A047451(n+2))²`
-/

namespace A014803.P12535294924164241676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 (A047451 (n + 2)).toNat ^ 2

end

end A014803.P12535294924164241676

namespace A014803

/-- `A173196(A047451(n+2))²` -/
def P12535294924164241676.Spec : Prop :=
  ∀ n, P12535294924164241676.a n = A014803 n

end A014803

/-! ## A014803.P18362000802064283167

`A173196(2*A014601(n+1))²`
-/

namespace A014803.P18362000802064283167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 (2 * A014601 (n + 1)).toNat ^ 2

end

end A014803.P18362000802064283167

namespace A014803

/-- `A173196(2*A014601(n+1))²` -/
def P18362000802064283167.Spec : Prop :=
  ∀ n, P18362000802064283167.a n = A014803 n

end A014803

/-!
# A014804: Inverse of 795th cyclotomic polynomial.

The programs for A014804, there is no canonical definition to state claims against.
-/

/-! ## A014804.P10905866914284703083

`A015074(n)^A113340(n+2)`
-/

namespace A014804.P10905866914284703083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015074 n : ℚ) ^ (A113340 (n + 2) : ℤ)

end

end A014804.P10905866914284703083

/-!
# A014805: Expansion of Jacobi theta constant (theta_2/2)^16.

The programs for A014805, there is no canonical definition to state claims against.
-/

/-! ## A014805.P9203098447941591901

`A286180(eq[17, A004736(n+1)])`
-/

namespace A014805.P9203098447941591901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  17

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286180 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A014805.P9203098447941591901

/-!
# A014806: Expansion of Jacobi theta constant (theta_2/2)^20.

The programs for A014806, there is no canonical definition to state claims against.
-/

/-! ## A014806.P18044590871268019884

`∑{#}[n, A226254(#)*A226254(n-#)]`
-/

namespace A014806.P18044590871268019884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A226254 k * A226254 (n - k)

end

end A014806.P18044590871268019884

/-!
# A014807: Inverse of 798th cyclotomic polynomial.

The programs for A014807, there is no canonical definition to state claims against.
-/

/-! ## A014807.P2873713124385153210

`A014408(n)*A033999(n)`
-/

namespace A014807.P2873713124385153210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014408 n * A033999 n

end

end A014807.P2873713124385153210

/-! ## A014807.P13180628383687046621

`A015605(2*n)`
-/

namespace A014807.P13180628383687046621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015605 (2 * n)

end

end A014807.P13180628383687046621

/-!
# A014808: Inverse of 799th cyclotomic polynomial.

The programs for A014808, there is no canonical definition to state claims against.
-/

/-! ## A014808.P13893815248450351957

`A015607(n)*A033999(n)`
-/

namespace A014808.P13893815248450351957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015607 n * A033999 n

end

end A014808.P13893815248450351957

/-! ## A014808.P6238506576148844272

`A014308(A279400(n+2))`
-/

namespace A014808.P6238506576148844272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014308 (A279400 (n + 2)).toNat

end

end A014808.P6238506576148844272

/-! ## A014808.P16961408123666196847

`A015366(A028773(n+1))`
-/

namespace A014808.P16961408123666196847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015366 (A028773 (n + 1)).toNat

end

end A014808.P16961408123666196847

/-! ## A014808.P8475723927265340436

`A014802(A248781(n+1))`
-/

namespace A014808.P8475723927265340436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014802 (A248781 (n + 1)).toNat

end

end A014808.P8475723927265340436

/-! ## A014808.P6450462896466728979

`A014562(A034392(n+2))`
-/

namespace A014808.P6450462896466728979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014562 (A034392 (n + 2)).toNat

end

end A014808.P6450462896466728979

/-!
# A014809: Expansion of Jacobi theta constant (theta_2/2)^24.

The programs for A014809, there is no canonical definition to state claims against.
-/

/-! ## A014809.P11611653722794135504

`∑{#}[n, A014787(#)*A014787(n-#)]`
-/

namespace A014809.P11611653722794135504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A014787 k * A014787 (n - k)

end

end A014809.P11611653722794135504

/-!
# A014810: Multiplicity of trivial character in V_n, where V = Sum V_n is the graded module for the Monster simple group.

The programs for A014810, there is no canonical definition to state claims against.
-/

/-! ## A014810.P12046428701948280638

`A055791(∑[n])`
-/

namespace A014810.P12046428701948280638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055791 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014810.P12046428701948280638

/-!
# A014811: a(n) = Sum_{k=1..n-1} ceiling(k^2/n).

The programs for A014811, the canonical program `A014811.P17711274825786031878` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014811 has offset 1).

The definition of A014811 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, ceil((#+1)²/(n+1))]` (program `A014811.P17711274825786031878`, by `A014811.P17711274825786031878.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014811.P17711274825786031878

`∑{#}[n-1, ceil((#+1)²/(n+1))]`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014811

/-- `∑{#}[n-1, ceil((#+1)²/(n+1))]` -/
def P17711274825786031878.Spec : Prop :=
  ∀ n, P17711274825786031878.a n = A014811 (n + 1)

theorem P17711274825786031878.correct : P17711274825786031878.Spec := by
  intro n
  simp only [A014811, Nat.add_sub_cancel]

end A014811

/-! ## A014811.P14241841092133764257

`∑[n]-A344552(n+1)`
-/

namespace A014811.P14241841092133764257
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A344552 (n + 1)

end

end A014811.P14241841092133764257

namespace A014811

/-- `∑[n]-A344552(n+1)` -/
def P14241841092133764257.Spec : Prop :=
  ∀ n, P14241841092133764257.a n = A014811 (n + 1)

end A014811

/-! ## A014811.P6408847154610951301

`A014785(1+n)-(n+1)`
-/

namespace A014811.P6408847154610951301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014785 (1 + n) - (n + 1 : ℤ)

end

end A014811.P6408847154610951301

namespace A014811

/-- `A014785(1+n)-(n+1)` -/
def P6408847154610951301.Spec : Prop :=
  ∀ n, P6408847154610951301.a n = A014811 (n + 1)

end A014811

/-! ## A014811.P9212646886547272858

`A014817(n+1)-A000188(n+1)`
-/

namespace A014811.P9212646886547272858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014817 (n + 1) - A000188 (n + 1)

end

end A014811.P9212646886547272858

namespace A014811

/-- `A014817(n+1)-A000188(n+1)` -/
def P9212646886547272858.Spec : Prop :=
  ∀ n, P9212646886547272858.a n = A014811 (n + 1)

end A014811

/-! ## A014811.P10526847806597759862

`A000124(n)-(A344552(n+1)+1)`
-/

namespace A014811.P10526847806597759862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - (A344552 (n + 1) + 1)

end

end A014811.P10526847806597759862

namespace A014811

/-- `A000124(n)-(A344552(n+1)+1)` -/
def P10526847806597759862.Spec : Prop :=
  ∀ n, P10526847806597759862.a n = A014811 (n + 1)

end A014811

/-! ## A014811.P764836381175800168

`A000096(n)-(A344552(n+1)+n)`
-/

namespace A014811.P764836381175800168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n - (A344552 (n + 1) + (n : ℤ))

end

end A014811.P764836381175800168

namespace A014811

/-- `A000096(n)-(A344552(n+1)+n)` -/
def P764836381175800168.Spec : Prop :=
  ∀ n, P764836381175800168.a n = A014811 (n + 1)

end A014811

/-! ## A014811.P2241521542300578724

`A014817(n+1)-(A057918(n+1)+1)`
-/

namespace A014811.P2241521542300578724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014817 (n + 1) - (A057918 (n + 1) + 1)

end

end A014811.P2241521542300578724

namespace A014811

/-- `A014817(n+1)-(A057918(n+1)+1)` -/
def P2241521542300578724.Spec : Prop :=
  ∀ n, P2241521542300578724.a n = A014811 (n + 1)

end A014811

/-! ## A014811.P6306311889356234323

`A014817(n+1)-A337101(2*(n+1))`
-/

namespace A014811.P6306311889356234323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014817 (n + 1) - A337101 (2 * (n + 1))

end

end A014811.P6306311889356234323

namespace A014811

/-- `A014817(n+1)-A337101(2*(n+1))` -/
def P6306311889356234323.Spec : Prop :=
  ∀ n, P6306311889356234323.a n = A014811 (n + 1)

end A014811

/-! ## A014811.P12863899729021595227

`A014817(n+1)-A019554(A003557(n+1))`
-/

namespace A014811.P12863899729021595227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014817 (n + 1) - A019554 (A003557 (n + 1)).toNat

end

end A014811.P12863899729021595227

namespace A014811

/-- `A014817(n+1)-A019554(A003557(n+1))` -/
def P12863899729021595227.Spec : Prop :=
  ∀ n, P12863899729021595227.a n = A014811 (n + 1)

end A014811

/-! ## A014811.P13754183585380770245

`record[A014785(A065033(n))-A008619(n)]`
-/

namespace A014811.P13754183585380770245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014785 (A065033 n).toNat - A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014811.P13754183585380770245

namespace A014811

/-- `record[A014785(A065033(n))-A008619(n)]` -/
def P13754183585380770245.Spec : Prop :=
  ∀ n, P13754183585380770245.a n = A014811 (n + 1)

end A014811

/-! ## A014811.P17781792953771838541

`A023443(A014785(n+1)-n)`
-/

namespace A014811.P17781792953771838541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A014785 (n + 1) - (n : ℤ)).toNat

end

end A014811.P17781792953771838541

namespace A014811

/-- `A023443(A014785(n+1)-n)` -/
def P17781792953771838541.Spec : Prop :=
  ∀ n, P17781792953771838541.a n = A014811 (n + 1)

end A014811

/-! ## A014811.P8984202705095520122

`A280653(A000217(n+2))/8`
-/

namespace A014811.P8984202705095520122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A280653 (A000217 (n + 2)).toNat : ℚ) / 8

end

end A014811.P8984202705095520122

namespace A014811

/-- `A280653(A000217(n+2))/8` -/
def P8984202705095520122.Spec : Prop :=
  ∀ n, P8984202705095520122.a n = (A014811 (n + 1) : ℚ)

end A014811

/-!
# A014812: Inverse of 803rd cyclotomic polynomial.

The programs for A014812, there is no canonical definition to state claims against.
-/

/-! ## A014812.P7259501001922521702

`(-1)^n*A015615(n)`
-/

namespace A014812.P7259501001922521702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015615 n

end

end A014812.P7259501001922521702

/-!
# A014813: a(n) = Sum_{k=0..n} ceiling(k^3/n).

The programs for A014813, the canonical program `A014813.P9598318263691899300` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014813 has offset 1).

The definition of A014813 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n+1, ceil(#^3/(n+1))]` (program `A014813.P9598318263691899300`, by `A014813.P9598318263691899300.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014813.P9598318263691899300

`∑{#}[n+1, ceil(#^3/(n+1))]`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014813

/-- `∑{#}[n+1, ceil(#^3/(n+1))]` -/
def P9598318263691899300.Spec : Prop :=
  ∀ n, P9598318263691899300.a n = A014813 (n + 1)

theorem P9598318263691899300.correct : P9598318263691899300.Spec := by
  intro n
  simp only [A014813, Nat.add_sub_cancel]

end A014813

/-! ## A014813.P12215300460194562373

`(A164845(n)-A000189(n+1))/2`
-/

namespace A014813.P12215300460194562373
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164845 n - A000189 (n + 1) : ℚ) / 2

end

end A014813.P12215300460194562373

namespace A014813

/-- `(A164845(n)-A000189(n+1))/2` -/
def P12215300460194562373.Spec : Prop :=
  ∀ n, P12215300460194562373.a n = (A014813 (n + 1) : ℚ)

end A014813

/-! ## A014813.P5098507070446575425

`∑[∑[A016789(n)]]-A014818(n+1)`
-/

namespace A014813.P5098507070446575425
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A014818 (n + 1)

end

end A014813.P5098507070446575425

namespace A014813

/-- `∑[∑[A016789(n)]]-A014818(n+1)` -/
def P5098507070446575425.Spec : Prop :=
  ∀ n, P5098507070446575425.a n = A014813 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5098507070446575425.correct : P5098507070446575425.Spec := by
  intro n
  simp only [A014813, Nat.add_sub_cancel, A014813.P5098507070446575425.f2, A014813.P5098507070446575425.f1, A014813.P5098507070446575425.a, A014813.P9598318263691899300.f1, A014813.P9598318263691899300.a, A014818, A014818.P18315329398595653602.f2, A014818.P18315329398595653602.f1, A014818.P18315329398595653602.a, A016789, A016789.P8277564872725303677.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A014813

/-! ## A014813.P15175860269782946957

`∑[A005449(n+1)]-A014818(n+1)`
-/

namespace A014813.P15175860269782946957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A014818 (n + 1)

end

end A014813.P15175860269782946957

namespace A014813

/-- `∑[A005449(n+1)]-A014818(n+1)` -/
def P15175860269782946957.Spec : Prop :=
  ∀ n, P15175860269782946957.a n = A014813 (n + 1)

end A014813

/-! ## A014813.P13013645445206754560

`Δ[A000914(n)]-A014818(n+1)`
-/

namespace A014813.P13013645445206754560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000914 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A014818 (n + 1)

end

end A014813.P13013645445206754560

namespace A014813

/-- `Δ[A000914(n)]-A014818(n+1)` -/
def P13013645445206754560.Spec : Prop :=
  ∀ n, P13013645445206754560.a n = A014813 (n + 1)

end A014813

/-! ## A014813.P16920215694489107578

`Δ[A000914(n)]-(A127736(n+1)+A000189(n+1))/2`
-/

namespace A014813.P16920215694489107578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000914 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) - (A127736 (n + 1) + A000189 (n + 1) : ℚ) / 2

end

end A014813.P16920215694489107578

namespace A014813

/-- `Δ[A000914(n)]-(A127736(n+1)+A000189(n+1))/2` -/
def P16920215694489107578.Spec : Prop :=
  ∀ n, P16920215694489107578.a n = (A014813 (n + 1) : ℚ)

end A014813

/-!
# A014814: Inverse of 805th cyclotomic polynomial.

The programs for A014814, there is no canonical definition to state claims against.
-/

/-! ## A014814.P17210445917078454267

`A015619(n)*A033999(n)`
-/

namespace A014814.P17210445917078454267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015619 n * A033999 n

end

end A014814.P17210445917078454267

/-! ## A014814.P13942262106661057093

`A015444(A272269(n+1))`
-/

namespace A014814.P13942262106661057093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015444 (A272269 (n + 1)).toNat

end

end A014814.P13942262106661057093

/-! ## A014814.P4666189765410626200

`A016346(A172328(n))`
-/

namespace A014814.P4666189765410626200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016346 (A172328 n).toNat

end

end A014814.P4666189765410626200

/-!
# A014815: Inverse of 806th cyclotomic polynomial.

The programs for A014815, there is no canonical definition to state claims against.
-/

/-! ## A014815.P10344104446384250361

`A014412(n)*A033999(n)`
-/

namespace A014815.P10344104446384250361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014412 n * A033999 n

end

end A014815.P10344104446384250361

/-! ## A014815.P13696859083925200014

`A015621(2*n)`
-/

namespace A014815.P13696859083925200014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015621 (2 * n)

end

end A014815.P13696859083925200014

/-! ## A014815.P1549237464276928121

`A015075(A182049(n+1))`
-/

namespace A014815.P1549237464276928121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015075 (A182049 (n + 1)).toNat

end

end A014815.P1549237464276928121

/-!
# A014816: a(n) = Sum_{k=1..n} ceiling(k^4/n).

The programs for A014816, the canonical program `A014816.P566663862768522911` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014816 has offset 1).

The definition of A014816 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, ceil((#+1)^4/(n+1))]` (program `A014816.P566663862768522911`, by `A014816.P566663862768522911.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014816.P566663862768522911

`∑{#}[n, ceil((#+1)^4/(n+1))]`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014816

/-- `∑{#}[n, ceil((#+1)^4/(n+1))]` -/
def P566663862768522911.Spec : Prop :=
  ∀ n, P566663862768522911.a n = A014816 (n + 1)

theorem P566663862768522911.correct : P566663862768522911.Spec := by
  intro n
  simp only [A014816, Nat.add_sub_cancel]

end A014816

/-! ## A014816.P14498117266866084295

`A014819(n+1)+A010848(A187829(n+1))`
-/

namespace A014816.P14498117266866084295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014819 (n + 1) + A010848 (A187829 (n + 1)).toNat

end

end A014816.P14498117266866084295

namespace A014816

/-- `A014819(n+1)+A010848(A187829(n+1))` -/
def P14498117266866084295.Spec : Prop :=
  ∀ n, P14498117266866084295.a n = A014816 (n + 1)

end A014816

/-!
# A014817: a(n) = Sum_{k=1..n} floor(k^2/n).

The programs for A014817, the canonical program `A014817.P4203490927317600068` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014817 has offset 1).

The definition of A014817 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, floor((#+1)²/(n+1))]` (program `A014817.P4203490927317600068`, by `A014817.P4203490927317600068.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014817.P4203490927317600068

`∑{#}[n, floor((#+1)²/(n+1))]`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014817

/-- `∑{#}[n, floor((#+1)²/(n+1))]` -/
def P4203490927317600068.Spec : Prop :=
  ∀ n, P4203490927317600068.a n = A014817 (n + 1)

theorem P4203490927317600068.correct : P4203490927317600068.Spec := by
  intro n
  simp only [A014817, Nat.add_sub_cancel]

end A014817

/-! ## A014817.P17831761344406148368

`A227842(n)+a(n-1)` with `a(0)=1`
-/

namespace A014817.P17831761344406148368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A227842 n + a (n - 1)

end

end A014817.P17831761344406148368

namespace A014817

/-- `A227842(n)+a(n-1)` -/
def P17831761344406148368.Spec : Prop :=
  ∀ n, P17831761344406148368.a n = A014817 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P17831761344406148368.correct : P17831761344406148368.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014817, Nat.add_sub_cancel, A014817.P17831761344406148368.a, A014817.P4203490927317600068.f1, A014817.P4203490927317600068.a, A227842, A227842.P1524967819528948601.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014817, Nat.add_sub_cancel, A014817.P17831761344406148368.a, A014817.P4203490927317600068.f1, A014817.P4203490927317600068.a, A227842, A227842.P1524967819528948601.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A014817

/-! ## A014817.P15756003097321049661

`∑[A227842(A004275(1+n)-n)]`
-/

namespace A014817.P15756003097321049661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227842 (A004275 (1 + n) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014817.P15756003097321049661

namespace A014817

/-- `∑[A227842(A004275(1+n)-n)]` -/
def P15756003097321049661.Spec : Prop :=
  ∀ n, P15756003097321049661.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P11672790530512404600

`A014811(1+n)+A000188(n+1)`
-/

namespace A014817.P11672790530512404600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014811 (1 + n) + A000188 (n + 1)

end

end A014817.P11672790530512404600

namespace A014817

/-- `A014811(1+n)+A000188(n+1)` -/
def P11672790530512404600.Spec : Prop :=
  ∀ n, P11672790530512404600.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P1574878178639356180

`A166375(ceil(sqrt(A059100(n))))+n+1`
-/

namespace A014817.P1574878178639356180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166375 ⌈Real.sqrt (A059100 n : ℝ)⌉.toNat + (n + 1 : ℤ)

end

end A014817.P1574878178639356180

namespace A014817

/-- `A166375(ceil(sqrt(A059100(n))))+n+1` -/
def P1574878178639356180.Spec : Prop :=
  ∀ n, P1574878178639356180.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P2671559367537530847

`A014811(n+1)+A057918(n+1)+1`
-/

namespace A014817.P2671559367537530847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014811 (n + 1) + (A057918 (n + 1) + 1)

end

end A014817.P2671559367537530847

namespace A014817

/-- `A014811(n+1)+A057918(n+1)+1` -/
def P2671559367537530847.Spec : Prop :=
  ∀ n, P2671559367537530847.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P14114330144938840470

`∑[A227842(n+1)]+1-A227842(n+1)`
-/

namespace A014817.P14114330144938840470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227842 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A227842 (n + 1))

end

end A014817.P14114330144938840470

namespace A014817

/-- `∑[A227842(n+1)]+1-A227842(n+1)` -/
def P14114330144938840470.Spec : Prop :=
  ∀ n, P14114330144938840470.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P16857995915133203744

`A014785(n+1)-(1-A000188(n+1)+n)`
-/

namespace A014817.P16857995915133203744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014785 (n + 1) - (1 - A000188 (n + 1) + (n : ℤ))

end

end A014817.P16857995915133203744

namespace A014817

/-- `A014785(n+1)-(1-A000188(n+1)+n)` -/
def P16857995915133203744.Spec : Prop :=
  ∀ n, P16857995915133203744.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P9892827506251505620

`A227841(n+2)-(A227842(n+1)+A227841(n+1))`
-/

namespace A014817.P9892827506251505620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227841 (n + 2) - (A227842 (n + 1) + A227841 (n + 1))

end

end A014817.P9892827506251505620

namespace A014817

/-- `A227841(n+2)-(A227842(n+1)+A227841(n+1))` -/
def P9892827506251505620.Spec : Prop :=
  ∀ n, P9892827506251505620.a n = A014817 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9892827506251505620.correct : P9892827506251505620.Spec := by
  sequence_tactic Tactics.window7_closers_references [A014817] [A014817.P9892827506251505620.a, A014817.P4203490927317600068.f1, A014817.P4203490927317600068.a] [A227841, A227841.P13551942224942623824.f1, A227841.P13551942224942623824.a, A227842, A227842.P1524967819528948601.a]

end A014817

/-! ## A014817.P18104076971120225513

`∑[A227842(A008619(A004275(n)))]`
-/

namespace A014817.P18104076971120225513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227842 (A008619 (A004275 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014817.P18104076971120225513

namespace A014817

/-- `∑[A227842(A008619(A004275(n)))]` -/
def P18104076971120225513.Spec : Prop :=
  ∀ n, P18104076971120225513.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P1401080925029914093

`∑[A227842(A008619(A004273(n)))]`
-/

namespace A014817.P1401080925029914093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227842 (A008619 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014817.P1401080925029914093

namespace A014817

/-- `∑[A227842(A008619(A004273(n)))]` -/
def P1401080925029914093.Spec : Prop :=
  ∀ n, P1401080925029914093.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P7287762070816446570

`∑[A227842(A065033(2*n))]`
-/

namespace A014817.P7287762070816446570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227842 (A065033 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014817.P7287762070816446570

namespace A014817

/-- `∑[A227842(A065033(2*n))]` -/
def P7287762070816446570.Spec : Prop :=
  ∀ n, P7287762070816446570.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P11655221092321745450

`A166375(A117818(2*(n+1)))+n+1`
-/

namespace A014817.P11655221092321745450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166375 (A117818 (2 * (n + 1))).toNat + (n + 1 : ℤ)

end

end A014817.P11655221092321745450

namespace A014817

/-- `A166375(A117818(2*(n+1)))+n+1` -/
def P11655221092321745450.Spec : Prop :=
  ∀ n, P11655221092321745450.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P11135406220961122586

`∑[A227842(A007318(A000124(n)))]`
-/

namespace A014817.P11135406220961122586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227842 (A007318 (A000124 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014817.P11135406220961122586

namespace A014817

/-- `∑[A227842(A007318(A000124(n)))]` -/
def P11135406220961122586.Spec : Prop :=
  ∀ n, P11135406220961122586.a n = A014817 (n + 1)

end A014817

/-! ## A014817.P4919290598527835559

`∑[A227842(A134478(∑[n]))]`
-/

namespace A014817.P4919290598527835559
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227842 (A134478 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014817.P4919290598527835559

namespace A014817

/-- `∑[A227842(A134478(∑[n]))]` -/
def P4919290598527835559.Spec : Prop :=
  ∀ n, P4919290598527835559.a n = A014817 (n + 1)

end A014817

/-!
# A014818: a(n) is the sum over all floor(k^3/n), k=0 to n inclusive.

The programs for A014818, the canonical program `A014818.P18315329398595653602` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014818 has offset 1).

The definition of A014818 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014818.P18315329398595653602

`∑[∑[A016789(n)]]-A014813(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014818

/-- `∑[∑[A016789(n)]]-A014813(n+1)` -/
def P18315329398595653602.Spec : Prop :=
  ∀ n, P18315329398595653602.a n = A014818 (n + 1)

theorem P18315329398595653602.correct : P18315329398595653602.Spec := by
  intro n
  simp only [A014818, Nat.add_sub_cancel]

end A014818

/-! ## A014818.P5574344135329480873

`(A127736(1+n)+A000189(n+1))/2`
-/

namespace A014818.P5574344135329480873
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127736 (1 + n) + A000189 (n + 1) : ℚ) / 2

end

end A014818.P5574344135329480873

namespace A014818

/-- `(A127736(1+n)+A000189(n+1))/2` -/
def P5574344135329480873.Spec : Prop :=
  ∀ n, P5574344135329480873.a n = (A014818 (n + 1) : ℚ)

end A014818

/-! ## A014818.P1739305579608661736

`A006002(n+1)-A014813(n+1)`
-/

namespace A014818.P1739305579608661736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 (n + 1) - A014813 (n + 1)

end

end A014818.P1739305579608661736

namespace A014818

/-- `A006002(n+1)-A014813(n+1)` -/
def P1739305579608661736.Spec : Prop :=
  ∀ n, P1739305579608661736.a n = A014818 (n + 1)

end A014818

/-! ## A014818.P3216640856530776596

`∑[A005449(n+1)]-A014813(n+1)`
-/

namespace A014818.P3216640856530776596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A014813 (n + 1)

end

end A014818.P3216640856530776596

namespace A014818

/-- `∑[A005449(n+1)]-A014813(n+1)` -/
def P3216640856530776596.Spec : Prop :=
  ∀ n, P3216640856530776596.a n = A014818 (n + 1)

end A014818

/-! ## A014818.P15567422316222363659

`Δ[A000914(n)]-A014813(n+1)`
-/

namespace A014818.P15567422316222363659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000914 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A014813 (n + 1)

end

end A014818.P15567422316222363659

namespace A014818

/-- `Δ[A000914(n)]-A014813(n+1)` -/
def P15567422316222363659.Spec : Prop :=
  ∀ n, P15567422316222363659.a n = A014818 (n + 1)

end A014818

/-!
# A014819: a(n) = Sum_{k=1..n} floor(k^4/n).

The programs for A014819, the canonical program `A014819.P18239085196842018219` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014819 has offset 1).

The definition of A014819 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, floor((#+1)^4/(n+1))]` (program `A014819.P18239085196842018219`, by `A014819.P18239085196842018219.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014819.P18239085196842018219

`∑{#}[n, floor((#+1)^4/(n+1))]`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014819

/-- `∑{#}[n, floor((#+1)^4/(n+1))]` -/
def P18239085196842018219.Spec : Prop :=
  ∀ n, P18239085196842018219.a n = A014819 (n + 1)

theorem P18239085196842018219.correct : P18239085196842018219.Spec := by
  intro n
  simp only [A014819, Nat.add_sub_cancel]

end A014819

/-! ## A014819.P15421437327599586311

`A014816(n+1)-A010848(A187829(n+1))`
-/

namespace A014819.P15421437327599586311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014816 (n + 1) - A010848 (A187829 (n + 1)).toNat

end

end A014819.P15421437327599586311

namespace A014819

/-- `A014816(n+1)-A010848(A187829(n+1))` -/
def P15421437327599586311.Spec : Prop :=
  ∀ n, P15421437327599586311.a n = A014819 (n + 1)

end A014819

/-!
# A014820: a(n) = (1/3)*(n^2 + 2*n + 3)*(n+1)^2.

The programs for A014820, the canonical program `A014820.P5934791679457644204` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014820 has offset 0).

The definition of A014820 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1/3*(n²+2*n+3)*(n+1)²` (program `A014820.P17394824953034372020`, by `A014820.P17394824953034372020.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014820.P1744293770549003739

`ogf((1+3x+3x^2+x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A014820.P1744293770549003739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 3, 1] [1, -5, 10, -10, 5, -1] n

end

end A014820.P1744293770549003739

namespace A014820

/-- `ogf((1+3x+3x^2+x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P1744293770549003739.Spec : Prop :=
  ∀ n, P1744293770549003739.a n = A014820 n

/-- Found by the tactic `generating_function`. -/
theorem P1744293770549003739.correct : P1744293770549003739.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014820, Nat.add_sub_cancel, A014820.P1744293770549003739.a, A014820.P5934791679457644204.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A014820

/-! ## A014820.P4355138320726080080

`((n+1)²+2)*(n+1)²/3`
-/

namespace A014820.P4355138320726080080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 + 2) * (n + 1) ^ 2 : ℚ) / 3

end

end A014820.P4355138320726080080

namespace A014820

/-- `((n+1)²+2)*(n+1)²/3` -/
def P4355138320726080080.Spec : Prop :=
  ∀ n, P4355138320726080080.a n = (A014820 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4355138320726080080.correct : P4355138320726080080.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A014820, Nat.add_sub_cancel, A014820.P4355138320726080080.a, A014820.P5934791679457644204.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A014820, Nat.add_sub_cancel, A014820.P4355138320726080080.a, A014820.P5934791679457644204.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014820

/-! ## A014820.P17394824953034372020

`1/3*(n²+2*n+3)*(n+1)²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A014820.P17394824953034372020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 3 * (n ^ 2 + 2 * n + 3 : ℚ) * ((n + 1) ^ 2 : ℚ)

end

end A014820.P17394824953034372020

namespace A014820

/-- `1/3*(n²+2*n+3)*(n+1)²` -/
def P17394824953034372020.Spec : Prop :=
  ∀ n, P17394824953034372020.a n = (A014820 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17394824953034372020.correct : P17394824953034372020.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A014820, Nat.add_sub_cancel, A014820.P17394824953034372020.a, A014820.P5934791679457644204.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A014820, Nat.add_sub_cancel, A014820.P17394824953034372020.a, A014820.P5934791679457644204.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014820

/-! ## A014820.P5934791679457644204

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=8, a(2)=33, a(3)=96, a(4)=225`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014820

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P5934791679457644204.Spec : Prop :=
  ∀ n, P5934791679457644204.a n = A014820 n

theorem P5934791679457644204.correct : P5934791679457644204.Spec := by
  intro n
  simp only [A014820]

end A014820

/-! ## A014820.P16019014330740536921

`A039623(n+1)+A002415(n+1)`
-/

namespace A014820.P16019014330740536921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039623 (n + 1) + A002415 (n + 1)

end

end A014820.P16019014330740536921

namespace A014820

/-- `A039623(n+1)+A002415(n+1)` -/
def P16019014330740536921.Spec : Prop :=
  ∀ n, P16019014330740536921.a n = A014820 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16019014330740536921.correct : P16019014330740536921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014820] [A014820.P16019014330740536921.a, A014820.P5934791679457644204.a] [A002415, A002415.P7373830119072566170.a, A039623, A039623.P6910103237488683780.a]

end A014820

/-! ## A014820.P11789081982226131746

`4*A002415(n+1)+A000290(n+1)`
-/

namespace A014820.P11789081982226131746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002415 (n + 1) + A000290 (n + 1)

end

end A014820.P11789081982226131746

namespace A014820

/-- `4*A002415(n+1)+A000290(n+1)` -/
def P11789081982226131746.Spec : Prop :=
  ∀ n, P11789081982226131746.a n = A014820 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11789081982226131746.correct : P11789081982226131746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014820] [A014820.P11789081982226131746.a, A014820.P5934791679457644204.a] [A000290, A000290.P12206242496348924484.a, A002415, A002415.P7373830119072566170.a]

end A014820

/-! ## A014820.P15448352634955695702

`A006325(n+1)+A006325(n+2)`
-/

namespace A014820.P15448352634955695702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006325 (n + 1) + A006325 (n + 2)

end

end A014820.P15448352634955695702

namespace A014820

/-- `A006325(n+1)+A006325(n+2)` -/
def P15448352634955695702.Spec : Prop :=
  ∀ n, P15448352634955695702.a n = A014820 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15448352634955695702.correct : P15448352634955695702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014820] [A014820.P15448352634955695702.a, A014820.P5934791679457644204.a] [A006325, A006325.P18271760623299916430.a]

end A014820

/-! ## A014820.P3928932521658722998

`∑[∑[floor((2/acot(n))²)]]`
-/

namespace A014820.P3928932521658722998
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 / SequenceMachineLib.acot (n : ℝ)) ^ 2⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014820.P3928932521658722998

namespace A014820

/-- `∑[∑[floor((2/acot(n))²)]]` -/
def P3928932521658722998.Spec : Prop :=
  ∀ n, P3928932521658722998.a n = A014820 n

end A014820

/-! ## A014820.P8170527277201369853

`∑[∑[or(2, (2*n)²)]-1]`
-/

namespace A014820.P8170527277201369853
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 ((2 * n) ^ 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014820.P8170527277201369853

namespace A014820

/-- `∑[∑[or(2, (2*n)²)]-1]` -/
def P8170527277201369853.Spec : Prop :=
  ∀ n, P8170527277201369853.a n = A014820 n

end A014820

/-! ## A014820.P6715972118792503418

`∑[∑[xor(2, (2*n)²)]-1]`
-/

namespace A014820.P6715972118792503418
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 ((2 * n) ^ 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014820.P6715972118792503418

namespace A014820

/-- `∑[∑[xor(2, (2*n)²)]-1]` -/
def P6715972118792503418.Spec : Prop :=
  ∀ n, P6715972118792503418.a n = A014820 n

end A014820

/-! ## A014820.P4678030214575039053

`(n+1)*∑[or(1, ∑[2*n])]`
-/

namespace A014820.P4678030214575039053
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014820.P4678030214575039053

namespace A014820

/-- `(n+1)*∑[or(1, ∑[2*n])]` -/
def P4678030214575039053.Spec : Prop :=
  ∀ n, (P4678030214575039053.a n : ℤ) = A014820 n

end A014820

/-! ## A014820.P3286842763957473767

`(n+1)*∑[xor(1, ∑[2*n])]`
-/

namespace A014820.P3286842763957473767
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014820.P3286842763957473767

namespace A014820

/-- `(n+1)*∑[xor(1, ∑[2*n])]` -/
def P3286842763957473767.Spec : Prop :=
  ∀ n, (P3286842763957473767.a n : ℤ) = A014820 n

end A014820

/-! ## A014820.P5115916617717802886

`∑[∑[∑[a(n-1)+8]]]` with `a(0)=1, a(1)=5, a(2)=12`
-/

namespace A014820.P5115916617717802886
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 12] fun n f3 =>
  f3 (n - 1) + 8

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014820.P5115916617717802886

namespace A014820

/-- `∑[∑[∑[a(n-1)+8]]]` -/
def P5115916617717802886.Spec : Prop :=
  ∀ n, (P5115916617717802886.a n : ℤ) = A014820 n

end A014820

/-! ## A014820.P11066371019415177398

`(n+1)*∑[lcm(n, n+1)+1]`
-/

namespace A014820.P11066371019415177398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014820.P11066371019415177398

namespace A014820

/-- `(n+1)*∑[lcm(n, n+1)+1]` -/
def P11066371019415177398.Spec : Prop :=
  ∀ n, (P11066371019415177398.a n : ℤ) = A014820 n

end A014820

/-! ## A014820.P16673624223876269426

`(n+1)*∑[record[(n-1)²]-n]`
-/

namespace A014820.P16673624223876269426
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014820.P16673624223876269426

namespace A014820

/-- `(n+1)*∑[record[(n-1)²]-n]` -/
def P16673624223876269426.Spec : Prop :=
  ∀ n, P16673624223876269426.a n = A014820 n

end A014820

/-! ## A014820.P13703154065629903990

`(n+1)*∑[ceil((n+1)/acot(n))]`
-/

namespace A014820.P13703154065629903990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014820.P13703154065629903990

namespace A014820

/-- `(n+1)*∑[ceil((n+1)/acot(n))]` -/
def P13703154065629903990.Spec : Prop :=
  ∀ n, P13703154065629903990.a n = A014820 n

end A014820

/-! ## A014820.P5572107766090267214

`(n+1)*(∑[n²]+C(n+2, 2))`
-/

namespace A014820.P5572107766090267214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (n + 2) 2)

end

end A014820.P5572107766090267214

namespace A014820

/-- `(n+1)*(∑[n²]+C(n+2, 2))` -/
def P5572107766090267214.Spec : Prop :=
  ∀ n, (P5572107766090267214.a n : ℤ) = A014820 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5572107766090267214.correct : P5572107766090267214.Spec := by
  sequence_tactic Tactics.keepers_merged [A014820] [A014820.P5572107766090267214.f1, A014820.P5572107766090267214.a, A014820.P5934791679457644204.a] []

end A014820

/-! ## A014820.P5363547688579915005

`(n+1)*∑[∑[n+1]+C(n, 2)]`
-/

namespace A014820.P5363547688579915005
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A014820.P5363547688579915005

namespace A014820

/-- `(n+1)*∑[∑[n+1]+C(n, 2)]` -/
def P5363547688579915005.Spec : Prop :=
  ∀ n, (P5363547688579915005.a n : ℤ) = A014820 n

end A014820

/-! ## A014820.P18147859507106714779

`∑{#}[3, C(3, #)*C(n+1+#, 4)]`
-/

namespace A014820.P18147859507106714779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose 3 k * Nat.choose (n + 1 + k) 4

end

end A014820.P18147859507106714779

namespace A014820

/-- `∑{#}[3, C(3, #)*C(n+1+#, 4)]` -/
def P18147859507106714779.Spec : Prop :=
  ∀ n, (P18147859507106714779.a n : ℤ) = A014820 n

end A014820

/-! ## A014820.P14383138142140262862

`a(n-2)+8*a(n-1)/n` with `a(0)=1, a(1)=8`
-/

namespace A014820.P14383138142140262862
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 8] fun n a =>
  a (n - 2) + 8 * (a (n - 1) / (n : ℚ))

end

end A014820.P14383138142140262862

namespace A014820

/-- `a(n-2)+8*a(n-1)/n` -/
def P14383138142140262862.Spec : Prop :=
  ∀ n, P14383138142140262862.a n = (A014820 n : ℚ)

end A014820

/-!
# A014821: Inverse of 812th cyclotomic polynomial.

The programs for A014821, there is no canonical definition to state claims against.
-/

/-! ## A014821.P1957703414145593982

`A014877(lt[A287768(n+1), A033010(n+1)])`
-/

namespace A014821.P1957703414145593982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014877 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A014821.P1957703414145593982

/-!
# A014822: Numbers k such that k divides s(k), where s(1)=1, s(j)=10*s(j-1)+j (A014824).

The programs for A014822, there is no canonical definition to state claims against.
-/

/-! ## A014822.P5153189598806949315

`record[gcd(n+1, A052245(n))]`
-/

namespace A014822.P5153189598806949315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A052245 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014822.P5153189598806949315

/-! ## A014822.P13035058395788384501

`record[gcd(10^(n+1)-10, A028310(n))]`
-/

namespace A014822.P13035058395788384501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((10 ^ (n + 1) : ℤ) - 10) (A028310 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014822.P13035058395788384501

/-! ## A014822.P14144101195062474958

`record[A028310(gcd(n, A014824(n)))]`
-/

namespace A014822.P14144101195062474958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (Int.gcd (n : ℤ) (A014824 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014822.P14144101195062474958

/-! ## A014822.P1325215957057309126

`record[gcd(A028310(n), A105279(n))]`
-/

namespace A014822.P1325215957057309126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A028310 n) (A105279 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014822.P1325215957057309126

/-! ## A014822.P16241299112918075731

`record[gcd(A065033(n), A094026(n))]`
-/

namespace A014822.P16241299112918075731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A065033 n) (A094026 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014822.P16241299112918075731

/-!
# A014823: Inverse of 814th cyclotomic polynomial.

The programs for A014823, there is no canonical definition to state claims against.
-/

/-! ## A014823.P14257882199931463330

`A014416(n)*A033999(n)`
-/

namespace A014823.P14257882199931463330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014416 n * A033999 n

end

end A014823.P14257882199931463330

/-! ## A014823.P4373392531402483393

`A015637(2*n)`
-/

namespace A014823.P4373392531402483393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015637 (2 * n)

end

end A014823.P4373392531402483393

/-! ## A014823.P14563694669819612094

`A015351(A370132(n+1))`
-/

namespace A014823.P14563694669819612094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015351 (A370132 (n + 1)).toNat

end

end A014823.P14563694669819612094

/-! ## A014823.P6276374466425827654

`A016251(A276876(n+2))`
-/

namespace A014823.P6276374466425827654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016251 (A276876 (n + 2)).toNat

end

end A014823.P6276374466425827654

/-! ## A014823.P5061359695961247167

`A014911(A175427(n+1))`
-/

namespace A014823.P5061359695961247167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014911 (A175427 (n + 1)).toNat

end

end A014823.P5061359695961247167

/-!
# A014824: a(0) = 0; for n>0, a(n) = 10*a(n-1) + n.

The programs for A014824, the canonical program `A014824.P10280532508089755097` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014824 has offset 0).

The definition of A014824 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*a(n-1)+n` (program `A014824.P10280532508089755097`, by `A014824.P10280532508089755097.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014824.P1960034397557825715

`ogf(x/(1-12x+21x^2-10x^3))`
-/

namespace A014824.P1960034397557825715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -12, 21, -10] n

end

end A014824.P1960034397557825715

namespace A014824

/-- `ogf(x/(1-12x+21x^2-10x^3))` -/
def P1960034397557825715.Spec : Prop :=
  ∀ n, P1960034397557825715.a n = A014824 n

/-- Found by the tactic `generating_function`. -/
theorem P1960034397557825715.correct : P1960034397557825715.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014824, Nat.add_sub_cancel, A014824.P1960034397557825715.a, A014824.P10280532508089755097.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014824

/-! ## A014824.P10280532508089755097

`10*a(n-1)+n` with `a(0)=0`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014824

/-- `10*a(n-1)+n` -/
def P10280532508089755097.Spec : Prop :=
  ∀ n, (P10280532508089755097.a n : ℤ) = A014824 n

theorem P10280532508089755097.correct : P10280532508089755097.Spec := by
  intro n
  simp only [A014824]

end A014824

/-! ## A014824.P4536242316268748403

`∑{#}[n, 10^(n-#)*#]`
-/

namespace A014824.P4536242316268748403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (10 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (k : ℚ)

end

end A014824.P4536242316268748403

namespace A014824

/-- `∑{#}[n, 10^(n-#)*#]` -/
def P4536242316268748403.Spec : Prop :=
  ∀ n, P4536242316268748403.a n = (A014824 n : ℚ)

end A014824

/-! ## A014824.P15051108640929560133

`(10^n-1)*10/81-n/9`
-/

namespace A014824.P15051108640929560133
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ n : ℤ) - 1 : ℚ) * ((10 : ℚ) / 81) - (n : ℚ) / 9

end

end A014824.P15051108640929560133

namespace A014824

/-- `(10^n-1)*10/81-n/9` -/
def P15051108640929560133.Spec : Prop :=
  ∀ n, P15051108640929560133.a n = (A014824 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15051108640929560133.correct : P15051108640929560133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014824, Nat.add_sub_cancel, A014824.P15051108640929560133.a, A014824.P10280532508089755097.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014824, Nat.add_sub_cancel, A014824.P15051108640929560133.a, A014824.P10280532508089755097.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014824

/-! ## A014824.P12246945593166165687

`∑[record[1+10*T(n-1,k)]]` with `a(0)=0`
-/

namespace A014824.P12246945593166165687
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  1 + 10 * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P12246945593166165687

namespace A014824

/-- `∑[record[1+10*T(n-1,k)]]` -/
def P12246945593166165687.Spec : Prop :=
  ∀ n, (P12246945593166165687.a n : ℤ) = A014824 n

end A014824

/-! ## A014824.P14236945835125073504

`∑[record[or(1, 10*T(n-1,k-1))]]` with `a(0)=0`
-/

namespace A014824.P14236945835125073504
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  Nat.lor 1 (10 * SequenceMachineLib.triUpLeft f2 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P14236945835125073504

namespace A014824

/-- `∑[record[or(1, 10*T(n-1,k-1))]]` -/
def P14236945835125073504.Spec : Prop :=
  ∀ n, (P14236945835125073504.a n : ℤ) = A014824 n

end A014824

/-! ## A014824.P17703725314526275588

`∑[ogf(x/(1-11x+10x^2))]`
-/

namespace A014824.P17703725314526275588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -11, 10] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P17703725314526275588

namespace A014824

/-- `∑[ogf(x/(1-11x+10x^2))]` -/
def P17703725314526275588.Spec : Prop :=
  ∀ n, P17703725314526275588.a n = A014824 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17703725314526275588.correct : P17703725314526275588.Spec := by
  sequence_tactic Tactics.keepers_merged [A014824] [A014824.P17703725314526275588.f1, A014824.P17703725314526275588.a, A014824.P10280532508089755097.a] []

end A014824

/-! ## A014824.P9312121367033588409

`∑[∑[and(10^n, -2)/10]]`
-/

namespace A014824.P9312121367033588409
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (10 ^ n : ℤ) (-2) : ℚ) / 10

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P9312121367033588409

namespace A014824

/-- `∑[∑[and(10^n, -2)/10]]` -/
def P9312121367033588409.Spec : Prop :=
  ∀ n, P9312121367033588409.a n = (A014824 n : ℚ)

end A014824

/-! ## A014824.P14970463778541044064

`∑[∑[10*a(n-1)]]` with `a(0)=0, a(1)=1`
-/

namespace A014824.P14970463778541044064
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  10 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P14970463778541044064

namespace A014824

/-- `∑[∑[10*a(n-1)]]` -/
def P14970463778541044064.Spec : Prop :=
  ∀ n, (P14970463778541044064.a n : ℤ) = A014824 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14970463778541044064.correct : P14970463778541044064.Spec := by
  sequence_tactic Tactics.keepers_merged [A014824] [A014824.P14970463778541044064.f2, A014824.P14970463778541044064.f1, A014824.P14970463778541044064.a, A014824.P10280532508089755097.a] []

end A014824

/-! ## A014824.P4327983382075173017

`∑[a(n-1)+10^(n-1)]` with `a(0)=0`
-/

namespace A014824.P4327983382075173017
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P4327983382075173017

namespace A014824

/-- `∑[a(n-1)+10^(n-1)]` -/
def P4327983382075173017.Spec : Prop :=
  ∀ n, P4327983382075173017.a n = (A014824 n : ℚ)

end A014824

/-! ## A014824.P8763289526334964509

`n-5*(a(n-1)-3*a(n-1))` with `a(0)=0`
-/

namespace A014824.P8763289526334964509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - 5 * (a (n - 1) - 3 * a (n - 1))

end

end A014824.P8763289526334964509

namespace A014824

/-- `n-5*(a(n-1)-3*a(n-1))` -/
def P8763289526334964509.Spec : Prop :=
  ∀ n, P8763289526334964509.a n = A014824 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8763289526334964509.correct : P8763289526334964509.Spec := by
  sequence_tactic Tactics.keepers_merged [A014824] [A014824.P8763289526334964509.a, A014824.P10280532508089755097.a] []

end A014824

/-! ## A014824.P8220866920747352069

`∑[A002275(n)]`
-/

namespace A014824.P8220866920747352069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P8220866920747352069

namespace A014824

/-- `∑[A002275(n)]` -/
def P8220866920747352069.Spec : Prop :=
  ∀ n, P8220866920747352069.a n = A014824 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8220866920747352069.correct : P8220866920747352069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014824] [A014824.P8220866920747352069.f1, A014824.P8220866920747352069.a, A014824.P10280532508089755097.a] [A002275, A002275.P11331712682657475845.a]

end A014824

/-! ## A014824.P12757568044362753400

`A099674(n)/7`
-/

namespace A014824.P12757568044362753400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099674 n : ℚ) / 7

end

end A014824.P12757568044362753400

namespace A014824

/-- `A099674(n)/7` -/
def P12757568044362753400.Spec : Prop :=
  ∀ n, P12757568044362753400.a n = (A014824 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12757568044362753400.correct : P12757568044362753400.Spec := by
  intro n
  simp only [A014824, Nat.add_sub_cancel, A014824.P12757568044362753400.a, A014824.P10280532508089755097.a, A099674, A099674.P10031925822857989779.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A014824

/-! ## A014824.P17676115618171908594

`∑[A071762(∑[n])]`
-/

namespace A014824.P17676115618171908594
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071762 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P17676115618171908594

namespace A014824

/-- `∑[A071762(∑[n])]` -/
def P17676115618171908594.Spec : Prop :=
  ∀ n, P17676115618171908594.a n = A014824 n

end A014824

/-! ## A014824.P16095413159837311224

`∑[∑[A178501(n)]]`
-/

namespace A014824.P16095413159837311224
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178501 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P16095413159837311224

namespace A014824

/-- `∑[∑[A178501(n)]]` -/
def P16095413159837311224.Spec : Prop :=
  ∀ n, P16095413159837311224.a n = A014824 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16095413159837311224.correct : P16095413159837311224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014824] [A014824.P16095413159837311224.f2, A014824.P16095413159837311224.f1, A014824.P16095413159837311224.a, A014824.P10280532508089755097.a] [A178501, A178501.P17615775985067343271.a]

end A014824

/-! ## A014824.P3098215505280346364

`∑[A081857(2*n)]`
-/

namespace A014824.P3098215505280346364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081857 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P3098215505280346364

namespace A014824

/-- `∑[A081857(2*n)]` -/
def P3098215505280346364.Spec : Prop :=
  ∀ n, P3098215505280346364.a n = A014824 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3098215505280346364.correct : P3098215505280346364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014824] [A014824.P3098215505280346364.f1, A014824.P3098215505280346364.a, A014824.P10280532508089755097.a] [A081857, A081857.P13674883407381429939.a]

end A014824

/-! ## A014824.P9859058188653126484

`∑[A002276(n)/2]`
-/

namespace A014824.P9859058188653126484
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002276 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P9859058188653126484

namespace A014824

/-- `∑[A002276(n)/2]` -/
def P9859058188653126484.Spec : Prop :=
  ∀ n, P9859058188653126484.a n = (A014824 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9859058188653126484.correct : P9859058188653126484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014824] [A014824.P9859058188653126484.f1, A014824.P9859058188653126484.a, A014824.P10280532508089755097.a] [A002276, A002276.P5858072646950609456.a]

end A014824

/-! ## A014824.P7515021838682107789

`∑[A002277(n)/3]`
-/

namespace A014824.P7515021838682107789
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002277 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P7515021838682107789

namespace A014824

/-- `∑[A002277(n)/3]` -/
def P7515021838682107789.Spec : Prop :=
  ∀ n, P7515021838682107789.a n = (A014824 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7515021838682107789.correct : P7515021838682107789.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014824] [A014824.P7515021838682107789.f1, A014824.P7515021838682107789.a, A014824.P10280532508089755097.a] [A002277, A002277.P12879065700277818312.a]

end A014824

/-! ## A014824.P16354391995377458565

`∑[A002278(n)/4]`
-/

namespace A014824.P16354391995377458565
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002278 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014824.P16354391995377458565

namespace A014824

/-- `∑[A002278(n)/4]` -/
def P16354391995377458565.Spec : Prop :=
  ∀ n, P16354391995377458565.a n = (A014824 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16354391995377458565.correct : P16354391995377458565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014824] [A014824.P16354391995377458565.f1, A014824.P16354391995377458565.a, A014824.P10280532508089755097.a] [A002278, A002278.P8453858393094762641.a]

end A014824

/-!
# A014825: a(n) = 4*a(n-1) + n with n > 1, a(1)=1.

The programs for A014825, the canonical program `A014825.P16985129911822375235` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014825 has offset 1).

The definition of A014825 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+n+1` (program `A014825.P16985129911822375235`, by `A014825.P16985129911822375235.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014825.P13853631461707096526

`ogf(1/(1-6x+9x^2-4x^3))`
-/

namespace A014825.P13853631461707096526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -6, 9, -4] n

end

end A014825.P13853631461707096526

namespace A014825

/-- `ogf(1/(1-6x+9x^2-4x^3))` -/
def P13853631461707096526.Spec : Prop :=
  ∀ n, P13853631461707096526.a n = A014825 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13853631461707096526.correct : P13853631461707096526.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014825, Nat.add_sub_cancel, A014825.P13853631461707096526.a, A014825.P16985129911822375235.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014825

/-! ## A014825.P16985129911822375235

`4*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014825

/-- `4*a(n-1)+n+1` -/
def P16985129911822375235.Spec : Prop :=
  ∀ n, (P16985129911822375235.a n : ℤ) = A014825 (n + 1)

theorem P16985129911822375235.correct : P16985129911822375235.Spec := by
  intro n
  simp only [A014825, Nat.add_sub_cancel]

end A014825

/-! ## A014825.P1870133017651476365

`∑{#}[n+1, (n+1-#)*4^#]`
-/

namespace A014825.P1870133017651476365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((n + 1 : ℤ) - (k : ℤ)) * (4 ^ k : ℤ)

end

end A014825.P1870133017651476365

namespace A014825

/-- `∑{#}[n+1, (n+1-#)*4^#]` -/
def P1870133017651476365.Spec : Prop :=
  ∀ n, P1870133017651476365.a n = A014825 (n + 1)

end A014825

/-! ## A014825.P16629748326214444764

`A091919(2*n)`
-/

namespace A014825.P16629748326214444764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091919 (2 * n)

end

end A014825.P16629748326214444764

namespace A014825

/-- `A091919(2*n)` -/
def P16629748326214444764.Spec : Prop :=
  ∀ n, P16629748326214444764.a n = A014825 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16629748326214444764.correct : P16629748326214444764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014825] [A014825.P16629748326214444764.a, A014825.P16985129911822375235.a] [A091919, A091919.P14926463586089378147.a]

end A014825

/-! ## A014825.P933618205469593266

`(4^(n+2)-3*(n+1)-4)/9`
-/

namespace A014825.P933618205469593266
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 ^ (n + 2) : ℤ) - (3 * (n + 1) : ℤ) - 4 : ℚ) / 9

end

end A014825.P933618205469593266

namespace A014825

/-- `(4^(n+2)-3*(n+1)-4)/9` -/
def P933618205469593266.Spec : Prop :=
  ∀ n, P933618205469593266.a n = (A014825 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P933618205469593266.correct : P933618205469593266.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014825, Nat.add_sub_cancel, A014825.P933618205469593266.a, A014825.P16985129911822375235.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014825, Nat.add_sub_cancel, A014825.P933618205469593266.a, A014825.P16985129911822375235.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014825

/-! ## A014825.P2570944821595311123

`∑[ogf(1/(1-5x+4x^2))]`
-/

namespace A014825.P2570944821595311123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -5, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014825.P2570944821595311123

namespace A014825

/-- `∑[ogf(1/(1-5x+4x^2))]` -/
def P2570944821595311123.Spec : Prop :=
  ∀ n, P2570944821595311123.a n = A014825 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2570944821595311123.correct : P2570944821595311123.Spec := by
  sequence_tactic Tactics.keepers_merged [A014825] [A014825.P2570944821595311123.f1, A014825.P2570944821595311123.a, A014825.P16985129911822375235.a] []

end A014825

/-! ## A014825.P5084417197125095652

`∑[∑[4*a(n-1)]]` with `a(0)=1`
-/

namespace A014825.P5084417197125095652
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  4 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014825.P5084417197125095652

namespace A014825

/-- `∑[∑[4*a(n-1)]]` -/
def P5084417197125095652.Spec : Prop :=
  ∀ n, (P5084417197125095652.a n : ℤ) = A014825 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5084417197125095652.correct : P5084417197125095652.Spec := by
  sequence_tactic Tactics.keepers_merged [A014825] [A014825.P5084417197125095652.f2, A014825.P5084417197125095652.f1, A014825.P5084417197125095652.a, A014825.P16985129911822375235.a] []

end A014825

/-! ## A014825.P166479012356559044

`∑[∑[a(n-1)/(1/2)²]]` with `a(0)=1`
-/

namespace A014825.P166479012356559044
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) / ((1 : ℚ) / 2) ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014825.P166479012356559044

namespace A014825

/-- `∑[∑[a(n-1)/(1/2)²]]` -/
def P166479012356559044.Spec : Prop :=
  ∀ n, P166479012356559044.a n = (A014825 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P166479012356559044.correct : P166479012356559044.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014825] [A014825.P166479012356559044.f2, A014825.P166479012356559044.f1, A014825.P166479012356559044.a, A014825.P16985129911822375235.a] []

end A014825

/-! ## A014825.P17430658698764217025

`5-(4*(1-a(n-1))-n)` with `a(0)=1`
-/

namespace A014825.P17430658698764217025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 - (4 * (1 - a (n - 1)) - (n : ℤ))

end

end A014825.P17430658698764217025

namespace A014825

/-- `5-(4*(1-a(n-1))-n)` -/
def P17430658698764217025.Spec : Prop :=
  ∀ n, P17430658698764217025.a n = A014825 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17430658698764217025.correct : P17430658698764217025.Spec := by
  sequence_tactic Tactics.keepers_merged [A014825] [A014825.P17430658698764217025.a, A014825.P16985129911822375235.a] []

end A014825

/-! ## A014825.P4210343060091014894

`a(n-1)/(1/2)²+n+1` with `a(0)=1`
-/

namespace A014825.P4210343060091014894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 + (n + 1 : ℚ)

end

end A014825.P4210343060091014894

namespace A014825

/-- `a(n-1)/(1/2)²+n+1` -/
def P4210343060091014894.Spec : Prop :=
  ∀ n, P4210343060091014894.a n = (A014825 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4210343060091014894.correct : P4210343060091014894.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014825] [A014825.P4210343060091014894.a, A014825.P16985129911822375235.a] []

end A014825

/-! ## A014825.P8619359837163146881

`floor(a(n-1)+4^(n+1)/3)` with `a(0)=1`
-/

namespace A014825.P8619359837163146881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℚ) + (4 ^ (n + 1) : ℚ) / 3⌋

end

end A014825.P8619359837163146881

namespace A014825

/-- `floor(a(n-1)+4^(n+1)/3)` -/
def P8619359837163146881.Spec : Prop :=
  ∀ n, P8619359837163146881.a n = A014825 (n + 1)

end A014825

/-! ## A014825.P15483964704175804968

`∑[4^(n+1)/4]+a(n-1)` with `a(0)=1`
-/

namespace A014825.P15483964704175804968
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A014825.P15483964704175804968

namespace A014825

/-- `∑[4^(n+1)/4]+a(n-1)` -/
def P15483964704175804968.Spec : Prop :=
  ∀ n, P15483964704175804968.a n = (A014825 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P15483964704175804968.correct : P15483964704175804968.Spec := by
  sequence_tactic Tactics.keepers_merged [A014825] [A014825.P15483964704175804968.f1, A014825.P15483964704175804968.a, A014825.P16985129911822375235.a] []

end A014825

/-! ## A014825.P18011995633982220941

`∑[∑[a(n-1)+lcm(3, a(n-1))]]` with `a(0)=1`
-/

namespace A014825.P18011995633982220941
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + Nat.lcm 3 (f2 (n - 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014825.P18011995633982220941

namespace A014825

/-- `∑[∑[a(n-1)+lcm(3, a(n-1))]]` -/
def P18011995633982220941.Spec : Prop :=
  ∀ n, (P18011995633982220941.a n : ℤ) = A014825 (n + 1)

end A014825

/-! ## A014825.P10183128606982008851

`n+1-a(n-1)/(3/4-1)` with `a(0)=1`
-/

namespace A014825.P10183128606982008851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℚ) - a (n - 1) / ((3 : ℚ) / 4 - 1)

end

end A014825.P10183128606982008851

namespace A014825

/-- `n+1-a(n-1)/(3/4-1)` -/
def P10183128606982008851.Spec : Prop :=
  ∀ n, P10183128606982008851.a n = (A014825 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10183128606982008851.correct : P10183128606982008851.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014825] [A014825.P10183128606982008851.a, A014825.P16985129911822375235.a] []

end A014825

/-! ## A014825.P10429589127533566865

`∑[∑[∑[a(n-1)+a(n-1)]²]]` with `a(0)=1, a(1)=1`
-/

namespace A014825.P10429589127533566865
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f3 =>
  f3 (n - 1) + f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014825.P10429589127533566865

namespace A014825

/-- `∑[∑[∑[a(n-1)+a(n-1)]²]]` -/
def P10429589127533566865.Spec : Prop :=
  ∀ n, (P10429589127533566865.a n : ℤ) = A014825 (n + 1)

end A014825

/-! ## A014825.P2750887510790256079

`a(n-1)+1+a(n-1)+a(n-1)+a(n-1)+n` with `a(0)=1`
-/

namespace A014825.P2750887510790256079
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 1 + (a (n - 1) + (a (n - 1) + (a (n - 1) + n)))

end

end A014825.P2750887510790256079

namespace A014825

/-- `a(n-1)+1+a(n-1)+a(n-1)+a(n-1)+n` -/
def P2750887510790256079.Spec : Prop :=
  ∀ n, (P2750887510790256079.a n : ℤ) = A014825 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P2750887510790256079.correct : P2750887510790256079.Spec := by
  intro n
  simp only [A014825, Nat.add_sub_cancel, A014825.P2750887510790256079.a, A014825.P16985129911822375235.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A014825

/-! ## A014825.P1302111765446200722

`A034299(Δ[n²])`
-/

namespace A014825.P1302111765446200722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034299 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A014825.P1302111765446200722

namespace A014825

/-- `A034299(Δ[n²])` -/
def P1302111765446200722.Spec : Prop :=
  ∀ n, P1302111765446200722.a n = A014825 (n + 1)

end A014825

/-! ## A014825.P14376075223161809619

`∑[∑[A000302(n)]]`
-/

namespace A014825.P14376075223161809619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014825.P14376075223161809619

namespace A014825

/-- `∑[∑[A000302(n)]]` -/
def P14376075223161809619.Spec : Prop :=
  ∀ n, P14376075223161809619.a n = A014825 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14376075223161809619.correct : P14376075223161809619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014825] [A014825.P14376075223161809619.f2, A014825.P14376075223161809619.f1, A014825.P14376075223161809619.a, A014825.P16985129911822375235.a] [A000302, A000302.P5166485833484575275.a]

end A014825

/-! ## A014825.P10314674633105262966

`∑[record[A176868(n)]]`
-/

namespace A014825.P10314674633105262966
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176868 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014825.P10314674633105262966

namespace A014825

/-- `∑[record[A176868(n)]]` -/
def P10314674633105262966.Spec : Prop :=
  ∀ n, P10314674633105262966.a n = A014825 (n + 1)

end A014825

/-! ## A014825.P15396460756305286203

`∑[record[A279030(n)]]`
-/

namespace A014825.P15396460756305286203
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279030 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014825.P15396460756305286203

namespace A014825

/-- `∑[record[A279030(n)]]` -/
def P15396460756305286203.Spec : Prop :=
  ∀ n, P15396460756305286203.a n = A014825 (n + 1)

end A014825

/-!
# A014826: Inverse of 817th cyclotomic polynomial.

The programs for A014826, there is no canonical definition to state claims against.
-/

/-! ## A014826.P12262016936525182901

`A015643(n)*A033999(n)`
-/

namespace A014826.P12262016936525182901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015643 n * A033999 n

end

end A014826.P12262016936525182901

/-! ## A014826.P17647424055304484967

`A014412(A073719(n))`
-/

namespace A014826.P17647424055304484967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014412 (A073719 n).toNat

end

end A014826.P17647424055304484967

/-! ## A014826.P17694287122831600334

`A016126(A076437(n+2))`
-/

namespace A014826.P17694287122831600334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016126 (A076437 (n + 2)).toNat

end

end A014826.P17694287122831600334

/-! ## A014826.P8935877261101792632

`A016300(A010455(n+1))`
-/

namespace A014826.P8935877261101792632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016300 (A010455 (n + 1)).toNat

end

end A014826.P8935877261101792632

/-! ## A014826.P5037976515698822095

`A015720(A028776(n+1))`
-/

namespace A014826.P5037976515698822095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015720 (A028776 (n + 1)).toNat

end

end A014826.P5037976515698822095

/-!
# A014827: a(1)=1, a(n) = 5*a(n-1) + n.

The programs for A014827, the canonical program `A014827.P12182837730254525356` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014827 has offset 1).

The definition of A014827 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)+n+1` (program `A014827.P12182837730254525356`, by `A014827.P12182837730254525356.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014827.P14913449083216644615

`ogf(1/(1-7x+11x^2-5x^3))`
-/

namespace A014827.P14913449083216644615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -7, 11, -5] n

end

end A014827.P14913449083216644615

namespace A014827

/-- `ogf(1/(1-7x+11x^2-5x^3))` -/
def P14913449083216644615.Spec : Prop :=
  ∀ n, P14913449083216644615.a n = A014827 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14913449083216644615.correct : P14913449083216644615.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014827, Nat.add_sub_cancel, A014827.P14913449083216644615.a, A014827.P12182837730254525356.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014827

/-! ## A014827.P12182837730254525356

`5*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014827

/-- `5*a(n-1)+n+1` -/
def P12182837730254525356.Spec : Prop :=
  ∀ n, (P12182837730254525356.a n : ℤ) = A014827 (n + 1)

theorem P12182837730254525356.correct : P12182837730254525356.Spec := by
  intro n
  simp only [A014827, Nat.add_sub_cancel]

end A014827

/-! ## A014827.P6944778537190347

`∑{#}[n+1, (n+1-#)*5^#]`
-/

namespace A014827.P6944778537190347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((n + 1 : ℤ) - (k : ℤ)) * (5 ^ k : ℤ)

end

end A014827.P6944778537190347

namespace A014827

/-- `∑{#}[n+1, (n+1-#)*5^#]` -/
def P6944778537190347.Spec : Prop :=
  ∀ n, P6944778537190347.a n = A014827 (n + 1)

end A014827

/-! ## A014827.P11176404484297220440

`(5^(n+2)-4*(n+1)-5)/16`
-/

namespace A014827.P11176404484297220440
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 ^ (n + 2) : ℤ) - (4 * (n + 1) : ℤ) - 5 : ℚ) / 16

end

end A014827.P11176404484297220440

namespace A014827

/-- `(5^(n+2)-4*(n+1)-5)/16` -/
def P11176404484297220440.Spec : Prop :=
  ∀ n, P11176404484297220440.a n = (A014827 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11176404484297220440.correct : P11176404484297220440.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014827, Nat.add_sub_cancel, A014827.P11176404484297220440.a, A014827.P12182837730254525356.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014827, Nat.add_sub_cancel, A014827.P11176404484297220440.a, A014827.P12182837730254525356.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014827

/-! ## A014827.P13329228877823851035

`∑[∑[or(1, 5^n)]]`
-/

namespace A014827.P13329228877823851035
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (5 ^ n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P13329228877823851035

namespace A014827

/-- `∑[∑[or(1, 5^n)]]` -/
def P13329228877823851035.Spec : Prop :=
  ∀ n, (P13329228877823851035.a n : ℤ) = A014827 (n + 1)

end A014827

/-! ## A014827.P3593268190189131375

`∑[∑[record[5*T(n-1,k)]]]` with `a(0)=1`
-/

namespace A014827.P3593268190189131375
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  5 * SequenceMachineLib.triUp f3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P3593268190189131375

namespace A014827

/-- `∑[∑[record[5*T(n-1,k)]]]` -/
def P3593268190189131375.Spec : Prop :=
  ∀ n, (P3593268190189131375.a n : ℤ) = A014827 (n + 1)

end A014827

/-! ## A014827.P4845112910548635836

`∑[ogf(1/(1-6x+5x^2))]`
-/

namespace A014827.P4845112910548635836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -6, 5] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P4845112910548635836

namespace A014827

/-- `∑[ogf(1/(1-6x+5x^2))]` -/
def P4845112910548635836.Spec : Prop :=
  ∀ n, P4845112910548635836.a n = A014827 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4845112910548635836.correct : P4845112910548635836.Spec := by
  sequence_tactic Tactics.keepers_merged [A014827] [A014827.P4845112910548635836.f1, A014827.P4845112910548635836.a, A014827.P12182837730254525356.a] []

end A014827

/-! ## A014827.P13937624331840424538

`∑[∑[5*a(n-1)]]` with `a(0)=1`
-/

namespace A014827.P13937624331840424538
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  5 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P13937624331840424538

namespace A014827

/-- `∑[∑[5*a(n-1)]]` -/
def P13937624331840424538.Spec : Prop :=
  ∀ n, (P13937624331840424538.a n : ℤ) = A014827 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13937624331840424538.correct : P13937624331840424538.Spec := by
  sequence_tactic Tactics.keepers_merged [A014827] [A014827.P13937624331840424538.f2, A014827.P13937624331840424538.f1, A014827.P13937624331840424538.a, A014827.P12182837730254525356.a] []

end A014827

/-! ## A014827.P1303353001261572944

`floor(a(n-1)+5^(n+1)/4)` with `a(0)=1`
-/

namespace A014827.P1303353001261572944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℚ) + (5 ^ (n + 1) : ℚ) / 4⌋

end

end A014827.P1303353001261572944

namespace A014827

/-- `floor(a(n-1)+5^(n+1)/4)` -/
def P1303353001261572944.Spec : Prop :=
  ∀ n, P1303353001261572944.a n = A014827 (n + 1)

end A014827

/-! ## A014827.P15373929138237930521

`∑[5^(n+1)/5]+a(n-1)` with `a(0)=1`
-/

namespace A014827.P15373929138237930521
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 ^ (n + 1) : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1)

end

end A014827.P15373929138237930521

namespace A014827

/-- `∑[5^(n+1)/5]+a(n-1)` -/
def P15373929138237930521.Spec : Prop :=
  ∀ n, P15373929138237930521.a n = (A014827 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P15373929138237930521.correct : P15373929138237930521.Spec := by
  sequence_tactic Tactics.keepers_merged [A014827] [A014827.P15373929138237930521.f1, A014827.P15373929138237930521.a, A014827.P12182837730254525356.a] []

end A014827

/-! ## A014827.P18115744504546452735

`a(n-1)/(1-4/5)+n+1` with `a(0)=1`
-/

namespace A014827.P18115744504546452735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / (1 - (4 : ℚ) / 5) + (n + 1 : ℚ)

end

end A014827.P18115744504546452735

namespace A014827

/-- `a(n-1)/(1-4/5)+n+1` -/
def P18115744504546452735.Spec : Prop :=
  ∀ n, P18115744504546452735.a n = (A014827 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P18115744504546452735.correct : P18115744504546452735.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014827] [A014827.P18115744504546452735.a, A014827.P12182837730254525356.a] []

end A014827

/-! ## A014827.P444412875105295802

`2*n-(n-1-5*a(n-1))` with `a(0)=1`
-/

namespace A014827.P444412875105295802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 * n : ℤ) - ((n : ℤ) - 1 - 5 * a (n - 1))

end

end A014827.P444412875105295802

namespace A014827

/-- `2*n-(n-1-5*a(n-1))` -/
def P444412875105295802.Spec : Prop :=
  ∀ n, P444412875105295802.a n = A014827 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P444412875105295802.correct : P444412875105295802.Spec := by
  sequence_tactic Tactics.keepers_merged [A014827] [A014827.P444412875105295802.a, A014827.P12182837730254525356.a] []

end A014827

/-! ## A014827.P6768655654841204553

`∑[∑[A000351(n)]]`
-/

namespace A014827.P6768655654841204553
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P6768655654841204553

namespace A014827

/-- `∑[∑[A000351(n)]]` -/
def P6768655654841204553.Spec : Prop :=
  ∀ n, P6768655654841204553.a n = A014827 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6768655654841204553.correct : P6768655654841204553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014827] [A014827.P6768655654841204553.f2, A014827.P6768655654841204553.f1, A014827.P6768655654841204553.a, A014827.P12182837730254525356.a] [A000351, A000351.P3157381177678935815.a]

end A014827

/-! ## A014827.P9544525582161942983

`∑[A003463(n+1)]`
-/

namespace A014827.P9544525582161942983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003463 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P9544525582161942983

namespace A014827

/-- `∑[A003463(n+1)]` -/
def P9544525582161942983.Spec : Prop :=
  ∀ n, P9544525582161942983.a n = A014827 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9544525582161942983.correct : P9544525582161942983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014827] [A014827.P9544525582161942983.f1, A014827.P9544525582161942983.a, A014827.P12182837730254525356.a] [A003463, A003463.P9179413395597355560.a]

end A014827

/-! ## A014827.P14956523972994633504

`∑[∑[A017919(2*n)]]`
-/

namespace A014827.P14956523972994633504
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017919 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P14956523972994633504

namespace A014827

/-- `∑[∑[A017919(2*n)]]` -/
def P14956523972994633504.Spec : Prop :=
  ∀ n, P14956523972994633504.a n = A014827 (n + 1)

end A014827

/-! ## A014827.P13728499577826742436

`∑[∑[A017920(2*n)]]`
-/

namespace A014827.P13728499577826742436
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017920 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P13728499577826742436

namespace A014827

/-- `∑[∑[A017920(2*n)]]` -/
def P13728499577826742436.Spec : Prop :=
  ∀ n, P13728499577826742436.a n = A014827 (n + 1)

end A014827

/-! ## A014827.P5053466840244208539

`∑[∑[A017921(2*n)]]`
-/

namespace A014827.P5053466840244208539
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017921 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P5053466840244208539

namespace A014827

/-- `∑[∑[A017921(2*n)]]` -/
def P5053466840244208539.Spec : Prop :=
  ∀ n, P5053466840244208539.a n = A014827 (n + 1)

end A014827

/-! ## A014827.P1325475245792982699

`∑[∑[A026383(2*n)]]`
-/

namespace A014827.P1325475245792982699
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026383 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P1325475245792982699

namespace A014827

/-- `∑[∑[A026383(2*n)]]` -/
def P1325475245792982699.Spec : Prop :=
  ∀ n, P1325475245792982699.a n = A014827 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1325475245792982699.correct : P1325475245792982699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014827] [A014827.P1325475245792982699.f2, A014827.P1325475245792982699.f1, A014827.P1325475245792982699.a, A014827.P12182837730254525356.a] [A026383, A026383.P10508355315579602220.a]

end A014827

/-! ## A014827.P4455295923813780376

`∑[∑[A056451(2*n)]]`
-/

namespace A014827.P4455295923813780376
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056451 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P4455295923813780376

namespace A014827

/-- `∑[∑[A056451(2*n)]]` -/
def P4455295923813780376.Spec : Prop :=
  ∀ n, P4455295923813780376.a n = A014827 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4455295923813780376.correct : P4455295923813780376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014827] [A014827.P4455295923813780376.f2, A014827.P4455295923813780376.f1, A014827.P4455295923813780376.a, A014827.P12182837730254525356.a] [A056451, A056451.P6670273673849657536.a]

end A014827

/-! ## A014827.P878185157209698813

`∑[∑[A056487(2*n)]]`
-/

namespace A014827.P878185157209698813
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056487 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014827.P878185157209698813

namespace A014827

/-- `∑[∑[A056487(2*n)]]` -/
def P878185157209698813.Spec : Prop :=
  ∀ n, P878185157209698813.a n = A014827 (n + 1)

end A014827

/-!
# A014828: Inverse of 819th cyclotomic polynomial.

The programs for A014828, there is no canonical definition to state claims against.
-/

/-! ## A014828.P16875806513235617114

`A010892(n)*A015647(n)`
-/

namespace A014828.P16875806513235617114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n * A015647 n

end

end A014828.P16875806513235617114

/-! ## A014828.P3460555938074202487

`A015647(n)*A033999(n)`
-/

namespace A014828.P3460555938074202487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A033999 n

end

end A014828.P3460555938074202487

/-! ## A014828.P5366363801282393055

`A015647(n)*A057079(n)`
-/

namespace A014828.P5366363801282393055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A057079 n

end

end A014828.P5366363801282393055

/-! ## A014828.P2580879151287980001

`A015647(n)*A081729(n)`
-/

namespace A014828.P2580879151287980001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A081729 n

end

end A014828.P2580879151287980001

/-! ## A014828.P12387743509868915828

`A015647(n)*A101676(n)`
-/

namespace A014828.P12387743509868915828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A101676 n

end

end A014828.P12387743509868915828

/-! ## A014828.P15323869077863208491

`A015647(n)*A103368(n)`
-/

namespace A014828.P15323869077863208491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A103368 n

end

end A014828.P15323869077863208491

/-! ## A014828.P17634207082331666183

`A015647(n)*A117373(n)`
-/

namespace A014828.P17634207082331666183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A117373 n

end

end A014828.P17634207082331666183

/-! ## A014828.P17133963558749873462

`A015647(n)*A117378(n)`
-/

namespace A014828.P17133963558749873462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A117378 n

end

end A014828.P17133963558749873462

/-! ## A014828.P9195932743081735638

`A015647(n)*A128213(n)`
-/

namespace A014828.P9195932743081735638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A128213 n

end

end A014828.P9195932743081735638

/-! ## A014828.P17551017959770542405

`A015647(n)*A130151(n)`
-/

namespace A014828.P17551017959770542405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A130151 n

end

end A014828.P17551017959770542405

/-! ## A014828.P1960903751355009268

`A015647(n)*A130806(n)`
-/

namespace A014828.P1960903751355009268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A130806 n

end

end A014828.P1960903751355009268

/-! ## A014828.P5694701148773206908

`A015647(n)*A130815(n)`
-/

namespace A014828.P5694701148773206908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A130815 n

end

end A014828.P5694701148773206908

/-! ## A014828.P13412419578256355657

`A015647(n)*A131017(n)`
-/

namespace A014828.P13412419578256355657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A131017 n

end

end A014828.P13412419578256355657

/-! ## A014828.P10255407677916710873

`A015647(n)*A131556(n)`
-/

namespace A014828.P10255407677916710873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A131556 n

end

end A014828.P10255407677916710873

/-! ## A014828.P2586605333645409001

`A015647(n)*A131714(n)`
-/

namespace A014828.P2586605333645409001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A131714 n

end

end A014828.P2586605333645409001

/-! ## A014828.P2161935828645157377

`A015647(n)*A132367(n)`
-/

namespace A014828.P2161935828645157377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A132367 n

end

end A014828.P2161935828645157377

/-! ## A014828.P17749406386745219693

`A015647(n)*A132419(n)`
-/

namespace A014828.P17749406386745219693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A132419 n

end

end A014828.P17749406386745219693

/-! ## A014828.P14942813966783915863

`A015647(n)*A132951(n)`
-/

namespace A014828.P14942813966783915863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A132951 n

end

end A014828.P14942813966783915863

/-! ## A014828.P17781974781531484467

`A015647(n)*A132954(n)`
-/

namespace A014828.P17781974781531484467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 n * A132954 n

end

end A014828.P17781974781531484467

/-! ## A014828.P14242864157916239232

`A015920(A047275(n+1))`
-/

namespace A014828.P14242864157916239232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015920 (A047275 (n + 1)).toNat

end

end A014828.P14242864157916239232

/-!
# A014829: a(1)=1, a(n) = 6*a(n-1) + n.

The programs for A014829, the canonical program `A014829.P1638713831257350806` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014829 has offset 1).

The definition of A014829 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)+n+1` (program `A014829.P1638713831257350806`, by `A014829.P1638713831257350806.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014829.P10591200601442502756

`ogf(1/(1-8x+13x^2-6x^3))`
-/

namespace A014829.P10591200601442502756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 13, -6] n

end

end A014829.P10591200601442502756

namespace A014829

/-- `ogf(1/(1-8x+13x^2-6x^3))` -/
def P10591200601442502756.Spec : Prop :=
  ∀ n, P10591200601442502756.a n = A014829 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10591200601442502756.correct : P10591200601442502756.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014829, Nat.add_sub_cancel, A014829.P10591200601442502756.a, A014829.P1638713831257350806.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014829

/-! ## A014829.P1638713831257350806

`6*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014829

/-- `6*a(n-1)+n+1` -/
def P1638713831257350806.Spec : Prop :=
  ∀ n, (P1638713831257350806.a n : ℤ) = A014829 (n + 1)

theorem P1638713831257350806.correct : P1638713831257350806.Spec := by
  intro n
  simp only [A014829, Nat.add_sub_cancel]

end A014829

/-! ## A014829.P1864533654165185369

`∑{#}[n, C(n+2, #+2)*5^#]`
-/

namespace A014829.P1864533654165185369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + 2) (k + 2) * 5 ^ k

end

end A014829.P1864533654165185369

namespace A014829

/-- `∑{#}[n, C(n+2, #+2)*5^#]` -/
def P1864533654165185369.Spec : Prop :=
  ∀ n, (P1864533654165185369.a n : ℤ) = A014829 (n + 1)

end A014829

/-! ## A014829.P15986777358875952051

`∑{#}[n+1, (n+1-#)*6^#]`
-/

namespace A014829.P15986777358875952051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((n + 1 : ℤ) - (k : ℤ)) * (6 ^ k : ℤ)

end

end A014829.P15986777358875952051

namespace A014829

/-- `∑{#}[n+1, (n+1-#)*6^#]` -/
def P15986777358875952051.Spec : Prop :=
  ∀ n, P15986777358875952051.a n = A014829 (n + 1)

end A014829

/-! ## A014829.P7596865824876851637

`(6^(n+2)-5*(n+1)-6)/25`
-/

namespace A014829.P7596865824876851637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ (n + 2) : ℤ) - (5 * (n + 1) : ℤ) - 6 : ℚ) / 25

end

end A014829.P7596865824876851637

namespace A014829

/-- `(6^(n+2)-5*(n+1)-6)/25` -/
def P7596865824876851637.Spec : Prop :=
  ∀ n, P7596865824876851637.a n = (A014829 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7596865824876851637.correct : P7596865824876851637.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014829, Nat.add_sub_cancel, A014829.P7596865824876851637.a, A014829.P1638713831257350806.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014829, Nat.add_sub_cancel, A014829.P7596865824876851637.a, A014829.P1638713831257350806.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014829

/-! ## A014829.P12995408586795764360

`∑[ogf(1/(1-7x+6x^2))]`
-/

namespace A014829.P12995408586795764360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -7, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P12995408586795764360

namespace A014829

/-- `∑[ogf(1/(1-7x+6x^2))]` -/
def P12995408586795764360.Spec : Prop :=
  ∀ n, P12995408586795764360.a n = A014829 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12995408586795764360.correct : P12995408586795764360.Spec := by
  sequence_tactic Tactics.keepers_merged [A014829] [A014829.P12995408586795764360.f1, A014829.P12995408586795764360.a, A014829.P1638713831257350806.a] []

end A014829

/-! ## A014829.P16178442463490296845

`∑[∑[6*a(n-1)]]` with `a(0)=1`
-/

namespace A014829.P16178442463490296845
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  6 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P16178442463490296845

namespace A014829

/-- `∑[∑[6*a(n-1)]]` -/
def P16178442463490296845.Spec : Prop :=
  ∀ n, (P16178442463490296845.a n : ℤ) = A014829 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16178442463490296845.correct : P16178442463490296845.Spec := by
  sequence_tactic Tactics.keepers_merged [A014829] [A014829.P16178442463490296845.f2, A014829.P16178442463490296845.f1, A014829.P16178442463490296845.a, A014829.P1638713831257350806.a] []

end A014829

/-! ## A014829.P10366465372504684146

`∑[∑[A000400(n)]]`
-/

namespace A014829.P10366465372504684146
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P10366465372504684146

namespace A014829

/-- `∑[∑[A000400(n)]]` -/
def P10366465372504684146.Spec : Prop :=
  ∀ n, P10366465372504684146.a n = A014829 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10366465372504684146.correct : P10366465372504684146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014829] [A014829.P10366465372504684146.f2, A014829.P10366465372504684146.f1, A014829.P10366465372504684146.a, A014829.P1638713831257350806.a] [A000400, A000400.P10889281521385558416.a]

end A014829

/-! ## A014829.P10002749862629690403

`∑[A003464(n+1)]`
-/

namespace A014829.P10002749862629690403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003464 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P10002749862629690403

namespace A014829

/-- `∑[A003464(n+1)]` -/
def P10002749862629690403.Spec : Prop :=
  ∀ n, P10002749862629690403.a n = A014829 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10002749862629690403.correct : P10002749862629690403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014829] [A014829.P10002749862629690403.f1, A014829.P10002749862629690403.a, A014829.P1638713831257350806.a] [A003464, A003464.P5796604965084250752.a]

end A014829

/-! ## A014829.P14270023302105287391

`∑[∑[A017922(2*n)]]`
-/

namespace A014829.P14270023302105287391
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017922 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P14270023302105287391

namespace A014829

/-- `∑[∑[A017922(2*n)]]` -/
def P14270023302105287391.Spec : Prop :=
  ∀ n, P14270023302105287391.a n = A014829 (n + 1)

end A014829

/-! ## A014829.P8722019716591125001

`∑[∑[A017923(2*n)]]`
-/

namespace A014829.P8722019716591125001
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017923 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P8722019716591125001

namespace A014829

/-- `∑[∑[A017923(2*n)]]` -/
def P8722019716591125001.Spec : Prop :=
  ∀ n, P8722019716591125001.a n = A014829 (n + 1)

end A014829

/-! ## A014829.P14601524572635442942

`∑[∑[A017924(2*n)]]`
-/

namespace A014829.P14601524572635442942
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017924 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P14601524572635442942

namespace A014829

/-- `∑[∑[A017924(2*n)]]` -/
def P14601524572635442942.Spec : Prop :=
  ∀ n, P14601524572635442942.a n = A014829 (n + 1)

end A014829

/-! ## A014829.P12799742076580583037

`∑[∑[A026549(2*n)]]`
-/

namespace A014829.P12799742076580583037
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026549 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P12799742076580583037

namespace A014829

/-- `∑[∑[A026549(2*n)]]` -/
def P12799742076580583037.Spec : Prop :=
  ∀ n, P12799742076580583037.a n = A014829 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12799742076580583037.correct : P12799742076580583037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014829] [A014829.P12799742076580583037.f2, A014829.P12799742076580583037.f1, A014829.P12799742076580583037.a, A014829.P1638713831257350806.a] [A026549, A026549.P5486993898927830943.a]

end A014829

/-! ## A014829.P2229171105887404766

`∑[∑[A056452(2*n)]]`
-/

namespace A014829.P2229171105887404766
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056452 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P2229171105887404766

namespace A014829

/-- `∑[∑[A056452(2*n)]]` -/
def P2229171105887404766.Spec : Prop :=
  ∀ n, P2229171105887404766.a n = A014829 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2229171105887404766.correct : P2229171105887404766.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014829] [A014829.P2229171105887404766.f2, A014829.P2229171105887404766.f1, A014829.P2229171105887404766.a, A014829.P1638713831257350806.a] [A056452, A056452.P11000333368806549846.a]

end A014829

/-! ## A014829.P11365884885702390346

`A094259(n+1)-(n+2)`
-/

namespace A014829.P11365884885702390346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094259 (n + 1) - (n + 2 : ℤ)

end

end A014829.P11365884885702390346

namespace A014829

/-- `A094259(n+1)-(n+2)` -/
def P11365884885702390346.Spec : Prop :=
  ∀ n, P11365884885702390346.a n = A014829 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11365884885702390346.correct : P11365884885702390346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014829] [A014829.P11365884885702390346.a, A014829.P1638713831257350806.a] [A094259, A094259.P6053762166966268874.a]

end A014829

/-! ## A014829.P14282759601277215557

`∑[∑[A026532(2*n+1)]]`
-/

namespace A014829.P14282759601277215557
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026532 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P14282759601277215557

namespace A014829

/-- `∑[∑[A026532(2*n+1)]]` -/
def P14282759601277215557.Spec : Prop :=
  ∀ n, P14282759601277215557.a n = A014829 (n + 1)

end A014829

/-! ## A014829.P14417501407674860727

`∑[∑[A164532(2*n+1)]]`
-/

namespace A014829.P14417501407674860727
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164532 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P14417501407674860727

namespace A014829

/-- `∑[∑[A164532(2*n+1)]]` -/
def P14417501407674860727.Spec : Prop :=
  ∀ n, P14417501407674860727.a n = A014829 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14417501407674860727.correct : P14417501407674860727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014829] [A014829.P14417501407674860727.f2, A014829.P14417501407674860727.f1, A014829.P14417501407674860727.a, A014829.P1638713831257350806.a] [A164532, A164532.P17557103870540829807.a]

end A014829

/-! ## A014829.P530119494772141607

`∑[∑[A166023(2*n+1)]]`
-/

namespace A014829.P530119494772141607
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166023 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014829.P530119494772141607

namespace A014829

/-- `∑[∑[A166023(2*n+1)]]` -/
def P530119494772141607.Spec : Prop :=
  ∀ n, P530119494772141607.a n = A014829 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P530119494772141607.correct : P530119494772141607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014829] [A014829.P530119494772141607.f2, A014829.P530119494772141607.f1, A014829.P530119494772141607.a, A014829.P1638713831257350806.a] [A166023, A166023.P16099367301674105979.a]

end A014829

/-! ## A014829.P1492689496900310067

`A178719(n+2)+A178719(n+1)`
-/

namespace A014829.P1492689496900310067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178719 (n + 2) + A178719 (n + 1)

end

end A014829.P1492689496900310067

namespace A014829

/-- `A178719(n+2)+A178719(n+1)` -/
def P1492689496900310067.Spec : Prop :=
  ∀ n, P1492689496900310067.a n = A014829 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1492689496900310067.correct : P1492689496900310067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014829] [A014829.P1492689496900310067.a, A014829.P1638713831257350806.a] [A178719, A178719.P7771550517365295319.a]

end A014829

/-! ## A014829.P3876896272185006363

`floor(a(n-1)+6^(n+1)/5)` with `a(0)=1`
-/

namespace A014829.P3876896272185006363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℚ) + (6 ^ (n + 1) : ℚ) / 5⌋

end

end A014829.P3876896272185006363

namespace A014829

/-- `floor(a(n-1)+6^(n+1)/5)` -/
def P3876896272185006363.Spec : Prop :=
  ∀ n, P3876896272185006363.a n = A014829 (n + 1)

end A014829

/-!
# A014830: a(1)=1; for n > 1, a(n) = 7*a(n-1) + n.

The programs for A014830, the canonical program `A014830.P14158286752139887081` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014830 has offset 1).

The definition of A014830 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*a(n-1)+n+1` (program `A014830.P14158286752139887081`, by `A014830.P14158286752139887081.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014830.P10432460112299208135

`ogf(1/(1-9x+15x^2-7x^3))`
-/

namespace A014830.P10432460112299208135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -9, 15, -7] n

end

end A014830.P10432460112299208135

namespace A014830

/-- `ogf(1/(1-9x+15x^2-7x^3))` -/
def P10432460112299208135.Spec : Prop :=
  ∀ n, P10432460112299208135.a n = A014830 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10432460112299208135.correct : P10432460112299208135.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014830, Nat.add_sub_cancel, A014830.P10432460112299208135.a, A014830.P14158286752139887081.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014830

/-! ## A014830.P14158286752139887081

`7*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014830

/-- `7*a(n-1)+n+1` -/
def P14158286752139887081.Spec : Prop :=
  ∀ n, (P14158286752139887081.a n : ℤ) = A014830 (n + 1)

theorem P14158286752139887081.correct : P14158286752139887081.Spec := by
  intro n
  simp only [A014830, Nat.add_sub_cancel]

end A014830

/-! ## A014830.P15757983179172891053

`∑{#}[n, 6^#*C(n+2, n-#)]`
-/

namespace A014830.P15757983179172891053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 6 ^ k * Nat.choose (n + 2) ((n : ℤ) - (k : ℤ)).toNat

end

end A014830.P15757983179172891053

namespace A014830

/-- `∑{#}[n, 6^#*C(n+2, n-#)]` -/
def P15757983179172891053.Spec : Prop :=
  ∀ n, (P15757983179172891053.a n : ℤ) = A014830 (n + 1)

end A014830

/-! ## A014830.P18090432134679737161

`(7^(n+2)-6*(n+1)-7)/36`
-/

namespace A014830.P18090432134679737161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 2) : ℤ) - (6 * (n + 1) : ℤ) - 7 : ℚ) / 36

end

end A014830.P18090432134679737161

namespace A014830

/-- `(7^(n+2)-6*(n+1)-7)/36` -/
def P18090432134679737161.Spec : Prop :=
  ∀ n, P18090432134679737161.a n = (A014830 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P18090432134679737161.correct : P18090432134679737161.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014830, Nat.add_sub_cancel, A014830.P18090432134679737161.a, A014830.P14158286752139887081.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014830, Nat.add_sub_cancel, A014830.P18090432134679737161.a, A014830.P14158286752139887081.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014830

/-! ## A014830.P15952130571656699071

`∑[∑[or(1, 7^n)]]`
-/

namespace A014830.P15952130571656699071
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (7 ^ n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P15952130571656699071

namespace A014830

/-- `∑[∑[or(1, 7^n)]]` -/
def P15952130571656699071.Spec : Prop :=
  ∀ n, (P15952130571656699071.a n : ℤ) = A014830 (n + 1)

end A014830

/-! ## A014830.P8940893954627662600

`∑[∑[record[7*T(n-1,k)]]]` with `a(0)=1`
-/

namespace A014830.P8940893954627662600
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  7 * SequenceMachineLib.triUp f3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P8940893954627662600

namespace A014830

/-- `∑[∑[record[7*T(n-1,k)]]]` -/
def P8940893954627662600.Spec : Prop :=
  ∀ n, (P8940893954627662600.a n : ℤ) = A014830 (n + 1)

end A014830

/-! ## A014830.P10703458799342967819

`∑[ogf(1/(1-8x+7x^2))]`
-/

namespace A014830.P10703458799342967819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 7] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P10703458799342967819

namespace A014830

/-- `∑[ogf(1/(1-8x+7x^2))]` -/
def P10703458799342967819.Spec : Prop :=
  ∀ n, P10703458799342967819.a n = A014830 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10703458799342967819.correct : P10703458799342967819.Spec := by
  sequence_tactic Tactics.keepers_merged [A014830] [A014830.P10703458799342967819.f1, A014830.P10703458799342967819.a, A014830.P14158286752139887081.a] []

end A014830

/-! ## A014830.P6968111095258011773

`∑[∑[7*a(n-1)]]` with `a(0)=1`
-/

namespace A014830.P6968111095258011773
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  7 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P6968111095258011773

namespace A014830

/-- `∑[∑[7*a(n-1)]]` -/
def P6968111095258011773.Spec : Prop :=
  ∀ n, (P6968111095258011773.a n : ℤ) = A014830 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6968111095258011773.correct : P6968111095258011773.Spec := by
  sequence_tactic Tactics.keepers_merged [A014830] [A014830.P6968111095258011773.f2, A014830.P6968111095258011773.f1, A014830.P6968111095258011773.a, A014830.P14158286752139887081.a] []

end A014830

/-! ## A014830.P2091084236232597061

`∑[∑[A000420(n)]]`
-/

namespace A014830.P2091084236232597061
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P2091084236232597061

namespace A014830

/-- `∑[∑[A000420(n)]]` -/
def P2091084236232597061.Spec : Prop :=
  ∀ n, P2091084236232597061.a n = A014830 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2091084236232597061.correct : P2091084236232597061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014830] [A014830.P2091084236232597061.f2, A014830.P2091084236232597061.f1, A014830.P2091084236232597061.a, A014830.P14158286752139887081.a] [A000420, A000420.P3695589171832359676.a]

end A014830

/-! ## A014830.P14481781928556328640

`∑[A023000(n+1)]`
-/

namespace A014830.P14481781928556328640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P14481781928556328640

namespace A014830

/-- `∑[A023000(n+1)]` -/
def P14481781928556328640.Spec : Prop :=
  ∀ n, P14481781928556328640.a n = A014830 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14481781928556328640.correct : P14481781928556328640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014830] [A014830.P14481781928556328640.f1, A014830.P14481781928556328640.a, A014830.P14158286752139887081.a] [A023000, A023000.P211291010459174643.a]

end A014830

/-! ## A014830.P17058757998367606396

`∑[∑[A017925(2*n)]]`
-/

namespace A014830.P17058757998367606396
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017925 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P17058757998367606396

namespace A014830

/-- `∑[∑[A017925(2*n)]]` -/
def P17058757998367606396.Spec : Prop :=
  ∀ n, P17058757998367606396.a n = A014830 (n + 1)

end A014830

/-! ## A014830.P12097609585719751324

`∑[∑[A017926(2*n)]]`
-/

namespace A014830.P12097609585719751324
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017926 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P12097609585719751324

namespace A014830

/-- `∑[∑[A017926(2*n)]]` -/
def P12097609585719751324.Spec : Prop :=
  ∀ n, P12097609585719751324.a n = A014830 (n + 1)

end A014830

/-! ## A014830.P12497992329209454081

`∑[∑[A017927(2*n)]]`
-/

namespace A014830.P12497992329209454081
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017927 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P12497992329209454081

namespace A014830

/-- `∑[∑[A017927(2*n)]]` -/
def P12497992329209454081.Spec : Prop :=
  ∀ n, P12497992329209454081.a n = A014830 (n + 1)

end A014830

/-! ## A014830.P3044938714484803815

`∑[∑[A123752(2*n)]]`
-/

namespace A014830.P3044938714484803815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123752 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P3044938714484803815

namespace A014830

/-- `∑[∑[A123752(2*n)]]` -/
def P3044938714484803815.Spec : Prop :=
  ∀ n, P3044938714484803815.a n = A014830 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3044938714484803815.correct : P3044938714484803815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014830] [A014830.P3044938714484803815.f2, A014830.P3044938714484803815.f1, A014830.P3044938714484803815.a, A014830.P14158286752139887081.a] [A123752, A123752.P3414450782834150481.a]

end A014830

/-! ## A014830.P15307122564397296646

`n+1+∑[A104896(n)]`
-/

namespace A014830.P15307122564397296646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P15307122564397296646

namespace A014830

/-- `n+1+∑[A104896(n)]` -/
def P15307122564397296646.Spec : Prop :=
  ∀ n, P15307122564397296646.a n = A014830 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15307122564397296646.correct : P15307122564397296646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014830] [A014830.P15307122564397296646.f1, A014830.P15307122564397296646.a, A014830.P14158286752139887081.a] [A104896, A104896.P4766500431864048289.a]

end A014830

/-! ## A014830.P15587810734319912910

`A238275(n)+a(n-2)` with `a(0)=1, a(1)=9`
-/

namespace A014830.P15587810734319912910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  A238275 n + a (n - 2)

end

end A014830.P15587810734319912910

namespace A014830

/-- `A238275(n)+a(n-2)` -/
def P15587810734319912910.Spec : Prop :=
  ∀ n, P15587810734319912910.a n = A014830 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15587810734319912910.correct : P15587810734319912910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014830] [A014830.P15587810734319912910.a, A014830.P14158286752139887081.a] [A238275, A238275.P6328807643074952866.a]

end A014830

/-! ## A014830.P15075213961806259693

`∑[n+1]+∑[∑[A024075(n)]]`
-/

namespace A014830.P15075213961806259693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024075 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A014830.P15075213961806259693

namespace A014830

/-- `∑[n+1]+∑[∑[A024075(n)]]` -/
def P15075213961806259693.Spec : Prop :=
  ∀ n, P15075213961806259693.a n = A014830 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15075213961806259693.correct : P15075213961806259693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014830] [A014830.P15075213961806259693.f1, A014830.P15075213961806259693.f3, A014830.P15075213961806259693.f2, A014830.P15075213961806259693.a, A014830.P14158286752139887081.a] [A024075, A024075.P909197775632093808.a]

end A014830

/-! ## A014830.P2401690477825086265

`A178730(n+1)+A178730(n+2)`
-/

namespace A014830.P2401690477825086265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178730 (n + 1) + A178730 (n + 2)

end

end A014830.P2401690477825086265

namespace A014830

/-- `A178730(n+1)+A178730(n+2)` -/
def P2401690477825086265.Spec : Prop :=
  ∀ n, P2401690477825086265.a n = A014830 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2401690477825086265.correct : P2401690477825086265.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014830] [A014830.P2401690477825086265.a, A014830.P14158286752139887081.a] [A178730, A178730.P17262977204900828279.a]

end A014830

/-! ## A014830.P4585815439690047213

`floor(a(n-1)+7^(n+1)/6)` with `a(0)=1`
-/

namespace A014830.P4585815439690047213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℚ) + (7 ^ (n + 1) : ℚ) / 6⌋

end

end A014830.P4585815439690047213

namespace A014830

/-- `floor(a(n-1)+7^(n+1)/6)` -/
def P4585815439690047213.Spec : Prop :=
  ∀ n, P4585815439690047213.a n = A014830 (n + 1)

end A014830

/-! ## A014830.P504974180977403933

`∑[a(n-1)+7^(n+1)/7]` with `a(0)=1`
-/

namespace A014830.P504974180977403933
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + (7 ^ (n + 1) : ℚ) / 7

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014830.P504974180977403933

namespace A014830

/-- `∑[a(n-1)+7^(n+1)/7]` -/
def P504974180977403933.Spec : Prop :=
  ∀ n, P504974180977403933.a n = (A014830 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P504974180977403933.correct : P504974180977403933.Spec := by
  sequence_tactic Tactics.keepers_merged [A014830] [A014830.P504974180977403933.f1, A014830.P504974180977403933.a, A014830.P14158286752139887081.a] []

end A014830

/-!
# A014831: a(1)=1; for n>1, a(n) = 8*a(n-1) + n.

The programs for A014831, the canonical program `A014831.P15083714595225687828` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014831 has offset 1).

The definition of A014831 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*a(n-1)+n+1` (program `A014831.P15083714595225687828`, by `A014831.P15083714595225687828.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014831.P17526408145503772372

`ogf(1/(1-10x+17x^2-8x^3))`
-/

namespace A014831.P17526408145503772372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 17, -8] n

end

end A014831.P17526408145503772372

namespace A014831

/-- `ogf(1/(1-10x+17x^2-8x^3))` -/
def P17526408145503772372.Spec : Prop :=
  ∀ n, P17526408145503772372.a n = A014831 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17526408145503772372.correct : P17526408145503772372.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014831, Nat.add_sub_cancel, A014831.P17526408145503772372.a, A014831.P15083714595225687828.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014831

/-! ## A014831.P15083714595225687828

`8*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014831

/-- `8*a(n-1)+n+1` -/
def P15083714595225687828.Spec : Prop :=
  ∀ n, (P15083714595225687828.a n : ℤ) = A014831 (n + 1)

theorem P15083714595225687828.correct : P15083714595225687828.Spec := by
  intro n
  simp only [A014831, Nat.add_sub_cancel]

end A014831

/-! ## A014831.P11936520529898045314

`∑{#}[n, 7^#*C(n+2, n-#)]`
-/

namespace A014831.P11936520529898045314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 7 ^ k * Nat.choose (n + 2) ((n : ℤ) - (k : ℤ)).toNat

end

end A014831.P11936520529898045314

namespace A014831

/-- `∑{#}[n, 7^#*C(n+2, n-#)]` -/
def P11936520529898045314.Spec : Prop :=
  ∀ n, (P11936520529898045314.a n : ℤ) = A014831 (n + 1)

end A014831

/-! ## A014831.P2605157970738524692

`(8^(n+2)-7*(n+1)-8)/49`
-/

namespace A014831.P2605157970738524692
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ (n + 2) : ℤ) - (7 * (n + 1) : ℤ) - 8 : ℚ) / 49

end

end A014831.P2605157970738524692

namespace A014831

/-- `(8^(n+2)-7*(n+1)-8)/49` -/
def P2605157970738524692.Spec : Prop :=
  ∀ n, P2605157970738524692.a n = (A014831 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2605157970738524692.correct : P2605157970738524692.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014831, Nat.add_sub_cancel, A014831.P2605157970738524692.a, A014831.P15083714595225687828.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014831, Nat.add_sub_cancel, A014831.P2605157970738524692.a, A014831.P15083714595225687828.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014831

/-! ## A014831.P4029716055651939898

`∑[or(1, ∑[8^n])]`
-/

namespace A014831.P4029716055651939898
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P4029716055651939898

namespace A014831

/-- `∑[or(1, ∑[8^n])]` -/
def P4029716055651939898.Spec : Prop :=
  ∀ n, (P4029716055651939898.a n : ℤ) = A014831 (n + 1)

end A014831

/-! ## A014831.P12921977850610736427

`∑[∑[8^and(n, n)]]`
-/

namespace A014831.P12921977850610736427
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 ^ Nat.land n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P12921977850610736427

namespace A014831

/-- `∑[∑[8^and(n, n)]]` -/
def P12921977850610736427.Spec : Prop :=
  ∀ n, (P12921977850610736427.a n : ℤ) = A014831 (n + 1)

end A014831

/-! ## A014831.P17374057817786516041

`∑[ogf(1/(1-9x+8x^2))]`
-/

namespace A014831.P17374057817786516041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -9, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P17374057817786516041

namespace A014831

/-- `∑[ogf(1/(1-9x+8x^2))]` -/
def P17374057817786516041.Spec : Prop :=
  ∀ n, P17374057817786516041.a n = A014831 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17374057817786516041.correct : P17374057817786516041.Spec := by
  sequence_tactic Tactics.keepers_merged [A014831] [A014831.P17374057817786516041.f1, A014831.P17374057817786516041.a, A014831.P15083714595225687828.a] []

end A014831

/-! ## A014831.P8901991245485401164

`∑[∑[8*a(n-1)]]` with `a(0)=1`
-/

namespace A014831.P8901991245485401164
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  8 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P8901991245485401164

namespace A014831

/-- `∑[∑[8*a(n-1)]]` -/
def P8901991245485401164.Spec : Prop :=
  ∀ n, (P8901991245485401164.a n : ℤ) = A014831 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8901991245485401164.correct : P8901991245485401164.Spec := by
  sequence_tactic Tactics.keepers_merged [A014831] [A014831.P8901991245485401164.f2, A014831.P8901991245485401164.f1, A014831.P8901991245485401164.a, A014831.P15083714595225687828.a] []

end A014831

/-! ## A014831.P13536426422385299269

`a(n-1)/(1/2)^3+n+1` with `a(0)=1`
-/

namespace A014831.P13536426422385299269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 3 + (n + 1 : ℚ)

end

end A014831.P13536426422385299269

namespace A014831

/-- `a(n-1)/(1/2)^3+n+1` -/
def P13536426422385299269.Spec : Prop :=
  ∀ n, P13536426422385299269.a n = (A014831 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13536426422385299269.correct : P13536426422385299269.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014831] [A014831.P13536426422385299269.a, A014831.P15083714595225687828.a] []

end A014831

/-! ## A014831.P16836455970962493088

`∑[∑[A001018(n)]]`
-/

namespace A014831.P16836455970962493088
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001018 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P16836455970962493088

namespace A014831

/-- `∑[∑[A001018(n)]]` -/
def P16836455970962493088.Spec : Prop :=
  ∀ n, P16836455970962493088.a n = A014831 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16836455970962493088.correct : P16836455970962493088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014831] [A014831.P16836455970962493088.f2, A014831.P16836455970962493088.f1, A014831.P16836455970962493088.a, A014831.P15083714595225687828.a] [A001018, A001018.P5588564631493008987.a]

end A014831

/-! ## A014831.P6380457691920777266

`∑[A023001(n+1)]`
-/

namespace A014831.P6380457691920777266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023001 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P6380457691920777266

namespace A014831

/-- `∑[A023001(n+1)]` -/
def P6380457691920777266.Spec : Prop :=
  ∀ n, P6380457691920777266.a n = A014831 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6380457691920777266.correct : P6380457691920777266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014831] [A014831.P6380457691920777266.f1, A014831.P6380457691920777266.a, A014831.P15083714595225687828.a] [A023001, A023001.P9482498461707251472.a]

end A014831

/-! ## A014831.P8184781461754935296

`A145729(n)+1+n`
-/

namespace A014831.P8184781461754935296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145729 n + 1 + (n : ℤ)

end

end A014831.P8184781461754935296

namespace A014831

/-- `A145729(n)+1+n` -/
def P8184781461754935296.Spec : Prop :=
  ∀ n, P8184781461754935296.a n = A014831 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8184781461754935296.correct : P8184781461754935296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014831] [A014831.P8184781461754935296.a, A014831.P15083714595225687828.a] [A145729, A145729.P11168930963504673180.a]

end A014831

/-! ## A014831.P8646186651506192955

`∑[∑[A017928(2*n)]]`
-/

namespace A014831.P8646186651506192955
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017928 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P8646186651506192955

namespace A014831

/-- `∑[∑[A017928(2*n)]]` -/
def P8646186651506192955.Spec : Prop :=
  ∀ n, P8646186651506192955.a n = A014831 (n + 1)

end A014831

/-! ## A014831.P8296330881551238

`∑[∑[A017929(2*n)]]`
-/

namespace A014831.P8296330881551238
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017929 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P8296330881551238

namespace A014831

/-- `∑[∑[A017929(2*n)]]` -/
def P8296330881551238.Spec : Prop :=
  ∀ n, P8296330881551238.a n = A014831 (n + 1)

end A014831

/-! ## A014831.P7210042509736521043

`∑[∑[A017930(2*n)]]`
-/

namespace A014831.P7210042509736521043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017930 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P7210042509736521043

namespace A014831

/-- `∑[∑[A017930(2*n)]]` -/
def P7210042509736521043.Spec : Prop :=
  ∀ n, P7210042509736521043.a n = A014831 (n + 1)

end A014831

/-! ## A014831.P18032084056115859986

`∑[∑[A094014(2*n)]]`
-/

namespace A014831.P18032084056115859986
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094014 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P18032084056115859986

namespace A014831

/-- `∑[∑[A094014(2*n)]]` -/
def P18032084056115859986.Spec : Prop :=
  ∀ n, P18032084056115859986.a n = A014831 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18032084056115859986.correct : P18032084056115859986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014831] [A014831.P18032084056115859986.f2, A014831.P18032084056115859986.f1, A014831.P18032084056115859986.a, A014831.P15083714595225687828.a] [A094014, A094014.P775050327425440977.a]

end A014831

/-! ## A014831.P15093821018687625632

`∑[∑[A094015(2*n)]]`
-/

namespace A014831.P15093821018687625632
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094015 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P15093821018687625632

namespace A014831

/-- `∑[∑[A094015(2*n)]]` -/
def P15093821018687625632.Spec : Prop :=
  ∀ n, P15093821018687625632.a n = A014831 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15093821018687625632.correct : P15093821018687625632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014831] [A014831.P15093821018687625632.f2, A014831.P15093821018687625632.f1, A014831.P15093821018687625632.a, A014831.P15083714595225687828.a] [A094015, A094015.P9062174375745411170.a]

end A014831

/-! ## A014831.P9029629979506932785

`∑[∑[A096886(2*n)]]`
-/

namespace A014831.P9029629979506932785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096886 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P9029629979506932785

namespace A014831

/-- `∑[∑[A096886(2*n)]]` -/
def P9029629979506932785.Spec : Prop :=
  ∀ n, P9029629979506932785.a n = A014831 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9029629979506932785.correct : P9029629979506932785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014831] [A014831.P9029629979506932785.f2, A014831.P9029629979506932785.f1, A014831.P9029629979506932785.a, A014831.P15083714595225687828.a] [A096886, A096886.P781847010953862512.a]

end A014831

/-! ## A014831.P7251989054636302147

`∑[∑[A379530(2*n)]]`
-/

namespace A014831.P7251989054636302147
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379530 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P7251989054636302147

namespace A014831

/-- `∑[∑[A379530(2*n)]]` -/
def P7251989054636302147.Spec : Prop :=
  ∀ n, P7251989054636302147.a n = A014831 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7251989054636302147.correct : P7251989054636302147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014831] [A014831.P7251989054636302147.f2, A014831.P7251989054636302147.f1, A014831.P7251989054636302147.a, A014831.P15083714595225687828.a] [A379530, A379530.P17922024253956413813.a]

end A014831

/-! ## A014831.P11813617998165900934

`∑[∑[A100097(2*n+1)]]`
-/

namespace A014831.P11813617998165900934
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100097 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014831.P11813617998165900934

namespace A014831

/-- `∑[∑[A100097(2*n+1)]]` -/
def P11813617998165900934.Spec : Prop :=
  ∀ n, P11813617998165900934.a n = A014831 (n + 1)

end A014831

/-!
# A014832: a(1)=1; for n>1, a(n) = 9*a(n-1) + n.

The programs for A014832, the canonical program `A014832.P16119270779884186029` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014832 has offset 1).

The definition of A014832 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*a(n-1)+n+1` (program `A014832.P16119270779884186029`, by `A014832.P16119270779884186029.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014832.P15103431233873723955

`ogf(1/(1-11x+19x^2-9x^3))`
-/

namespace A014832.P15103431233873723955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -11, 19, -9] n

end

end A014832.P15103431233873723955

namespace A014832

/-- `ogf(1/(1-11x+19x^2-9x^3))` -/
def P15103431233873723955.Spec : Prop :=
  ∀ n, P15103431233873723955.a n = A014832 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15103431233873723955.correct : P15103431233873723955.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014832, Nat.add_sub_cancel, A014832.P15103431233873723955.a, A014832.P16119270779884186029.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014832

/-! ## A014832.P16119270779884186029

`9*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014832

/-- `9*a(n-1)+n+1` -/
def P16119270779884186029.Spec : Prop :=
  ∀ n, (P16119270779884186029.a n : ℤ) = A014832 (n + 1)

theorem P16119270779884186029.correct : P16119270779884186029.Spec := by
  intro n
  simp only [A014832, Nat.add_sub_cancel]

end A014832

/-! ## A014832.P10628206656926740798

`∑{#}[n, 8^#*C(n+2, n-#)]`
-/

namespace A014832.P10628206656926740798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 8 ^ k * Nat.choose (n + 2) ((n : ℤ) - (k : ℤ)).toNat

end

end A014832.P10628206656926740798

namespace A014832

/-- `∑{#}[n, 8^#*C(n+2, n-#)]` -/
def P10628206656926740798.Spec : Prop :=
  ∀ n, (P10628206656926740798.a n : ℤ) = A014832 (n + 1)

end A014832

/-! ## A014832.P11473295713199491677

`(9^(n+2)-8*(n+1)-9)/64`
-/

namespace A014832.P11473295713199491677
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 2) : ℤ) - (8 * (n + 1) : ℤ) - 9 : ℚ) / 64

end

end A014832.P11473295713199491677

namespace A014832

/-- `(9^(n+2)-8*(n+1)-9)/64` -/
def P11473295713199491677.Spec : Prop :=
  ∀ n, P11473295713199491677.a n = (A014832 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11473295713199491677.correct : P11473295713199491677.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014832, Nat.add_sub_cancel, A014832.P11473295713199491677.a, A014832.P16119270779884186029.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014832, Nat.add_sub_cancel, A014832.P11473295713199491677.a, A014832.P16119270779884186029.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014832

/-! ## A014832.P3142565967710937274

`∑[∑[record[(-3)^n]]]`
-/

namespace A014832.P3142565967710937274
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-3) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P3142565967710937274

namespace A014832

/-- `∑[∑[record[(-3)^n]]]` -/
def P3142565967710937274.Spec : Prop :=
  ∀ n, P3142565967710937274.a n = A014832 (n + 1)

end A014832

/-! ## A014832.P13973362068997859981

`∑[∑[or(1, 9^n)]]`
-/

namespace A014832.P13973362068997859981
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (9 ^ n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P13973362068997859981

namespace A014832

/-- `∑[∑[or(1, 9^n)]]` -/
def P13973362068997859981.Spec : Prop :=
  ∀ n, (P13973362068997859981.a n : ℤ) = A014832 (n + 1)

end A014832

/-! ## A014832.P8890334232300107835

`∑[∑[9^and(n, n)]]`
-/

namespace A014832.P8890334232300107835
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 ^ Nat.land n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P8890334232300107835

namespace A014832

/-- `∑[∑[9^and(n, n)]]` -/
def P8890334232300107835.Spec : Prop :=
  ∀ n, (P8890334232300107835.a n : ℤ) = A014832 (n + 1)

end A014832

/-! ## A014832.P10810802343563394638

`∑[ogf(1/(1-10x+9x^2))]`
-/

namespace A014832.P10810802343563394638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 9] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P10810802343563394638

namespace A014832

/-- `∑[ogf(1/(1-10x+9x^2))]` -/
def P10810802343563394638.Spec : Prop :=
  ∀ n, P10810802343563394638.a n = A014832 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10810802343563394638.correct : P10810802343563394638.Spec := by
  sequence_tactic Tactics.keepers_merged [A014832] [A014832.P10810802343563394638.f1, A014832.P10810802343563394638.a, A014832.P16119270779884186029.a] []

end A014832

/-! ## A014832.P15505375645595617877

`∑[∑[9*a(n-1)]]` with `a(0)=1`
-/

namespace A014832.P15505375645595617877
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  9 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P15505375645595617877

namespace A014832

/-- `∑[∑[9*a(n-1)]]` -/
def P15505375645595617877.Spec : Prop :=
  ∀ n, (P15505375645595617877.a n : ℤ) = A014832 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15505375645595617877.correct : P15505375645595617877.Spec := by
  sequence_tactic Tactics.keepers_merged [A014832] [A014832.P15505375645595617877.f2, A014832.P15505375645595617877.f1, A014832.P15505375645595617877.a, A014832.P16119270779884186029.a] []

end A014832

/-! ## A014832.P6379062892964870762

`∑{#}[n, 9^(n-#)*(#+1)]`
-/

namespace A014832.P6379062892964870762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (9 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (k + 1 : ℚ)

end

end A014832.P6379062892964870762

namespace A014832

/-- `∑{#}[n, 9^(n-#)*(#+1)]` -/
def P6379062892964870762.Spec : Prop :=
  ∀ n, P6379062892964870762.a n = (A014832 (n + 1) : ℚ)

end A014832

/-! ## A014832.P14149715516473675842

`∑[∑[a(n-1)/(1/3)²]]` with `a(0)=1`
-/

namespace A014832.P14149715516473675842
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) / ((1 : ℚ) / 3) ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P14149715516473675842

namespace A014832

/-- `∑[∑[a(n-1)/(1/3)²]]` -/
def P14149715516473675842.Spec : Prop :=
  ∀ n, P14149715516473675842.a n = (A014832 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P14149715516473675842.correct : P14149715516473675842.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014832] [A014832.P14149715516473675842.f2, A014832.P14149715516473675842.f1, A014832.P14149715516473675842.a, A014832.P16119270779884186029.a] []

end A014832

/-! ## A014832.P4287923405678846235

`a(n-1)/(1/3)²+n+1` with `a(0)=1`
-/

namespace A014832.P4287923405678846235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 + (n + 1 : ℚ)

end

end A014832.P4287923405678846235

namespace A014832

/-- `a(n-1)/(1/3)²+n+1` -/
def P4287923405678846235.Spec : Prop :=
  ∀ n, P4287923405678846235.a n = (A014832 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4287923405678846235.correct : P4287923405678846235.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014832] [A014832.P4287923405678846235.a, A014832.P16119270779884186029.a] []

end A014832

/-! ## A014832.P6983246954334249134

`∑[∑[A001019(n)]]`
-/

namespace A014832.P6983246954334249134
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P6983246954334249134

namespace A014832

/-- `∑[∑[A001019(n)]]` -/
def P6983246954334249134.Spec : Prop :=
  ∀ n, P6983246954334249134.a n = A014832 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6983246954334249134.correct : P6983246954334249134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014832] [A014832.P6983246954334249134.f2, A014832.P6983246954334249134.f1, A014832.P6983246954334249134.a, A014832.P16119270779884186029.a] [A001019, A001019.P4632907595368420400.a]

end A014832

/-! ## A014832.P6705387104235087795

`∑[A002452(n+1)]`
-/

namespace A014832.P6705387104235087795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002452 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P6705387104235087795

namespace A014832

/-- `∑[A002452(n+1)]` -/
def P6705387104235087795.Spec : Prop :=
  ∀ n, P6705387104235087795.a n = A014832 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6705387104235087795.correct : P6705387104235087795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014832] [A014832.P6705387104235087795.f1, A014832.P6705387104235087795.a, A014832.P16119270779884186029.a] [A002452, A002452.P5938841596421156250.a]

end A014832

/-! ## A014832.P12484310036940687475

`∑[A239577(2*n)]`
-/

namespace A014832.P12484310036940687475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239577 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P12484310036940687475

namespace A014832

/-- `∑[A239577(2*n)]` -/
def P12484310036940687475.Spec : Prop :=
  ∀ n, P12484310036940687475.a n = A014832 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12484310036940687475.correct : P12484310036940687475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014832] [A014832.P12484310036940687475.f1, A014832.P12484310036940687475.a, A014832.P16119270779884186029.a] [A239577, A239577.P14423411176807096057.a]

end A014832

/-! ## A014832.P16214467396961255268

`∑[∑[A000244(n)²]]`
-/

namespace A014832.P16214467396961255268
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P16214467396961255268

namespace A014832

/-- `∑[∑[A000244(n)²]]` -/
def P16214467396961255268.Spec : Prop :=
  ∀ n, P16214467396961255268.a n = A014832 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16214467396961255268.correct : P16214467396961255268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014832] [A014832.P16214467396961255268.f2, A014832.P16214467396961255268.f1, A014832.P16214467396961255268.a, A014832.P16119270779884186029.a] [A000244, A000244.P17162167222172810417.a]

end A014832

/-! ## A014832.P4503098539957482483

`∑[∑[A352779(n)²]]`
-/

namespace A014832.P4503098539957482483
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352779 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P4503098539957482483

namespace A014832

/-- `∑[∑[A352779(n)²]]` -/
def P4503098539957482483.Spec : Prop :=
  ∀ n, P4503098539957482483.a n = A014832 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4503098539957482483.correct : P4503098539957482483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014832] [A014832.P4503098539957482483.f2, A014832.P4503098539957482483.f1, A014832.P4503098539957482483.a, A014832.P16119270779884186029.a] [A352779, A352779.P6023694692476343587.a]

end A014832

/-! ## A014832.P2438710953134749426

`∑[∑[A000244(2*n)]]`
-/

namespace A014832.P2438710953134749426
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P2438710953134749426

namespace A014832

/-- `∑[∑[A000244(2*n)]]` -/
def P2438710953134749426.Spec : Prop :=
  ∀ n, P2438710953134749426.a n = A014832 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2438710953134749426.correct : P2438710953134749426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014832] [A014832.P2438710953134749426.f2, A014832.P2438710953134749426.f1, A014832.P2438710953134749426.a, A014832.P16119270779884186029.a] [A000244, A000244.P17162167222172810417.a]

end A014832

/-! ## A014832.P3097674071760554357

`∑[∑[A083423(2*n)]]`
-/

namespace A014832.P3097674071760554357
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083423 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P3097674071760554357

namespace A014832

/-- `∑[∑[A083423(2*n)]]` -/
def P3097674071760554357.Spec : Prop :=
  ∀ n, P3097674071760554357.a n = A014832 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3097674071760554357.correct : P3097674071760554357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014832] [A014832.P3097674071760554357.f2, A014832.P3097674071760554357.f1, A014832.P3097674071760554357.a, A014832.P16119270779884186029.a] [A083423, A083423.P5623227609196984548.a]

end A014832

/-! ## A014832.P10982725531275944994

`∑[∑[A092270(2*n)]]`
-/

namespace A014832.P10982725531275944994
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092270 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014832.P10982725531275944994

namespace A014832

/-- `∑[∑[A092270(2*n)]]` -/
def P10982725531275944994.Spec : Prop :=
  ∀ n, P10982725531275944994.a n = A014832 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10982725531275944994.correct : P10982725531275944994.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014832] [A014832.P10982725531275944994.f2, A014832.P10982725531275944994.f1, A014832.P10982725531275944994.a, A014832.P16119270779884186029.a] [A092270, A092270.P17601386684851033590.a]

end A014832

/-!
# A014833: a(n) = 2^n - n*(n+1)/2.

The programs for A014833, the canonical program `A014833.P4361222254184479498` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014833 has offset 0).

The definition of A014833 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n-n*(n+1)/2` (program `A014833.P10131480639018625507`, by `A014833.P10131480639018625507.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014833.P10131480639018625507

`2^n-n*(n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A014833.P10131480639018625507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) - (n * (n + 1) : ℚ) / 2

end

end A014833.P10131480639018625507

namespace A014833

/-- `2^n-n*(n+1)/2` -/
def P10131480639018625507.Spec : Prop :=
  ∀ n, P10131480639018625507.a n = (A014833 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10131480639018625507.correct : P10131480639018625507.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A014833, Nat.add_sub_cancel, A014833.P10131480639018625507.a, A014833.P4361222254184479498.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A014833, Nat.add_sub_cancel, A014833.P10131480639018625507.a, A014833.P4361222254184479498.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014833

/-! ## A014833.P4361222254184479498

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014833

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P4361222254184479498.Spec : Prop :=
  ∀ n, P4361222254184479498.a n = A014833 n

theorem P4361222254184479498.correct : P4361222254184479498.Spec := by
  intro n
  simp only [A014833]

end A014833

/-! ## A014833.P9196722988682716590

`ogf((1-6x+14x^2-15x^3+7x^4-x^5)/(1-7x+20x^2-30x^3+25x^4-11x^5+2x^6))`
-/

namespace A014833.P9196722988682716590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 14, -15, 7, -1] [1, -7, 20, -30, 25, -11, 2] n

end

end A014833.P9196722988682716590

namespace A014833

/-- `ogf((1-6x+14x^2-15x^3+7x^4-x^5)/(1-7x+20x^2-30x^3+25x^4-11x^5+2x^6))` -/
def P9196722988682716590.Spec : Prop :=
  ∀ n, P9196722988682716590.a n = A014833 n

/-- Found by the tactic `generating_function`. -/
theorem P9196722988682716590.correct : P9196722988682716590.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014833, Nat.add_sub_cancel, A014833.P9196722988682716590.a, A014833.P4361222254184479498.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014833

/-! ## A014833.P3316669643438031524

`-or(-2^n, ∑[n])`
-/

namespace A014833.P3316669643438031524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor (-(2 ^ n : ℤ)) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A014833.P3316669643438031524

namespace A014833

/-- `-or(-2^n, ∑[n])` -/
def P3316669643438031524.Spec : Prop :=
  ∀ n, P3316669643438031524.a n = A014833 n

end A014833

/-! ## A014833.P16203617884778589701

`-xor(-2^n, ∑[n])`
-/

namespace A014833.P16203617884778589701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (-(2 ^ n : ℤ)) ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A014833.P16203617884778589701

namespace A014833

/-- `-xor(-2^n, ∑[n])` -/
def P16203617884778589701.Spec : Prop :=
  ∀ n, P16203617884778589701.a n = A014833 n

end A014833

/-! ## A014833.P28763060589411630

`2^n-C(n+1, 2)`
-/

namespace A014833.P28763060589411630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (Nat.choose (n + 1) 2 : ℤ)

end

end A014833.P28763060589411630

namespace A014833

/-- `2^n-C(n+1, 2)` -/
def P28763060589411630.Spec : Prop :=
  ∀ n, P28763060589411630.a n = A014833 n

/-- Found by the tactic `keepers_merged`. -/
theorem P28763060589411630.correct : P28763060589411630.Spec := by
  sequence_tactic Tactics.keepers_merged [A014833] [A014833.P28763060589411630.a, A014833.P4361222254184479498.a] []

end A014833

/-! ## A014833.P9859619325809248654

`2^n-C(n, 2)-n`
-/

namespace A014833.P9859619325809248654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (Nat.choose n 2 : ℤ) - (n : ℤ)

end

end A014833.P9859619325809248654

namespace A014833

/-- `2^n-C(n, 2)-n` -/
def P9859619325809248654.Spec : Prop :=
  ∀ n, P9859619325809248654.a n = A014833 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9859619325809248654.correct : P9859619325809248654.Spec := by
  sequence_tactic Tactics.keepers_merged [A014833] [A014833.P9859619325809248654.a, A014833.P4361222254184479498.a] []

end A014833

/-! ## A014833.P7464124711474542266

`∑[Δ[2*a(n-1)]-n]` with `a(0)=0, a(1)=1`
-/

namespace A014833.P7464124711474542266
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014833.P7464124711474542266

namespace A014833

/-- `∑[Δ[2*a(n-1)]-n]` -/
def P7464124711474542266.Spec : Prop :=
  ∀ n, P7464124711474542266.a n = A014833 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7464124711474542266.correct : P7464124711474542266.Spec := by
  sequence_tactic Tactics.keepers_merged [A014833] [A014833.P7464124711474542266.f2, A014833.P7464124711474542266.f1, A014833.P7464124711474542266.a, A014833.P4361222254184479498.a] []

end A014833

/-! ## A014833.P2456275823999687345

`∑[2*a(n-1)]-∑[n]` with `a(0)=1, a(1)=1`
-/

namespace A014833.P2456275823999687345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * f1 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A014833.P2456275823999687345

namespace A014833

/-- `∑[2*a(n-1)]-∑[n]` -/
def P2456275823999687345.Spec : Prop :=
  ∀ n, P2456275823999687345.a n = A014833 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2456275823999687345.correct : P2456275823999687345.Spec := by
  sequence_tactic Tactics.keepers_merged [A014833] [A014833.P2456275823999687345.f1, A014833.P2456275823999687345.f2, A014833.P2456275823999687345.a, A014833.P4361222254184479498.a] []

end A014833

/-! ## A014833.P14423746707837664635

`a(n-1)+2^(n-1)-n` with `a(0)=1`
-/

namespace A014833.P14423746707837664635
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (n : ℚ)

end

end A014833.P14423746707837664635

namespace A014833

/-- `a(n-1)+2^(n-1)-n` -/
def P14423746707837664635.Spec : Prop :=
  ∀ n, P14423746707837664635.a n = (A014833 n : ℚ)

end A014833

/-! ## A014833.P67489051776077462

`∑[a(n-1)-2+a(n-1)+n]` with `a(0)=1, a(1)=0`
-/

namespace A014833.P67489051776077462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) - 2 + (f1 (n - 1) + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014833.P67489051776077462

namespace A014833

/-- `∑[a(n-1)-2+a(n-1)+n]` -/
def P67489051776077462.Spec : Prop :=
  ∀ n, P67489051776077462.a n = A014833 n

/-- Found by the tactic `keepers_merged`. -/
theorem P67489051776077462.correct : P67489051776077462.Spec := by
  sequence_tactic Tactics.keepers_merged [A014833] [A014833.P67489051776077462.f1, A014833.P67489051776077462.a, A014833.P4361222254184479498.a] []

end A014833

/-! ## A014833.P17499609443736075861

`∑[a(n-1)-(2-a(n-1)-n)]` with `a(0)=1, a(1)=0`
-/

namespace A014833.P17499609443736075861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) - (2 - f1 (n - 1) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014833.P17499609443736075861

namespace A014833

/-- `∑[a(n-1)-(2-a(n-1)-n)]` -/
def P17499609443736075861.Spec : Prop :=
  ∀ n, P17499609443736075861.a n = A014833 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17499609443736075861.correct : P17499609443736075861.Spec := by
  sequence_tactic Tactics.keepers_merged [A014833] [A014833.P17499609443736075861.f1, A014833.P17499609443736075861.a, A014833.P4361222254184479498.a] []

end A014833

/-! ## A014833.P420947784960137186

`∑[A011782(n)-n]`
-/

namespace A014833.P420947784960137186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014833.P420947784960137186

namespace A014833

/-- `∑[A011782(n)-n]` -/
def P420947784960137186.Spec : Prop :=
  ∀ n, P420947784960137186.a n = A014833 n

end A014833

/-! ## A014833.P11757172197883133031

`abs(∑[n]-A000079(n))`
-/

namespace A014833.P11757172197883133031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A000079 n|

end

end A014833.P11757172197883133031

namespace A014833

/-- `abs(∑[n]-A000079(n))` -/
def P11757172197883133031.Spec : Prop :=
  ∀ n, P11757172197883133031.a n = A014833 n

end A014833

/-! ## A014833.P11746647626484213783

`∑[abs(A123344(n))-n]`
-/

namespace A014833.P11746647626484213783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A123344 n| - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014833.P11746647626484213783

namespace A014833

/-- `∑[abs(A123344(n))-n]` -/
def P11746647626484213783.Spec : Prop :=
  ∀ n, P11746647626484213783.a n = A014833 n

end A014833

/-! ## A014833.P13598224845377846376

`abs(∑[n]-A186949(n))`
-/

namespace A014833.P13598224845377846376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A186949 n|

end

end A014833.P13598224845377846376

namespace A014833

/-- `abs(∑[n]-A186949(n))` -/
def P13598224845377846376.Spec : Prop :=
  ∀ n, P13598224845377846376.a n = A014833 n

end A014833

/-! ## A014833.P12241963779471312250

`∑[∑[A034008(n)]-n]`
-/

namespace A014833.P12241963779471312250
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014833.P12241963779471312250

namespace A014833

/-- `∑[∑[A034008(n)]-n]` -/
def P12241963779471312250.Spec : Prop :=
  ∀ n, P12241963779471312250.a n = A014833 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12241963779471312250.correct : P12241963779471312250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014833] [A014833.P12241963779471312250.f2, A014833.P12241963779471312250.f1, A014833.P12241963779471312250.a, A014833.P4361222254184479498.a] [A034008, A034008.P3865077651518371232.a]

end A014833

/-! ## A014833.P11424616091932064472

`∑[Δ[A056469(n)]-n]`
-/

namespace A014833.P11424616091932064472
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056469 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014833.P11424616091932064472

namespace A014833

/-- `∑[Δ[A056469(n)]-n]` -/
def P11424616091932064472.Spec : Prop :=
  ∀ n, P11424616091932064472.a n = A014833 n

end A014833

/-! ## A014833.P18275278508667896960

`∑[Δ[A131577(n)]-n]`
-/

namespace A014833.P18275278508667896960
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014833.P18275278508667896960

namespace A014833

/-- `∑[Δ[A131577(n)]-n]` -/
def P18275278508667896960.Spec : Prop :=
  ∀ n, P18275278508667896960.a n = A014833 n

end A014833

/-! ## A014833.P14831316060926236168

`abs(A000217(n)-2^n)`
-/

namespace A014833.P14831316060926236168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000217 n - (2 ^ n : ℤ)|

end

end A014833.P14831316060926236168

namespace A014833

/-- `abs(A000217(n)-2^n)` -/
def P14831316060926236168.Spec : Prop :=
  ∀ n, P14831316060926236168.a n = A014833 n

end A014833

/-!
# A014834: Inverse of 825th cyclotomic polynomial.

The programs for A014834, there is no canonical definition to state claims against.
-/

/-! ## A014834.P7910464246504364344

`A014504(A340615(n))`
-/

namespace A014834.P7910464246504364344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014504 (A340615 n).toNat

end

end A014834.P7910464246504364344

/-! ## A014834.P11579923358550183265

`A014019(n)*A015659(n)`
-/

namespace A014834.P11579923358550183265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014019 n * A015659 n

end

end A014834.P11579923358550183265

/-! ## A014834.P11350355490259776884

`A015494(A187318(n))`
-/

namespace A014834.P11350355490259776884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015494 (A187318 n).toNat

end

end A014834.P11350355490259776884

/-! ## A014834.P6539925464278828272

`A015659(n)*A016379(n)`
-/

namespace A014834.P6539925464278828272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015659 n * A016379 n

end

end A014834.P6539925464278828272

/-!
# A014835: Inverse of 826th cyclotomic polynomial.

The programs for A014835, there is no canonical definition to state claims against.
-/

/-! ## A014835.P15623744135311418589

`A014422(n)*A033999(n)`
-/

namespace A014835.P15623744135311418589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014422 n * A033999 n

end

end A014835.P15623744135311418589

/-!
# A014836: Sum modulo n of all the digits of n in every base from 2 to n-1.

The programs for A014836, there is no canonical definition to state claims against.
-/

/-! ## A014836.P6502815487006330386

`A014837(n+3)%(n+3)`
-/

namespace A014836.P6502815487006330386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014837 (n + 3)) (n + 3 : ℤ)

end

end A014836.P6502815487006330386

/-! ## A014836.P7148228186045962434

`(A014842(n+3)+A014841(n+3))%(n+3)`
-/

namespace A014836.P7148228186045962434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014842 (n + 3) + A014841 (n + 3)) (n + 3 : ℤ)

end

end A014836.P7148228186045962434

/-! ## A014836.P1383881367946489837

`(A043306(3+n)-1)%(n+3)`
-/

namespace A014836.P1383881367946489837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A043306 (3 + n) - 1) (n + 3 : ℤ)

end

end A014836.P1383881367946489837

/-! ## A014836.P13395675342391140038

`(A131383(n+3)-1)%(n+3)`
-/

namespace A014836.P13395675342391140038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A131383 (n + 3) - 1) (n + 3 : ℤ)

end

end A014836.P13395675342391140038

/-! ## A014836.P16807419030502509347

`(A233583(n+3)+A043306(n+3))%A233583(n+4)`
-/

namespace A014836.P16807419030502509347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A233583 (n + 3) + A043306 (n + 3)) (A233583 (n + 4))

end

end A014836.P16807419030502509347

/-! ## A014836.P15528173899919677235

`(A233583(n+3)+A131383(n+3))%A233583(n+4)`
-/

namespace A014836.P15528173899919677235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A233583 (n + 3) + A131383 (n + 3)) (A233583 (n + 4))

end

end A014836.P15528173899919677235

/-! ## A014836.P12256628372019942423

`A233583(A131383(n+3))%(n+3)`
-/

namespace A014836.P12256628372019942423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A233583 (A131383 (n + 3)).toNat) (n + 3 : ℤ)

end

end A014836.P12256628372019942423

/-!
# A014837: Sum of all the digits of n in every base from 2 to n-1.

The programs for A014837, there is no canonical definition to state claims against.
-/

/-! ## A014837.P13112156625084257931

`A043306(n+3)-1`
-/

namespace A014837.P13112156625084257931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043306 (n + 3) - 1

end

end A014837.P13112156625084257931

/-! ## A014837.P7752058997547833156

`A014842(3+n)+A014841(n+3)`
-/

namespace A014837.P7752058997547833156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014842 (3 + n) + A014841 (n + 3)

end

end A014837.P7752058997547833156

/-! ## A014837.P10744149272420664331

`∑[-Δ[-A043306(2+n)]]`
-/

namespace A014837.P10744149272420664331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A043306 (2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014837.P10744149272420664331

/-! ## A014837.P4973904868373193182

`∑[Δ[A043306(n+2)]%A005101(n+1)]`
-/

namespace A014837.P4973904868373193182
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043306 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A005101 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014837.P4973904868373193182

/-! ## A014837.P7890490451936963754

`A131383(3+n)-(n+4)`
-/

namespace A014837.P7890490451936963754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131383 (3 + n) - (n + 4 : ℤ)

end

end A014837.P7890490451936963754

/-! ## A014837.P2369774792311013222

`A023443(A043306(n+3))`
-/

namespace A014837.P2369774792311013222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A043306 (n + 3)).toNat

end

end A014837.P2369774792311013222

/-!
# A014841: Sum modulo the base of all the digits of n in every base from 2 to n-1.

The programs for A014841, there is no canonical definition to state claims against.
-/

/-! ## A014841.P17950073194405906328

`A014837(n+3)-A014842(n+3)`
-/

namespace A014841.P17950073194405906328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014837 (n + 3) - A014842 (n + 3)

end

end A014841.P17950073194405906328

/-! ## A014841.P1049631765552176615

`A043306(n+3)-(A014842(n+3)+1)`
-/

namespace A014841.P1049631765552176615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043306 (n + 3) - (A014842 (n + 3) + 1)

end

end A014841.P1049631765552176615

/-! ## A014841.P2745274430191274143

`A131383(n+3)-(n+4)-A014842(n+3)`
-/

namespace A014841.P2745274430191274143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131383 (n + 3) - (n + 4 : ℤ) - A014842 (n + 3)

end

end A014841.P2745274430191274143

/-! ## A014841.P12050374600982062463

`A023443(A043306(n+3))-A014842(n+3)`
-/

namespace A014841.P12050374600982062463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A043306 (n + 3)).toNat - A014842 (n + 3)

end

end A014841.P12050374600982062463

/-!
# A014842: Difference between A014837 and A014841.

The programs for A014842, there is no canonical definition to state claims against.
-/

/-! ## A014842.P12907766792286568327

`A014837(n+3)-A014841(n+3)`
-/

namespace A014842.P12907766792286568327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014837 (n + 3) - A014841 (n + 3)

end

end A014842.P12907766792286568327

/-! ## A014842.P1440356107089472050

`A043306(n+3)-(A014841(n+3)+1)`
-/

namespace A014842.P1440356107089472050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043306 (n + 3) - (A014841 (n + 3) + 1)

end

end A014842.P1440356107089472050

/-! ## A014842.P15737539321135251995

`A131383(n+3)-(n+4)-A014841(n+3)`
-/

namespace A014842.P15737539321135251995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131383 (n + 3) - (n + 4 : ℤ) - A014841 (n + 3)

end

end A014842.P15737539321135251995

/-! ## A014842.P15794237893035263120

`A023443(A043306(n+3))-A014841(n+3)`
-/

namespace A014842.P15794237893035263120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A043306 (n + 3)).toNat - A014841 (n + 3)

end

end A014842.P15794237893035263120

/-!
# A014844: a(n) = 2^n - n*(n-1)/2.

The programs for A014844, the canonical program `A014844.P9751159147757894953` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014844 has offset 0).

The definition of A014844 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n-n*(n-1)/2` (program `A014844.P3478116556774223249`, by `A014844.P3478116556774223249.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014844.P9751159147757894953

`2^n-C(n, 2)`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014844

/-- `2^n-C(n, 2)` -/
def P9751159147757894953.Spec : Prop :=
  ∀ n, P9751159147757894953.a n = A014844 n

theorem P9751159147757894953.correct : P9751159147757894953.Spec := by
  intro n
  simp only [A014844]

end A014844

/-! ## A014844.P3478116556774223249

`2^n-n*(n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A014844.P3478116556774223249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) - ((n : ℤ) * ((n : ℤ) - 1) : ℚ) / 2

end

end A014844.P3478116556774223249

namespace A014844

/-- `2^n-n*(n-1)/2` -/
def P3478116556774223249.Spec : Prop :=
  ∀ n, P3478116556774223249.a n = (A014844 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3478116556774223249.correct : P3478116556774223249.Spec := by
  intro n
  simp only [A014844, Nat.add_sub_cancel, A014844.P3478116556774223249.a, A014844.P9751159147757894953.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A014844

/-! ## A014844.P5017525045244518186

`ogf((1-3x+2x^2+x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A014844.P5017525045244518186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 2, 1] [1, -5, 9, -7, 2] n

end

end A014844.P5017525045244518186

namespace A014844

/-- `ogf((1-3x+2x^2+x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P5017525045244518186.Spec : Prop :=
  ∀ n, P5017525045244518186.a n = A014844 n

/-- Found by the tactic `generating_function`. -/
theorem P5017525045244518186.correct : P5017525045244518186.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014844, Nat.add_sub_cancel, A014844.P5017525045244518186.a, A014844.P9751159147757894953.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A014844

/-! ## A014844.P1880512398836751585

`∑[∑[1+2*a(n-1)]]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A014844.P1880512398836751585
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  1 + 2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P1880512398836751585

namespace A014844

/-- `∑[∑[1+2*a(n-1)]]` -/
def P1880512398836751585.Spec : Prop :=
  ∀ n, (P1880512398836751585.a n : ℤ) = A014844 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1880512398836751585.correct : P1880512398836751585.Spec := by
  sequence_tactic Tactics.keepers_merged [A014844] [A014844.P1880512398836751585.f2, A014844.P1880512398836751585.f1, A014844.P1880512398836751585.a, A014844.P9751159147757894953.a] []

end A014844

/-! ## A014844.P5723347833469633229

`∑[∑[lcm(2, a(n-1))+1]]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A014844.P5723347833469633229
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  Nat.lcm 2 (f2 (n - 1)) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P5723347833469633229

namespace A014844

/-- `∑[∑[lcm(2, a(n-1))+1]]` -/
def P5723347833469633229.Spec : Prop :=
  ∀ n, (P5723347833469633229.a n : ℤ) = A014844 n

end A014844

/-! ## A014844.P15291233662129210176

`∑[∑[or(1, 2*a(n-1))]]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A014844.P15291233662129210176
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  Nat.lor 1 (2 * f2 (n - 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P15291233662129210176

namespace A014844

/-- `∑[∑[or(1, 2*a(n-1))]]` -/
def P15291233662129210176.Spec : Prop :=
  ∀ n, (P15291233662129210176.a n : ℤ) = A014844 n

end A014844

/-! ## A014844.P3875894417873731307

`∑[∑[xor(1, 2*a(n-1))]]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A014844.P3875894417873731307
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  Nat.xor 1 (2 * f2 (n - 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P3875894417873731307

namespace A014844

/-- `∑[∑[xor(1, 2*a(n-1))]]` -/
def P3875894417873731307.Spec : Prop :=
  ∀ n, (P3875894417873731307.a n : ℤ) = A014844 n

end A014844

/-! ## A014844.P5875326457539841761

`∑[2*a(n-1)-(3-n)]` with `a(0)=1, a(1)=1`
-/

namespace A014844.P5875326457539841761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  2 * f1 (n - 1) - (3 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P5875326457539841761

namespace A014844

/-- `∑[2*a(n-1)-(3-n)]` -/
def P5875326457539841761.Spec : Prop :=
  ∀ n, P5875326457539841761.a n = A014844 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5875326457539841761.correct : P5875326457539841761.Spec := by
  sequence_tactic Tactics.keepers_merged [A014844] [A014844.P5875326457539841761.f1, A014844.P5875326457539841761.a, A014844.P9751159147757894953.a] []

end A014844

/-! ## A014844.P1859726595583931974

`a(n-1)+2^(n-1)-(n-1)` with `a(0)=1`
-/

namespace A014844.P1859726595583931974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - ((n : ℤ) - 1 : ℚ)

end

end A014844.P1859726595583931974

namespace A014844

/-- `a(n-1)+2^(n-1)-(n-1)` -/
def P1859726595583931974.Spec : Prop :=
  ∀ n, P1859726595583931974.a n = (A014844 n : ℚ)

end A014844

/-! ## A014844.P15684363047004978935

`∑[∑[a(n-1)+a(n-1)+1]]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A014844.P15684363047004978935
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P15684363047004978935

namespace A014844

/-- `∑[∑[a(n-1)+a(n-1)+1]]` -/
def P15684363047004978935.Spec : Prop :=
  ∀ n, (P15684363047004978935.a n : ℤ) = A014844 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15684363047004978935.correct : P15684363047004978935.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014844] [A014844.P15684363047004978935.f2, A014844.P15684363047004978935.f1, A014844.P15684363047004978935.a, A014844.P9751159147757894953.a] []

end A014844

/-! ## A014844.P8017006956830694322

`∑[a(n-1)-(3-a(n-1)-n)]` with `a(0)=1, a(1)=1`
-/

namespace A014844.P8017006956830694322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) - (3 - f1 (n - 1) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P8017006956830694322

namespace A014844

/-- `∑[a(n-1)-(3-a(n-1)-n)]` -/
def P8017006956830694322.Spec : Prop :=
  ∀ n, P8017006956830694322.a n = A014844 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8017006956830694322.correct : P8017006956830694322.Spec := by
  sequence_tactic Tactics.keepers_merged [A014844] [A014844.P8017006956830694322.f1, A014844.P8017006956830694322.a, A014844.P9751159147757894953.a] []

end A014844

/-! ## A014844.P10089429975566905581

`∑[A094373(n)-n]`
-/

namespace A014844.P10089429975566905581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094373 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P10089429975566905581

namespace A014844

/-- `∑[A094373(n)-n]` -/
def P10089429975566905581.Spec : Prop :=
  ∀ n, P10089429975566905581.a n = A014844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10089429975566905581.correct : P10089429975566905581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014844] [A014844.P10089429975566905581.f1, A014844.P10089429975566905581.a, A014844.P9751159147757894953.a] [A094373, A094373.P16878444854315470639.a]

end A014844

/-! ## A014844.P6117503482126090607

`∑[A000325(abs(1-n))]`
-/

namespace A014844.P6117503482126090607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000325 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P6117503482126090607

namespace A014844

/-- `∑[A000325(abs(1-n))]` -/
def P6117503482126090607.Spec : Prop :=
  ∀ n, P6117503482126090607.a n = A014844 n

end A014844

/-! ## A014844.P16467163781624663416

`∑[abs(A248155(n))-n]`
-/

namespace A014844.P16467163781624663416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A248155 n| - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P16467163781624663416

namespace A014844

/-- `∑[abs(A248155(n))-n]` -/
def P16467163781624663416.Spec : Prop :=
  ∀ n, P16467163781624663416.a n = A014844 n

end A014844

/-! ## A014844.P6250282946469661401

`∑[A056469(n)-(n+1)]`
-/

namespace A014844.P6250282946469661401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056469 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P6250282946469661401

namespace A014844

/-- `∑[A056469(n)-(n+1)]` -/
def P6250282946469661401.Spec : Prop :=
  ∀ n, P6250282946469661401.a n = A014844 n

end A014844

/-! ## A014844.P1014319875211575764

`∑[A131577(n)+1-n]`
-/

namespace A014844.P1014319875211575764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + (1 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P1014319875211575764

namespace A014844

/-- `∑[A131577(n)+1-n]` -/
def P1014319875211575764.Spec : Prop :=
  ∀ n, P1014319875211575764.a n = A014844 n

end A014844

/-! ## A014844.P5608922678550842069

`∑[A228693(2*n)-n]`
-/

namespace A014844.P5608922678550842069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228693 (2 * n) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P5608922678550842069

namespace A014844

/-- `∑[A228693(2*n)-n]` -/
def P5608922678550842069.Spec : Prop :=
  ∀ n, P5608922678550842069.a n = A014844 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5608922678550842069.correct : P5608922678550842069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014844] [A014844.P5608922678550842069.f1, A014844.P5608922678550842069.a, A014844.P9751159147757894953.a] [A228693, A228693.P17030381401072709166.a]

end A014844

/-! ## A014844.P7887974054975805909

`∑[A133140(n)/2-n]`
-/

namespace A014844.P7887974054975805909
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133140 n : ℚ) / 2 - (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P7887974054975805909

namespace A014844

/-- `∑[A133140(n)/2-n]` -/
def P7887974054975805909.Spec : Prop :=
  ∀ n, P7887974054975805909.a n = (A014844 n : ℚ)

end A014844

/-! ## A014844.P15162419833094042946

`∑[A323227(n+1)-(2*n+1)]`
-/

namespace A014844.P15162419833094042946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323227 (n + 1) - (2 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014844.P15162419833094042946

namespace A014844

/-- `∑[A323227(n+1)-(2*n+1)]` -/
def P15162419833094042946.Spec : Prop :=
  ∀ n, P15162419833094042946.a n = A014844 n

end A014844

/-! ## A014844.P13773045483545978454

`(∑[A132824(n)]+1)/2`
-/

namespace A014844.P13773045483545978454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132824 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A014844.P13773045483545978454

namespace A014844

/-- `(∑[A132824(n)]+1)/2` -/
def P13773045483545978454.Spec : Prop :=
  ∀ n, P13773045483545978454.a n = (A014844 n : ℚ)

end A014844

/-!
# A014845: Inverse of 836th cyclotomic polynomial.

The programs for A014845, there is no canonical definition to state claims against.
-/

/-! ## A014845.P11499446885377321885

`A015681(A022998(n))`
-/

namespace A014845.P11499446885377321885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015681 (A022998 n).toNat

end

end A014845.P11499446885377321885

/-! ## A014845.P16656745590610641379

`A015681(2*n)`
-/

namespace A014845.P16656745590610641379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015681 (2 * n)

end

end A014845.P16656745590610641379

/-!
# A014846: a(n) = 2^(n-1) - n*(n+1)/2.

The programs for A014846, the canonical program `A014846.P11792114727721091064` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014846 has offset 1).

The definition of A014846 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A014846.anchor (n : ℕ) : (A014846 (n + 1) : ℚ) = (2 ^ n : ℚ) - ((n + 1) * (n + 2) : ℚ) / 2` in `Proof.A014.A014846`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014846.P11792114727721091064

`2^n-(n+1)*(n+2)/2`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014846

/-- `2^n-(n+1)*(n+2)/2` -/
def P11792114727721091064.Spec : Prop :=
  ∀ n, P11792114727721091064.a n = (A014846 (n + 1) : ℚ)

end A014846

/-! ## A014846.P15882458941320280151

`ogf((-x+3x^2-x^3)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A014846.P15882458941320280151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 3, -1] [1, -5, 9, -7, 2] n

end

end A014846.P15882458941320280151

namespace A014846

/-- `ogf((-x+3x^2-x^3)/(1-5x+9x^2-7x^3+2x^4))` -/
def P15882458941320280151.Spec : Prop :=
  ∀ n, P15882458941320280151.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P11157251351334078899

`5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=-1, a(2)=-2, a(3)=-2`
-/

namespace A014846.P11157251351334078899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -1, -2, -2] fun n a =>
  5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)

end

end A014846.P11157251351334078899

namespace A014846

/-- `5*a(n-1)-9*a(n-2)+7*a(n-3)-2*a(n-4)` -/
def P11157251351334078899.Spec : Prop :=
  ∀ n, P11157251351334078899.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P15778857378866911768

`∑[xor(n, -1)]+2^n`
-/

namespace A014846.P15778857378866911768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 ^ n : ℤ)

end

end A014846.P15778857378866911768

namespace A014846

/-- `∑[xor(n, -1)]+2^n` -/
def P15778857378866911768.Spec : Prop :=
  ∀ n, P15778857378866911768.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P2918930292594071970

`2^n-C(n+2, 2)`
-/

namespace A014846.P2918930292594071970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - (Nat.choose (n + 2) 2 : ℤ)

end

end A014846.P2918930292594071970

namespace A014846

/-- `2^n-C(n+2, 2)` -/
def P2918930292594071970.Spec : Prop :=
  ∀ n, P2918930292594071970.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P8552879825703715319

`∑[n-1]+2*a(n-1)` with `a(0)=0`
-/

namespace A014846.P8552879825703715319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A014846.P8552879825703715319

namespace A014846

/-- `∑[n-1]+2*a(n-1)` -/
def P8552879825703715319.Spec : Prop :=
  ∀ n, P8552879825703715319.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P15257496841923875131

`2*a(n-1)-∑[1-n]` with `a(0)=0`
-/

namespace A014846.P15257496841923875131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * a (n - 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P15257496841923875131

namespace A014846

/-- `2*a(n-1)-∑[1-n]` -/
def P15257496841923875131.Spec : Prop :=
  ∀ n, P15257496841923875131.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P11749319178858215189

`a(n-1)+2^(n-1)-(n+1)` with `a(0)=0`
-/

namespace A014846.P11749319178858215189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (n + 1 : ℚ)

end

end A014846.P11749319178858215189

namespace A014846

/-- `a(n-1)+2^(n-1)-(n+1)` -/
def P11749319178858215189.Spec : Prop :=
  ∀ n, P11749319178858215189.a n = (A014846 (n + 1) : ℚ)

end A014846

/-! ## A014846.P6963595590353258108

`floor(a(n-1)+∑[n-1]+a(n-1))` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A014846.P6963595590353258108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A014846.P6963595590353258108

namespace A014846

/-- `floor(a(n-1)+∑[n-1]+a(n-1))` -/
def P6963595590353258108.Spec : Prop :=
  ∀ n, P6963595590353258108.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P16845262660560020201

`∑[∑[a(n-1)+a(n-1)+1]]` with `a(0)=0, a(1)=-1, a(2)=0`
-/

namespace A014846.P16845262660560020201
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 0] fun n f2 =>
  f2 (n - 1) + (f2 (n - 1) + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P16845262660560020201

namespace A014846

/-- `∑[∑[a(n-1)+a(n-1)+1]]` -/
def P16845262660560020201.Spec : Prop :=
  ∀ n, P16845262660560020201.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P5114474835637058357

`∑[n-(1-a(n-1)-a(n-1))]` with `a(0)=0, a(1)=-1`
-/

namespace A014846.P5114474835637058357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -1] fun n f1 =>
  (n : ℤ) - (1 - f1 (n - 1) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P5114474835637058357

namespace A014846

/-- `∑[n-(1-a(n-1)-a(n-1))]` -/
def P5114474835637058357.Spec : Prop :=
  ∀ n, P5114474835637058357.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P5329046364088509335

`∑[∑[A034008(n)-1]]`
-/

namespace A014846.P5329046364088509335
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 n - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P5329046364088509335

namespace A014846

/-- `∑[∑[A034008(n)-1]]` -/
def P5329046364088509335.Spec : Prop :=
  ∀ n, P5329046364088509335.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P17500833257462131272

`∑[A011782(n)-(n+1)]`
-/

namespace A014846.P17500833257462131272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P17500833257462131272

namespace A014846

/-- `∑[A011782(n)-(n+1)]` -/
def P17500833257462131272.Spec : Prop :=
  ∀ n, P17500833257462131272.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P12954114336005994394

`∑[1-(A122958(n)+n)]`
-/

namespace A014846.P12954114336005994394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A122958 n + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P12954114336005994394

namespace A014846

/-- `∑[1-(A122958(n)+n)]` -/
def P12954114336005994394.Spec : Prop :=
  ∀ n, P12954114336005994394.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P4943934572459570319

`∑[A116601(2*n)-n]`
-/

namespace A014846.P4943934572459570319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116601 (2 * n) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P4943934572459570319

namespace A014846

/-- `∑[A116601(2*n)-n]` -/
def P4943934572459570319.Spec : Prop :=
  ∀ n, P4943934572459570319.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P11822607444799538464

`∑[Δ[A131577(n)]-(n+1)]`
-/

namespace A014846.P11822607444799538464
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P11822607444799538464

namespace A014846

/-- `∑[Δ[A131577(n)]-(n+1)]` -/
def P11822607444799538464.Spec : Prop :=
  ∀ n, P11822607444799538464.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P4496390777319215366

`∑[A166444(n+1)-(n+1)]`
-/

namespace A014846.P4496390777319215366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P4496390777319215366

namespace A014846

/-- `∑[A166444(n+1)-(n+1)]` -/
def P4496390777319215366.Spec : Prop :=
  ∀ n, P4496390777319215366.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P6149734116997125651

`-(A000217(n)+n-2^n+1)`
-/

namespace A014846.P6149734116997125651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A000217 n + (n : ℤ) - (2 ^ n : ℤ) + 1)

end

end A014846.P6149734116997125651

namespace A014846

/-- `-(A000217(n)+n-2^n+1)` -/
def P6149734116997125651.Spec : Prop :=
  ∀ n, P6149734116997125651.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P160545030663154678

`∑[A000225(n)-n-A131577(n)]`
-/

namespace A014846.P160545030663154678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n - (n : ℤ) - A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P160545030663154678

namespace A014846

/-- `∑[A000225(n)-n-A131577(n)]` -/
def P160545030663154678.Spec : Prop :=
  ∀ n, P160545030663154678.a n = A014846 (n + 1)

end A014846

/-! ## A014846.P14973097885318533193

`∑[∑[A011782(n)-1]-A131577(n)]`
-/

namespace A014846.P14973097885318533193
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A131577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014846.P14973097885318533193

namespace A014846

/-- `∑[∑[A011782(n)-1]-A131577(n)]` -/
def P14973097885318533193.Spec : Prop :=
  ∀ n, P14973097885318533193.a n = A014846 (n + 1)

end A014846

/-!
# A014847: Numbers k such that k-th Catalan number C(2k,k)/(k+1) is divisible by k.

The programs for A014847, there is no canonical definition to state claims against.
-/

/-! ## A014847.P17301215001897005677

`A004782(n+1)-1`
-/

namespace A014847.P17301215001897005677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004782 (n + 1) - 1

end

end A014847.P17301215001897005677

/-! ## A014847.P5587001748503685802

`A048618(n+1)/2`
-/

namespace A014847.P5587001748503685802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048618 (n + 1) : ℚ) / 2

end

end A014847.P5587001748503685802

/-! ## A014847.P5621900615484220084

`A103391(A048618(n+1)+2)-2`
-/

namespace A014847.P5621900615484220084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (A048618 (n + 1) + 2).toNat - 2

end

end A014847.P5621900615484220084

/-! ## A014847.P12257421861847528204

`eq[1, A093527(n)]+1`
-/

namespace A014847.P12257421861847528204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093527 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A014847.P12257421861847528204

/-! ## A014847.P14150606256109478599

`record[A071416(1+n)]`
-/

namespace A014847.P14150606256109478599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071416 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014847.P14150606256109478599

/-! ## A014847.P1407290663852276994

`record[gcd(n, A053214(n))]`
-/

namespace A014847.P1407290663852276994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A053214 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014847.P1407290663852276994

/-! ## A014847.P3276640609288721007

`eq[0, A059288(n+1)]+1`
-/

namespace A014847.P3276640609288721007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059288 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A014847.P3276640609288721007

/-! ## A014847.P6558531426771968785

`eq[1, A059289(n+1)]+1`
-/

namespace A014847.P6558531426771968785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059289 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A014847.P6558531426771968785

/-! ## A014847.P2752506344529885511

`record[gcd(A000027(n+1), A059288(n+1))]`
-/

namespace A014847.P2752506344529885511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A059288 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014847.P2752506344529885511

/-! ## A014847.P8741998517606546754

`record[(n+1)/A121943(A059288(n+1)+1)]`
-/

namespace A014847.P8741998517606546754
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A121943 (A059288 (n + 1) + 1).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014847.P8741998517606546754

/-! ## A014847.P1473333460911153771

`A023443(A004782(n+1))`
-/

namespace A014847.P1473333460911153771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A004782 (n + 1)).toNat

end

end A014847.P1473333460911153771

/-! ## A014847.P4252565483498955677

`A001281(A048618(n+1))`
-/

namespace A014847.P4252565483498955677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A048618 (n + 1)).toNat

end

end A014847.P4252565483498955677

/-! ## A014847.P805256201032389667

`A123108(A048618(n+1)+1)`
-/

namespace A014847.P805256201032389667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A048618 (n + 1) + 1).toNat

end

end A014847.P805256201032389667

/-! ## A014847.P15082271499279359750

`A000463(A048618(n+1)-1)`
-/

namespace A014847.P15082271499279359750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A048618 (n + 1) - 1).toNat

end

end A014847.P15082271499279359750

/-! ## A014847.P8171720369878410196

`A008619(A048618(n+1)-1)`
-/

namespace A014847.P8171720369878410196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A048618 (n + 1) - 1).toNat

end

end A014847.P8171720369878410196

/-! ## A014847.P579338211541033868

`A246277(A048618(n+1)+2)-1`
-/

namespace A014847.P579338211541033868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246277 (A048618 (n + 1) + 2).toNat - 1

end

end A014847.P579338211541033868

/-! ## A014847.P7891046148730868378

`fp[A235037(n+1)]+1`
-/

namespace A014847.P7891046148730868378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235037 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A014847.P7891046148730868378

/-!
# A014848: a(n) = n^2 - floor( n/2 ).

The programs for A014848, the canonical program `A014848.P13929426272128160422` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014848 has offset 0).

The definition of A014848 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²-floor(n/2)` (program `A014848.P13929426272128160422`, by `A014848.P13929426272128160422.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014848.P13929426272128160422

`n²-floor(n/2)`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014848

/-- `n²-floor(n/2)` -/
def P13929426272128160422.Spec : Prop :=
  ∀ n, P13929426272128160422.a n = A014848 n

theorem P13929426272128160422.correct : P13929426272128160422.Spec := by
  intro n
  simp only [A014848]

end A014848

/-! ## A014848.P14756846366457226373

`ogf((x+x^2+2x^3)/(1-2x+2x^3-x^4))`
-/

namespace A014848.P14756846366457226373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 2] [1, -2, 0, 2, -1] n

end

end A014848.P14756846366457226373

namespace A014848

/-- `ogf((x+x^2+2x^3)/(1-2x+2x^3-x^4))` -/
def P14756846366457226373.Spec : Prop :=
  ∀ n, P14756846366457226373.a n = A014848 n

end A014848

/-! ## A014848.P16421620493534724667

`∑[comp[1+or(2, n)]]`
-/

namespace A014848.P16421620493534724667
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.lor 2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P16421620493534724667

namespace A014848

/-- `∑[comp[1+or(2, n)]]` -/
def P16421620493534724667.Spec : Prop :=
  ∀ n, (P16421620493534724667.a n : ℤ) = A014848 n

end A014848

/-! ## A014848.P13385444372966265540

`∑[comp[3+and(-3, n)]]`
-/

namespace A014848.P13385444372966265540
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 + Int.land (-3) (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P13385444372966265540

namespace A014848

/-- `∑[comp[3+and(-3, n)]]` -/
def P13385444372966265540.Spec : Prop :=
  ∀ n, (P13385444372966265540.a n : ℤ) = A014848 n

end A014848

/-! ## A014848.P4140834675026557536

`ceil(C(2*n, 2)/2)`
-/

namespace A014848.P4140834675026557536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (2 * n) 2 : ℚ) / 2⌉

end

end A014848.P4140834675026557536

namespace A014848

/-- `ceil(C(2*n, 2)/2)` -/
def P4140834675026557536.Spec : Prop :=
  ∀ n, P4140834675026557536.a n = A014848 n

end A014848

/-! ## A014848.P11893232397488215878

`round(C(2*n, 2)/2)`
-/

namespace A014848.P11893232397488215878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (2 * n) 2 : ℚ) / 2)

end

end A014848.P11893232397488215878

namespace A014848

/-- `round(C(2*n, 2)/2)` -/
def P11893232397488215878.Spec : Prop :=
  ∀ n, P11893232397488215878.a n = A014848 n

end A014848

/-! ## A014848.P15068218278953115144

`∑[comp[∑[gcd(3, n%2)]]]`
-/

namespace A014848.P15068218278953115144
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 (n % 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P15068218278953115144

namespace A014848

/-- `∑[comp[∑[gcd(3, n%2)]]]` -/
def P15068218278953115144.Spec : Prop :=
  ∀ n, (P15068218278953115144.a n : ℤ) = A014848 n

end A014848

/-! ## A014848.P6158040185022010227

`∑[record[and(n, -and(3, n))]]`
-/

namespace A014848.P6158040185022010227
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(Nat.land 3 n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P6158040185022010227

namespace A014848

/-- `∑[record[and(n, -and(3, n))]]` -/
def P6158040185022010227.Spec : Prop :=
  ∀ n, P6158040185022010227.a n = A014848 n

end A014848

/-! ## A014848.P5106920501064999014

`∑[record[C(n, xor(2, n+1))]]`
-/

namespace A014848.P5106920501064999014
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Nat.xor 2 (n + 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P5106920501064999014

namespace A014848

/-- `∑[record[C(n, xor(2, n+1))]]` -/
def P5106920501064999014.Spec : Prop :=
  ∀ n, (P5106920501064999014.a n : ℤ) = A014848 n

end A014848

/-! ## A014848.P12020019029321034282

`∑[a(n-2)+4]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A014848.P12020019029321034282
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  f1 (n - 2) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P12020019029321034282

namespace A014848

/-- `∑[a(n-2)+4]` -/
def P12020019029321034282.Spec : Prop :=
  ∀ n, (P12020019029321034282.a n : ℤ) = A014848 n

end A014848

/-! ## A014848.P4736720062679109947

`floor((C(2*n, 2)+1)/2)`
-/

namespace A014848.P4736720062679109947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (2 * n) 2 + 1 : ℚ) / 2⌋

end

end A014848.P4736720062679109947

namespace A014848

/-- `floor((C(2*n, 2)+1)/2)` -/
def P4736720062679109947.Spec : Prop :=
  ∀ n, P4736720062679109947.a n = A014848 n

end A014848

/-! ## A014848.P4859461496902507478

`ceil(lcm(n, 1-2*n)/2)`
-/

namespace A014848.P4859461496902507478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.lcm (n : ℤ) (1 - (2 * n : ℤ)) : ℚ) / 2⌉

end

end A014848.P4859461496902507478

namespace A014848

/-- `ceil(lcm(n, 1-2*n)/2)` -/
def P4859461496902507478.Spec : Prop :=
  ∀ n, P4859461496902507478.a n = A014848 n

end A014848

/-! ## A014848.P8511310580135243753

`∑[eq[0, n*and(2, n-1)]]`
-/

namespace A014848.P8511310580135243753
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.land 2 ((n : ℤ) - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P8511310580135243753

namespace A014848

/-- `∑[eq[0, n*and(2, n-1)]]` -/
def P8511310580135243753.Spec : Prop :=
  ∀ n, (P8511310580135243753.a n : ℤ) = A014848 n

end A014848

/-! ## A014848.P1019433217893743919

`∑[lt[xor(n+1, n-1), 3]]`
-/

namespace A014848.P1019433217893743919
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n + 1 : ℤ) ((n : ℤ) - 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P1019433217893743919

namespace A014848

/-- `∑[lt[xor(n+1, n-1), 3]]` -/
def P1019433217893743919.Spec : Prop :=
  ∀ n, (P1019433217893743919.a n : ℤ) = A014848 n

end A014848

/-! ## A014848.P7573294294006722423

`∑[comp[∑[3^((n+1)%2)]]]`
-/

namespace A014848.P7573294294006722423
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ ((n + 1) % 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P7573294294006722423

namespace A014848

/-- `∑[comp[∑[3^((n+1)%2)]]]` -/
def P7573294294006722423.Spec : Prop :=
  ∀ n, (P7573294294006722423.a n : ℤ) = A014848 n

end A014848

/-! ## A014848.P8453142085763756299

`∑[comp[∑[3-2*and(1, n)]]]`
-/

namespace A014848.P8453142085763756299
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (2 * Nat.land 1 n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P8453142085763756299

namespace A014848

/-- `∑[comp[∑[3-2*and(1, n)]]]` -/
def P8453142085763756299.Spec : Prop :=
  ∀ n, (P8453142085763756299.a n : ℤ) = A014848 n

end A014848

/-! ## A014848.P8683947655586115968

`record[ceil(2*n/5)²-n]`
-/

namespace A014848.P8683947655586115968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * ((n : ℚ) / 5)⌉ ^ 2 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014848.P8683947655586115968

namespace A014848

/-- `record[ceil(2*n/5)²-n]` -/
def P8683947655586115968.Spec : Prop :=
  ∀ n, P8683947655586115968.a n = A014848 n

end A014848

/-! ## A014848.P12052088407086916627

`∑[∑[4-a(n-1)]]` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A014848.P12052088407086916627
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n f2 =>
  4 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014848.P12052088407086916627

namespace A014848

/-- `∑[∑[4-a(n-1)]]` -/
def P12052088407086916627.Spec : Prop :=
  ∀ n, P12052088407086916627.a n = A014848 n

end A014848

/-! ## A014848.P16880865354095832537

`(and(1, n)+C(2*n, 2))/2`
-/

namespace A014848.P16880865354095832537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n + Nat.choose (2 * n) 2 : ℚ) / 2

end

end A014848.P16880865354095832537

namespace A014848

/-- `(and(1, n)+C(2*n, 2))/2` -/
def P16880865354095832537.Spec : Prop :=
  ∀ n, P16880865354095832537.a n = (A014848 n : ℚ)

end A014848

/-!
# A014849: Inverse of 840th cyclotomic polynomial.

The programs for A014849, there is no canonical definition to state claims against.
-/

/-! ## A014849.P13679837977357966179

`A014429(A004525(n))`
-/

namespace A014849.P13679837977357966179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014429 (A004525 n).toNat

end

end A014849.P13679837977357966179

/-! ## A014849.P15880189647232854329

`A014639(A160079(n))`
-/

namespace A014849.P15880189647232854329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014639 (A160079 n).toNat

end

end A014849.P15880189647232854329

/-! ## A014849.P17477325891035906198

`A015059(A001068(n))`
-/

namespace A014849.P17477325891035906198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015059 (A001068 n).toNat

end

end A014849.P17477325891035906198

/-! ## A014849.P1968259757118319738

`A015269(A006368(n))`
-/

namespace A014849.P1968259757118319738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015269 (A006368 n).toNat

end

end A014849.P1968259757118319738

/-! ## A014849.P16012134698382186881

`A015689(2*n)`
-/

namespace A014849.P16012134698382186881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015689 (2 * n)

end

end A014849.P16012134698382186881

/-! ## A014849.P1920205671053046862

`A015899(A055264(n))`
-/

namespace A014849.P1920205671053046862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015899 (A055264 n).toNat

end

end A014849.P1920205671053046862

/-!
# A014850: Numbers k that divide s(k), where s(1)=1, s(j)=3*s(j-1)+j.

The programs for A014850, there is no canonical definition to state claims against.
-/

/-! ## A014850.P3978480659313609567

`A158605(a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A014850.P3978480659313609567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A158605 (a (n - 1)).toNat

end

end A014850.P3978480659313609567

/-!
# A014851: Numbers k that divide s(k), where s(1)=1, s(j)=4*s(j-1)+j.

The programs for A014851, the canonical program `A014851.P4266678184961084627` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014851 has offset 1).

The definition of A014851 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 213 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014851.P4266678184961084627

`record[lcm(A000189(n+1), A014491(n+1))]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A014851

/-- `record[lcm(A000189(n+1), A014491(n+1))]` -/
def P4266678184961084627.Spec : Prop :=
  ∀ n, (P4266678184961084627.a n : ℤ) = A014851 (n + 1)

theorem P4266678184961084627.correct : P4266678184961084627.Spec := by
  intro n
  simp only [A014851, Nat.add_sub_cancel]

end A014851

/-! ## A014851.P8076383244751590845

`record[gcd(n+1, 4-4^(n+2))]`
-/

namespace A014851.P8076383244751590845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (4 - (4 ^ (n + 2) : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014851.P8076383244751590845

namespace A014851

/-- `record[gcd(n+1, 4-4^(n+2))]` -/
def P8076383244751590845.Spec : Prop :=
  ∀ n, (P8076383244751590845.a n : ℤ) = A014851 (n + 1)

end A014851

/-! ## A014851.P1291801707983290930

`lt[A280169(n), gcd(n, A033042(n))]`
-/

namespace A014851.P1291801707983290930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280169 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A033042 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A014851.P1291801707983290930

namespace A014851

/-- `lt[A280169(n), gcd(n, A033042(n))]` -/
def P1291801707983290930.Spec : Prop :=
  ∀ n, (P1291801707983290930.a n : ℤ) = A014851 (n + 1)

end A014851

/-! ## A014851.P6211392935114102657

`lt[A399926(A111036(n+1)), Δ[n²]]`
-/

namespace A014851.P6211392935114102657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399926 (A111036 (n + 1)).toNat

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A014851.P6211392935114102657

namespace A014851

/-- `lt[A399926(A111036(n+1)), Δ[n²]]` -/
def P6211392935114102657.Spec : Prop :=
  ∀ n, (P6211392935114102657.a n : ℤ) = A014851 (n + 1)

end A014851

/-! ## A014851.P12929338106286298487

`eq[A010194(n), A111008(A111008(n)²)]`
-/

namespace A014851.P12929338106286298487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010194 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111008 (A111008 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A014851.P12929338106286298487

namespace A014851

/-- `eq[A010194(n), A111008(A111008(n)²)]` -/
def P12929338106286298487.Spec : Prop :=
  ∀ n, (P12929338106286298487.a n : ℤ) = A014851 (n + 1)

end A014851

/-!
# A014852: Numbers k that divide s(k), where s(1)=1, s(j)=5*s(j-1)+j.

The programs for A014852, there is no canonical definition to state claims against.
-/

/-! ## A014852.P7765534880206185393

`A106609(A222193(n+1)+A228196(n+1)+7^n)`
-/

namespace A014852.P7765534880206185393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106609 (A222193 (n + 1) + (A228196 (n + 1) + (7 ^ n : ℤ))).toNat

end

end A014852.P7765534880206185393

/-!
# A014853: Numbers k that divide s(k), where s(1)=1, s(j)=6*s(j-1)+j.

The programs for A014853, there is no canonical definition to state claims against.
-/

/-! ## A014853.P3573114634651799327

`record[gcd(n+1, A014829(n+1))]`
-/

namespace A014853.P3573114634651799327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A014829 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014853.P3573114634651799327

/-!
# A014854: Numbers k that divide s(k), where s(1)=1, s(j)=7*s(j-1)+j.

The programs for A014854, there is no canonical definition to state claims against.
-/

/-! ## A014854.P14848460226666624587

`∩[A324699(n+1), A386687(n+1)]`
-/

namespace A014854.P14848460226666624587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324699 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386687 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014854.P14848460226666624587

/-! ## A014854.P7060901819072207455

`A191106(lt[A097876(3*n+1), A061393(n)])`
-/

namespace A014854.P7060901819072207455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097876 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061393 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191106 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A014854.P7060901819072207455

/-! ## A014854.P17033361383832222281

`∩[A235591(n+1), A125227(n+3)]`
-/

namespace A014854.P17033361383832222281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125227 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014854.P17033361383832222281

/-! ## A014854.P7385781313305811891

`∩[A351467(n+1), A125227(n+3)]`
-/

namespace A014854.P7385781313305811891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351467 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125227 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014854.P7385781313305811891

/-! ## A014854.P11671920819937149664

`A191106(A191283(n+1)%A276136(n+1))`
-/

namespace A014854.P11671920819937149664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191106 (Int.tmod (A191283 (n + 1)) (A276136 (n + 1))).toNat

end

end A014854.P11671920819937149664

/-!
# A014855: Numbers k that divide s(k), where s(1)=1, s(j)=8*s(j-1)+j.

The programs for A014855, there is no canonical definition to state claims against.
-/

/-! ## A014855.P11898009286136845693

`record[gcd(n+1, ∑[A036294(n)])]`
-/

namespace A014855.P11898009286136845693
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036294 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014855.P11898009286136845693

/-! ## A014855.P352012494131348519

`record[gcd(8*A023001(n), A028310(n))]`
-/

namespace A014855.P352012494131348519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (8 * A023001 n) (A028310 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014855.P352012494131348519

/-! ## A014855.P6380019548278111747

`A165412(A158025(n+1)+floor(n/6))`
-/

namespace A014855.P6380019548278111747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165412 (A158025 (n + 1) + ⌊(n : ℚ) / 6⌋).toNat

end

end A014855.P6380019548278111747

/-! ## A014855.P13886301305480838654

`lt[A032305(A260895(n+1)), A236104(n+1)]`
-/

namespace A014855.P13886301305480838654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032305 (A260895 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236104 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A014855.P13886301305480838654

/-! ## A014855.P16257473418763970298

`lt[A002033(A027193(n)), A196020(n+1)]`
-/

namespace A014855.P16257473418763970298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (A027193 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196020 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A014855.P16257473418763970298

/-!
# A014856: Inverse of 847th cyclotomic polynomial.

The programs for A014856, there is no canonical definition to state claims against.
-/

/-! ## A014856.P4088707714702226308

`A015703(n)*A033999(n)`
-/

namespace A014856.P4088707714702226308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015703 n * A033999 n

end

end A014856.P4088707714702226308

/-!
# A014858: Numbers k that divide s(k), where s(1)=1, s(j)=11*s(j-1)+j.

The programs for A014858, there is no canonical definition to state claims against.
-/

/-! ## A014858.P10780047101416041310

`record[A195140(2*a(floor(n/2))+1-n%2)]` with `a(0)=1`
-/

namespace A014858.P10780047101416041310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A195140 (2 * f1 ⌊(n : ℚ) / 2⌋.toNat + 1 - ((n % 2 : ℕ) : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014858.P10780047101416041310

/-! ## A014858.P13801086945790410668

`record[A108548(A107466(n+1))]`
-/

namespace A014858.P13801086945790410668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108548 (A107466 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014858.P13801086945790410668

/-! ## A014858.P13252350482929464484

`record[A003961(A215800(n+1))]`
-/

namespace A014858.P13252350482929464484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A215800 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014858.P13252350482929464484

/-! ## A014858.P1985675862235221546

`record[A003961(A324699(n+1))]`
-/

namespace A014858.P1985675862235221546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A324699 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014858.P1985675862235221546

/-! ## A014858.P14319018791040423583

`record[A242603(A249735(n+1))]`
-/

namespace A014858.P14319018791040423583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242603 (A249735 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014858.P14319018791040423583

/-!
# A014860: Inverse of 851st cyclotomic polynomial.

The programs for A014860, there is no canonical definition to state claims against.
-/

/-! ## A014860.P13727459152456316671

`A015711(n)*A033999(n)`
-/

namespace A014860.P13727459152456316671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015711 n * A033999 n

end

end A014860.P13727459152456316671

/-! ## A014860.P4033313258492647707

`A015970(A028781(n+2))`
-/

namespace A014860.P4033313258492647707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015970 (A028781 (n + 2)).toNat

end

end A014860.P4033313258492647707

/-! ## A014860.P11539111564380412258

`A014952(A175427(n+1))`
-/

namespace A014860.P11539111564380412258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014952 (A175427 (n + 1)).toNat

end

end A014860.P11539111564380412258

/-! ## A014860.P14615827427886121600

`A014536(A305503(n+1))`
-/

namespace A014860.P14615827427886121600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014536 (A305503 (n + 1)).toNat

end

end A014860.P14615827427886121600

/-! ## A014860.P13259056003479214469

`A015838(A368365(n+2))`
-/

namespace A014860.P13259056003479214469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015838 (A368365 (n + 2)).toNat

end

end A014860.P13259056003479214469

/-!
# A014861: Numbers k that divide s(k), where s(1)=1, s(j)=13*s(j-1)+j.

The programs for A014861, there is no canonical definition to state claims against.
-/

/-! ## A014861.P1530249893681751949

`A185284(A000123(n))+A107364(n+1)`
-/

namespace A014861.P1530249893681751949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A000123 n).toNat + A107364 (n + 1)

end

end A014861.P1530249893681751949

/-! ## A014861.P1082690788631314973

`A185284(A000217(n))+A107364(n+1)`
-/

namespace A014861.P1082690788631314973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A000217 n).toNat + A107364 (n + 1)

end

end A014861.P1082690788631314973

/-!
# A014862: Numbers k that divide s(k), where s(1)=1, s(j)=14*s(j-1)+j.

The programs for A014862, there is no canonical definition to state claims against.
-/

/-! ## A014862.P9901016017945552558

`record[gcd(n+1, A014897(n+1))]`
-/

namespace A014862.P9901016017945552558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A014897 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014862.P9901016017945552558

/-!
# A014863: Inverse of 854th cyclotomic polynomial.

The programs for A014863, there is no canonical definition to state claims against.
-/

/-! ## A014863.P3516349342110154076

`A015717(2*n)`
-/

namespace A014863.P3516349342110154076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015717 (2 * n)

end

end A014863.P3516349342110154076

/-!
# A014864: Inverse of 855th cyclotomic polynomial.

The programs for A014864, there is no canonical definition to state claims against.
-/

/-! ## A014864.P11243930071749324937

`A010892(n)*A015719(n)`
-/

namespace A014864.P11243930071749324937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n * A015719 n

end

end A014864.P11243930071749324937

/-!
# A014865: Numbers k that divide s(k), where s(1)=1, s(j)=15*s(j-1)+j.

The programs for A014865, there is no canonical definition to state claims against.
-/

/-! ## A014865.P9358727385239526149

`record[A360908(A242330(n+1))]`
-/

namespace A014865.P9358727385239526149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360908 (A242330 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014865.P9358727385239526149

/-! ## A014865.P11133000774363773011

`record[A000005(record[A347228(n+1)²])]`
-/

namespace A014865.P11133000774363773011
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347228 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014865.P11133000774363773011

/-! ## A014865.P14187251961458337889

`record[A018617(n+1)%A166054(n+1)]`
-/

namespace A014865.P14187251961458337889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A018617 (n + 1)) (A166054 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014865.P14187251961458337889

/-! ## A014865.P15492319307134618873

`lt[A339658(n+1), A324198(A008597(n))]`
-/

namespace A014865.P15492319307134618873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339658 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324198 (A008597 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A014865.P15492319307134618873

/-! ## A014865.P12224274170019827803

`A252753(record[A112824(n+2)%A054500(n+1)])`
-/

namespace A014865.P12224274170019827803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112824 (n + 2)) (A054500 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252753 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A014865.P12224274170019827803

/-!
# A014866: Numbers k that divide s(k), where s(1)=1, s(j)=16*s(j-1)+j.

The programs for A014866, the canonical program `A014866.P7494396681222093559` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014866 has offset 1).

The definition of A014866 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 299 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A014866.P7494396681222093559

`eq[A014491(A008574(n)), A106617(n)]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A014866

/-- `eq[A014491(A008574(n)), A106617(n)]` -/
def P7494396681222093559.Spec : Prop :=
  ∀ n, (P7494396681222093559.a n : ℤ) = A014866 (n + 1)

theorem P7494396681222093559.correct : P7494396681222093559.Spec := by
  intro n
  simp only [A014866, Nat.add_sub_cancel]

end A014866

/-! ## A014866.P1375301346628978935

`record[gcd(n+1, ∑[(4^(n+1))²])]`
-/

namespace A014866.P1375301346628978935
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (4 ^ (n + 1)) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014866.P1375301346628978935

namespace A014866

/-- `record[gcd(n+1, ∑[(4^(n+1))²])]` -/
def P1375301346628978935.Spec : Prop :=
  ∀ n, (P1375301346628978935.a n : ℤ) = A014866 (n + 1)

end A014866

/-! ## A014866.P17173334027760620536

`A097752(n+1)+A010894(A097757(n))`
-/

namespace A014866.P17173334027760620536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097752 (n + 1) + A010894 ((A097757 n).toNat + 21)

end

end A014866.P17173334027760620536

namespace A014866

/-- `A097752(n+1)+A010894(A097757(n))` -/
def P17173334027760620536.Spec : Prop :=
  ∀ n, P17173334027760620536.a n = A014866 (n + 1)

end A014866

/-! ## A014866.P10945450885029326910

`A097752(n+1)+A010894(∑[A280169(n)])`
-/

namespace A014866.P10945450885029326910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097752 (n + 1) + A010894 ((∑ j ∈ Finset.range (n + 1), f1 j).toNat + 21)

end

end A014866.P10945450885029326910

namespace A014866

/-- `A097752(n+1)+A010894(∑[A280169(n)])` -/
def P10945450885029326910.Spec : Prop :=
  ∀ n, P10945450885029326910.a n = A014866 (n + 1)

end A014866

/-!
# A014867: Inverse of 858th cyclotomic polynomial.

The programs for A014867, there is no canonical definition to state claims against.
-/

/-! ## A014867.P13864073124455820346

`A014438(n)*A033999(n)`
-/

namespace A014867.P13864073124455820346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014438 n * A033999 n

end

end A014867.P13864073124455820346

/-! ## A014867.P14764592075689283153

`A015725(2*n)`
-/

namespace A014867.P14764592075689283153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015725 (2 * n)

end

end A014867.P14764592075689283153

/-!
# A014868: Numbers k that divide s(k), where s(1)=1, s(j)=18*s(j-1)+j.

The programs for A014868, there is no canonical definition to state claims against.
-/

/-! ## A014868.P11948402087304997998

`record[gcd(A014901(n+1), A323404(n+1))]`
-/

namespace A014868.P11948402087304997998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A014901 (n + 1)) (A323404 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014868.P11948402087304997998

/-! ## A014868.P8168140781263186819

`∑[A225572(A310847(n)²)]`
-/

namespace A014868.P8168140781263186819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225572 (A310847 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014868.P8168140781263186819

/-! ## A014868.P17561321574399338999

`∑[A002033(∑[A212093(n)])]`
-/

namespace A014868.P17561321574399338999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212093 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014868.P17561321574399338999

/-! ## A014868.P10675122794286774561

`record[A175213(Δ[A120043(n)])]`
-/

namespace A014868.P10675122794286774561
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120043 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175213 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014868.P10675122794286774561

/-! ## A014868.P11073316559942334653

`∑[A002033(A185959(3*n+1))]`
-/

namespace A014868.P11073316559942334653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002033 (A185959 (3 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014868.P11073316559942334653

/-!
# A014869: Numbers k that divide s(k), where s(1)=1, s(j)=19*s(j-1)+j.

The programs for A014869, there is no canonical definition to state claims against.
-/

/-! ## A014869.P12296991876121410583

`A057257(A084092(n+1))`
-/

namespace A014869.P12296991876121410583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057257 (A084092 (n + 1)).toNat

end

end A014869.P12296991876121410583

/-! ## A014869.P4532859554885982928

`A182182(A015955(n+2))`
-/

namespace A014869.P4532859554885982928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182182 (A015955 (n + 2)).toNat

end

end A014869.P4532859554885982928

/-! ## A014869.P8445585969221013282

`A214919(A093665(n+2))`
-/

namespace A014869.P8445585969221013282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214919 (A093665 (n + 2)).toNat

end

end A014869.P8445585969221013282

/-! ## A014869.P15336602876727782315

`A306556(A025612(n+2))`
-/

namespace A014869.P15336602876727782315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306556 (A025612 (n + 2)).toNat

end

end A014869.P15336602876727782315

/-! ## A014869.P1558879491740020880

`∩[A006046(n), A105266(n+1)]`
-/

namespace A014869.P1558879491740020880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006046 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105266 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014869.P1558879491740020880

/-!
# A014870: Inverse of 861st cyclotomic polynomial.

The programs for A014870, there is no canonical definition to state claims against.
-/

/-! ## A014870.P11109081132363695042

`(-1)^n*A015731(n)`
-/

namespace A014870.P11109081132363695042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015731 n

end

end A014870.P11109081132363695042

/-! ## A014870.P8704543818628127077

`A015731(n)*A033999(n)`
-/

namespace A014870.P8704543818628127077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015731 n * A033999 n

end

end A014870.P8704543818628127077

/-! ## A014870.P8127207369448608516

`A015416(A004896(n+1))`
-/

namespace A014870.P8127207369448608516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015416 (A004896 (n + 1)).toNat

end

end A014870.P8127207369448608516

/-!
# A014871: Numbers k that divide s(k), where s(1)=1, s(j)=20*s(j-1)+j.

The programs for A014871, there is no canonical definition to state claims against.
-/

/-! ## A014871.P13185501988639106830

`record[gcd(n+1, A014904(n+1))]`
-/

namespace A014871.P13185501988639106830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A014904 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014871.P13185501988639106830

/-!
# A014872: Numbers k that divide s(k), where s(1)=1, s(j)=21*s(j-1)+j.

The programs for A014872, there is no canonical definition to state claims against.
-/

/-! ## A014872.P15548557611869550380

`A008626(eq[8, A343251(n+1)])`
-/

namespace A014872.P15548557611869550380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008626 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A014872.P15548557611869550380

/-! ## A014872.P7609313153818765769

`A018501(A036965(n+1))%200`
-/

namespace A014872.P7609313153818765769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A018501 (A036965 (n + 1)).toNat) 200

end

end A014872.P7609313153818765769

/-! ## A014872.P4171549373256416865

`A018501(A101170(n+1))%200`
-/

namespace A014872.P4171549373256416865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A018501 (A101170 (n + 1)).toNat) 200

end

end A014872.P4171549373256416865

/-! ## A014872.P5510557419052797392

`A018501(A216556(n))`
-/

namespace A014872.P5510557419052797392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018501 (A216556 n).toNat

end

end A014872.P5510557419052797392

/-! ## A014872.P10824213468928254012

`∩[A176526(n+1), A325128(n+1)]`
-/

namespace A014872.P10824213468928254012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176526 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325128 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A014872.P10824213468928254012

/-!
# A014873: Numbers k that divide s(k), where s(1)=1, s(j)=22*s(j-1)+j.

The programs for A014873, there is no canonical definition to state claims against.
-/

/-! ## A014873.P2739625772638120758

`record[gcd(n+1, A014907(n+1))]`
-/

namespace A014873.P2739625772638120758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A014907 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014873.P2739625772638120758

/-! ## A014873.P14911286660626467036

`record[gcd(2*A002281(n), A065033(n))]`
-/

namespace A014873.P14911286660626467036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A002281 n) (A065033 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014873.P14911286660626467036

/-!
# A014874: Numbers k that divide s(k), where s(1)=1, s(j)=23*s(j-1)+j.

The programs for A014874, there is no canonical definition to state claims against.
-/

/-! ## A014874.P1527016222952308840

`A314236(a(n-2)+a(n-2))` with `a(0)=1, a(1)=11, a(2)=23`
-/

namespace A014874.P1527016222952308840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11, 23] fun n a =>
  A314236 (a (n - 2) + a (n - 2)).toNat

end

end A014874.P1527016222952308840

/-! ## A014874.P6561568827302850057

`∏{e}[A110567(n), A068231(#)]`
-/

namespace A014874.P6561568827302850057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110567 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A068231 (Nat.factorization (f1 n).natAbs p)

end

end A014874.P6561568827302850057

/-! ## A014874.P16117639389343339670

`record[∏{e}[A206815(n+1), A208326(#)]]`
-/

namespace A014874.P16117639389343339670
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206815 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, A208326 (Nat.factorization (f2 n).natAbs p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A014874.P16117639389343339670

/-!
# A014876: Numbers k that divide s(k), where s(1)=1, s(j)=25*s(j-1)+j.

The programs for A014876, there is no canonical definition to state claims against.
-/

/-! ## A014876.P10890572474104182358

`filter[A014957(n+1), A337264(#)]`
-/

namespace A014876.P10890572474104182358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014957 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A337264 (f1 j).toNat = 1) n)

end

end A014876.P10890572474104182358

/-! ## A014876.P14909529610958045737

`filter[A014957(n+1), A385395(#)]`
-/

namespace A014876.P14909529610958045737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014957 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A385395 (f1 j).toNat = 1) n)

end

end A014876.P14909529610958045737

/-! ## A014876.P16024230093443693468

`filter[A014957(n+1), A337263(#)]`
-/

namespace A014876.P16024230093443693468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014957 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A337263 (f1 j).toNat = 1) n)

end

end A014876.P16024230093443693468

/-! ## A014876.P5325709537287611057

`eq[A221273(n+1), A359287(n+1)]`
-/

namespace A014876.P5325709537287611057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359287 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A014876.P5325709537287611057

/-!
# A014877: Inverse of 868th cyclotomic polynomial.

The programs for A014877, there is no canonical definition to state claims against.
-/

/-! ## A014877.P9709829587024597636

`A014821(n)*A354807(A014865(n+4))`
-/

namespace A014877.P9709829587024597636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014821 n * A354807 (A014865 (n + 4)).toNat

end

end A014877.P9709829587024597636

/-!
# A014878: Inverse of 869th cyclotomic polynomial.

The programs for A014878, there is no canonical definition to state claims against.
-/

/-! ## A014878.P9948107142037063172

`A015966(A151878(n+2)+comp[A152412(n+1)])`
-/

namespace A014878.P9948107142037063172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152412 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015966 (A151878 (n + 2) + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)).toNat

end

end A014878.P9948107142037063172

/-!
# A014879: Inverse of 870th cyclotomic polynomial.

The programs for A014879, there is no canonical definition to state claims against.
-/

/-! ## A014879.P3441736486970013977

`A015749(2*n)`
-/

namespace A014879.P3441736486970013977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015749 (2 * n)

end

end A014879.P3441736486970013977

/-! ## A014879.P15755485714339847271

`A014444(n)/(-1)^n`
-/

namespace A014879.P15755485714339847271
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014444 n : ℚ) / ((-1) ^ n : ℚ)

end

end A014879.P15755485714339847271

/-! ## A014879.P2998866148658749205

`A014444(n)*A033999(n)`
-/

namespace A014879.P2998866148658749205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014444 n * A033999 n

end

end A014879.P2998866148658749205

/-! ## A014879.P1760505149838226272

`A014939(A182049(n+1))`
-/

namespace A014879.P1760505149838226272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014939 (A182049 (n + 1)).toNat

end

end A014879.P1760505149838226272

/-! ## A014879.P2819418031376483067

`A016139(A035062(n+1))`
-/

namespace A014879.P2819418031376483067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016139 (A035062 (n + 1)).toNat

end

end A014879.P2819418031376483067

/-!
# A014880: Inverse of 871st cyclotomic polynomial.

The programs for A014880, there is no canonical definition to state claims against.
-/

/-! ## A014880.P7226681902560241366

`A015751(n)*A033999(n)`
-/

namespace A014880.P7226681902560241366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015751 n * A033999 n

end

end A014880.P7226681902560241366

/-!
# A014881: a(1)=1, a(n) = 11*a(n-1) + n.

The programs for A014881, the canonical program `A014881.P17775345361805548799` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014881 has offset 1).

The definition of A014881 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `11*a(n-1)+n+1` (program `A014881.P17775345361805548799`, by `A014881.P17775345361805548799.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014881.P18121366147518307158

`ogf(1/(1-13x+23x^2-11x^3))`
-/

namespace A014881.P18121366147518307158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -13, 23, -11] n

end

end A014881.P18121366147518307158

namespace A014881

/-- `ogf(1/(1-13x+23x^2-11x^3))` -/
def P18121366147518307158.Spec : Prop :=
  ∀ n, P18121366147518307158.a n = A014881 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18121366147518307158.correct : P18121366147518307158.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014881, Nat.add_sub_cancel, A014881.P18121366147518307158.a, A014881.P17775345361805548799.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014881

/-! ## A014881.P17775345361805548799

`11*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014881

/-- `11*a(n-1)+n+1` -/
def P17775345361805548799.Spec : Prop :=
  ∀ n, (P17775345361805548799.a n : ℤ) = A014881 (n + 1)

theorem P17775345361805548799.correct : P17775345361805548799.Spec := by
  intro n
  simp only [A014881, Nat.add_sub_cancel]

end A014881

/-! ## A014881.P10551447182511294164

`(11^(n+2)-10*(n+1)-11)/100`
-/

namespace A014881.P10551447182511294164
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 2) : ℤ) - (10 * (n + 1) : ℤ) - 11 : ℚ) / 100

end

end A014881.P10551447182511294164

namespace A014881

/-- `(11^(n+2)-10*(n+1)-11)/100` -/
def P10551447182511294164.Spec : Prop :=
  ∀ n, P10551447182511294164.a n = (A014881 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10551447182511294164.correct : P10551447182511294164.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014881, Nat.add_sub_cancel, A014881.P10551447182511294164.a, A014881.P17775345361805548799.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014881, Nat.add_sub_cancel, A014881.P10551447182511294164.a, A014881.P17775345361805548799.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014881

/-! ## A014881.P11237556939188765213

`∑[ogf(1/(1-12x+11x^2))]`
-/

namespace A014881.P11237556939188765213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -12, 11] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014881.P11237556939188765213

namespace A014881

/-- `∑[ogf(1/(1-12x+11x^2))]` -/
def P11237556939188765213.Spec : Prop :=
  ∀ n, P11237556939188765213.a n = A014881 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11237556939188765213.correct : P11237556939188765213.Spec := by
  sequence_tactic Tactics.keepers_merged [A014881] [A014881.P11237556939188765213.f1, A014881.P11237556939188765213.a, A014881.P17775345361805548799.a] []

end A014881

/-! ## A014881.P319682030785341030

`∑[∑[11^or(n, char[1])]]`
-/

namespace A014881.P319682030785341030
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 ^ Nat.lor n (if ∃ j, f3 j = n then 1 else 0)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014881.P319682030785341030

namespace A014881

/-- `∑[∑[11^or(n, char[1])]]` -/
def P319682030785341030.Spec : Prop :=
  ∀ n, (P319682030785341030.a n : ℤ) = A014881 (n + 1)

end A014881

/-! ## A014881.P6184344037052104579

`∑[∑[11*a(n-1)]]` with `a(0)=1`
-/

namespace A014881.P6184344037052104579
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  11 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014881.P6184344037052104579

namespace A014881

/-- `∑[∑[11*a(n-1)]]` -/
def P6184344037052104579.Spec : Prop :=
  ∀ n, (P6184344037052104579.a n : ℤ) = A014881 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6184344037052104579.correct : P6184344037052104579.Spec := by
  sequence_tactic Tactics.keepers_merged [A014881] [A014881.P6184344037052104579.f2, A014881.P6184344037052104579.f1, A014881.P6184344037052104579.a, A014881.P17775345361805548799.a] []

end A014881

/-! ## A014881.P15253834984973789918

`∑[A016123(n)]`
-/

namespace A014881.P15253834984973789918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014881.P15253834984973789918

namespace A014881

/-- `∑[A016123(n)]` -/
def P15253834984973789918.Spec : Prop :=
  ∀ n, P15253834984973789918.a n = A014881 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15253834984973789918.correct : P15253834984973789918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014881] [A014881.P15253834984973789918.f1, A014881.P15253834984973789918.a, A014881.P17775345361805548799.a] [A016123, A016123.P12151105359055444619.a]

end A014881

/-! ## A014881.P11607520626253568858

`∑[∑[A001020(n)]]`
-/

namespace A014881.P11607520626253568858
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001020 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014881.P11607520626253568858

namespace A014881

/-- `∑[∑[A001020(n)]]` -/
def P11607520626253568858.Spec : Prop :=
  ∀ n, P11607520626253568858.a n = A014881 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11607520626253568858.correct : P11607520626253568858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014881] [A014881.P11607520626253568858.f2, A014881.P11607520626253568858.f1, A014881.P11607520626253568858.a, A014881.P17775345361805548799.a] [A001020, A001020.P6110418391945528251.a]

end A014881

/-! ## A014881.P2586073231863283577

`∑[∑[A017937(2*n)]]`
-/

namespace A014881.P2586073231863283577
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017937 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014881.P2586073231863283577

namespace A014881

/-- `∑[∑[A017937(2*n)]]` -/
def P2586073231863283577.Spec : Prop :=
  ∀ n, P2586073231863283577.a n = A014881 (n + 1)

end A014881

/-! ## A014881.P9860317072546207373

`∑[∑[A017938(2*n)]]`
-/

namespace A014881.P9860317072546207373
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017938 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014881.P9860317072546207373

namespace A014881

/-- `∑[∑[A017938(2*n)]]` -/
def P9860317072546207373.Spec : Prop :=
  ∀ n, P9860317072546207373.a n = A014881 (n + 1)

end A014881

/-!
# A014882: a(1) = 1, a(n) = 12*a(n-1) + n.

The programs for A014882, the canonical program `A014882.P7900666385490449814` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014882 has offset 1).

The definition of A014882 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `12*a(n-1)+n+1` (program `A014882.P7900666385490449814`, by `A014882.P7900666385490449814.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014882.P13048867737246043151

`ogf(1/(1-14x+25x^2-12x^3))`
-/

namespace A014882.P13048867737246043151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -14, 25, -12] n

end

end A014882.P13048867737246043151

namespace A014882

/-- `ogf(1/(1-14x+25x^2-12x^3))` -/
def P13048867737246043151.Spec : Prop :=
  ∀ n, P13048867737246043151.a n = A014882 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13048867737246043151.correct : P13048867737246043151.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014882, Nat.add_sub_cancel, A014882.P13048867737246043151.a, A014882.P7900666385490449814.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014882

/-! ## A014882.P7900666385490449814

`12*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014882

/-- `12*a(n-1)+n+1` -/
def P7900666385490449814.Spec : Prop :=
  ∀ n, (P7900666385490449814.a n : ℤ) = A014882 (n + 1)

theorem P7900666385490449814.correct : P7900666385490449814.Spec := by
  intro n
  simp only [A014882, Nat.add_sub_cancel]

end A014882

/-! ## A014882.P12049075045016790818

`(12^(n+2)-11*(n+1)-12)/121`
-/

namespace A014882.P12049075045016790818
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 2) : ℤ) - (11 * (n + 1) : ℤ) - 12 : ℚ) / 121

end

end A014882.P12049075045016790818

namespace A014882

/-- `(12^(n+2)-11*(n+1)-12)/121` -/
def P12049075045016790818.Spec : Prop :=
  ∀ n, P12049075045016790818.a n = (A014882 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12049075045016790818.correct : P12049075045016790818.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014882, Nat.add_sub_cancel, A014882.P12049075045016790818.a, A014882.P7900666385490449814.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014882, Nat.add_sub_cancel, A014882.P12049075045016790818.a, A014882.P7900666385490449814.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014882

/-! ## A014882.P703091010211804648

`∑[or(1, ∑[12^n])]`
-/

namespace A014882.P703091010211804648
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014882.P703091010211804648

namespace A014882

/-- `∑[or(1, ∑[12^n])]` -/
def P703091010211804648.Spec : Prop :=
  ∀ n, (P703091010211804648.a n : ℤ) = A014882 (n + 1)

end A014882

/-! ## A014882.P3100895405153137164

`∑[∑[12^and(n, n)]]`
-/

namespace A014882.P3100895405153137164
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 ^ Nat.land n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014882.P3100895405153137164

namespace A014882

/-- `∑[∑[12^and(n, n)]]` -/
def P3100895405153137164.Spec : Prop :=
  ∀ n, (P3100895405153137164.a n : ℤ) = A014882 (n + 1)

end A014882

/-! ## A014882.P5121855412166963292

`∑[∑[record[12*T(n-1,k-1)]]]` with `a(0)=1`
-/

namespace A014882.P5121855412166963292
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  12 * SequenceMachineLib.triUpLeft f3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014882.P5121855412166963292

namespace A014882

/-- `∑[∑[record[12*T(n-1,k-1)]]]` -/
def P5121855412166963292.Spec : Prop :=
  ∀ n, (P5121855412166963292.a n : ℤ) = A014882 (n + 1)

end A014882

/-! ## A014882.P1289443806449428062

`∑[∑[record[12^col(n)]]]`
-/

namespace A014882.P1289443806449428062
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 ^ SequenceMachineLib.triCol n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014882.P1289443806449428062

namespace A014882

/-- `∑[∑[record[12^col(n)]]]` -/
def P1289443806449428062.Spec : Prop :=
  ∀ n, (P1289443806449428062.a n : ℤ) = A014882 (n + 1)

end A014882

/-! ## A014882.P16292182784378232151

`∑[ogf(1/(1-13x+12x^2))]`
-/

namespace A014882.P16292182784378232151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -13, 12] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014882.P16292182784378232151

namespace A014882

/-- `∑[ogf(1/(1-13x+12x^2))]` -/
def P16292182784378232151.Spec : Prop :=
  ∀ n, P16292182784378232151.a n = A014882 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16292182784378232151.correct : P16292182784378232151.Spec := by
  sequence_tactic Tactics.keepers_merged [A014882] [A014882.P16292182784378232151.f1, A014882.P16292182784378232151.a, A014882.P7900666385490449814.a] []

end A014882

/-! ## A014882.P1207808860153332438

`∑[∑[12*a(n-1)]]` with `a(0)=1`
-/

namespace A014882.P1207808860153332438
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  12 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014882.P1207808860153332438

namespace A014882

/-- `∑[∑[12*a(n-1)]]` -/
def P1207808860153332438.Spec : Prop :=
  ∀ n, (P1207808860153332438.a n : ℤ) = A014882 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1207808860153332438.correct : P1207808860153332438.Spec := by
  sequence_tactic Tactics.keepers_merged [A014882] [A014882.P1207808860153332438.f2, A014882.P1207808860153332438.f1, A014882.P1207808860153332438.a, A014882.P7900666385490449814.a] []

end A014882

/-! ## A014882.P14237283631098036452

`∑[A016125(n)]`
-/

namespace A014882.P14237283631098036452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016125 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014882.P14237283631098036452

namespace A014882

/-- `∑[A016125(n)]` -/
def P14237283631098036452.Spec : Prop :=
  ∀ n, P14237283631098036452.a n = A014882 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14237283631098036452.correct : P14237283631098036452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014882] [A014882.P14237283631098036452.f1, A014882.P14237283631098036452.a, A014882.P7900666385490449814.a] [A016125, A016125.P3021173108386415644.a]

end A014882

/-!
# A014883: Inverse of 874th cyclotomic polynomial.

The programs for A014883, there is no canonical definition to state claims against.
-/

/-! ## A014883.P4612213913617847984

`A014446(n)*A033999(n)`
-/

namespace A014883.P4612213913617847984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014446 n * A033999 n

end

end A014883.P4612213913617847984

/-! ## A014883.P2542444374412678562

`A015757(2*n)`
-/

namespace A014883.P2542444374412678562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015757 (2 * n)

end

end A014883.P2542444374412678562

/-! ## A014883.P2993769734200065669

`A014295(A330239(n+2))`
-/

namespace A014883.P2993769734200065669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014295 (A330239 (n + 2)).toNat

end

end A014883.P2993769734200065669

/-!
# A014890: n is equal to the number of 1's in all numbers <= n written in base 6.

The programs for A014890, there is no canonical definition to state claims against.
-/

/-! ## A014890.P17776106983340431193

`∑[gcd(1-n, A166784(n+1))]`
-/

namespace A014890.P17776106983340431193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - (n : ℤ)) (A166784 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014890.P17776106983340431193

/-! ## A014890.P10141056796674991455

`∑[gcd(n*A166784(n+1), A023443(n))]`
-/

namespace A014890.P10141056796674991455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) * A166784 (n + 1)) (A023443 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014890.P10141056796674991455

/-!
# A014893: Inverse of 884th cyclotomic polynomial.

The programs for A014893, there is no canonical definition to state claims against.
-/

/-! ## A014893.P13098149540179483413

`A015777(2*n)`
-/

namespace A014893.P13098149540179483413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015777 (2 * n)

end

end A014893.P13098149540179483413

/-! ## A014893.P2972646102101149576

`A014997(A175427(n+1))`
-/

namespace A014893.P2972646102101149576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014997 (A175427 (n + 1)).toNat

end

end A014893.P2972646102101149576

/-! ## A014893.P2354506647012913389

`A015985(A175427(n+1)+A175427(n+1))`
-/

namespace A014893.P2354506647012913389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015985 (A175427 (n + 1) + A175427 (n + 1)).toNat

end

end A014893.P2354506647012913389

/-!
# A014894: Inverse of 885th cyclotomic polynomial.

The programs for A014894, there is no canonical definition to state claims against.
-/

/-! ## A014894.P10101014136292341294

`A015779(n)*A033999(n)`
-/

namespace A014894.P10101014136292341294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015779 n * A033999 n

end

end A014894.P10101014136292341294

/-!
# A014896: a(1) = 1, a(n) = 13*a(n-1) + n.

The programs for A014896, the canonical program `A014896.P12230836874285414713` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014896 has offset 1).

The definition of A014896 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `13*a(n-1)+n+1` (program `A014896.P12230836874285414713`, by `A014896.P12230836874285414713.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014896.P7711505036764259438

`ogf(1/(1-15x+27x^2-13x^3))`
-/

namespace A014896.P7711505036764259438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -15, 27, -13] n

end

end A014896.P7711505036764259438

namespace A014896

/-- `ogf(1/(1-15x+27x^2-13x^3))` -/
def P7711505036764259438.Spec : Prop :=
  ∀ n, P7711505036764259438.a n = A014896 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7711505036764259438.correct : P7711505036764259438.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014896, Nat.add_sub_cancel, A014896.P7711505036764259438.a, A014896.P12230836874285414713.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014896

/-! ## A014896.P12230836874285414713

`13*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014896

/-- `13*a(n-1)+n+1` -/
def P12230836874285414713.Spec : Prop :=
  ∀ n, (P12230836874285414713.a n : ℤ) = A014896 (n + 1)

theorem P12230836874285414713.correct : P12230836874285414713.Spec := by
  intro n
  simp only [A014896, Nat.add_sub_cancel]

end A014896

/-! ## A014896.P15836835781433791988

`∑[∑[13^n]]`
-/

namespace A014896.P15836835781433791988
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014896.P15836835781433791988

namespace A014896

/-- `∑[∑[13^n]]` -/
def P15836835781433791988.Spec : Prop :=
  ∀ n, (P15836835781433791988.a n : ℤ) = A014896 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15836835781433791988.correct : P15836835781433791988.Spec := by
  sequence_tactic Tactics.keepers_merged [A014896] [A014896.P15836835781433791988.f2, A014896.P15836835781433791988.f1, A014896.P15836835781433791988.a, A014896.P12230836874285414713.a] []

end A014896

/-! ## A014896.P16361163939645738727

`∑[∑[13*a(n-1)]]` with `a(0)=1`
-/

namespace A014896.P16361163939645738727
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  13 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014896.P16361163939645738727

namespace A014896

/-- `∑[∑[13*a(n-1)]]` -/
def P16361163939645738727.Spec : Prop :=
  ∀ n, (P16361163939645738727.a n : ℤ) = A014896 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16361163939645738727.correct : P16361163939645738727.Spec := by
  sequence_tactic Tactics.keepers_merged [A014896] [A014896.P16361163939645738727.f2, A014896.P16361163939645738727.f1, A014896.P16361163939645738727.a, A014896.P12230836874285414713.a] []

end A014896

/-! ## A014896.P2202539857676124518

`∑[2*A091030(n+1)]/2`
-/

namespace A014896.P2202539857676124518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A091030 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A014896.P2202539857676124518

namespace A014896

/-- `∑[2*A091030(n+1)]/2` -/
def P2202539857676124518.Spec : Prop :=
  ∀ n, P2202539857676124518.a n = (A014896 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2202539857676124518.correct : P2202539857676124518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014896] [A014896.P2202539857676124518.f1, A014896.P2202539857676124518.a, A014896.P12230836874285414713.a] [A091030, A091030.P17678457236857780542.f1, A091030.P17678457236857780542.a]

end A014896

/-! ## A014896.P3572720210207426725

`∑[∑[A153079(n)-1]]-∑[n+1]`
-/

namespace A014896.P3572720210207426725
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153079 n - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

end

end A014896.P3572720210207426725

namespace A014896

/-- `∑[∑[A153079(n)-1]]-∑[n+1]` -/
def P3572720210207426725.Spec : Prop :=
  ∀ n, P3572720210207426725.a n = A014896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3572720210207426725.correct : P3572720210207426725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014896] [A014896.P3572720210207426725.f2, A014896.P3572720210207426725.f1, A014896.P3572720210207426725.f3, A014896.P3572720210207426725.a, A014896.P12230836874285414713.a] [A153079, A153079.P14027319011045439574.a]

end A014896

/-!
# A014897: a(1)=1, a(n) = 14*a(n-1) + n.

The programs for A014897, the canonical program `A014897.P5496574227829042255` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014897 has offset 1).

The definition of A014897 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `14*a(n-1)+n+1` (program `A014897.P5496574227829042255`, by `A014897.P5496574227829042255.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014897.P4952301835388866188

`ogf(1/(1-16x+29x^2-14x^3))`
-/

namespace A014897.P4952301835388866188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -16, 29, -14] n

end

end A014897.P4952301835388866188

namespace A014897

/-- `ogf(1/(1-16x+29x^2-14x^3))` -/
def P4952301835388866188.Spec : Prop :=
  ∀ n, P4952301835388866188.a n = A014897 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4952301835388866188.correct : P4952301835388866188.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014897, Nat.add_sub_cancel, A014897.P4952301835388866188.a, A014897.P5496574227829042255.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014897

/-! ## A014897.P5496574227829042255

`14*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014897

/-- `14*a(n-1)+n+1` -/
def P5496574227829042255.Spec : Prop :=
  ∀ n, (P5496574227829042255.a n : ℤ) = A014897 (n + 1)

theorem P5496574227829042255.correct : P5496574227829042255.Spec := by
  intro n
  simp only [A014897, Nat.add_sub_cancel]

end A014897

/-! ## A014897.P1881168852221119401

`∑[∑[14^n]]`
-/

namespace A014897.P1881168852221119401
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014897.P1881168852221119401

namespace A014897

/-- `∑[∑[14^n]]` -/
def P1881168852221119401.Spec : Prop :=
  ∀ n, (P1881168852221119401.a n : ℤ) = A014897 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1881168852221119401.correct : P1881168852221119401.Spec := by
  sequence_tactic Tactics.keepers_merged [A014897] [A014897.P1881168852221119401.f2, A014897.P1881168852221119401.f1, A014897.P1881168852221119401.a, A014897.P5496574227829042255.a] []

end A014897

/-! ## A014897.P16145743956150992641

`∑[∑[14*a(n-1)]]` with `a(0)=1`
-/

namespace A014897.P16145743956150992641
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  14 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014897.P16145743956150992641

namespace A014897

/-- `∑[∑[14*a(n-1)]]` -/
def P16145743956150992641.Spec : Prop :=
  ∀ n, (P16145743956150992641.a n : ℤ) = A014897 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16145743956150992641.correct : P16145743956150992641.Spec := by
  sequence_tactic Tactics.keepers_merged [A014897] [A014897.P16145743956150992641.f2, A014897.P16145743956150992641.f1, A014897.P16145743956150992641.a, A014897.P5496574227829042255.a] []

end A014897

/-! ## A014897.P5033625555257714388

`A135519(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A014897.P5033625555257714388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A135519 (n + 1) + a (n - 1)

end

end A014897.P5033625555257714388

namespace A014897

/-- `A135519(n+1)+a(n-1)` -/
def P5033625555257714388.Spec : Prop :=
  ∀ n, P5033625555257714388.a n = A014897 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5033625555257714388.correct : P5033625555257714388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014897] [A014897.P5033625555257714388.a, A014897.P5496574227829042255.a] [A135519, A135519.P3294554345052010031.a]

end A014897

/-!
# A014898: a(1)=1, a(n) = 15*a(n-1) + n.

The programs for A014898, the canonical program `A014898.P12346041002976962238` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014898 has offset 1).

The definition of A014898 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `15*a(n-1)+n+1` (program `A014898.P12346041002976962238`, by `A014898.P12346041002976962238.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014898.P5423268380162444812

`ogf(1/(1-17x+31x^2-15x^3))`
-/

namespace A014898.P5423268380162444812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -17, 31, -15] n

end

end A014898.P5423268380162444812

namespace A014898

/-- `ogf(1/(1-17x+31x^2-15x^3))` -/
def P5423268380162444812.Spec : Prop :=
  ∀ n, P5423268380162444812.a n = A014898 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5423268380162444812.correct : P5423268380162444812.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014898, Nat.add_sub_cancel, A014898.P5423268380162444812.a, A014898.P12346041002976962238.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014898

/-! ## A014898.P12346041002976962238

`15*a(n-1)+n+1` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014898

/-- `15*a(n-1)+n+1` -/
def P12346041002976962238.Spec : Prop :=
  ∀ n, (P12346041002976962238.a n : ℤ) = A014898 (n + 1)

theorem P12346041002976962238.correct : P12346041002976962238.Spec := by
  intro n
  simp only [A014898, Nat.add_sub_cancel]

end A014898

/-! ## A014898.P10715065140118861300

`(15^(n+2)-14*(n+1)-15)/196`
-/

namespace A014898.P10715065140118861300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((15 ^ (n + 2) : ℤ) - (14 * (n + 1) : ℤ) - 15 : ℚ) / 196

end

end A014898.P10715065140118861300

namespace A014898

/-- `(15^(n+2)-14*(n+1)-15)/196` -/
def P10715065140118861300.Spec : Prop :=
  ∀ n, P10715065140118861300.a n = (A014898 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10715065140118861300.correct : P10715065140118861300.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014898, Nat.add_sub_cancel, A014898.P10715065140118861300.a, A014898.P12346041002976962238.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014898, Nat.add_sub_cancel, A014898.P10715065140118861300.a, A014898.P12346041002976962238.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014898

/-! ## A014898.P3439880049764493020

`∑[∑[or(1, 15^n)]]`
-/

namespace A014898.P3439880049764493020
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (15 ^ n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014898.P3439880049764493020

namespace A014898

/-- `∑[∑[or(1, 15^n)]]` -/
def P3439880049764493020.Spec : Prop :=
  ∀ n, (P3439880049764493020.a n : ℤ) = A014898 (n + 1)

end A014898

/-! ## A014898.P5503860233559231229

`∑[∑[15^and(-1, n)]]`
-/

namespace A014898.P5503860233559231229
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (15 : ℚ) ^ (Int.land (-1) (n : ℤ) : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014898.P5503860233559231229

namespace A014898

/-- `∑[∑[15^and(-1, n)]]` -/
def P5503860233559231229.Spec : Prop :=
  ∀ n, P5503860233559231229.a n = (A014898 (n + 1) : ℚ)

end A014898

/-! ## A014898.P6114993766700329527

`∑[ogf(1/(1-16x+15x^2))]`
-/

namespace A014898.P6114993766700329527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -16, 15] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014898.P6114993766700329527

namespace A014898

/-- `∑[ogf(1/(1-16x+15x^2))]` -/
def P6114993766700329527.Spec : Prop :=
  ∀ n, P6114993766700329527.a n = A014898 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6114993766700329527.correct : P6114993766700329527.Spec := by
  sequence_tactic Tactics.keepers_merged [A014898] [A014898.P6114993766700329527.f1, A014898.P6114993766700329527.a, A014898.P12346041002976962238.a] []

end A014898

/-! ## A014898.P4979914465263031838

`∑[∑[15*a(n-1)]]` with `a(0)=1`
-/

namespace A014898.P4979914465263031838
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  15 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014898.P4979914465263031838

namespace A014898

/-- `∑[∑[15*a(n-1)]]` -/
def P4979914465263031838.Spec : Prop :=
  ∀ n, (P4979914465263031838.a n : ℤ) = A014898 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4979914465263031838.correct : P4979914465263031838.Spec := by
  sequence_tactic Tactics.keepers_merged [A014898] [A014898.P4979914465263031838.f2, A014898.P4979914465263031838.f1, A014898.P4979914465263031838.a, A014898.P12346041002976962238.a] []

end A014898

/-! ## A014898.P18139971499296203134

`abs(xor(15*a(n-1), -1)-n)` with `a(0)=1`
-/

namespace A014898.P18139971499296203134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |Int.xor (15 * a (n - 1)) (-1) - (n : ℤ)|

end

end A014898.P18139971499296203134

namespace A014898

/-- `abs(xor(15*a(n-1), -1)-n)` -/
def P18139971499296203134.Spec : Prop :=
  ∀ n, P18139971499296203134.a n = A014898 (n + 1)

end A014898

/-! ## A014898.P6139908910514418091

`∑[∑[A001024(n)]]`
-/

namespace A014898.P6139908910514418091
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001024 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014898.P6139908910514418091

namespace A014898

/-- `∑[∑[A001024(n)]]` -/
def P6139908910514418091.Spec : Prop :=
  ∀ n, P6139908910514418091.a n = A014898 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6139908910514418091.correct : P6139908910514418091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014898] [A014898.P6139908910514418091.f2, A014898.P6139908910514418091.f1, A014898.P6139908910514418091.a, A014898.P12346041002976962238.a] [A001024, A001024.P4674574780989564658.a]

end A014898

/-! ## A014898.P10797833558777101597

`∑[A135518(n+1)]`
-/

namespace A014898.P10797833558777101597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135518 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014898.P10797833558777101597

namespace A014898

/-- `∑[A135518(n+1)]` -/
def P10797833558777101597.Spec : Prop :=
  ∀ n, P10797833558777101597.a n = A014898 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10797833558777101597.correct : P10797833558777101597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A014898] [A014898.P10797833558777101597.f1, A014898.P10797833558777101597.a, A014898.P12346041002976962238.a] [A135518, A135518.P2132915257929064057.a]

end A014898

/-!
# A014899: a(n) = (16^(n+1) - 15*n - 16)/225.

The programs for A014899, the canonical program `A014899.P1691869335658777091` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A014899 has offset 0).

The definition of A014899 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(16^(n+1)-15*n-16)/225` (program `A014899.P10473353271910284881`, by `A014899.P10473353271910284881.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A014899.P3049396734766068613

`ogf(x/(1-18x+33x^2-16x^3))`
-/

namespace A014899.P3049396734766068613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -18, 33, -16] n

end

end A014899.P3049396734766068613

namespace A014899

/-- `ogf(x/(1-18x+33x^2-16x^3))` -/
def P3049396734766068613.Spec : Prop :=
  ∀ n, P3049396734766068613.a n = A014899 n

/-- Found by the tactic `generating_function`. -/
theorem P3049396734766068613.correct : P3049396734766068613.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A014899, Nat.add_sub_cancel, A014899.P3049396734766068613.a, A014899.P1691869335658777091.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A014899

/-! ## A014899.P1691869335658777091

`16*a(n-1)+n` with `a(0)=0`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A014899

/-- `16*a(n-1)+n` -/
def P1691869335658777091.Spec : Prop :=
  ∀ n, (P1691869335658777091.a n : ℤ) = A014899 n

theorem P1691869335658777091.correct : P1691869335658777091.Spec := by
  intro n
  simp only [A014899]

end A014899

/-! ## A014899.P10473353271910284881

`(16^(n+1)-15*n-16)/225`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A014899.P10473353271910284881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((16 ^ (n + 1) : ℤ) - (15 * n : ℤ) - 16 : ℚ) / 225

end

end A014899.P10473353271910284881

namespace A014899

/-- `(16^(n+1)-15*n-16)/225` -/
def P10473353271910284881.Spec : Prop :=
  ∀ n, P10473353271910284881.a n = (A014899 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10473353271910284881.correct : P10473353271910284881.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A014899, Nat.add_sub_cancel, A014899.P10473353271910284881.a, A014899.P1691869335658777091.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A014899, Nat.add_sub_cancel, A014899.P10473353271910284881.a, A014899.P1691869335658777091.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A014899

/-! ## A014899.P11629862410143225377

`∑[∑[16*a(n-1)]]` with `a(0)=0, a(1)=1`
-/

namespace A014899.P11629862410143225377
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  16 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014899.P11629862410143225377

namespace A014899

/-- `∑[∑[16*a(n-1)]]` -/
def P11629862410143225377.Spec : Prop :=
  ∀ n, (P11629862410143225377.a n : ℤ) = A014899 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11629862410143225377.correct : P11629862410143225377.Spec := by
  sequence_tactic Tactics.keepers_merged [A014899] [A014899.P11629862410143225377.f2, A014899.P11629862410143225377.f1, A014899.P11629862410143225377.a, A014899.P1691869335658777091.a] []

end A014899

/-! ## A014899.P15017084237762518892

`a(n-1)/(1/4)²+n` with `a(0)=0`
-/

namespace A014899.P15017084237762518892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) / ((1 : ℚ) / 4) ^ 2 + (n : ℚ)

end

end A014899.P15017084237762518892

namespace A014899

/-- `a(n-1)/(1/4)²+n` -/
def P15017084237762518892.Spec : Prop :=
  ∀ n, P15017084237762518892.a n = (A014899 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15017084237762518892.correct : P15017084237762518892.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014899] [A014899.P15017084237762518892.a, A014899.P1691869335658777091.a] []

end A014899

/-! ## A014899.P3958485908165433423

`∑[lcm(16, a(n-1))+1]-1` with `a(0)=1, a(1)=1`
-/

namespace A014899.P3958485908165433423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  Nat.lcm 16 (f1 (n - 1)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A014899.P3958485908165433423

namespace A014899

/-- `∑[lcm(16, a(n-1))+1]-1` -/
def P3958485908165433423.Spec : Prop :=
  ∀ n, P3958485908165433423.a n = A014899 n

end A014899

/-! ## A014899.P8214128670866513975

`∑[∑[a(n-1)/(1/4)²]]` with `a(0)=0, a(1)=1`
-/

namespace A014899.P8214128670866513975
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  f2 (n - 1) / ((1 : ℚ) / 4) ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014899.P8214128670866513975

namespace A014899

/-- `∑[∑[a(n-1)/(1/4)²]]` -/
def P8214128670866513975.Spec : Prop :=
  ∀ n, P8214128670866513975.a n = (A014899 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8214128670866513975.correct : P8214128670866513975.Spec := by
  sequence_tactic Tactics.offset_window_closers [A014899] [A014899.P8214128670866513975.f2, A014899.P8214128670866513975.f1, A014899.P8214128670866513975.a, A014899.P1691869335658777091.a] []

end A014899

/-! ## A014899.P15554567864189373646

`∑[a(n-1)+(4^(n-1))²]` with `a(0)=0`
-/

namespace A014899.P15554567864189373646
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) + ((4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014899.P15554567864189373646

namespace A014899

/-- `∑[a(n-1)+(4^(n-1))²]` -/
def P15554567864189373646.Spec : Prop :=
  ∀ n, P15554567864189373646.a n = (A014899 n : ℚ)

end A014899

/-! ## A014899.P136637849866101311

`n-4*(a(n-1)-5*a(n-1))` with `a(0)=0`
-/

namespace A014899.P136637849866101311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - 4 * (a (n - 1) - 5 * a (n - 1))

end

end A014899.P136637849866101311

namespace A014899

/-- `n-4*(a(n-1)-5*a(n-1))` -/
def P136637849866101311.Spec : Prop :=
  ∀ n, P136637849866101311.a n = A014899 n

/-- Found by the tactic `keepers_merged`. -/
theorem P136637849866101311.correct : P136637849866101311.Spec := by
  sequence_tactic Tactics.keepers_merged [A014899] [A014899.P136637849866101311.a, A014899.P1691869335658777091.a] []

end A014899

/-! ## A014899.P7751375321815807909

`∑[A115851(4*n)]`
-/

namespace A014899.P7751375321815807909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115851 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A014899.P7751375321815807909

namespace A014899

/-- `∑[A115851(4*n)]` -/
def P7751375321815807909.Spec : Prop :=
  ∀ n, P7751375321815807909.a n = A014899 n

end A014899

