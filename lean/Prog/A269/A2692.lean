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
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C004
import Seq.B005.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B008.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A269200: Number of n X 7 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269200, there is no canonical definition to state claims against.
-/

/-! ## A269200.P13407754597799104495

`A269201(eq[4, A219347(n)])`
-/

namespace A269200.P13407754597799104495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269201 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269200.P13407754597799104495

/-!
# A269201: T(n,k)=Number of nXk 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269201, there is no canonical definition to state claims against.
-/

/-! ## A269201.P17280964751898163254

`A269214(n+1)+4*A232955(n+1)`
-/

namespace A269201.P17280964751898163254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (n + 1) + 4 * A232955 (n + 1)

end

end A269201.P17280964751898163254

/-! ## A269201.P7963012495625568707

`A269214(n+1)+A008574(A232955(n+1))`
-/

namespace A269201.P7963012495625568707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (n + 1) + A008574 (A232955 (n + 1)).toNat

end

end A269201.P7963012495625568707

/-! ## A269201.P3602256069380164987

`A269109(n+1)+A192323(A048876(n))`
-/

namespace A269201.P3602256069380164987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269109 (n + 1) + A192323 (A048876 n).toNat

end

end A269201.P3602256069380164987

/-!
# A269202: Number of 2 X n 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269202, the canonical program `A269202.P15034608504103091759` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269202 has offset 1).

The definition of A269202 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 125 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269202.P15034608504103091759

`ogf((16+20x-308x^2+72x^3)/(1-10x+13x^2+60x^3+36x^4))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269202

/-- `ogf((16+20x-308x^2+72x^3)/(1-10x+13x^2+60x^3+36x^4))` -/
def P15034608504103091759.Spec : Prop :=
  ∀ n, P15034608504103091759.a n = A269202 (n + 1)

theorem P15034608504103091759.correct : P15034608504103091759.Spec := by
  intro n
  simp only [A269202, Nat.add_sub_cancel]

end A269202

/-! ## A269202.P8582946314493916645

`A269201(∑[n+1]+2)`
-/

namespace A269202.P8582946314493916645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269201 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A269202.P8582946314493916645

namespace A269202

/-- `A269201(∑[n+1]+2)` -/
def P8582946314493916645.Spec : Prop :=
  ∀ n, P8582946314493916645.a n = A269202 (n + 1)

end A269202

/-! ## A269202.P6498268654944966531

`record[A010054(n)*A269201(n+2)]`
-/

namespace A269202.P6498268654944966531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A269201 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269202.P6498268654944966531

namespace A269202

/-- `record[A010054(n)*A269201(n+2)]` -/
def P6498268654944966531.Spec : Prop :=
  ∀ n, P6498268654944966531.a n = A269202 (n + 1)

end A269202

/-! ## A269202.P13619191619239483239

`record[root(A269201(n+2), A002260(n+1))]`
-/

namespace A269202.P13619191619239483239
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A269201 (n + 2) : ℝ) ^ (1 / (A002260 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269202.P13619191619239483239

namespace A269202

/-- `record[root(A269201(n+2), A002260(n+1))]` -/
def P13619191619239483239.Spec : Prop :=
  ∀ n, P13619191619239483239.a n = (A269202 (n + 1) : ℝ)

end A269202

/-! ## A269202.P13232217950565118974

`record[gcd(A269201(n+3), A269214(n+1))]`
-/

namespace A269202.P13232217950565118974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A269201 (n + 3)) (A269214 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269202.P13232217950565118974

namespace A269202

/-- `record[gcd(A269201(n+3), A269214(n+1))]` -/
def P13232217950565118974.Spec : Prop :=
  ∀ n, (P13232217950565118974.a n : ℤ) = A269202 (n + 1)

end A269202

/-!
# A269203: Number of 3 X n 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269203, there is no canonical definition to state claims against.
-/

/-! ## A269203.P6880153626034045949

`A269201(∑[n+2]+4)`
-/

namespace A269203.P6880153626034045949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269201 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A269203.P6880153626034045949

/-!
# A269204: Number of 4Xn 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269204, there is no canonical definition to state claims against.
-/

/-! ## A269204.P967483872368238334

`A269201(A141214(n)+7)`
-/

namespace A269204.P967483872368238334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269201 (A141214 n + 7).toNat

end

end A269204.P967483872368238334

/-!
# A269205: Number of 5 X n 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269205, there is no canonical definition to state claims against.
-/

/-! ## A269205.P3117700316436237688

`A269201(A167499(n+3))`
-/

namespace A269205.P3117700316436237688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269201 (A167499 (n + 3)).toNat

end

end A269205.P3117700316436237688

/-!
# A269206: Number of 6Xn 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269206, there is no canonical definition to state claims against.
-/

/-! ## A269206.P3152610879708547023

`A269201(A056115(n)+21)`
-/

namespace A269206.P3152610879708547023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269201 (A056115 n + 21).toNat

end

end A269206.P3152610879708547023

/-!
# A269207: Number of 7Xn 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269207, there is no canonical definition to state claims against.
-/

/-! ## A269207.P625303221399495396

`A269201(A166136(n+5)+1)`
-/

namespace A269207.P625303221399495396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269201 (A166136 (n + 5) + 1).toNat

end

end A269207.P625303221399495396

/-!
# A269208: Number of n X n 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269208, there is no canonical definition to state claims against.
-/

/-! ## A269208.P16270489728253462731

`A269214(∑[4*n]+1)`
-/

namespace A269208.P16270489728253462731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269208.P16270489728253462731

/-! ## A269208.P15053689925342669224

`record[A003982(n)*A269214(n+1)]`
-/

namespace A269208.P15053689925342669224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A269214 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269208.P15053689925342669224

/-!
# A269209: Number of n X 3 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269209, there is no canonical definition to state claims against.
-/

/-! ## A269209.P10155747318959654218

`A269214(∑[n+3]+1)`
-/

namespace A269209.P10155747318959654218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269209.P10155747318959654218

/-! ## A269209.P14803841245445603328

`record[Δ[A269214(A130297(n+1))]]`
-/

namespace A269209.P14803841245445603328
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (A130297 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269209.P14803841245445603328

/-!
# A269210: Number of n X 4 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269210, there is no canonical definition to state claims against.
-/

/-! ## A269210.P12113705665030824414

`A269214(A141214(n+1))`
-/

namespace A269210.P12113705665030824414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (A141214 (n + 1)).toNat

end

end A269210.P12113705665030824414

/-!
# A269211: Number of nX5 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269211, there is no canonical definition to state claims against.
-/

/-! ## A269211.P8267456286359956509

`A269214(Δ[A264443(n)])`
-/

namespace A269211.P8267456286359956509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (f1 (n + 1) - f1 n).toNat

end

end A269211.P8267456286359956509

/-!
# A269212: Number of nX6 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269212, there is no canonical definition to state claims against.
-/

/-! ## A269212.P8254177163648662407

`A269214(A052905(n+3))`
-/

namespace A269212.P8254177163648662407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (A052905 (n + 3)).toNat

end

end A269212.P8254177163648662407

/-!
# A269213: Number of nX7 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269213, there is no canonical definition to state claims against.
-/

/-! ## A269213.P6056757010570985900

`A269214(A055999(n+4))`
-/

namespace A269213.P6056757010570985900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (A055999 (n + 4)).toNat

end

end A269213.P6056757010570985900

/-!
# A269214: T(n,k)=Number of nXk 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269214, there is no canonical definition to state claims against.
-/

/-! ## A269214.P7347850364977279486

`A269201(n+1)-4*A232955(n+1)`
-/

namespace A269214.P7347850364977279486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269201 (n + 1) - 4 * A232955 (n + 1)

end

end A269214.P7347850364977279486

/-! ## A269214.P15605048770787926219

`A269201(n+1)-A008574(A232955(n+1))`
-/

namespace A269214.P15605048770787926219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269201 (n + 1) - A008574 (A232955 (n + 1)).toNat

end

end A269214.P15605048770787926219

/-! ## A269214.P11585447114437932443

`A003137(A308463(n+1))*A269186(n+1)`
-/

namespace A269214.P11585447114437932443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (A308463 (n + 1)).toNat * A269186 (n + 1)

end

end A269214.P11585447114437932443

/-!
# A269215: Number of 2 X n 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269215, the canonical program `A269215.P14918010367798175228` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269215 has offset 1).

The definition of A269215 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269215.P14918010367798175228

`ogf((96x-192x^2+96x^3)/(1-10x+13x^2+60x^3+36x^4))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269215

/-- `ogf((96x-192x^2+96x^3)/(1-10x+13x^2+60x^3+36x^4))` -/
def P14918010367798175228.Spec : Prop :=
  ∀ n, P14918010367798175228.a n = A269215 (n + 1)

theorem P14918010367798175228.correct : P14918010367798175228.Spec := by
  intro n
  simp only [A269215, Nat.add_sub_cancel]

end A269215

/-! ## A269215.P7972137597065170788

`A269214(∑[n+1]+2)`
-/

namespace A269215.P7972137597065170788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A269215.P7972137597065170788

namespace A269215

/-- `A269214(∑[n+1]+2)` -/
def P7972137597065170788.Spec : Prop :=
  ∀ n, P7972137597065170788.a n = A269215 (n + 1)

end A269215

/-! ## A269215.P16155888220473987754

`record[A269214(A133263(∑[(-1)^(n%3)]))]`
-/

namespace A269215.P16155888220473987754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n % 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (A133263 (∑ j ∈ Finset.range (n + 1), f2 j).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269215.P16155888220473987754

namespace A269215

/-- `record[A269214(A133263(∑[(-1)^(n%3)]))]` -/
def P16155888220473987754.Spec : Prop :=
  ∀ n, P16155888220473987754.a n = A269215 (n + 1)

end A269215

/-! ## A269215.P2199907776201755373

`record[A269214(A133263(gcd(xor(1, n²), ∑[n])))]`
-/

namespace A269215.P2199907776201755373
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (A133263 (Nat.gcd (Nat.xor 1 (n ^ 2)) (∑ j ∈ Finset.range (n + 1), f2 j))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269215.P2199907776201755373

namespace A269215

/-- `record[A269214(A133263(gcd(xor(1, n²), ∑[n])))]` -/
def P2199907776201755373.Spec : Prop :=
  ∀ n, P2199907776201755373.a n = A269215 (n + 1)

end A269215

/-! ## A269215.P15733883871621339357

`record[(1-A284823(n+1))*A269214(n+1)]`
-/

namespace A269215.P15733883871621339357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A284823 (n + 1)) * A269214 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269215.P15733883871621339357

namespace A269215

/-- `record[(1-A284823(n+1))*A269214(n+1)]` -/
def P15733883871621339357.Spec : Prop :=
  ∀ n, P15733883871621339357.a n = A269215 (n + 1)

end A269215

/-!
# A269216: Number of 3Xn 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269216, there is no canonical definition to state claims against.
-/

/-! ## A269216.P255073071443591938

`A269214(∑[n+2]+4)`
-/

namespace A269216.P255073071443591938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A269216.P255073071443591938

/-!
# A269217: Number of 4 X n 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269217, there is no canonical definition to state claims against.
-/

/-! ## A269217.P3845678768061415059

`A269214(A141214(n)+7)`
-/

namespace A269217.P3845678768061415059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (A141214 n + 7).toNat

end

end A269217.P3845678768061415059

/-!
# A269218: Number of 5Xn 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269218, there is no canonical definition to state claims against.
-/

/-! ## A269218.P6745353313645070531

`A269214(A167499(n+3))`
-/

namespace A269218.P6745353313645070531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (A167499 (n + 3)).toNat

end

end A269218.P6745353313645070531

/-!
# A269219: Number of 6Xn 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269219, there is no canonical definition to state claims against.
-/

/-! ## A269219.P4795790316471784880

`A269214(A056115(n)+21)`
-/

namespace A269219.P4795790316471784880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (A056115 n + 21).toNat

end

end A269219.P4795790316471784880

/-!
# A269220: Number of 7Xn 0..3 arrays with some element plus some horizontally, diagonally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269220, there is no canonical definition to state claims against.
-/

/-! ## A269220.P14193125871240454424

`A269214(A166136(n+5)+1)`
-/

namespace A269220.P14193125871240454424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269214 (A166136 (n + 5) + 1).toNat

end

end A269220.P14193125871240454424

/-!
# A269221: Factorial of the sum of decimal digits of n.

The programs for A269221, the canonical program `A269221.P1374925129774373028` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269221 has offset 0).

The definition of A269221 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269221.P1374925129774373028

`A007953(n)!`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A269221

/-- `A007953(n)!` -/
def P1374925129774373028.Spec : Prop :=
  ∀ n, (P1374925129774373028.a n : ℤ) = A269221 n

theorem P1374925129774373028.correct : P1374925129774373028.Spec := by
  intro n
  simp only [A269221]

end A269221

/-! ## A269221.P16991346444194408351

`A000142(A007953(n))`
-/

namespace A269221.P16991346444194408351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (A007953 n).toNat

end

end A269221.P16991346444194408351

namespace A269221

/-- `A000142(A007953(n))` -/
def P16991346444194408351.Spec : Prop :=
  ∀ n, P16991346444194408351.a n = A269221 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16991346444194408351.correct : P16991346444194408351.Spec := by
  sequence_tactic Tactics.offset_window_closers [A269221] [A269221.P16991346444194408351.a, A269221.P1374925129774373028.a] []

end A269221

/-! ## A269221.P11814205944874321602

`∑{digits}[n, #]!`
-/

namespace A269221.P11814205944874321602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A269221.P11814205944874321602

namespace A269221

/-- `∑{digits}[n, #]!` -/
def P11814205944874321602.Spec : Prop :=
  ∀ n, (P11814205944874321602.a n : ℤ) = A269221 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11814205944874321602.correct : P11814205944874321602.Spec := by
  sequence_tactic Tactics.offset_window_closers [A269221] [A269221.P11814205944874321602.f1, A269221.P11814205944874321602.a, A269221.P1374925129774373028.a] []

end A269221

/-! ## A269221.P285517766416939810

`log(∏{digits}[n, exp(#)])!`
-/

namespace A269221.P285517766416939810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.log ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Real.exp (x : ℝ)).prod)).toNat

end

end A269221.P285517766416939810

namespace A269221

/-- `log(∏{digits}[n, exp(#)])!` -/
def P285517766416939810.Spec : Prop :=
  ∀ n, (P285517766416939810.a n : ℤ) = A269221 n

end A269221

/-! ## A269221.P12615847790396989566

`log2(∏{digits}[n, 2^#])!`
-/

namespace A269221.P12615847790396989566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.logb 2 ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 2 ^ x).prod : ℕ) : ℝ))).toNat

end

end A269221.P12615847790396989566

namespace A269221

/-- `log2(∏{digits}[n, 2^#])!` -/
def P12615847790396989566.Spec : Prop :=
  ∀ n, (P12615847790396989566.a n : ℤ) = A269221 n

end A269221

/-! ## A269221.P10716000893149570266

`val(∏{digits}[n, 2^#], 2)!`
-/

namespace A269221.P10716000893149570266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 2 ^ x).prod 2)

end

end A269221.P10716000893149570266

namespace A269221

/-- `val(∏{digits}[n, 2^#], 2)!` -/
def P10716000893149570266.Spec : Prop :=
  ∀ n, (P10716000893149570266.a n : ℤ) = A269221 n

end A269221

/-! ## A269221.P3571078388736199068

`sqrt(A118881(n))!`
-/

namespace A269221.P3571078388736199068
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.sqrt (A118881 n : ℝ))).toNat

end

end A269221.P3571078388736199068

namespace A269221

/-- `sqrt(A118881(n))!` -/
def P3571078388736199068.Spec : Prop :=
  ∀ n, (P3571078388736199068.a n : ℤ) = A269221 n

end A269221

/-! ## A269221.P16994276568636765364

`log2(A329562(n))!`
-/

namespace A269221.P16994276568636765364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.logb 2 (A329562 n : ℝ))).toNat

end

end A269221.P16994276568636765364

namespace A269221

/-- `log2(A329562(n))!` -/
def P16994276568636765364.Spec : Prop :=
  ∀ n, (P16994276568636765364.a n : ℤ) = A269221 n

end A269221

/-! ## A269221.P2274754399044101087

`A000142(∑{digits}[n, #])`
-/

namespace A269221.P2274754399044101087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A269221.P2274754399044101087

namespace A269221

/-- `A000142(∑{digits}[n, #])` -/
def P2274754399044101087.Spec : Prop :=
  ∀ n, P2274754399044101087.a n = A269221 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2274754399044101087.correct : P2274754399044101087.Spec := by
  sequence_tactic Tactics.offset_window_closers [A269221] [A269221.P2274754399044101087.f1, A269221.P2274754399044101087.a, A269221.P1374925129774373028.a] []

end A269221

/-! ## A269221.P17964613060480932842

`(A169805(n)/2)!`
-/

namespace A269221.P17964613060480932842
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway ((A169805 n : ℚ) / 2)).toNat

end

end A269221.P17964613060480932842

namespace A269221

/-- `(A169805(n)/2)!` -/
def P17964613060480932842.Spec : Prop :=
  ∀ n, (P17964613060480932842.a n : ℤ) = A269221 n

end A269221

/-! ## A269221.P16783599872348680052

`(A062028(n)-n)!`
-/

namespace A269221.P16783599872348680052
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A062028 n - (n : ℤ)).toNat

end

end A269221.P16783599872348680052

namespace A269221

/-- `(A062028(n)-n)!` -/
def P16783599872348680052.Spec : Prop :=
  ∀ n, (P16783599872348680052.a n : ℤ) = A269221 n

/-- Found by the tactic `unfold_references`. -/
theorem P16783599872348680052.correct : P16783599872348680052.Spec := by
  intro n
  simp only [A269221, Nat.add_sub_cancel, A269221.P16783599872348680052.a, A269221.P1374925129774373028.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A062028, A062028.P8420805724104474199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A269221

/-! ## A269221.P975182989811030932

`A214078(∑{digits}[n, #]²)`
-/

namespace A269221.P975182989811030932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214078 (((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum ^ 2)

end

end A269221.P975182989811030932

namespace A269221

/-- `A214078(∑{digits}[n, #]²)` -/
def P975182989811030932.Spec : Prop :=
  ∀ n, P975182989811030932.a n = A269221 n

end A269221

/-! ## A269221.P1884377039682791560

`A322225(∑{digits}[n, #]²)`
-/

namespace A269221.P1884377039682791560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322225 (((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum ^ 2)

end

end A269221.P1884377039682791560

namespace A269221

/-- `A322225(∑{digits}[n, #]²)` -/
def P1884377039682791560.Spec : Prop :=
  ∀ n, P1884377039682791560.a n = A269221 n

end A269221

/-! ## A269221.P18310378103059628488

`A322229(∑{digits}[n, #]²)`
-/

namespace A269221.P18310378103059628488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322229 (((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum ^ 2)

end

end A269221.P18310378103059628488

namespace A269221

/-- `A322229(∑{digits}[n, #]²)` -/
def P18310378103059628488.Spec : Prop :=
  ∀ n, P18310378103059628488.a n = A269221 n

end A269221

/-! ## A269221.P18110604835779553578

`A322235(∑{digits}[n, #]²)`
-/

namespace A269221.P18110604835779553578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322235 (((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum ^ 2)

end

end A269221.P18110604835779553578

namespace A269221

/-- `A322235(∑{digits}[n, #]²)` -/
def P18110604835779553578.Spec : Prop :=
  ∀ n, P18110604835779553578.a n = A269221 n

end A269221

/-! ## A269221.P2240811543201778685

`A322891(∑{digits}[n, #]²)`
-/

namespace A269221.P2240811543201778685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322891 (((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum ^ 2)

end

end A269221.P2240811543201778685

namespace A269221

/-- `A322891(∑{digits}[n, #]²)` -/
def P2240811543201778685.Spec : Prop :=
  ∀ n, P2240811543201778685.a n = A269221 n

end A269221

/-! ## A269221.P1553884169193255273

`A104150(∑{digits}[n, #]+1)`
-/

namespace A269221.P1553884169193255273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104150 (((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum + 1)

end

end A269221.P1553884169193255273

namespace A269221

/-- `A104150(∑{digits}[n, #]+1)` -/
def P1553884169193255273.Spec : Prop :=
  ∀ n, P1553884169193255273.a n = A269221 n

end A269221

/-! ## A269221.P11771703287241876501

`A081123(2*∑{digits}[n, #])`
-/

namespace A269221.P11771703287241876501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081123 (2 * ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum)

end

end A269221.P11771703287241876501

namespace A269221

/-- `A081123(2*∑{digits}[n, #])` -/
def P11771703287241876501.Spec : Prop :=
  ∀ n, P11771703287241876501.a n = A269221 n

end A269221

/-! ## A269221.P16932815952318609332

`A072346(A169805(n))`
-/

namespace A269221.P16932815952318609332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072346 (A169805 n).toNat

end

end A269221.P16932815952318609332

namespace A269221

/-- `A072346(A169805(n))` -/
def P16932815952318609332.Spec : Prop :=
  ∀ n, P16932815952318609332.a n = A269221 n

end A269221

/-!
# A269222: Period 4: repeat [1,9,8,9].

The programs for A269222, the canonical program `A269222.P9344918775292562836` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269222 has offset 1).

The definition of A269222 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A269222.anchor (n : ℕ) (hn : 1 ≤ n) : A269222 n = (([1, 9, 8, 9].getD ((n - 1) % 4) 0 : ℕ) : ℤ)` in `Proof.A269.A269222`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269222.P9344918775292562836

`a(n-4)` with `a(0)=1, a(1)=9, a(2)=8, a(3)=9`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269222

/-- `a(n-4)` -/
def P9344918775292562836.Spec : Prop :=
  ∀ n, (P9344918775292562836.a n : ℤ) = A269222 (n + 1)

theorem P9344918775292562836.correct : P9344918775292562836.Spec := by
  intro n
  simp only [A269222, Nat.add_sub_cancel]

end A269222

/-!
# A269223: Factorial of the sum of digits of n in base 3.

The programs for A269223, the canonical program `A269223.P14814624165986150479` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269223 has offset 0).

The definition of A269223 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269223.P14814624165986150479

`A000142(A053735(n))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A269223

/-- `A000142(A053735(n))` -/
def P14814624165986150479.Spec : Prop :=
  ∀ n, P14814624165986150479.a n = A269223 n

theorem P14814624165986150479.correct : P14814624165986150479.Spec := by
  intro n
  simp only [A269223]

end A269223

/-! ## A269223.P4257812258737692824

`(n-2*∑[val(abs(1-n)+1, 3)])!`
-/

namespace A269223.P4257812258737692824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (|1 - (n : ℤ)| + 1).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((n : ℤ) - ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ)).toNat

end

end A269223.P4257812258737692824

namespace A269223

/-- `(n-2*∑[val(abs(1-n)+1, 3)])!` -/
def P4257812258737692824.Spec : Prop :=
  ∀ n, (P4257812258737692824.a n : ℤ) = A269223 n

end A269223

/-! ## A269223.P11337531806191193863

`(3*n-∑[val(floor(3/acot(n))², 3)])!`
-/

namespace A269223.P11337531806191193863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (⌊3 / SequenceMachineLib.acot (n : ℝ)⌋ ^ 2).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((3 * n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A269223.P11337531806191193863

namespace A269223

/-- `(3*n-∑[val(floor(3/acot(n))², 3)])!` -/
def P11337531806191193863.Spec : Prop :=
  ∀ n, (P11337531806191193863.a n : ℤ) = A269223 n

end A269223

/-! ## A269223.P1920560033974913218

`A053735(n)!`
-/

namespace A269223.P1920560033974913218
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A053735 n).toNat

end

end A269223.P1920560033974913218

namespace A269223

/-- `A053735(n)!` -/
def P1920560033974913218.Spec : Prop :=
  ∀ n, (P1920560033974913218.a n : ℤ) = A269223 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1920560033974913218.correct : P1920560033974913218.Spec := by
  sequence_tactic Tactics.offset_window_closers [A269223] [A269223.P1920560033974913218.a, A269223.P14814624165986150479.a] []

end A269223

/-! ## A269223.P18177593303405113185

`A365722(3*n)!`
-/

namespace A269223.P18177593303405113185
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A365722 (3 * n)).toNat

end

end A269223.P18177593303405113185

namespace A269223

/-- `A365722(3*n)!` -/
def P18177593303405113185.Spec : Prop :=
  ∀ n, (P18177593303405113185.a n : ℤ) = A269223 n

end A269223

/-! ## A269223.P2506316705182579350

`(A230641(n)-n)!`
-/

namespace A269223.P2506316705182579350
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A230641 n - (n : ℤ)).toNat

end

end A269223.P2506316705182579350

namespace A269223

/-- `(A230641(n)-n)!` -/
def P2506316705182579350.Spec : Prop :=
  ∀ n, (P2506316705182579350.a n : ℤ) = A269223 n

/-- Found by the tactic `unfold_references`. -/
theorem P2506316705182579350.correct : P2506316705182579350.Spec := by
  intro n
  simp only [A269223, Nat.add_sub_cancel, A269223.P2506316705182579350.a, A269223.P14814624165986150479.a, A000142, A000142.P3272619076580183195.a, A053735, A053735.P3640341592284089632.a, A230641, A230641.P12572480448472300178.a, A054861, A054861.P6137810495506521191.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A269223

/-! ## A269223.P15080787555820930821

`(n-A344853(n))!`
-/

namespace A269223.P15080787555820930821
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((n : ℤ) - A344853 n).toNat

end

end A269223.P15080787555820930821

namespace A269223

/-- `(n-A344853(n))!` -/
def P15080787555820930821.Spec : Prop :=
  ∀ n, (P15080787555820930821.a n : ℤ) = A269223 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15080787555820930821.correct : P15080787555820930821.Spec := by
  sequence_tactic Tactics.offset_window_closers [A269223] [A269223.P15080787555820930821.a, A269223.P14814624165986150479.a] []

end A269223

/-! ## A269223.P3525661334339792177

`(A173523(n+1)-1)!`
-/

namespace A269223.P3525661334339792177
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A173523 (n + 1) - 1).toNat

end

end A269223.P3525661334339792177

namespace A269223

/-- `(A173523(n+1)-1)!` -/
def P3525661334339792177.Spec : Prop :=
  ∀ n, (P3525661334339792177.a n : ℤ) = A269223 n

/-- Found by the tactic `unfold_references`. -/
theorem P3525661334339792177.correct : P3525661334339792177.Spec := by
  intro n
  simp only [A269223, Nat.add_sub_cancel, A269223.P3525661334339792177.a, A269223.P14814624165986150479.a, A000142, A000142.P3272619076580183195.a, A053735, A053735.P3640341592284089632.a, A173523, A173523.P2383759421144788857.a, A054861, A054861.P6137810495506521191.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A269223

/-! ## A269223.P11850885554762245759

`A269224(A023717(n))`
-/

namespace A269223.P11850885554762245759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269224 (A023717 n).toNat

end

end A269223.P11850885554762245759

namespace A269223

/-- `A269224(A023717(n))` -/
def P11850885554762245759.Spec : Prop :=
  ∀ n, P11850885554762245759.a n = A269223 n

end A269223

/-! ## A269223.P4426623256446659553

`A093659(A325985(n))`
-/

namespace A269223.P4426623256446659553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093659 (A325985 n).toNat

end

end A269223.P4426623256446659553

namespace A269223

/-- `A093659(A325985(n))` -/
def P4426623256446659553.Spec : Prop :=
  ∀ n, P4426623256446659553.a n = A269223 n

end A269223

/-! ## A269223.P13076977962590525342

`A093659(A006288(n))`
-/

namespace A269223.P13076977962590525342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093659 (A006288 n).toNat

end

end A269223.P13076977962590525342

namespace A269223

/-- `A093659(A006288(n))` -/
def P13076977962590525342.Spec : Prop :=
  ∀ n, P13076977962590525342.a n = A269223 n

end A269223

/-! ## A269223.P10947510252459010788

`A269221(A038586(n))`
-/

namespace A269223.P10947510252459010788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269221 (A038586 n).toNat

end

end A269223.P10947510252459010788

namespace A269223

/-- `A269221(A038586(n))` -/
def P10947510252459010788.Spec : Prop :=
  ∀ n, P10947510252459010788.a n = A269223 n

end A269223

/-!
# A269224: Factorial of the sum of digits of n in base 4.

The programs for A269224, the canonical program `A269224.P2228145044449409064` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269224 has offset 0).

The definition of A269224 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A269224.P2228145044449409064

`A000142(A053737(n))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A269224

/-- `A000142(A053737(n))` -/
def P2228145044449409064.Spec : Prop :=
  ∀ n, P2228145044449409064.a n = A269224 n

theorem P2228145044449409064.correct : P2228145044449409064.Spec := by
  intro n
  simp only [A269224]

end A269224

/-! ## A269224.P18165666091883608968

`A053737(n)!`
-/

namespace A269224.P18165666091883608968
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A053737 n).toNat

end

end A269224.P18165666091883608968

namespace A269224

/-- `A053737(n)!` -/
def P18165666091883608968.Spec : Prop :=
  ∀ n, (P18165666091883608968.a n : ℤ) = A269224 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P18165666091883608968.correct : P18165666091883608968.Spec := by
  sequence_tactic Tactics.offset_window_closers [A269224] [A269224.P18165666091883608968.a, A269224.P2228145044449409064.a] []

end A269224

/-! ## A269224.P9150195861851260262

`(A230631(n)-n)!`
-/

namespace A269224.P9150195861851260262
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A230631 n - (n : ℤ)).toNat

end

end A269224.P9150195861851260262

namespace A269224

/-- `(A230631(n)-n)!` -/
def P9150195861851260262.Spec : Prop :=
  ∀ n, (P9150195861851260262.a n : ℤ) = A269224 n

/-- Found by the tactic `unfold_references`. -/
theorem P9150195861851260262.correct : P9150195861851260262.Spec := by
  intro n
  simp only [A269224, Nat.add_sub_cancel, A269224.P9150195861851260262.a, A269224.P2228145044449409064.a, A000142, A000142.P3272619076580183195.a, A053737, A053737.P2884229603739038868.a, A230631, A230631.P4210711857821606968.a, A054893, A054893.P4971289715501713883.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A269224

/-! ## A269224.P12111278244336637484

`∑{digits}[A007090(n), #]!`
-/

namespace A269224.P12111278244336637484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A269224.P12111278244336637484

namespace A269224

/-- `∑{digits}[A007090(n), #]!` -/
def P12111278244336637484.Spec : Prop :=
  ∀ n, (P12111278244336637484.a n : ℤ) = A269224 n

end A269224

/-! ## A269224.P2074050849795572729

`(n-3*A054893(n))!`
-/

namespace A269224.P2074050849795572729
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((n : ℤ) - 3 * A054893 n).toNat

end

end A269224.P2074050849795572729

namespace A269224

/-- `(n-3*A054893(n))!` -/
def P2074050849795572729.Spec : Prop :=
  ∀ n, (P2074050849795572729.a n : ℤ) = A269224 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2074050849795572729.correct : P2074050849795572729.Spec := by
  sequence_tactic Tactics.offset_window_closers [A269224] [A269224.P2074050849795572729.a, A269224.P2228145044449409064.a] []

end A269224

/-! ## A269224.P3338775116977917440

`(A139352(n)+∑[∑{e}[xor(n, -n), 2-#]])!`
-/

namespace A269224.P3338775116977917440
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, (2 - (Nat.factorization (f2 n).natAbs p : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A139352 n + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A269224.P3338775116977917440

namespace A269224

/-- `(A139352(n)+∑[∑{e}[xor(n, -n), 2-#]])!` -/
def P3338775116977917440.Spec : Prop :=
  ∀ n, (P3338775116977917440.a n : ℤ) = A269224 n

end A269224

/-! ## A269224.P1390982463941747067

`A104150(A053737(n)+1)`
-/

namespace A269224.P1390982463941747067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104150 (A053737 n + 1).toNat

end

end A269224.P1390982463941747067

namespace A269224

/-- `A104150(A053737(n)+1)` -/
def P1390982463941747067.Spec : Prop :=
  ∀ n, P1390982463941747067.a n = A269224 n

end A269224

/-! ## A269224.P12652673327658885234

`A269221(A007090(n))`
-/

namespace A269224.P12652673327658885234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269221 (A007090 n).toNat

end

end A269224.P12652673327658885234

namespace A269224

/-- `A269221(A007090(n))` -/
def P12652673327658885234.Spec : Prop :=
  ∀ n, P12652673327658885234.a n = A269224 n

end A269224

/-! ## A269224.P10543352509719620551

`(A173524(n+1)-1)!`
-/

namespace A269224.P10543352509719620551
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A173524 (n + 1) - 1).toNat

end

end A269224.P10543352509719620551

namespace A269224

/-- `(A173524(n+1)-1)!` -/
def P10543352509719620551.Spec : Prop :=
  ∀ n, (P10543352509719620551.a n : ℤ) = A269224 n

end A269224

/-! ## A269224.P14214168857748211507

`A130675(A101942(n))`
-/

namespace A269224.P14214168857748211507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130675 (A101942 n).toNat

end

end A269224.P14214168857748211507

namespace A269224

/-- `A130675(A101942(n))` -/
def P14214168857748211507.Spec : Prop :=
  ∀ n, P14214168857748211507.a n = A269224 n

end A269224

/-!
# A269225: Smallest k such that k! > 2^n.

The programs for A269225, the canonical program `A269225.P17468612033473441380` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269225 has offset 0).

The definition of A269225 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269225.P15010868390203517789

`fp[∑[log2(n+1)]]+1`
-/

namespace A269225.P15010868390203517789
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (n + 1 : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 + 1

end

end A269225.P15010868390203517789

namespace A269225

/-- `fp[∑[log2(n+1)]]+1` -/
def P15010868390203517789.Spec : Prop :=
  ∀ n, (P15010868390203517789.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P17468612033473441380

`char[ceil(∑[log2(n+1)])]+a(n-1)` with `a(0)=2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269225

/-- `char[ceil(∑[log2(n+1)])]+a(n-1)` -/
def P17468612033473441380.Spec : Prop :=
  ∀ n, (P17468612033473441380.a n : ℤ) = A269225 n

theorem P17468612033473441380.correct : P17468612033473441380.Spec := by
  intro n
  simp only [A269225]

end A269225

/-! ## A269225.P6186970913246372049

`fp[A003070(n)]`
-/

namespace A269225.P6186970913246372049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003070 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A269225.P6186970913246372049

namespace A269225

/-- `fp[A003070(n)]` -/
def P6186970913246372049.Spec : Prop :=
  ∀ n, (P6186970913246372049.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P2723168251554606496

`A020725(∑[char[A003070(n)]])`
-/

namespace A269225.P2723168251554606496
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003070 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269225.P2723168251554606496

namespace A269225

/-- `A020725(∑[char[A003070(n)]])` -/
def P2723168251554606496.Spec : Prop :=
  ∀ n, P2723168251554606496.a n = A269225 n

end A269225

/-! ## A269225.P2146325886298336827

`A028242(∑[2*char[A003070(n)]])`
-/

namespace A269225.P2146325886298336827
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003070 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A269225.P2146325886298336827

namespace A269225

/-- `A028242(∑[2*char[A003070(n)]])` -/
def P2146325886298336827.Spec : Prop :=
  ∀ n, P2146325886298336827.a n = A269225 n

end A269225

/-! ## A269225.P13017805465863319667

`∑[char[A003070(n)]-A336017(a(n-1))]` with `a(0)=2`
-/

namespace A269225.P13017805465863319667
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003070 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - A336017 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269225.P13017805465863319667

namespace A269225

/-- `∑[char[A003070(n)]-A336017(a(n-1))]` -/
def P13017805465863319667.Spec : Prop :=
  ∀ n, P13017805465863319667.a n = A269225 n

end A269225

/-! ## A269225.P3913948269001681557

`fp[log2(n!)]`
-/

namespace A269225.P3913948269001681557
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.factorial n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A269225.P3913948269001681557

namespace A269225

/-- `fp[log2(n!)]` -/
def P3913948269001681557.Spec : Prop :=
  ∀ n, (P3913948269001681557.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P16681069978178816963

`fp[log2(A000142(n))]`
-/

namespace A269225.P16681069978178816963
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A000142 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A269225.P16681069978178816963

namespace A269225

/-- `fp[log2(A000142(n))]` -/
def P16681069978178816963.Spec : Prop :=
  ∀ n, (P16681069978178816963.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P12086972851910124561

`fp[log2(A090583(n))]`
-/

namespace A269225.P12086972851910124561
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A090583 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A269225.P12086972851910124561

namespace A269225

/-- `fp[log2(A090583(n))]` -/
def P12086972851910124561.Spec : Prop :=
  ∀ n, (P12086972851910124561.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P2942875185549339491

`fp[log2(A095817(n))]`
-/

namespace A269225.P2942875185549339491
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A095817 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A269225.P2942875185549339491

namespace A269225

/-- `fp[log2(A095817(n))]` -/
def P2942875185549339491.Spec : Prop :=
  ∀ n, (P2942875185549339491.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P7679632284319901519

`fp[log2(A095818(n))]`
-/

namespace A269225.P7679632284319901519
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A095818 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A269225.P7679632284319901519

namespace A269225

/-- `fp[log2(A095818(n))]` -/
def P7679632284319901519.Spec : Prop :=
  ∀ n, (P7679632284319901519.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P5753570545528850196

`fp[log2(A129949(n))]`
-/

namespace A269225.P5753570545528850196
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A129949 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A269225.P5753570545528850196

namespace A269225

/-- `fp[log2(A129949(n))]` -/
def P5753570545528850196.Spec : Prop :=
  ∀ n, (P5753570545528850196.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P4709518735713158996

`fp[log2(A132647(n))]`
-/

namespace A269225.P4709518735713158996
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A132647 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A269225.P4709518735713158996

namespace A269225

/-- `fp[log2(A132647(n))]` -/
def P4709518735713158996.Spec : Prop :=
  ∀ n, (P4709518735713158996.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P4434252307210047777

`fp[log2(A177251(n))]`
-/

namespace A269225.P4434252307210047777
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A177251 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A269225.P4434252307210047777

namespace A269225

/-- `fp[log2(A177251(n))]` -/
def P4434252307210047777.Spec : Prop :=
  ∀ n, (P4434252307210047777.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P8714978607091856829

`fp[log2(A177253(n))]`
-/

namespace A269225.P8714978607091856829
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A177253 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A269225.P8714978607091856829

namespace A269225

/-- `fp[log2(A177253(n))]` -/
def P8714978607091856829.Spec : Prop :=
  ∀ n, (P8714978607091856829.a n : ℤ) = A269225 n

end A269225

/-! ## A269225.P11031869296469566582

`fp[log2(∏[n+1]/(n+1))]`
-/

namespace A269225.P11031869296469566582
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / (n + 1 : ℚ) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A269225.P11031869296469566582

namespace A269225

/-- `fp[log2(∏[n+1]/(n+1))]` -/
def P11031869296469566582.Spec : Prop :=
  ∀ n, (P11031869296469566582.a n : ℤ) = A269225 n

end A269225

/-!
# A269226: Period 6: repeat [3, 9, 6, 6, 9, 3].

The programs for A269226, the canonical program `A269226.P14483200775463609233` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269226 has offset 1).

The definition of A269226 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A269226.anchor (n : ℕ) (hn : 1 ≤ n) : A269226 n = (([3, 9, 6, 6, 9, 3].getD ((n - 1) % 6) 0 : ℕ) : ℤ)` in `Proof.A269.A269226`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269226.P14483200775463609233

`a(n-6)` with `a(0)=3, a(1)=9, a(2)=6, a(3)=6, a(4)=9, a(5)=3`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269226

/-- `a(n-6)` -/
def P14483200775463609233.Spec : Prop :=
  ∀ n, (P14483200775463609233.a n : ℤ) = A269226 (n + 1)

theorem P14483200775463609233.correct : P14483200775463609233.Spec := by
  intro n
  simp only [A269226, Nat.add_sub_cancel]

end A269226

/-!
# A269228: Number of nondirected diagonally convex polyominoes with perimeter 2n + 2.

The programs for A269228, there is no canonical definition to state claims against.
-/

/-! ## A269228.P6079194423148905488

`A026741(A151195(n)+A026724(n))`
-/

namespace A269228.P6079194423148905488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A151195 n + A026724 n).toNat

end

end A269228.P6079194423148905488

/-! ## A269228.P2915295850075852113

`A300763(A150639(n+1))`
-/

namespace A269228.P2915295850075852113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300763 (A150639 (n + 1)).toNat

end

end A269228.P2915295850075852113

/-!
# A269229: Decimal expansion of the sum of the alternating series of reciprocals of composite numbers.

The programs for A269229, there is no canonical definition to state claims against.
-/

/-! ## A269229.P8812063684474577635

`9-A275712(n)`
-/

namespace A269229.P8812063684474577635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A275712 n

end

end A269229.P8812063684474577635

/-!
# A269232: a(n) = (n + 1)*(6*n^2 + 15*n + 4)/2.

The programs for A269232, the canonical program `A269232.P6056888066640517290` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269232 has offset 0).

The definition of A269232 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(6*n²+15*n+4)/2` (program `A269232.P3606821106756377299`, by `A269232.P3606821106756377299.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269232.P6056888066640517290

`ogf((2+17x-x^2)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269232

/-- `ogf((2+17x-x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P6056888066640517290.Spec : Prop :=
  ∀ n, P6056888066640517290.a n = A269232 n

theorem P6056888066640517290.correct : P6056888066640517290.Spec := by
  intro n
  simp only [A269232]

end A269232

/-! ## A269232.P3606821106756377299

`(n+1)*(6*n²+15*n+4)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A269232.P3606821106756377299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (6 * n ^ 2 + 15 * n + 4) : ℚ) / 2

end

end A269232.P3606821106756377299

namespace A269232

/-- `(n+1)*(6*n²+15*n+4)/2` -/
def P3606821106756377299.Spec : Prop :=
  ∀ n, P3606821106756377299.a n = (A269232 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3606821106756377299.correct : P3606821106756377299.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269232, Nat.add_sub_cancel, A269232.P3606821106756377299.a, A269232.P6056888066640517290.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269232

/-! ## A269232.P10558152589510064284

`∑[or(2, (3*n+2)²-2)]`
-/

namespace A269232.P10558152589510064284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (((3 * n + 2) ^ 2 : ℤ) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269232.P10558152589510064284

namespace A269232

/-- `∑[or(2, (3*n+2)²-2)]` -/
def P10558152589510064284.Spec : Prop :=
  ∀ n, P10558152589510064284.a n = A269232 n

end A269232

/-! ## A269232.P2687046198394338991

`∑[∑[a(n-1)+18]+n]` with `a(0)=2`
-/

namespace A269232.P2687046198394338991
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (n - 1) + 18

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269232.P2687046198394338991

namespace A269232

/-- `∑[∑[a(n-1)+18]+n]` -/
def P2687046198394338991.Spec : Prop :=
  ∀ n, (P2687046198394338991.a n : ℤ) = A269232 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2687046198394338991.correct : P2687046198394338991.Spec := by
  sequence_tactic Tactics.offset_window_closers [A269232] [A269232.P2687046198394338991.f2, A269232.P2687046198394338991.f1, A269232.P2687046198394338991.a, A269232.P6056888066640517290.a] []

end A269232

/-! ## A269232.P5543929202514602478

`(2*n+n+2)²+a(n-1)-2` with `a(0)=2`
-/

namespace A269232.P5543929202514602478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ((2 * n + (n + 2)) ^ 2 : ℤ) + (a (n - 1) - 2)

end

end A269232.P5543929202514602478

namespace A269232

/-- `(2*n+n+2)²+a(n-1)-2` -/
def P5543929202514602478.Spec : Prop :=
  ∀ n, P5543929202514602478.a n = A269232 n

/-- Found by the tactic `generating_function`. -/
theorem P5543929202514602478.correct : P5543929202514602478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269232, Nat.add_sub_cancel, A269232.P5543929202514602478.a, A269232.P6056888066640517290.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269232

/-! ## A269232.P12767138923314787814

`∑[A016789(n)²-2]`
-/

namespace A269232.P12767138923314787814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 n ^ 2 - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269232.P12767138923314787814

namespace A269232

/-- `∑[A016789(n)²-2]` -/
def P12767138923314787814.Spec : Prop :=
  ∀ n, P12767138923314787814.a n = A269232 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12767138923314787814.correct : P12767138923314787814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269232] [A269232.P12767138923314787814.f1, A269232.P12767138923314787814.a, A269232.P6056888066640517290.a] [A016789, A016789.P8277564872725303677.a]

end A269232

/-! ## A269232.P2896801252028845132

`∑[A185939(n+1)-3]`
-/

namespace A269232.P2896801252028845132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185939 (n + 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269232.P2896801252028845132

namespace A269232

/-- `∑[A185939(n+1)-3]` -/
def P2896801252028845132.Spec : Prop :=
  ∀ n, P2896801252028845132.a n = A269232 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2896801252028845132.correct : P2896801252028845132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269232, Nat.add_sub_cancel, A269232.P2896801252028845132.f1, A269232.P2896801252028845132.a, A269232.P6056888066640517290.a, A185939, A185939.P12191819639223184938.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 17, -1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269232

/-! ## A269232.P5096746986868345128

`Δ[A264852(n)]+(n+1)²`
-/

namespace A269232.P5096746986868345128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264852 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ((n + 1) ^ 2 : ℤ)

end

end A269232.P5096746986868345128

namespace A269232

/-- `Δ[A264852(n)]+(n+1)²` -/
def P5096746986868345128.Spec : Prop :=
  ∀ n, P5096746986868345128.a n = A269232 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5096746986868345128.correct : P5096746986868345128.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269232, Nat.add_sub_cancel, A269232.P5096746986868345128.f1, A269232.P5096746986868345128.a, A269232.P6056888066640517290.a, A264852, A264852.P9857269522530241047.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [2, 17, -1] [1, -4, 6, -4, 1] [1, -5, 10, -10, 5, -1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269232

/-! ## A269232.P238369184587823732

`A294315(n+1)+∑[n-2]`
-/

namespace A269232.P238369184587823732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294315 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269232.P238369184587823732

namespace A269232

/-- `A294315(n+1)+∑[n-2]` -/
def P238369184587823732.Spec : Prop :=
  ∀ n, P238369184587823732.a n = A269232 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P238369184587823732.correct : P238369184587823732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269232] [A269232.P238369184587823732.f1, A269232.P238369184587823732.a, A269232.P6056888066640517290.a] [A294315, A294315.P3866111110080714343.a]

end A269232

/-! ## A269232.P1190031855225472766

`A024394(n+1)-2*(n+1)`
-/

namespace A269232.P1190031855225472766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024394 (n + 1) - (2 * (n + 1) : ℤ)

end

end A269232.P1190031855225472766

namespace A269232

/-- `A024394(n+1)-2*(n+1)` -/
def P1190031855225472766.Spec : Prop :=
  ∀ n, P1190031855225472766.a n = A269232 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1190031855225472766.correct : P1190031855225472766.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269232, Nat.add_sub_cancel, A269232.P1190031855225472766.a, A269232.P6056888066640517290.a, A024394, A024394.P10844495699878849543.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 17, -1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269232

/-! ## A269232.P5433511185250415063

`3*A002414(n+1)-(n+1)`
-/

namespace A269232.P5433511185250415063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002414 (n + 1) - (n + 1 : ℤ)

end

end A269232.P5433511185250415063

namespace A269232

/-- `3*A002414(n+1)-(n+1)` -/
def P5433511185250415063.Spec : Prop :=
  ∀ n, P5433511185250415063.a n = A269232 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5433511185250415063.correct : P5433511185250415063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269232] [A269232.P5433511185250415063.a, A269232.P6056888066640517290.a] [A002414, A002414.P8561750749900891247.a]

end A269232

/-! ## A269232.P5372822804236935666

`A209646(n+1)/3-(n+1)`
-/

namespace A269232.P5372822804236935666
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209646 (n + 1) : ℚ) / 3 - (n + 1 : ℚ)

end

end A269232.P5372822804236935666

namespace A269232

/-- `A209646(n+1)/3-(n+1)` -/
def P5372822804236935666.Spec : Prop :=
  ∀ n, P5372822804236935666.a n = (A269232 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5372822804236935666.correct : P5372822804236935666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269232] [A269232.P5372822804236935666.a, A269232.P6056888066640517290.a] [A209646, A209646.P16593754843951379940.a, A002414, A002414.P8561750749900891247.a]

end A269232

/-! ## A269232.P7338574760531270081

`∑[A194431(n+1)+(n+1)²]`
-/

namespace A269232.P7338574760531270081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194431 (n + 1) + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269232.P7338574760531270081

namespace A269232

/-- `∑[A194431(n+1)+(n+1)²]` -/
def P7338574760531270081.Spec : Prop :=
  ∀ n, P7338574760531270081.a n = A269232 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7338574760531270081.correct : P7338574760531270081.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269232, Nat.add_sub_cancel, A269232.P7338574760531270081.f1, A269232.P7338574760531270081.a, A269232.P6056888066640517290.a, A194431, A194431.P5303150014679859653.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 17, -1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A269232

/-! ## A269232.P1636883315848187938

`∑[(A016777(n)+1)²-1]-(n+1)`
-/

namespace A269232.P1636883315848187938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A016777 n + 1) ^ 2 - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A269232.P1636883315848187938

namespace A269232

/-- `∑[(A016777(n)+1)²-1]-(n+1)` -/
def P1636883315848187938.Spec : Prop :=
  ∀ n, P1636883315848187938.a n = A269232 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1636883315848187938.correct : P1636883315848187938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269232] [A269232.P1636883315848187938.f1, A269232.P1636883315848187938.a, A269232.P6056888066640517290.a] [A016777, A016777.P9931792138852554157.a]

end A269232

/-! ## A269232.P10732683005944403110

`(6*n+3)*A000217(n+1)-1-n`
-/

namespace A269232.P10732683005944403110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * n + 3 : ℤ) * A000217 (n + 1) - 1 - (n : ℤ)

end

end A269232.P10732683005944403110

namespace A269232

/-- `(6*n+3)*A000217(n+1)-1-n` -/
def P10732683005944403110.Spec : Prop :=
  ∀ n, P10732683005944403110.a n = A269232 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10732683005944403110.correct : P10732683005944403110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269232] [A269232.P10732683005944403110.a, A269232.P6056888066640517290.a] [A000217, A000217.P10269402890581615239.a]

end A269232

/-! ## A269232.P13567011990940012081

`A115519(n)+A001504(n)`
-/

namespace A269232.P13567011990940012081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115519 n + A001504 n

end

end A269232.P13567011990940012081

namespace A269232

/-- `A115519(n)+A001504(n)` -/
def P13567011990940012081.Spec : Prop :=
  ∀ n, P13567011990940012081.a n = A269232 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13567011990940012081.correct : P13567011990940012081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269232] [A269232.P13567011990940012081.a, A269232.P6056888066640517290.a] [A001504, A001504.P13639601878872911563.a, A115519, A115519.P13720756281229786258.a]

end A269232

/-! ## A269232.P5994222348530259627

`A130884(n)+A069130(n+1)`
-/

namespace A269232.P5994222348530259627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130884 n + A069130 (n + 1)

end

end A269232.P5994222348530259627

namespace A269232

/-- `A130884(n)+A069130(n+1)` -/
def P5994222348530259627.Spec : Prop :=
  ∀ n, P5994222348530259627.a n = A269232 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P5994222348530259627.correct : P5994222348530259627.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A269232] [A269232.P5994222348530259627.a, A269232.P6056888066640517290.a] [A069130, A069130.P10071785890437190694.a, A130884, A130884.P3109233479067967411.a]

end A269232

/-! ## A269232.P8638998304872041474

`A213772(n+1)+A090197(n)`
-/

namespace A269232.P8638998304872041474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213772 (n + 1) + A090197 n

end

end A269232.P8638998304872041474

namespace A269232

/-- `A213772(n+1)+A090197(n)` -/
def P8638998304872041474.Spec : Prop :=
  ∀ n, P8638998304872041474.a n = A269232 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8638998304872041474.correct : P8638998304872041474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269232] [A269232.P8638998304872041474.a, A269232.P6056888066640517290.a] [A090197, A090197.P16054348597824220922.a, A213772, A213772.P5510246262199692766.a]

end A269232

/-! ## A269232.P268192095849030400

`A163815(n)+A162256(n+1)`
-/

namespace A269232.P268192095849030400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163815 n + A162256 (n + 1)

end

end A269232.P268192095849030400

namespace A269232

/-- `A163815(n)+A162256(n+1)` -/
def P268192095849030400.Spec : Prop :=
  ∀ n, P268192095849030400.a n = A269232 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P268192095849030400.correct : P268192095849030400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269232] [A269232.P268192095849030400.a, A269232.P6056888066640517290.a] [A162256, A162256.P11135924603036935486.f1, A162256.P11135924603036935486.a, A163815, A163815.P6753554903624383614.a]

end A269232

/-! ## A269232.P13308040317338895050

`A317637(n)+A125200(n+1)`
-/

namespace A269232.P13308040317338895050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317637 n + A125200 (n + 1)

end

end A269232.P13308040317338895050

namespace A269232

/-- `A317637(n)+A125200(n+1)` -/
def P13308040317338895050.Spec : Prop :=
  ∀ n, P13308040317338895050.a n = A269232 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13308040317338895050.correct : P13308040317338895050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269232] [A269232.P13308040317338895050.a, A269232.P6056888066640517290.a] [A125200, A125200.P15027065757027609428.a, A317637, A317637.P12410921374359631461.a]

end A269232

/-!
# A269234: Record (maximal) gaps between primes of the form 10k + 3.

The programs for A269234, there is no canonical definition to state claims against.
-/

/-! ## A269234.P8745465395125729745

`A269236(n+1)-A269235(n+1)`
-/

namespace A269234.P8745465395125729745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269236 (n + 1) - A269235 (n + 1)

end

end A269234.P8745465395125729745

/-! ## A269234.P1260201889316433825

`record[A030431(n+2)-A030431(n+1)]`
-/

namespace A269234.P1260201889316433825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 2) - A030431 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269234.P1260201889316433825

/-! ## A269234.P2457330951176124356

`record[A030431(n+3)%A030431(n+2)]`
-/

namespace A269234.P2457330951176124356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030431 (n + 3)) (A030431 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269234.P2457330951176124356

/-! ## A269234.P12715191873935627776

`record[A045414(n+4)-A045414(n+3)]`
-/

namespace A269234.P12715191873935627776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 4) - A045414 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269234.P12715191873935627776

/-! ## A269234.P3325027234243757666

`10*lt[A243070(3*n+4), A241435(∑[2+n])]`
-/

namespace A269234.P3325027234243757666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243070 (3 * n + 4)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241435 (∑ j ∈ Finset.range (n + 1), f3 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A269234.P3325027234243757666

/-!
# A269235: Primes 10k + 3 preceding the maximal gaps in A269234.

The programs for A269235, there is no canonical definition to state claims against.
-/

/-! ## A269235.P14457866214573868965

`A269236(n+1)-A269234(n+1)`
-/

namespace A269235.P14457866214573868965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269236 (n + 1) - A269234 (n + 1)

end

end A269235.P14457866214573868965

/-! ## A269235.P16507058243070836067

`A269236(n+1)-record[A030431(n+2)-A030431(n+1)]`
-/

namespace A269235.P16507058243070836067
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 2) - A030431 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269236 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269235.P16507058243070836067

/-! ## A269235.P16280428810268705498

`A269236(n+1)-record[A045414(n+4)-A045414(n+3)]`
-/

namespace A269235.P16280428810268705498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 4) - A045414 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269236 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269235.P16280428810268705498

/-! ## A269235.P3280146081900386006

`A269236(n+1)-∑[10*A014963(A096840(n))]`
-/

namespace A269235.P3280146081900386006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A014963 (A096840 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269236 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269235.P3280146081900386006

/-!
# A269236: Primes 10k + 3 at the end of the maximal gaps in A269234.

The programs for A269236, there is no canonical definition to state claims against.
-/

/-! ## A269236.P5007289037599951970

`A269235(n+1)+A269234(n+1)`
-/

namespace A269236.P5007289037599951970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269235 (n + 1) + A269234 (n + 1)

end

end A269236.P5007289037599951970

/-! ## A269236.P12620577855605145340

`A269235(n+1)+record[A030431(n+2)-A030431(n+1)]`
-/

namespace A269236.P12620577855605145340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030431 (n + 2) - A030431 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269235 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269236.P12620577855605145340

/-! ## A269236.P15496114766763264593

`A269235(n+1)+record[A030431(n+3)%A030431(n+2)]`
-/

namespace A269236.P15496114766763264593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030431 (n + 3)) (A030431 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269235 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269236.P15496114766763264593

/-! ## A269236.P13020750550780028953

`A269235(n+1)+record[A045414(n+4)-A045414(n+3)]`
-/

namespace A269236.P13020750550780028953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 4) - A045414 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269235 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269236.P13020750550780028953

/-!
# A269237: a(n) = (n + 1)^2*(5*n^2 + 10*n + 2)/2.

The programs for A269237, the canonical program `A269237.P5983247258928371231` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269237 has offset 0).

The definition of A269237 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)²*(5*n²+10*n+2)/2` (program `A269237.P11350782798657220293`, by `A269237.P11350782798657220293.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269237.P10000917189315167852

`ogf((1+29x+29x^2+x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A269237.P10000917189315167852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 29, 29, 1] [1, -5, 10, -10, 5, -1] n

end

end A269237.P10000917189315167852

namespace A269237

/-- `ogf((1+29x+29x^2+x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10000917189315167852.Spec : Prop :=
  ∀ n, P10000917189315167852.a n = A269237 n

/-- Found by the tactic `generating_function`. -/
theorem P10000917189315167852.correct : P10000917189315167852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269237, Nat.add_sub_cancel, A269237.P10000917189315167852.a, A269237.P5983247258928371231.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269237

/-! ## A269237.P11350782798657220293

`(n+1)²*(5*n²+10*n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A269237.P11350782798657220293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 * (5 * n ^ 2 + 10 * n + 2) : ℚ) / 2

end

end A269237.P11350782798657220293

namespace A269237

/-- `(n+1)²*(5*n²+10*n+2)/2` -/
def P11350782798657220293.Spec : Prop :=
  ∀ n, P11350782798657220293.a n = (A269237 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11350782798657220293.correct : P11350782798657220293.Spec := by
  intro n
  simp only [A269237, Nat.add_sub_cancel, A269237.P11350782798657220293.a, A269237.P5983247258928371231.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A269237

/-! ## A269237.P416222707842987950

`∑[∑[or(1, 30*n²)]]+∑[n]`
-/

namespace A269237.P416222707842987950
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (30 * n ^ 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f3 j

end

end A269237.P416222707842987950

namespace A269237

/-- `∑[∑[or(1, 30*n²)]]+∑[n]` -/
def P416222707842987950.Spec : Prop :=
  ∀ n, (P416222707842987950.a n : ℤ) = A269237 n

end A269237

/-! ## A269237.P378461475172885765

`∑[∑[xor(1, 30*n²)]]+∑[n]`
-/

namespace A269237.P378461475172885765
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (30 * n ^ 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f3 j

end

end A269237.P378461475172885765

namespace A269237

/-- `∑[∑[xor(1, 30*n²)]]+∑[n]` -/
def P378461475172885765.Spec : Prop :=
  ∀ n, (P378461475172885765.a n : ℤ) = A269237 n

end A269237

/-! ## A269237.P5983247258928371231

`(n+1)²+5*C((n+1)², 2)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269237

/-- `(n+1)²+5*C((n+1)², 2)` -/
def P5983247258928371231.Spec : Prop :=
  ∀ n, (P5983247258928371231.a n : ℤ) = A269237 n

theorem P5983247258928371231.correct : P5983247258928371231.Spec := by
  intro n
  simp only [A269237]

end A269237

/-! ## A269237.P13184888743606346941

`∑[A005904(n)]`
-/

namespace A269237.P13184888743606346941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005904 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269237.P13184888743606346941

namespace A269237

/-- `∑[A005904(n)]` -/
def P13184888743606346941.Spec : Prop :=
  ∀ n, P13184888743606346941.a n = A269237 n

end A269237

/-! ## A269237.P17351797436024327579

`∑[∑[A005903(n)]]`
-/

namespace A269237.P17351797436024327579
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005903 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A269237.P17351797436024327579

namespace A269237

/-- `∑[∑[A005903(n)]]` -/
def P17351797436024327579.Spec : Prop :=
  ∀ n, P17351797436024327579.a n = A269237 n

end A269237

/-! ## A269237.P1127956031628112765

`(n+2)*A006564(n+1)-(n+1)`
-/

namespace A269237.P1127956031628112765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A006564 (n + 1) - (n + 1 : ℤ)

end

end A269237.P1127956031628112765

namespace A269237

/-- `(n+2)*A006564(n+1)-(n+1)` -/
def P1127956031628112765.Spec : Prop :=
  ∀ n, P1127956031628112765.a n = A269237 n

/-- Found by the tactic `unfold_references`. -/
theorem P1127956031628112765.correct : P1127956031628112765.Spec := by
  intro n
  simp only [A269237, Nat.add_sub_cancel, A269237.P1127956031628112765.a, A269237.P5983247258928371231.a, A006564, A006564.P15430177408506957222.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A269237

/-! ## A269237.P1335406740405513848

`A000217(n)+A000217(n+1)*A062786(n+1)`
-/

namespace A269237.P1335406740405513848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + A000217 (n + 1) * A062786 (n + 1)

end

end A269237.P1335406740405513848

namespace A269237

/-- `A000217(n)+A000217(n+1)*A062786(n+1)` -/
def P1335406740405513848.Spec : Prop :=
  ∀ n, P1335406740405513848.a n = A269237 n

/-- Found by the tactic `unfold_references`. -/
theorem P1335406740405513848.correct : P1335406740405513848.Spec := by
  intro n
  simp only [A269237, Nat.add_sub_cancel, A269237.P1335406740405513848.a, A269237.P5983247258928371231.a, A000217, A000217.P10269402890581615239.a, A062786, A062786.P7119948337593956357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A269237

/-! ## A269237.P14392245117741540489

`A083374(n+1)+A047928(n+2)+A000583(n+1)`
-/

namespace A269237.P14392245117741540489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083374 (n + 1) + A047928 (n + 2) + A000583 (n + 1)

end

end A269237.P14392245117741540489

namespace A269237

/-- `A083374(n+1)+A047928(n+2)+A000583(n+1)` -/
def P14392245117741540489.Spec : Prop :=
  ∀ n, P14392245117741540489.a n = A269237 n

end A269237

/-! ## A269237.P1215325818307369860

`A002593(n+1)+A002593(n+1)-A260810(n+1)`
-/

namespace A269237.P1215325818307369860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002593 (n + 1) + A002593 (n + 1) - A260810 (n + 1)

end

end A269237.P1215325818307369860

namespace A269237

/-- `A002593(n+1)+A002593(n+1)-A260810(n+1)` -/
def P1215325818307369860.Spec : Prop :=
  ∀ n, P1215325818307369860.a n = A269237 n

end A269237

/-! ## A269237.P3137276302065917143

`A172047(n+1)+A172047(n+1)-A063521(n+1)`
-/

namespace A269237.P3137276302065917143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172047 (n + 1) + A172047 (n + 1) - A063521 (n + 1)

end

end A269237.P3137276302065917143

namespace A269237

/-- `A172047(n+1)+A172047(n+1)-A063521(n+1)` -/
def P3137276302065917143.Spec : Prop :=
  ∀ n, P3137276302065917143.a n = A269237 n

end A269237

/-! ## A269237.P11712728558203658038

`A037270(n+1)+A047928(n+2)+A047928(n+2)`
-/

namespace A269237.P11712728558203658038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037270 (n + 1) + (A047928 (n + 2) + A047928 (n + 2))

end

end A269237.P11712728558203658038

namespace A269237

/-- `A037270(n+1)+A047928(n+2)+A047928(n+2)` -/
def P11712728558203658038.Spec : Prop :=
  ∀ n, P11712728558203658038.a n = A269237 n

end A269237

/-! ## A269237.P16856877698085420139

`A105636(2*n+1)+n*A002411(n+1)`
-/

namespace A269237.P16856877698085420139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105636 (2 * n + 1) + (n : ℤ) * A002411 (n + 1)

end

end A269237.P16856877698085420139

namespace A269237

/-- `A105636(2*n+1)+n*A002411(n+1)` -/
def P16856877698085420139.Spec : Prop :=
  ∀ n, P16856877698085420139.a n = A269237 n

end A269237

/-! ## A269237.P4979781184625820987

`A227970(2*(n+1))+A083374(n+1)`
-/

namespace A269237.P4979781184625820987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227970 (2 * (n + 1)) + A083374 (n + 1)

end

end A269237.P4979781184625820987

namespace A269237

/-- `A227970(2*(n+1))+A083374(n+1)` -/
def P4979781184625820987.Spec : Prop :=
  ∀ n, P4979781184625820987.a n = A269237 n

end A269237

/-! ## A269237.P2332116090892036633

`A000566((n+1)²)`
-/

namespace A269237.P2332116090892036633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000566 ((n + 1) ^ 2)

end

end A269237.P2332116090892036633

namespace A269237

/-- `A000566((n+1)²)` -/
def P2332116090892036633.Spec : Prop :=
  ∀ n, P2332116090892036633.a n = A269237 n

end A269237

/-! ## A269237.P18242336393981078001

`record[A000566((1-n)²)]`
-/

namespace A269237.P18242336393981078001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000566 ((1 - (n : ℤ)) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269237.P18242336393981078001

namespace A269237

/-- `record[A000566((1-n)²)]` -/
def P18242336393981078001.Spec : Prop :=
  ∀ n, P18242336393981078001.a n = A269237 n

end A269237

/-! ## A269237.P11196201620343109137

`A192136((n+1)²)-1`
-/

namespace A269237.P11196201620343109137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192136 ((n + 1) ^ 2) - 1

end

end A269237.P11196201620343109137

namespace A269237

/-- `A192136((n+1)²)-1` -/
def P11196201620343109137.Spec : Prop :=
  ∀ n, P11196201620343109137.a n = A269237 n

end A269237

/-!
# A269238: Record (maximal) gaps between primes of the form 10k + 7.

The programs for A269238, there is no canonical definition to state claims against.
-/

/-! ## A269238.P5421804444212869073

`A269240(n+1)-A269239(n+1)`
-/

namespace A269238.P5421804444212869073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269240 (n + 1) - A269239 (n + 1)

end

end A269238.P5421804444212869073

/-! ## A269238.P9466866046181338045

`record[A030432(n+2)-A030432(n+1)]`
-/

namespace A269238.P9466866046181338045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 2) - A030432 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269238.P9466866046181338045

/-! ## A269238.P12425294093065545978

`record[A045380(n+3)-A045380(n+2)]`
-/

namespace A269238.P12425294093065545978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045380 (n + 3) - A045380 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269238.P12425294093065545978

/-! ## A269238.P15299108706818484576

`10*A056792(A047009(n))`
-/

namespace A269238.P15299108706818484576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A056792 (A047009 n).toNat

end

end A269238.P15299108706818484576

/-!
# A269239: Primes 10k + 7 preceding the maximal gaps in A269238.

The programs for A269239, there is no canonical definition to state claims against.
-/

/-! ## A269239.P4187861009591849165

`A269240(n+1)-A269238(n+1)`
-/

namespace A269239.P4187861009591849165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269240 (n + 1) - A269238 (n + 1)

end

end A269239.P4187861009591849165

/-! ## A269239.P3256674733143826035

`A269240(n+1)-record[A030432(n+2)-A030432(n+1)]`
-/

namespace A269239.P3256674733143826035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 2) - A030432 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269240 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269239.P3256674733143826035

/-! ## A269239.P7326274714302130535

`A269240(n+1)-record[Δ[A030432(n+1)]]`
-/

namespace A269239.P7326274714302130535
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269240 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269239.P7326274714302130535

/-! ## A269239.P9947400522988219998

`A269240(n+1)-record[A045380(n+3)-A045380(n+2)]`
-/

namespace A269239.P9947400522988219998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045380 (n + 3) - A045380 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269240 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269239.P9947400522988219998

/-!
# A269240: Primes 10k + 7 at the end of the maximal gaps in A269238.

The programs for A269240, there is no canonical definition to state claims against.
-/

/-! ## A269240.P17373124237302564256

`A269239(n+1)+A269238(n+1)`
-/

namespace A269240.P17373124237302564256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269239 (n + 1) + A269238 (n + 1)

end

end A269240.P17373124237302564256

/-! ## A269240.P11544634275911489632

`A269239(n+1)+record[A030432(n+2)-A030432(n+1)]`
-/

namespace A269240.P11544634275911489632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 2) - A030432 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269239 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269240.P11544634275911489632

/-! ## A269240.P2199459706755941292

`A269239(n+1)+record[Δ[A030432(n+1)]]`
-/

namespace A269240.P2199459706755941292
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269239 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269240.P2199459706755941292

/-! ## A269240.P8001344880061404012

`A269239(n+1)+record[A045380(n+3)-A045380(n+2)]`
-/

namespace A269240.P8001344880061404012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045380 (n + 3) - A045380 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269239 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269240.P8001344880061404012

/-!
# A269241: Number of times the digit 1 appears in the decimal expansion of n^3.

The programs for A269241, the canonical program `A269241.P11070152512614251641` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269241 has offset 0).

The definition of A269241 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A268643, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A269241.P11070152512614251641

`A268643(n^3)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A269241

/-- `A268643(n^3)` -/
def P11070152512614251641.Spec : Prop :=
  ∀ n, P11070152512614251641.a n = A269241 n

theorem P11070152512614251641.correct : P11070152512614251641.Spec := by
  intro n
  simp only [A269241]

end A269241

/-! ## A269241.P9544274486884464578

`∑{digits}[n^3, C(C(2, #), 2)]`
-/

namespace A269241.P9544274486884464578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.choose (Nat.choose 2 x) 2).sum

end

end A269241.P9544274486884464578

namespace A269241

/-- `∑{digits}[n^3, C(C(2, #), 2)]` -/
def P9544274486884464578.Spec : Prop :=
  ∀ n, (P9544274486884464578.a n : ℤ) = A269241 n

end A269241

/-! ## A269241.P944768591207749625

`∑{digits}[n^3, and(#, #!²)]`
-/

namespace A269241.P944768591207749625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.land x (Nat.factorial x ^ 2)).sum

end

end A269241.P944768591207749625

namespace A269241

/-- `∑{digits}[n^3, and(#, #!²)]` -/
def P944768591207749625.Spec : Prop :=
  ∀ n, (P944768591207749625.a n : ℤ) = A269241 n

end A269241

/-! ## A269241.P12075408083635340879

`∑{digits}[n*n², val(#+8, 9)]`
-/

namespace A269241.P12075408083635340879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => SequenceMachineLib.valuation (x + 8) 9).sum

end

end A269241.P12075408083635340879

namespace A269241

/-- `∑{digits}[n*n², val(#+8, 9)]` -/
def P12075408083635340879.Spec : Prop :=
  ∀ n, (P12075408083635340879.a n : ℤ) = A269241 n

/-- Found by the tactic `unfold_references`. -/
theorem P12075408083635340879.correct : P12075408083635340879.Spec := by
  intro n
  simp only [A269241, Nat.add_sub_cancel, A269241.P12075408083635340879.f1, A269241.P12075408083635340879.a, A269241.P11070152512614251641.a, A268643, A268643.P17597955422080004304.f1, A268643.P17597955422080004304.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A269241

/-! ## A269241.P14533853398355603468

`∑{digits}[n^3, A033683(#)]`
-/

namespace A269241.P14533853398355603468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A033683 x).sum

end

end A269241.P14533853398355603468

namespace A269241

/-- `∑{digits}[n^3, A033683(#)]` -/
def P14533853398355603468.Spec : Prop :=
  ∀ n, P14533853398355603468.a n = A269241 n

end A269241

/-! ## A269241.P1438901316361766625

`∑{digits}[n^3, A063524(#)]`
-/

namespace A269241.P1438901316361766625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A063524 x).sum

end

end A269241.P1438901316361766625

namespace A269241

/-- `∑{digits}[n^3, A063524(#)]` -/
def P1438901316361766625.Spec : Prop :=
  ∀ n, P1438901316361766625.a n = A269241 n

end A269241

/-! ## A269241.P13074556601738997131

`∑{digits}[n^3, A178333(#)]`
-/

namespace A269241.P13074556601738997131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A178333 x).sum

end

end A269241.P13074556601738997131

namespace A269241

/-- `∑{digits}[n^3, A178333(#)]` -/
def P13074556601738997131.Spec : Prop :=
  ∀ n, P13074556601738997131.a n = A269241 n

end A269241

/-! ## A269241.P8224427574535912152

`∑{digits}[n^3, A326168(#)]`
-/

namespace A269241.P8224427574535912152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A326168 x).sum

end

end A269241.P8224427574535912152

namespace A269241

/-- `∑{digits}[n^3, A326168(#)]` -/
def P8224427574535912152.Spec : Prop :=
  ∀ n, P8224427574535912152.a n = A269241 n

end A269241

/-! ## A269241.P8963694465695238794

`∑{digits}[n^3, C(#, A000032(#))]`
-/

namespace A269241.P8963694465695238794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.choose x (A000032 x).toNat).sum

end

end A269241.P8963694465695238794

namespace A269241

/-- `∑{digits}[n^3, C(#, A000032(#))]` -/
def P8963694465695238794.Spec : Prop :=
  ∀ n, (P8963694465695238794.a n : ℤ) = A269241 n

end A269241

/-! ## A269241.P3616495647653572793

`∑{digits}[A000578(n), A030215(#)]`
-/

namespace A269241.P3616495647653572793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A030215 x).sum

end

end A269241.P3616495647653572793

namespace A269241

/-- `∑{digits}[A000578(n), A030215(#)]` -/
def P3616495647653572793.Spec : Prop :=
  ∀ n, P3616495647653572793.a n = A269241 n

end A269241

/-! ## A269241.P4260391849725809237

`∑{digits}[A000578(n), A030217(#)]`
-/

namespace A269241.P4260391849725809237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A030217 x).sum

end

end A269241.P4260391849725809237

namespace A269241

/-- `∑{digits}[A000578(n), A030217(#)]` -/
def P4260391849725809237.Spec : Prop :=
  ∀ n, P4260391849725809237.a n = A269241 n

end A269241

/-! ## A269241.P14037967610219987701

`∑{digits}[A000578(n), A181499(#)]`
-/

namespace A269241.P14037967610219987701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A181499 x).sum

end

end A269241.P14037967610219987701

namespace A269241

/-- `∑{digits}[A000578(n), A181499(#)]` -/
def P14037967610219987701.Spec : Prop :=
  ∀ n, P14037967610219987701.a n = A269241 n

end A269241

/-!
# A269242: Number of times the digit 2 appears in the decimal expansion of n^3.

The programs for A269242, the canonical program `A269242.P14846144689689619762` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269242 has offset 0).

The definition of A269242 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269242.P7349295159090234871

`∑{digits}[n*n², val(#+6, 8)]`
-/

namespace A269242.P7349295159090234871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => SequenceMachineLib.valuation (x + 6) 8).sum

end

end A269242.P7349295159090234871

namespace A269242

/-- `∑{digits}[n*n², val(#+6, 8)]` -/
def P7349295159090234871.Spec : Prop :=
  ∀ n, (P7349295159090234871.a n : ℤ) = A269242 n

end A269242

/-! ## A269242.P14067536638865367099

`val(∏{digits}[n*n², #+53], 11)`
-/

namespace A269242.P14067536638865367099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x + 53).prod 11

end

end A269242.P14067536638865367099

namespace A269242

/-- `val(∏{digits}[n*n², #+53], 11)` -/
def P14067536638865367099.Spec : Prop :=
  ∀ n, (P14067536638865367099.a n : ℤ) = A269242 n

end A269242

/-! ## A269242.P10421179660227998054

`∑{digits}[n^3, A080300(#)]`
-/

namespace A269242.P10421179660227998054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A080300 x).sum

end

end A269242.P10421179660227998054

namespace A269242

/-- `∑{digits}[n^3, A080300(#)]` -/
def P10421179660227998054.Spec : Prop :=
  ∀ n, P10421179660227998054.a n = A269242 n

end A269242

/-! ## A269242.P331757352546406283

`∑{digits}[n*n², A251765(#)]`
-/

namespace A269242.P331757352546406283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A251765 x).sum

end

end A269242.P331757352546406283

namespace A269242

/-- `∑{digits}[n*n², A251765(#)]` -/
def P331757352546406283.Spec : Prop :=
  ∀ n, P331757352546406283.a n = A269242 n

end A269242

/-! ## A269242.P17723974432940592407

`∑{digits}[n^3, A255404(#)-1]`
-/

namespace A269242.P17723974432940592407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A255404 x - 1).sum

end

end A269242.P17723974432940592407

namespace A269242

/-- `∑{digits}[n^3, A255404(#)-1]` -/
def P17723974432940592407.Spec : Prop :=
  ∀ n, P17723974432940592407.a n = A269242 n

end A269242

/-! ## A269242.P867591576973914469

`∑{digits}[n^3, A316867(3*#)]`
-/

namespace A269242.P867591576973914469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A316867 (3 * x)).sum

end

end A269242.P867591576973914469

namespace A269242

/-- `∑{digits}[n^3, A316867(3*#)]` -/
def P867591576973914469.Spec : Prop :=
  ∀ n, P867591576973914469.a n = A269242 n

end A269242

/-! ## A269242.P16649582155374907055

`∑{digits}[n^3, and(1, A001866(#))]`
-/

namespace A269242.P16649582155374907055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Int.land 1 (A001866 x)).sum

end

end A269242.P16649582155374907055

namespace A269242

/-- `∑{digits}[n^3, and(1, A001866(#))]` -/
def P16649582155374907055.Spec : Prop :=
  ∀ n, P16649582155374907055.a n = A269242 n

end A269242

/-! ## A269242.P14733891475461112615

`∑{digits}[A000578(n), A185012(#)]`
-/

namespace A269242.P14733891475461112615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A185012 x).sum

end

end A269242.P14733891475461112615

namespace A269242

/-- `∑{digits}[A000578(n), A185012(#)]` -/
def P14733891475461112615.Spec : Prop :=
  ∀ n, P14733891475461112615.a n = A269242 n

end A269242

/-! ## A269242.P16820121349623527844

`∑{digits}[A000578(n), A008437(#+1)]`
-/

namespace A269242.P16820121349623527844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A008437 (x + 1)).sum

end

end A269242.P16820121349623527844

namespace A269242

/-- `∑{digits}[A000578(n), A008437(#+1)]` -/
def P16820121349623527844.Spec : Prop :=
  ∀ n, P16820121349623527844.a n = A269242 n

end A269242

/-! ## A269242.P9628506397429164211

`∑{digits}[A000578(n), A045840(#+1)]`
-/

namespace A269242.P9628506397429164211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A045840 (x + 1)).sum

end

end A269242.P9628506397429164211

namespace A269242

/-- `∑{digits}[A000578(n), A045840(#+1)]` -/
def P9628506397429164211.Spec : Prop :=
  ∀ n, P9628506397429164211.a n = A269242 n

end A269242

/-! ## A269242.P4506447339268812028

`∑{digits}[A000578(n), A193243(#+1)]`
-/

namespace A269242.P4506447339268812028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A193243 (x + 1)).sum

end

end A269242.P4506447339268812028

namespace A269242

/-- `∑{digits}[A000578(n), A193243(#+1)]` -/
def P4506447339268812028.Spec : Prop :=
  ∀ n, P4506447339268812028.a n = A269242 n

end A269242

/-! ## A269242.P9551806991971808955

`∑{digits}[A000578(n), A316864(#+1)]`
-/

namespace A269242.P9551806991971808955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A316864 (x + 1)).sum

end

end A269242.P9551806991971808955

namespace A269242

/-- `∑{digits}[A000578(n), A316864(#+1)]` -/
def P9551806991971808955.Spec : Prop :=
  ∀ n, P9551806991971808955.a n = A269242 n

end A269242

/-! ## A269242.P14846144689689619762

`∑{digits}[A000578(n), A003982(#+2)]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A269242

/-- `∑{digits}[A000578(n), A003982(#+2)]` -/
def P14846144689689619762.Spec : Prop :=
  ∀ n, P14846144689689619762.a n = A269242 n

theorem P14846144689689619762.correct : P14846144689689619762.Spec := by
  intro n
  simp only [A269242]

end A269242

/-! ## A269242.P13890342704211235468

`∑{digits}[n*n², A051344(A006369(#))]`
-/

namespace A269242.P13890342704211235468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A051344 (A006369 x).toNat).sum

end

end A269242.P13890342704211235468

namespace A269242

/-- `∑{digits}[n*n², A051344(A006369(#))]` -/
def P13890342704211235468.Spec : Prop :=
  ∀ n, P13890342704211235468.a n = A269242 n

end A269242

/-! ## A269242.P3074803958670072806

`∑{digits}[n*n², A316864(A007913(#+1))]`
-/

namespace A269242.P3074803958670072806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A316864 (A007913 (x + 1)).toNat).sum

end

end A269242.P3074803958670072806

namespace A269242

/-- `∑{digits}[n*n², A316864(A007913(#+1))]` -/
def P3074803958670072806.Spec : Prop :=
  ∀ n, P3074803958670072806.a n = A269242 n

end A269242

/-! ## A269242.P2170251516077229776

`∑{digits}[A000578(n), A316869(A000578(#))]`
-/

namespace A269242.P2170251516077229776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A316869 (A000578 x).toNat).sum

end

end A269242.P2170251516077229776

namespace A269242

/-- `∑{digits}[A000578(n), A316869(A000578(#))]` -/
def P2170251516077229776.Spec : Prop :=
  ∀ n, P2170251516077229776.a n = A269242 n

end A269242

/-!
# A269243: Number of times the digit 3 appears in the decimal expansion of n^3.

The programs for A269243, the canonical program `A269243.P7565114935221747975` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269243 has offset 0).

The definition of A269243 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269243.P7565114935221747975

`∑{digits}[n^3, val(#+4, 7)]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269243

/-- `∑{digits}[n^3, val(#+4, 7)]` -/
def P7565114935221747975.Spec : Prop :=
  ∀ n, (P7565114935221747975.a n : ℤ) = A269243 n

theorem P7565114935221747975.correct : P7565114935221747975.Spec := by
  intro n
  simp only [A269243]

end A269243

/-! ## A269243.P1329884266203310962

`∑{digits}[n^3, A008437(#)]`
-/

namespace A269243.P1329884266203310962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A008437 x).sum

end

end A269243.P1329884266203310962

namespace A269243

/-- `∑{digits}[n^3, A008437(#)]` -/
def P1329884266203310962.Spec : Prop :=
  ∀ n, P1329884266203310962.a n = A269243 n

end A269243

/-! ## A269243.P7846512290757884718

`∑{digits}[n^3, A025456(#)]`
-/

namespace A269243.P7846512290757884718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A025456 x).sum

end

end A269243.P7846512290757884718

namespace A269243

/-- `∑{digits}[n^3, A025456(#)]` -/
def P7846512290757884718.Spec : Prop :=
  ∀ n, P7846512290757884718.a n = A269243 n

end A269243

/-! ## A269243.P3991615103905888925

`∑{digits}[n^3, A045840(#)]`
-/

namespace A269243.P3991615103905888925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A045840 x).sum

end

end A269243.P3991615103905888925

namespace A269243

/-- `∑{digits}[n^3, A045840(#)]` -/
def P3991615103905888925.Spec : Prop :=
  ∀ n, P3991615103905888925.a n = A269243 n

end A269243

/-! ## A269243.P12054467490009790760

`∑{digits}[n^3, A051344(#)]`
-/

namespace A269243.P12054467490009790760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A051344 x).sum

end

end A269243.P12054467490009790760

namespace A269243

/-- `∑{digits}[n^3, A051344(#)]` -/
def P12054467490009790760.Spec : Prop :=
  ∀ n, P12054467490009790760.a n = A269243 n

end A269243

/-! ## A269243.P14537875527629299473

`∑{digits}[n^3, A316864(#)]`
-/

namespace A269243.P14537875527629299473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A316864 x).sum

end

end A269243.P14537875527629299473

namespace A269243

/-- `∑{digits}[n^3, A316864(#)]` -/
def P14537875527629299473.Spec : Prop :=
  ∀ n, P14537875527629299473.a n = A269243 n

end A269243

/-! ## A269243.P14546098400944616914

`∑{digits}[n*n², A011702(#²)]`
-/

namespace A269243.P14546098400944616914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A011702 (x ^ 2)).sum

end

end A269243.P14546098400944616914

namespace A269243

/-- `∑{digits}[n*n², A011702(#²)]` -/
def P14546098400944616914.Spec : Prop :=
  ∀ n, P14546098400944616914.a n = A269243 n

end A269243

/-! ## A269243.P530164839632766714

`∑{digits}[A000578(n), A193243(#)]`
-/

namespace A269243.P530164839632766714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A193243 x).sum

end

end A269243.P530164839632766714

namespace A269243

/-- `∑{digits}[A000578(n), A193243(#)]` -/
def P530164839632766714.Spec : Prop :=
  ∀ n, P530164839632766714.a n = A269243 n

end A269243

/-! ## A269243.P1582325847570561428

`∑{digits}[A000578(n), A003982(#+1)]`
-/

namespace A269243.P1582325847570561428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A003982 (x + 1)).sum

end

end A269243.P1582325847570561428

namespace A269243

/-- `∑{digits}[A000578(n), A003982(#+1)]` -/
def P1582325847570561428.Spec : Prop :=
  ∀ n, P1582325847570561428.a n = A269243 n

end A269243

/-! ## A269243.P17958792323834352474

`∑{digits}[n^3, A115346(A000045(#))%2]`
-/

namespace A269243.P17958792323834352474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Int.tmod (A115346 (A000045 x).toNat) 2).sum

end

end A269243.P17958792323834352474

namespace A269243

/-- `∑{digits}[n^3, A115346(A000045(#))%2]` -/
def P17958792323834352474.Spec : Prop :=
  ∀ n, P17958792323834352474.a n = A269243 n

end A269243

/-!
# A269244: Number of times the digit 4 appears in the decimal expansion of n^3.

The programs for A269244, the canonical program `A269244.P13071982595472903123` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269244 has offset 0).

The definition of A269244 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269244.P12261610033228103887

`val(∏{digits}[n^3, #+3], 7)`
-/

namespace A269244.P12261610033228103887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x + 3).prod 7

end

end A269244.P12261610033228103887

namespace A269244

/-- `val(∏{digits}[n^3, #+3], 7)` -/
def P12261610033228103887.Spec : Prop :=
  ∀ n, (P12261610033228103887.a n : ℤ) = A269244 n

end A269244

/-! ## A269244.P4318657534624311147

`∑{digits}[n*n², val(#+2, 6)]`
-/

namespace A269244.P4318657534624311147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => SequenceMachineLib.valuation (x + 2) 6).sum

end

end A269244.P4318657534624311147

namespace A269244

/-- `∑{digits}[n*n², val(#+2, 6)]` -/
def P4318657534624311147.Spec : Prop :=
  ∀ n, (P4318657534624311147.a n : ℤ) = A269244 n

end A269244

/-! ## A269244.P13071982595472903123

`∑{digits}[n^3, A004198(#)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A269244

/-- `∑{digits}[n^3, A004198(#)]` -/
def P13071982595472903123.Spec : Prop :=
  ∀ n, P13071982595472903123.a n = A269244 n

theorem P13071982595472903123.correct : P13071982595472903123.Spec := by
  intro n
  simp only [A269244]

end A269244

/-! ## A269244.P5719025675413801147

`∑{digits}[n^3, A316865(#)]`
-/

namespace A269244.P5719025675413801147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A316865 x).sum

end

end A269244.P5719025675413801147

namespace A269244

/-- `∑{digits}[n^3, A316865(#)]` -/
def P5719025675413801147.Spec : Prop :=
  ∀ n, P5719025675413801147.a n = A269244 n

end A269244

/-! ## A269244.P16841598712881528487

`∑{digits}[n^3, A024326(#+1)]`
-/

namespace A269244.P16841598712881528487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A024326 (x + 1)).sum

end

end A269244.P16841598712881528487

namespace A269244

/-- `∑{digits}[n^3, A024326(#+1)]` -/
def P16841598712881528487.Spec : Prop :=
  ∀ n, P16841598712881528487.a n = A269244 n

end A269244

/-! ## A269244.P3601301202087835153

`∑{digits}[n*n², A084863(#+1)]`
-/

namespace A269244.P3601301202087835153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A084863 (x + 1)).sum

end

end A269244.P3601301202087835153

namespace A269244

/-- `∑{digits}[n*n², A084863(#+1)]` -/
def P3601301202087835153.Spec : Prop :=
  ∀ n, P3601301202087835153.a n = A269244 n

end A269244

/-! ## A269244.P7664576365861784062

`∑{digits}[A000578(n), A025457(#)]`
-/

namespace A269244.P7664576365861784062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025457 x).sum

end

end A269244.P7664576365861784062

namespace A269244

/-- `∑{digits}[A000578(n), A025457(#)]` -/
def P7664576365861784062.Spec : Prop :=
  ∀ n, P7664576365861784062.a n = A269244 n

end A269244

/-! ## A269244.P10642380266931744334

`∑{digits}[A017271(n), A025457(#)]`
-/

namespace A269244.P10642380266931744334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025457 x).sum

end

end A269244.P10642380266931744334

namespace A269244

/-- `∑{digits}[A017271(n), A025457(#)]` -/
def P10642380266931744334.Spec : Prop :=
  ∀ n, P10642380266931744334.a n = A269244 n

end A269244

/-! ## A269244.P5041953798576287686

`∑{digits}[A032554(n), A025457(#)]`
-/

namespace A269244.P5041953798576287686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032554 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025457 x).sum

end

end A269244.P5041953798576287686

namespace A269244

/-- `∑{digits}[A032554(n), A025457(#)]` -/
def P5041953798576287686.Spec : Prop :=
  ∀ n, P5041953798576287686.a n = A269244 n

end A269244

/-! ## A269244.P16880600520483774001

`∑{digits}[n^3, A189668(A189779(#+1)+1)]`
-/

namespace A269244.P16880600520483774001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A189668 (A189779 (x + 1) + 1).toNat).sum

end

end A269244.P16880600520483774001

namespace A269244

/-- `∑{digits}[n^3, A189668(A189779(#+1)+1)]` -/
def P16880600520483774001.Spec : Prop :=
  ∀ n, P16880600520483774001.a n = A269244 n

end A269244

/-! ## A269244.P11607564725827319554

`∑{digits}[A000578(n), A186084(A007318(#))]`
-/

namespace A269244.P11607564725827319554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A186084 (A007318 x).toNat).sum

end

end A269244.P11607564725827319554

namespace A269244

/-- `∑{digits}[A000578(n), A186084(A007318(#))]` -/
def P11607564725827319554.Spec : Prop :=
  ∀ n, P11607564725827319554.a n = A269244 n

end A269244

/-!
# A269245: Number of times the digit 5 appears in the decimal expansion of n^3.

The programs for A269245, the canonical program `A269245.P4235120936654781142` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269245 has offset 0).

The definition of A269245 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269245.P4235120936654781142

`∑{digits}[n^3, val(#+1, 6)]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269245

/-- `∑{digits}[n^3, val(#+1, 6)]` -/
def P4235120936654781142.Spec : Prop :=
  ∀ n, (P4235120936654781142.a n : ℤ) = A269245 n

theorem P4235120936654781142.correct : P4235120936654781142.Spec := by
  intro n
  simp only [A269245]

end A269245

/-! ## A269245.P17713522159686399364

`∑{digits}[n^3, A011673(#)]`
-/

namespace A269245.P17713522159686399364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A011673 x).sum

end

end A269245.P17713522159686399364

namespace A269245

/-- `∑{digits}[n^3, A011673(#)]` -/
def P17713522159686399364.Spec : Prop :=
  ∀ n, P17713522159686399364.a n = A269245 n

end A269245

/-! ## A269245.P12192986624998742193

`∑{digits}[n^3, A025441(#)]`
-/

namespace A269245.P12192986624998742193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A025441 x).sum

end

end A269245.P12192986624998742193

namespace A269245

/-- `∑{digits}[n^3, A025441(#)]` -/
def P12192986624998742193.Spec : Prop :=
  ∀ n, P12192986624998742193.a n = A269245 n

end A269245

/-! ## A269245.P13474478577586662932

`∑{digits}[n^3, A103673(#)]`
-/

namespace A269245.P13474478577586662932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A103673 x).sum

end

end A269245.P13474478577586662932

namespace A269245

/-- `∑{digits}[n^3, A103673(#)]` -/
def P13474478577586662932.Spec : Prop :=
  ∀ n, P13474478577586662932.a n = A269245 n

end A269245

/-! ## A269245.P2213035301463130542

`∑{digits}[n^3, A316866(#)]`
-/

namespace A269245.P2213035301463130542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A316866 x).sum

end

end A269245.P2213035301463130542

namespace A269245

/-- `∑{digits}[n^3, A316866(#)]` -/
def P2213035301463130542.Spec : Prop :=
  ∀ n, P2213035301463130542.a n = A269245 n

end A269245

/-! ## A269245.P6927868706151550272

`∑{digits}[n^3, A083893(#+1)]`
-/

namespace A269245.P6927868706151550272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A083893 (x + 1)).sum

end

end A269245.P6927868706151550272

namespace A269245

/-- `∑{digits}[n^3, A083893(#+1)]` -/
def P6927868706151550272.Spec : Prop :=
  ∀ n, P6927868706151550272.a n = A269245 n

end A269245

/-! ## A269245.P9516847824498449061

`∑{digits}[n^3, A025460(#+2)]`
-/

namespace A269245.P9516847824498449061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A025460 (x + 2)).sum

end

end A269245.P9516847824498449061

namespace A269245

/-- `∑{digits}[n^3, A025460(#+2)]` -/
def P9516847824498449061.Spec : Prop :=
  ∀ n, P9516847824498449061.a n = A269245 n

end A269245

/-! ## A269245.P1234721124991293450

`∑{digits}[n*n², A051584(#+1)]`
-/

namespace A269245.P1234721124991293450
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A051584 (x + 1)).sum

end

end A269245.P1234721124991293450

namespace A269245

/-- `∑{digits}[n*n², A051584(#+1)]` -/
def P1234721124991293450.Spec : Prop :=
  ∀ n, P1234721124991293450.a n = A269245 n

end A269245

/-! ## A269245.P11542645973482624052

`∑{digits}[n*n², A061853(#+1)]`
-/

namespace A269245.P11542645973482624052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A061853 (x + 1)).sum

end

end A269245.P11542645973482624052

namespace A269245

/-- `∑{digits}[n*n², A061853(#+1)]` -/
def P11542645973482624052.Spec : Prop :=
  ∀ n, P11542645973482624052.a n = A269245 n

end A269245

/-! ## A269245.P6367855441437548670

`∑{digits}[A000578(n), A316864(A000141(#))]`
-/

namespace A269245.P6367855441437548670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A316864 (A000141 x).toNat).sum

end

end A269245.P6367855441437548670

namespace A269245

/-- `∑{digits}[A000578(n), A316864(A000141(#))]` -/
def P6367855441437548670.Spec : Prop :=
  ∀ n, P6367855441437548670.a n = A269245 n

end A269245

/-! ## A269245.P2066838414933816026

`∑{digits}[A000578(n), A316864(A153234(#))]`
-/

namespace A269245.P2066838414933816026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A316864 (A153234 x).toNat).sum

end

end A269245.P2066838414933816026

namespace A269245

/-- `∑{digits}[A000578(n), A316864(A153234(#))]` -/
def P2066838414933816026.Spec : Prop :=
  ∀ n, P2066838414933816026.a n = A269245 n

end A269245

/-!
# A269246: Number of times the digit 6 appears in the decimal expansion of n^3.

The programs for A269246, the canonical program `A269246.P11189101600261398533` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269246 has offset 0).

The definition of A269246 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269246.P5329837816673617638

`∑{digits}[n^3, A124760(#)]`
-/

namespace A269246.P5329837816673617638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A124760 x).sum

end

end A269246.P5329837816673617638

namespace A269246

/-- `∑{digits}[n^3, A124760(#)]` -/
def P5329837816673617638.Spec : Prop :=
  ∀ n, P5329837816673617638.a n = A269246 n

end A269246

/-! ## A269246.P3195809231269720696

`∑{digits}[n^3, A185016(#)]`
-/

namespace A269246.P3195809231269720696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A185016 x).sum

end

end A269246.P3195809231269720696

namespace A269246

/-- `∑{digits}[n^3, A185016(#)]` -/
def P3195809231269720696.Spec : Prop :=
  ∀ n, P3195809231269720696.a n = A269246 n

end A269246

/-! ## A269246.P12004142006485090838

`∑{digits}[n^3, A316867(#)]`
-/

namespace A269246.P12004142006485090838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A316867 x).sum

end

end A269246.P12004142006485090838

namespace A269246

/-- `∑{digits}[n^3, A316867(#)]` -/
def P12004142006485090838.Spec : Prop :=
  ∀ n, P12004142006485090838.a n = A269246 n

end A269246

/-! ## A269246.P12468867160365107521

`∑{digits}[n*n², A002924(#)]`
-/

namespace A269246.P12468867160365107521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A002924 x).sum

end

end A269246.P12468867160365107521

namespace A269246

/-- `∑{digits}[n*n², A002924(#)]` -/
def P12468867160365107521.Spec : Prop :=
  ∀ n, P12468867160365107521.a n = A269246 n

end A269246

/-! ## A269246.P9491897299515029760

`∑{digits}[n*n², A079692(#)]`
-/

namespace A269246.P9491897299515029760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A079692 x).sum

end

end A269246.P9491897299515029760

namespace A269246

/-- `∑{digits}[n*n², A079692(#)]` -/
def P9491897299515029760.Spec : Prop :=
  ∀ n, P9491897299515029760.a n = A269246 n

end A269246

/-! ## A269246.P11189101600261398533

`∑{digits}[n*n², A085862(#)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A269246

/-- `∑{digits}[n*n², A085862(#)]` -/
def P11189101600261398533.Spec : Prop :=
  ∀ n, P11189101600261398533.a n = A269246 n

theorem P11189101600261398533.correct : P11189101600261398533.Spec := by
  intro n
  simp only [A269246]

end A269246

/-! ## A269246.P9255307490284320066

`∑{digits}[n^3, A036855(#+2)]`
-/

namespace A269246.P9255307490284320066
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A036855 (x + 2)).sum

end

end A269246.P9255307490284320066

namespace A269246

/-- `∑{digits}[n^3, A036855(#+2)]` -/
def P9255307490284320066.Spec : Prop :=
  ∀ n, P9255307490284320066.a n = A269246 n

end A269246

/-! ## A269246.P1578420647402847044

`∑{digits}[n^3, A004530(#+3)]`
-/

namespace A269246.P1578420647402847044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A004530 (x + 3)).sum

end

end A269246.P1578420647402847044

namespace A269246

/-- `∑{digits}[n^3, A004530(#+3)]` -/
def P1578420647402847044.Spec : Prop :=
  ∀ n, P1578420647402847044.a n = A269246 n

end A269246

/-! ## A269246.P1427244122562543239

`∑{digits}[A000578(n), A025459(#)]`
-/

namespace A269246.P1427244122562543239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025459 x).sum

end

end A269246.P1427244122562543239

namespace A269246

/-- `∑{digits}[A000578(n), A025459(#)]` -/
def P1427244122562543239.Spec : Prop :=
  ∀ n, P1427244122562543239.a n = A269246 n

end A269246

/-! ## A269246.P7468773833466700088

`∑{digits}[A000578(n), A026799(#)]`
-/

namespace A269246.P7468773833466700088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A026799 x).sum

end

end A269246.P7468773833466700088

namespace A269246

/-- `∑{digits}[A000578(n), A026799(#)]` -/
def P7468773833466700088.Spec : Prop :=
  ∀ n, P7468773833466700088.a n = A269246 n

end A269246

/-! ## A269246.P3096880910494072902

`∑{digits}[A000578(n), A316864(#²)]`
-/

namespace A269246.P3096880910494072902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A316864 (x ^ 2)).sum

end

end A269246.P3096880910494072902

namespace A269246

/-- `∑{digits}[A000578(n), A316864(#²)]` -/
def P3096880910494072902.Spec : Prop :=
  ∀ n, P3096880910494072902.a n = A269246 n

end A269246

/-! ## A269246.P10822353096116641306

`∑{digits}[n^3, A115120(A033630(#))]`
-/

namespace A269246.P10822353096116641306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A115120 (A033630 x).toNat).sum

end

end A269246.P10822353096116641306

namespace A269246

/-- `∑{digits}[n^3, A115120(A033630(#))]` -/
def P10822353096116641306.Spec : Prop :=
  ∀ n, P10822353096116641306.a n = A269246 n

end A269246

/-! ## A269246.P2793437960032174060

`∑{digits}[n^3, A011885(A126801(#+1))]`
-/

namespace A269246.P2793437960032174060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A011885 (A126801 (x + 1)).toNat).sum

end

end A269246.P2793437960032174060

namespace A269246

/-- `∑{digits}[n^3, A011885(A126801(#+1))]` -/
def P2793437960032174060.Spec : Prop :=
  ∀ n, P2793437960032174060.a n = A269246 n

end A269246

/-! ## A269246.P11920749671326121272

`A000005(∏{digits}[n*n², A085862(#)+1])-1`
-/

namespace A269246.P11920749671326121272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A085862 x + 1).prod.toNat - 1

end

end A269246.P11920749671326121272

namespace A269246

/-- `A000005(∏{digits}[n*n², A085862(#)+1])-1` -/
def P11920749671326121272.Spec : Prop :=
  ∀ n, P11920749671326121272.a n = A269246 n

end A269246

/-! ## A269246.P2257507859425941237

`∑{digits}[A032554(n), A025457(A032554(#))]`
-/

namespace A269246.P2257507859425941237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032554 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025457 (A032554 x).toNat).sum

end

end A269246.P2257507859425941237

namespace A269246

/-- `∑{digits}[A032554(n), A025457(A032554(#))]` -/
def P2257507859425941237.Spec : Prop :=
  ∀ n, P2257507859425941237.a n = A269246 n

end A269246

/-!
# A269247: Number of times the digit 7 appears in the decimal expansion of n^3.

The programs for A269247, the canonical program `A269247.P10113956743542093435` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269247 has offset 0).

The definition of A269247 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269247.P10113956743542093435

`∑{digits}[n^3, val(#+1, 8)]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269247

/-- `∑{digits}[n^3, val(#+1, 8)]` -/
def P10113956743542093435.Spec : Prop :=
  ∀ n, (P10113956743542093435.a n : ℤ) = A269247 n

theorem P10113956743542093435.correct : P10113956743542093435.Spec := by
  intro n
  simp only [A269247]

end A269247

/-! ## A269247.P16487083320675859052

`val(∏{digits}[n*n², #+4], 11)`
-/

namespace A269247.P16487083320675859052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x + 4).prod 11

end

end A269247.P16487083320675859052

namespace A269247

/-- `val(∏{digits}[n*n², #+4], 11)` -/
def P16487083320675859052.Spec : Prop :=
  ∀ n, (P16487083320675859052.a n : ℤ) = A269247 n

end A269247

/-! ## A269247.P12344104132857457297

`∑{digits}[n*n², and(1, C(#, 7))]`
-/

namespace A269247.P12344104132857457297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.land 1 (Nat.choose x 7)).sum

end

end A269247.P12344104132857457297

namespace A269247

/-- `∑{digits}[n*n², and(1, C(#, 7))]` -/
def P12344104132857457297.Spec : Prop :=
  ∀ n, (P12344104132857457297.a n : ℤ) = A269247 n

end A269247

/-! ## A269247.P1935226917733555819

`∑{digits}[n^3, A011694(#)]`
-/

namespace A269247.P1935226917733555819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A011694 x).sum

end

end A269247.P1935226917733555819

namespace A269247

/-- `∑{digits}[n^3, A011694(#)]` -/
def P1935226917733555819.Spec : Prop :=
  ∀ n, P1935226917733555819.a n = A269247 n

end A269247

/-! ## A269247.P14195574929229093058

`∑{digits}[n^3, A011721(#)]`
-/

namespace A269247.P14195574929229093058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A011721 x).sum

end

end A269247.P14195574929229093058

namespace A269247

/-- `∑{digits}[n^3, A011721(#)]` -/
def P14195574929229093058.Spec : Prop :=
  ∀ n, P14195574929229093058.a n = A269247 n

end A269247

/-! ## A269247.P16452878501535397948

`∑{digits}[n^3, A014082(#)]`
-/

namespace A269247.P16452878501535397948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A014082 x).sum

end

end A269247.P16452878501535397948

namespace A269247

/-- `∑{digits}[n^3, A014082(#)]` -/
def P16452878501535397948.Spec : Prop :=
  ∀ n, P16452878501535397948.a n = A269247 n

end A269247

/-! ## A269247.P6819286188654369736

`∑{digits}[n^3, A025460(#)]`
-/

namespace A269247.P6819286188654369736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A025460 x).sum

end

end A269247.P6819286188654369736

namespace A269247

/-- `∑{digits}[n^3, A025460(#)]` -/
def P6819286188654369736.Spec : Prop :=
  ∀ n, P6819286188654369736.a n = A269247 n

end A269247

/-! ## A269247.P4004786429424306505

`∑{digits}[n^3, A064873(#)]`
-/

namespace A269247.P4004786429424306505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A064873 x).sum

end

end A269247.P4004786429424306505

namespace A269247

/-- `∑{digits}[n^3, A064873(#)]` -/
def P4004786429424306505.Spec : Prop :=
  ∀ n, P4004786429424306505.a n = A269247 n

end A269247

/-! ## A269247.P14290248366610269111

`∑{digits}[n^3, A079690(#)]`
-/

namespace A269247.P14290248366610269111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A079690 x).sum

end

end A269247.P14290248366610269111

namespace A269247

/-- `∑{digits}[n^3, A079690(#)]` -/
def P14290248366610269111.Spec : Prop :=
  ∀ n, P14290248366610269111.a n = A269247 n

end A269247

/-! ## A269247.P7581754880108835960

`∑{digits}[n^3, A135133(#)]`
-/

namespace A269247.P7581754880108835960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A135133 x).sum

end

end A269247.P7581754880108835960

namespace A269247

/-- `∑{digits}[n^3, A135133(#)]` -/
def P7581754880108835960.Spec : Prop :=
  ∀ n, P7581754880108835960.a n = A269247 n

end A269247

/-! ## A269247.P4978669280561695926

`∑{digits}[n^3, A151755(#)]`
-/

namespace A269247.P4978669280561695926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A151755 x).sum

end

end A269247.P4978669280561695926

namespace A269247

/-- `∑{digits}[n^3, A151755(#)]` -/
def P4978669280561695926.Spec : Prop :=
  ∀ n, P4978669280561695926.a n = A269247 n

end A269247

/-! ## A269247.P12561879420308911887

`∑{digits}[n^3, A293162(#)]`
-/

namespace A269247.P12561879420308911887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A293162 x).sum

end

end A269247.P12561879420308911887

namespace A269247

/-- `∑{digits}[n^3, A293162(#)]` -/
def P12561879420308911887.Spec : Prop :=
  ∀ n, P12561879420308911887.a n = A269247 n

end A269247

/-! ## A269247.P8492653547054069083

`∑{digits}[n^3, A316868(#)]`
-/

namespace A269247.P8492653547054069083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A316868 x).sum

end

end A269247.P8492653547054069083

namespace A269247

/-- `∑{digits}[n^3, A316868(#)]` -/
def P8492653547054069083.Spec : Prop :=
  ∀ n, P8492653547054069083.a n = A269247 n

end A269247

/-! ## A269247.P18196830818608371318

`∑{digits}[n*n², A046778(#)]`
-/

namespace A269247.P18196830818608371318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A046778 x).sum

end

end A269247.P18196830818608371318

namespace A269247

/-- `∑{digits}[n*n², A046778(#)]` -/
def P18196830818608371318.Spec : Prop :=
  ∀ n, P18196830818608371318.a n = A269247 n

end A269247

/-! ## A269247.P12304017810713980553

`∑{digits}[n*n², A169673(#)]`
-/

namespace A269247.P12304017810713980553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A169673 x).sum

end

end A269247.P12304017810713980553

namespace A269247

/-- `∑{digits}[n*n², A169673(#)]` -/
def P12304017810713980553.Spec : Prop :=
  ∀ n, P12304017810713980553.a n = A269247 n

end A269247

/-! ## A269247.P14124004909491887880

`∑{digits}[n*n², A229658(#)]`
-/

namespace A269247.P14124004909491887880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A229658 x).sum

end

end A269247.P14124004909491887880

namespace A269247

/-- `∑{digits}[n*n², A229658(#)]` -/
def P14124004909491887880.Spec : Prop :=
  ∀ n, P14124004909491887880.a n = A269247 n

end A269247

/-! ## A269247.P2583034464211035926

`∑{digits}[A000578(n), A025431(#)]`
-/

namespace A269247.P2583034464211035926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025431 x).sum

end

end A269247.P2583034464211035926

namespace A269247

/-- `∑{digits}[A000578(n), A025431(#)]` -/
def P2583034464211035926.Spec : Prop :=
  ∀ n, P2583034464211035926.a n = A269247 n

end A269247

/-! ## A269247.P5573602720606425299

`∑{digits}[A000578(n), A026800(#)]`
-/

namespace A269247.P5573602720606425299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A026800 x).sum

end

end A269247.P5573602720606425299

namespace A269247

/-- `∑{digits}[A000578(n), A026800(#)]` -/
def P5573602720606425299.Spec : Prop :=
  ∀ n, P5573602720606425299.a n = A269247 n

end A269247

/-! ## A269247.P8875963187293846264

`∑{digits}[A032554(n), A026800(#)]`
-/

namespace A269247.P8875963187293846264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032554 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A026800 x).sum

end

end A269247.P8875963187293846264

namespace A269247

/-- `∑{digits}[A032554(n), A026800(#)]` -/
def P8875963187293846264.Spec : Prop :=
  ∀ n, P8875963187293846264.a n = A269247 n

end A269247

/-! ## A269247.P15773158880446073476

`∑{digits}[A000578(n), A083929(#)]`
-/

namespace A269247.P15773158880446073476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A083929 x).sum

end

end A269247.P15773158880446073476

namespace A269247

/-- `∑{digits}[A000578(n), A083929(#)]` -/
def P15773158880446073476.Spec : Prop :=
  ∀ n, P15773158880446073476.a n = A269247 n

end A269247

/-!
# A269248: Number of times the digit 8 appears in the decimal expansion of n^3.

The programs for A269248, the canonical program `A269248.P4045940614686739703` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269248 has offset 0).

The definition of A269248 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269248.P4045940614686739703

`∑{digits}[n^3, val(#+1, 9)]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269248

/-- `∑{digits}[n^3, val(#+1, 9)]` -/
def P4045940614686739703.Spec : Prop :=
  ∀ n, (P4045940614686739703.a n : ℤ) = A269248 n

theorem P4045940614686739703.correct : P4045940614686739703.Spec := by
  intro n
  simp only [A269248]

end A269248

/-! ## A269248.P2854347102011945362

`∑{digits}[n^3, A011722(#)]`
-/

namespace A269248.P2854347102011945362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A011722 x).sum

end

end A269248.P2854347102011945362

namespace A269248

/-- `∑{digits}[n^3, A011722(#)]` -/
def P2854347102011945362.Spec : Prop :=
  ∀ n, P2854347102011945362.a n = A269248 n

end A269248

/-! ## A269248.P8355224505992786266

`∑{digits}[n^3, A025461(#)]`
-/

namespace A269248.P8355224505992786266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A025461 x).sum

end

end A269248.P8355224505992786266

namespace A269248

/-- `∑{digits}[n^3, A025461(#)]` -/
def P8355224505992786266.Spec : Prop :=
  ∀ n, P8355224505992786266.a n = A269248 n

end A269248

/-! ## A269248.P9379087538076909058

`∑{digits}[n^3, A026829(#)]`
-/

namespace A269248.P9379087538076909058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A026829 x).sum

end

end A269248.P9379087538076909058

namespace A269248

/-- `∑{digits}[n^3, A026829(#)]` -/
def P9379087538076909058.Spec : Prop :=
  ∀ n, P9379087538076909058.a n = A269248 n

end A269248

/-! ## A269248.P16016397689047232686

`∑{digits}[n^3, A045698(#)]`
-/

namespace A269248.P16016397689047232686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A045698 x).sum

end

end A269248.P16016397689047232686

namespace A269248

/-- `∑{digits}[n^3, A045698(#)]` -/
def P16016397689047232686.Spec : Prop :=
  ∀ n, P16016397689047232686.a n = A269248 n

end A269248

/-! ## A269248.P7948796449891548869

`∑{digits}[n^3, A160086(#)]`
-/

namespace A269248.P7948796449891548869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A160086 x).sum

end

end A269248.P7948796449891548869

namespace A269248

/-- `∑{digits}[n^3, A160086(#)]` -/
def P7948796449891548869.Spec : Prop :=
  ∀ n, P7948796449891548869.a n = A269248 n

end A269248

/-! ## A269248.P9030985955145830967

`∑{digits}[n^3, A165091(#)]`
-/

namespace A269248.P9030985955145830967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A165091 x).sum

end

end A269248.P9030985955145830967

namespace A269248

/-- `∑{digits}[n^3, A165091(#)]` -/
def P9030985955145830967.Spec : Prop :=
  ∀ n, P9030985955145830967.a n = A269248 n

end A269248

/-! ## A269248.P16432974368836748864

`∑{digits}[n*n², A072931(#)]`
-/

namespace A269248.P16432974368836748864
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A072931 x).sum

end

end A269248.P16432974368836748864

namespace A269248

/-- `∑{digits}[n*n², A072931(#)]` -/
def P16432974368836748864.Spec : Prop :=
  ∀ n, P16432974368836748864.a n = A269248 n

end A269248

/-! ## A269248.P5706556922471893891

`∑{digits}[A000578(n), A025432(#)]`
-/

namespace A269248.P5706556922471893891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A025432 x).sum

end

end A269248.P5706556922471893891

namespace A269248

/-- `∑{digits}[A000578(n), A025432(#)]` -/
def P5706556922471893891.Spec : Prop :=
  ∀ n, P5706556922471893891.a n = A269248 n

end A269248

/-! ## A269248.P6852690333744115809

`∑{digits}[A000578(n), A035582(#)]`
-/

namespace A269248.P6852690333744115809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A035582 x).sum

end

end A269248.P6852690333744115809

namespace A269248

/-- `∑{digits}[A000578(n), A035582(#)]` -/
def P6852690333744115809.Spec : Prop :=
  ∀ n, P6852690333744115809.a n = A269248 n

end A269248

/-! ## A269248.P10939465655422175151

`∑{digits}[A000578(n), A186748(#)]`
-/

namespace A269248.P10939465655422175151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A186748 x).sum

end

end A269248.P10939465655422175151

namespace A269248

/-- `∑{digits}[A000578(n), A186748(#)]` -/
def P10939465655422175151.Spec : Prop :=
  ∀ n, P10939465655422175151.a n = A269248 n

end A269248

/-! ## A269248.P10110558406136718100

`∑{digits}[A000578(n), A241319(#)]`
-/

namespace A269248.P10110558406136718100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A241319 x).sum

end

end A269248.P10110558406136718100

namespace A269248

/-- `∑{digits}[A000578(n), A241319(#)]` -/
def P10110558406136718100.Spec : Prop :=
  ∀ n, P10110558406136718100.a n = A269248 n

end A269248

/-! ## A269248.P10886753364953909725

`∑{digits}[A000578(n), A251759(#)]`
-/

namespace A269248.P10886753364953909725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A251759 x).sum

end

end A269248.P10886753364953909725

namespace A269248

/-- `∑{digits}[A000578(n), A251759(#)]` -/
def P10886753364953909725.Spec : Prop :=
  ∀ n, P10886753364953909725.a n = A269248 n

end A269248

/-! ## A269248.P17398102673602196207

`∑{digits}[A000578(n), A277149(#)]`
-/

namespace A269248.P17398102673602196207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A277149 x).sum

end

end A269248.P17398102673602196207

namespace A269248

/-- `∑{digits}[A000578(n), A277149(#)]` -/
def P17398102673602196207.Spec : Prop :=
  ∀ n, P17398102673602196207.a n = A269248 n

end A269248

/-! ## A269248.P9876903620203236742

`∑{digits}[A000578(n), A316869(#)]`
-/

namespace A269248.P9876903620203236742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A316869 x).sum

end

end A269248.P9876903620203236742

namespace A269248

/-- `∑{digits}[A000578(n), A316869(#)]` -/
def P9876903620203236742.Spec : Prop :=
  ∀ n, P9876903620203236742.a n = A269248 n

end A269248

/-! ## A269248.P11636513359181332251

`∑{digits}[n^3, A025437(A000045(#))]`
-/

namespace A269248.P11636513359181332251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A025437 (A000045 x).toNat).sum

end

end A269248.P11636513359181332251

namespace A269248

/-- `∑{digits}[n^3, A025437(A000045(#))]` -/
def P11636513359181332251.Spec : Prop :=
  ∀ n, P11636513359181332251.a n = A269248 n

end A269248

/-! ## A269248.P15048509358681225627

`∑{digits}[n*n², A055641(A000108(#))]`
-/

namespace A269248.P15048509358681225627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A055641 (A000108 x).toNat).sum

end

end A269248.P15048509358681225627

namespace A269248

/-- `∑{digits}[n*n², A055641(A000108(#))]` -/
def P15048509358681225627.Spec : Prop :=
  ∀ n, P15048509358681225627.a n = A269248 n

end A269248

/-!
# A269249: Number of times the digit 9 appears in the decimal expansion of n^3.

The programs for A269249, the canonical program `A269249.P8053805747722071623` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269249 has offset 0).

The definition of A269249 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269249.P8053805747722071623

`∑{digits}[n^3, C(#, 9)]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269249

/-- `∑{digits}[n^3, C(#, 9)]` -/
def P8053805747722071623.Spec : Prop :=
  ∀ n, (P8053805747722071623.a n : ℤ) = A269249 n

theorem P8053805747722071623.correct : P8053805747722071623.Spec := by
  intro n
  simp only [A269249]

end A269249

/-! ## A269249.P5217146537040376722

`∑{digits}[n*n², floor(#/9)]`
-/

namespace A269249.P5217146537040376722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => ⌊(x : ℚ) / 9⌋).sum

end

end A269249.P5217146537040376722

namespace A269249

/-- `∑{digits}[n*n², floor(#/9)]` -/
def P5217146537040376722.Spec : Prop :=
  ∀ n, P5217146537040376722.a n = A269249 n

end A269249

/-! ## A269249.P16717995181167775438

`char[A294999(n+1)+A000007(3^(n+1))]`
-/

namespace A269249.P16717995181167775438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294999 (n + 1) + A000007 (3 ^ (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A269249.P16717995181167775438

namespace A269249

/-- `char[A294999(n+1)+A000007(3^(n+1))]` -/
def P16717995181167775438.Spec : Prop :=
  ∀ n, (P16717995181167775438.a n : ℤ) = A269249 n

end A269249

/-! ## A269249.P17299117466668061488

`char[A294999(n+1)+A000007(3*n!)]`
-/

namespace A269249.P17299117466668061488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294999 (n + 1) + A000007 (3 * Nat.factorial n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A269249.P17299117466668061488

namespace A269249

/-- `char[A294999(n+1)+A000007(3*n!)]` -/
def P17299117466668061488.Spec : Prop :=
  ∀ n, (P17299117466668061488.a n : ℤ) = A269249 n

end A269249

/-! ## A269249.P11258881242426331290

`A083890(A100119(n))`
-/

namespace A269249.P11258881242426331290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083890 (A100119 n).toNat

end

end A269249.P11258881242426331290

namespace A269249

/-- `A083890(A100119(n))` -/
def P11258881242426331290.Spec : Prop :=
  ∀ n, P11258881242426331290.a n = A269249 n

end A269249

/-!
# A269250: Number of times the digit 0 appears in the decimal expansion of n^3.

The programs for A269250, the canonical program `A269250.P7239805870743640431` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269250 has offset 0).

The definition of A269250 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269250.P293979572686257580

`∑{digits}[n*n², floor(γ^#)]`
-/

namespace A269250.P293979572686257580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => ⌊Real.eulerMascheroniConstant ^ x⌋).sum

end

end A269250.P293979572686257580

namespace A269250

/-- `∑{digits}[n*n², floor(γ^#)]` -/
def P293979572686257580.Spec : Prop :=
  ∀ n, P293979572686257580.a n = A269250 n

end A269250

/-! ## A269250.P7239805870743640431

`val(∏{digits}[n*n², #+65], 13)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269250

/-- `val(∏{digits}[n*n², #+65], 13)` -/
def P7239805870743640431.Spec : Prop :=
  ∀ n, (P7239805870743640431.a n : ℤ) = A269250 n

theorem P7239805870743640431.correct : P7239805870743640431.Spec := by
  intro n
  simp only [A269250]

end A269250

/-!
# A269252: Define a sequence by s(k) = n*s(k-1) - s(k-2), with s(0) = 1, s(1) = n - 1. a(n) is the smallest index k such that s(k) is prime, or -1 if no such k exists.

The programs for A269252, there is no canonical definition to state claims against.
-/

/-! ## A269252.P16404361734525144849

`A167866(n)-A008683(A076722(n+1))`
-/

namespace A269252.P16404361734525144849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167866 n - A008683 (A076722 (n + 1)).toNat

end

end A269252.P16404361734525144849

/-! ## A269252.P10411029513464042826

`A299912(A024622(n))+A260803(n)`
-/

namespace A269252.P10411029513464042826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299912 (A024622 n).toNat + A260803 n

end

end A269252.P10411029513464042826

/-! ## A269252.P11820846698516744147

`A260803(n)-A023900(A011782(n))`
-/

namespace A269252.P11820846698516744147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260803 n - A023900 (A011782 n).toNat

end

end A269252.P11820846698516744147

/-! ## A269252.P11832673899280273479

`A260803(n)-A023900(A213173(n))`
-/

namespace A269252.P11832673899280273479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260803 n - A023900 (A213173 n).toNat

end

end A269252.P11832673899280273479

/-! ## A269252.P3627894245954025190

`A260804(n+1)-A023900(A011782(n))`
-/

namespace A269252.P3627894245954025190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260804 (n + 1) - A023900 (A011782 n).toNat

end

end A269252.P3627894245954025190

/-!
# A269254: To find a(n), define a sequence by s(k) = n*s(k-1) - s(k-2), with s(0) = 1, s(1) = n + 1; then a(n) is the smallest index k such that s(k) is prime, or -1 if no such k exists.

The programs for A269254, there is no canonical definition to state claims against.
-/

/-! ## A269254.P16374972445689878028

`A057079(A058327(n+1)%A124151(n+1))`
-/

namespace A269254.P16374972445689878028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057079 (Int.tmod (A058327 (n + 1)) (A124151 (n + 1))).toNat

end

end A269254.P16374972445689878028

/-! ## A269254.P12634807924886919812

`A105931(A380708(n))`
-/

namespace A269254.P12634807924886919812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105931 (A380708 n).toNat

end

end A269254.P12634807924886919812

/-! ## A269254.P3517824535653968318

`A057079(gcd(A060964(n), A270829(n+1)))`
-/

namespace A269254.P3517824535653968318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057079 (Int.gcd (A060964 n) (A270829 (n + 1)))

end

end A269254.P3517824535653968318

/-! ## A269254.P17799692393697070544

`A099837(A223172(n+2)*A295989(n))`
-/

namespace A269254.P17799692393697070544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099837 (A223172 (n + 2) * A295989 n).toNat

end

end A269254.P17799692393697070544

/-! ## A269254.P10921276293746827870

`A280193(A064918(n+2)*A328692(n))`
-/

namespace A269254.P10921276293746827870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280193 (A064918 (n + 2) * A328692 n).toNat

end

end A269254.P10921276293746827870

/-!
# A269255: a(n) = (2^(2*n+1) - 1)*(3^(n+1) - 1)/2.

The programs for A269255, the canonical program `A269255.P5290247633318186032` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269255 has offset 0).

The definition of A269255 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A269255.anchor (n : ℕ) : (A269255 n : ℚ) = (((2 ^ (2 * n + 1) : ℤ) - 1) * ((3 ^ (n + 1) : ℤ) - 1) : ℚ) / 2` in `Proof.A269.A269255`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269255.P8191128007855530729

`ogf((1+8x-42x^2)/(1-20x+115x^2-240x^3+144x^4))`
-/

namespace A269255.P8191128007855530729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, -42] [1, -20, 115, -240, 144] n

end

end A269255.P8191128007855530729

namespace A269255

/-- `ogf((1+8x-42x^2)/(1-20x+115x^2-240x^3+144x^4))` -/
def P8191128007855530729.Spec : Prop :=
  ∀ n, P8191128007855530729.a n = A269255 n

end A269255

/-! ## A269255.P12237341277011884646

`A083420(n)*A003462(n+1)`
-/

namespace A269255.P12237341277011884646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083420 n * A003462 (n + 1)

end

end A269255.P12237341277011884646

namespace A269255

/-- `A083420(n)*A003462(n+1)` -/
def P12237341277011884646.Spec : Prop :=
  ∀ n, P12237341277011884646.a n = A269255 n

end A269255

/-! ## A269255.P5290247633318186032

`(2^(2*n+1)-1)*(3^(n+1)-1)/2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269255

/-- `(2^(2*n+1)-1)*(3^(n+1)-1)/2` -/
def P5290247633318186032.Spec : Prop :=
  ∀ n, P5290247633318186032.a n = (A269255 n : ℚ)

end A269255

/-! ## A269255.P7603600236340847398

`A000203(A000244(n))*A000203(A000302(n))`
-/

namespace A269255.P7603600236340847398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000244 n).toNat * A000203 (A000302 n).toNat

end

end A269255.P7603600236340847398

namespace A269255

/-- `A000203(A000244(n))*A000203(A000302(n))` -/
def P7603600236340847398.Spec : Prop :=
  ∀ n, P7603600236340847398.a n = A269255 n

end A269255

/-! ## A269255.P756149527007967309

`lcm(∑[A000244(n)], A000225(2*n+1))`
-/

namespace A269255.P756149527007967309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A000225 (2 * n + 1))

end

end A269255.P756149527007967309

namespace A269255

/-- `lcm(∑[A000244(n)], A000225(2*n+1))` -/
def P756149527007967309.Spec : Prop :=
  ∀ n, (P756149527007967309.a n : ℤ) = A269255 n

end A269255

/-! ## A269255.P9503347874691249479

`A000225(2*n+1)*A003462(n+1)`
-/

namespace A269255.P9503347874691249479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (2 * n + 1) * A003462 (n + 1)

end

end A269255.P9503347874691249479

namespace A269255

/-- `A000225(2*n+1)*A003462(n+1)` -/
def P9503347874691249479.Spec : Prop :=
  ∀ n, P9503347874691249479.a n = A269255 n

end A269255

/-! ## A269255.P18116678535533283373

`A000225(2*n+1)*A261547(n+1)`
-/

namespace A269255.P18116678535533283373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (2 * n + 1) * A261547 (n + 1)

end

end A269255.P18116678535533283373

namespace A269255

/-- `A000225(2*n+1)*A261547(n+1)` -/
def P18116678535533283373.Spec : Prop :=
  ∀ n, P18116678535533283373.a n = A269255 n

end A269255

/-! ## A269255.P10000089470187266205

`A000225(2*n+1)*A052993(2*n)`
-/

namespace A269255.P10000089470187266205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (2 * n + 1) * A052993 (2 * n)

end

end A269255.P10000089470187266205

namespace A269255

/-- `A000225(2*n+1)*A052993(2*n)` -/
def P10000089470187266205.Spec : Prop :=
  ∀ n, P10000089470187266205.a n = A269255 n

end A269255

/-! ## A269255.P1835998274880179045

`A000225(2*n+1)*A120463(2*n+1)`
-/

namespace A269255.P1835998274880179045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (2 * n + 1) * A120463 (2 * n + 1)

end

end A269255.P1835998274880179045

namespace A269255

/-- `A000225(2*n+1)*A120463(2*n+1)` -/
def P1835998274880179045.Spec : Prop :=
  ∀ n, P1835998274880179045.a n = A269255 n

end A269255

/-! ## A269255.P8264695327147254908

`A003462(n+1)*A004171(n)-A003462(n+1)`
-/

namespace A269255.P8264695327147254908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (n + 1) * A004171 n - A003462 (n + 1)

end

end A269255.P8264695327147254908

namespace A269255

/-- `A003462(n+1)*A004171(n)-A003462(n+1)` -/
def P8264695327147254908.Spec : Prop :=
  ∀ n, P8264695327147254908.a n = A269255 n

end A269255

/-!
# A269256: Chen primes p such that there are Chen primes p > q > r in arithmetic progression.

The programs for A269256, there is no canonical definition to state claims against.
-/

/-! ## A269256.P4184955561392707366

`∩[A109611(n+1), A309264(n+1)]`
-/

namespace A269256.P4184955561392707366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109611 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269256.P4184955561392707366

/-! ## A269256.P4923492322421511699

`∩[A139690(n+1)-2, A309264(n+1)]`
-/

namespace A269256.P4923492322421511699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139690 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269256.P4923492322421511699

/-! ## A269256.P14406286194610820997

`∩[A309264(n+1), A118776(n)+a(n-1)]` with `a(0)=2`
-/

namespace A269256.P14406286194610820997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A118776 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269256.P14406286194610820997

/-! ## A269256.P18042466517141114169

`∩[A023444(A139690(n+1)), A309264(n+1)]`
-/

namespace A269256.P18042466517141114169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A139690 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269256.P18042466517141114169

/-! ## A269256.P18444260908555166680

`∩[A118482(n+1)-A118482(n), A309264(n+1)]`
-/

namespace A269256.P18444260908555166680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118482 (n + 1) - A118482 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309264 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269256.P18444260908555166680

/-!
# A269257: Primes p such that p+2^4, p+2^6 and p+2^8 are all primes.

The programs for A269257, there is no canonical definition to state claims against.
-/

/-! ## A269257.P13233166498713318425

`A291276(A026644(n+1))`
-/

namespace A269257.P13233166498713318425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291276 (A026644 (n + 1)).toNat

end

end A269257.P13233166498713318425

/-!
# A269258: Primes p such that p+2^4, p+2^6, p+2^8 and p+2^10 are all primes.

The programs for A269258, there is no canonical definition to state claims against.
-/

/-! ## A269258.P4558544985301484545

`∩[A269257(n+1), A361485(n+1)]`
-/

namespace A269258.P4558544985301484545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269257 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361485 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A269258.P4558544985301484545

/-!
# A269261: Record (maximal) gaps between primes of the form 10k + 9.

The programs for A269261, there is no canonical definition to state claims against.
-/

/-! ## A269261.P14879835438661505581

`A269263(n+1)-A269262(n+1)`
-/

namespace A269261.P14879835438661505581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269263 (n + 1) - A269262 (n + 1)

end

end A269261.P14879835438661505581

/-! ## A269261.P16094342384897245066

`record[A030433(n+2)-A030433(n+1)]`
-/

namespace A269261.P16094342384897245066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 2) - A030433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269261.P16094342384897245066

/-!
# A269262: Primes 10k + 9 preceding the maximal gaps in A269261.

The programs for A269262, there is no canonical definition to state claims against.
-/

/-! ## A269262.P641671065632499755

`A269263(n+1)-A269261(n+1)`
-/

namespace A269262.P641671065632499755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269263 (n + 1) - A269261 (n + 1)

end

end A269262.P641671065632499755

/-! ## A269262.P15968519056079047543

`A269263(n+1)-record[A030433(n+2)-A030433(n+1)]`
-/

namespace A269262.P15968519056079047543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 2) - A030433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269263 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269262.P15968519056079047543

/-!
# A269263: Primes 10k + 9 at the end of the maximal gaps in A269261.

The programs for A269263, there is no canonical definition to state claims against.
-/

/-! ## A269263.P422621030263552904

`A269262(n+1)+A269261(n+1)`
-/

namespace A269263.P422621030263552904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269262 (n + 1) + A269261 (n + 1)

end

end A269263.P422621030263552904

/-! ## A269263.P9474449710299910165

`A269262(n+1)+record[A030433(n+2)-A030433(n+1)]`
-/

namespace A269263.P9474449710299910165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 2) - A030433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269262 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269263.P9474449710299910165

/-!
# A269264: Numbers k such that (2^k-1)^2 - 2 is a semiprime.

The programs for A269264, there is no canonical definition to state claims against.
-/

/-! ## A269264.P5945878340016621427

`xor(4*n+5, A257994(A300335(n)))`
-/

namespace A269264.P5945878340016621427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (4 * n + 5 : ℤ) (A257994 (A300335 n).toNat)

end

end A269264.P5945878340016621427

/-! ## A269264.P11754597403317743434

`A334462(A001157(n+1))+4*(n+1)`
-/

namespace A269264.P11754597403317743434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334462 (A001157 (n + 1)).toNat + (4 * (n + 1) : ℤ)

end

end A269264.P11754597403317743434

/-! ## A269264.P11787929873106701539

`xor(A303386(n+2), A311445(A032559(n+1)))`
-/

namespace A269264.P11787929873106701539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A303386 (n + 2)) (A311445 (A032559 (n + 1)).toNat)

end

end A269264.P11787929873106701539

/-!
# A269265: a(0) = a(1) = 1; thereafter a(n) = a(n-1) + a(n-2) if n is even, otherwise a(n) = a(n-1)^2.

The programs for A269265, there is no canonical definition to state claims against.
-/

/-! ## A269265.P6859341905002247869

`A139145(A075427(n))`
-/

namespace A269265.P6859341905002247869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139145 (A075427 n).toNat

end

end A269265.P6859341905002247869

/-! ## A269265.P10227952577846360178

`A007018(A004526(n))^A000034(n)`
-/

namespace A269265.P10227952577846360178
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007018 (A004526 n).toNat : ℚ) ^ (A000034 n : ℤ)

end

end A269265.P10227952577846360178

/-! ## A269265.P11839438518689420869

`A343511(A016116(n))^A000034(n)`
-/

namespace A269265.P11839438518689420869
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A343511 (A016116 n).toNat : ℚ) ^ (A000034 n : ℤ)

end

end A269265.P11839438518689420869

/-! ## A269265.P6183642247559980003

`A007018(A004526(n))^A257993(n²+1)`
-/

namespace A269265.P6183642247559980003
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007018 (A004526 n).toNat : ℚ) ^ (A257993 (n ^ 2 + 1) : ℤ)

end

end A269265.P6183642247559980003

/-!
# A269266: a(n) = 2^n mod 31.

The programs for A269266, the canonical program `A269266.P12852389097956688681` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269266 has offset 0).

The definition of A269266 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^n)%31` (program `A269266.P12852389097956688681`, by `A269266.P12852389097956688681.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A269266.P10451627557696357728

`2^(n%5)`
-/

namespace A269266.P10451627557696357728
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n % 5)

end

end A269266.P10451627557696357728

namespace A269266

/-- `2^(n%5)` -/
def P10451627557696357728.Spec : Prop :=
  ∀ n, (P10451627557696357728.a n : ℤ) = A269266 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10451627557696357728.correct : P10451627557696357728.Spec := by
  sequence_tactic Tactics.keepers_merged [A269266] [A269266.P10451627557696357728.a, A269266.P12852389097956688681.a] []

end A269266

/-! ## A269266.P12852389097956688681

`(2^n)%31`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269266

/-- `(2^n)%31` -/
def P12852389097956688681.Spec : Prop :=
  ∀ n, (P12852389097956688681.a n : ℤ) = A269266 n

theorem P12852389097956688681.correct : P12852389097956688681.Spec := by
  intro n
  simp only [A269266]

end A269266

/-!
# A269267: Indices k such that A107435(k) != A268057(k).

The programs for A269267, there is no canonical definition to state claims against.
-/

/-! ## A269267.P1827400111058581723

`comp[A269331(1+n)-1]+1`
-/

namespace A269267.P1827400111058581723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269331 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A269267.P1827400111058581723

/-! ## A269267.P13474741383006498009

`comp[∪[A269331(1+n), A000217(n)]]`
-/

namespace A269267.P13474741383006498009
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269331 (1 + n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A269267.P13474741383006498009

/-!
# A269269: Number of n X n 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269269, there is no canonical definition to state claims against.
-/

/-! ## A269269.P2531434224143676624

`A269276((n+1)²+n²)`
-/

namespace A269269.P2531434224143676624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 ((n + 1) ^ 2 + n ^ 2)

end

end A269269.P2531434224143676624

/-!
# A269270: Number of n X 2 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269270, the canonical program `A269270.P771955795899553641` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269270 has offset 1).

The definition of A269270 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 102 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269270.P771955795899553641

`ogf((4+36x)/(1-18x+81x^2))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269270

/-- `ogf((4+36x)/(1-18x+81x^2))` -/
def P771955795899553641.Spec : Prop :=
  ∀ n, P771955795899553641.a n = A269270 (n + 1)

theorem P771955795899553641.correct : P771955795899553641.Spec := by
  intro n
  simp only [A269270, Nat.add_sub_cancel]

end A269270

/-! ## A269270.P13576787852954229587

`9^n*(8*(n+1)-4)`
-/

namespace A269270.P13576787852954229587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (9 ^ n : ℤ) * ((8 * (n + 1) : ℤ) - 4)

end

end A269270.P13576787852954229587

namespace A269270

/-- `9^n*(8*(n+1)-4)` -/
def P13576787852954229587.Spec : Prop :=
  ∀ n, P13576787852954229587.a n = A269270 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13576787852954229587.correct : P13576787852954229587.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269270, Nat.add_sub_cancel, A269270.P13576787852954229587.a, A269270.P771955795899553641.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A269270

/-! ## A269270.P11003379450827744302

`18*a(n-1)-81*a(n-2)` with `a(0)=4, a(1)=108`
-/

namespace A269270.P11003379450827744302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 108] fun n a =>
  18 * a (n - 1) - 81 * a (n - 2)

end

end A269270.P11003379450827744302

namespace A269270

/-- `18*a(n-1)-81*a(n-2)` -/
def P11003379450827744302.Spec : Prop :=
  ∀ n, P11003379450827744302.a n = A269270 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11003379450827744302.correct : P11003379450827744302.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A269270, Nat.add_sub_cancel, A269270.P11003379450827744302.a, A269270.P771955795899553641.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A269270

/-! ## A269270.P7998389559337378630

`lcm(4, 9^n*Δ[n²])`
-/

namespace A269270.P7998389559337378630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 ((9 ^ n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A269270.P7998389559337378630

namespace A269270

/-- `lcm(4, 9^n*Δ[n²])` -/
def P7998389559337378630.Spec : Prop :=
  ∀ n, (P7998389559337378630.a n : ℤ) = A269270 (n + 1)

end A269270

/-! ## A269270.P8065143340359578224

`(2*n+1)*Δ[3*a(n-1)]²` with `a(0)=1`
-/

namespace A269270.P8065143340359578224
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A269270.P8065143340359578224

namespace A269270

/-- `(2*n+1)*Δ[3*a(n-1)]²` -/
def P8065143340359578224.Spec : Prop :=
  ∀ n, P8065143340359578224.a n = A269270 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8065143340359578224.correct : P8065143340359578224.Spec := by
  sequence_tactic Tactics.keepers_merged [A269270] [A269270.P8065143340359578224.f1, A269270.P8065143340359578224.a, A269270.P771955795899553641.a] []

end A269270

/-! ## A269270.P5417025387554889785

`(2*n+1)*∏[-a(n-1)]²` with `a(0)=2, a(1)=3`
-/

namespace A269270.P5417025387554889785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A269270.P5417025387554889785

namespace A269270

/-- `(2*n+1)*∏[-a(n-1)]²` -/
def P5417025387554889785.Spec : Prop :=
  ∀ n, P5417025387554889785.a n = A269270 (n + 1)

end A269270

/-! ## A269270.P9350633512298165725

`(2*n+1)*record[-(3*a(n-1))]` with `a(0)=4`
-/

namespace A269270.P9350633512298165725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  -(3 * f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269270.P9350633512298165725

namespace A269270

/-- `(2*n+1)*record[-(3*a(n-1))]` -/
def P9350633512298165725.Spec : Prop :=
  ∀ n, P9350633512298165725.a n = A269270 (n + 1)

end A269270

/-! ## A269270.P7964765538612832544

`A120908(2*(n+1))`
-/

namespace A269270.P7964765538612832544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120908 (2 * (n + 1))

end

end A269270.P7964765538612832544

namespace A269270

/-- `A120908(2*(n+1))` -/
def P7964765538612832544.Spec : Prop :=
  ∀ n, P7964765538612832544.a n = A269270 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7964765538612832544.correct : P7964765538612832544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269270] [A269270.P7964765538612832544.a, A269270.P771955795899553641.a] [A120908, A120908.P10945925463007001876.a]

end A269270

/-! ## A269270.P2923445239926766125

`A203230(4*n+2)`
-/

namespace A269270.P2923445239926766125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203230 (4 * n + 2)

end

end A269270.P2923445239926766125

namespace A269270

/-- `A203230(4*n+2)` -/
def P2923445239926766125.Spec : Prop :=
  ∀ n, P2923445239926766125.a n = A269270 (n + 1)

end A269270

/-! ## A269270.P11492880597902164942

`A203231(4*n+2)`
-/

namespace A269270.P11492880597902164942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203231 (4 * n + 2)

end

end A269270.P11492880597902164942

namespace A269270

/-- `A203231(4*n+2)` -/
def P11492880597902164942.Spec : Prop :=
  ∀ n, P11492880597902164942.a n = A269270 (n + 1)

end A269270

/-! ## A269270.P15977720029775621329

`A236967(Δ[n²])/3`
-/

namespace A269270.P15977720029775621329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A236967 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 3

end

end A269270.P15977720029775621329

namespace A269270

/-- `A236967(Δ[n²])/3` -/
def P15977720029775621329.Spec : Prop :=
  ∀ n, P15977720029775621329.a n = (A269270 (n + 1) : ℚ)

end A269270

/-! ## A269270.P17494632802349304622

`4*A060851(n+1)/3`
-/

namespace A269270.P17494632802349304622
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A060851 (n + 1) : ℚ) / 3

end

end A269270.P17494632802349304622

namespace A269270

/-- `4*A060851(n+1)/3` -/
def P17494632802349304622.Spec : Prop :=
  ∀ n, P17494632802349304622.a n = (A269270 (n + 1) : ℚ)

end A269270

/-! ## A269270.P4176199184864233120

`A187273(A016825(n))/3`
-/

namespace A269270.P4176199184864233120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187273 (A016825 n).toNat : ℚ) / 3

end

end A269270.P4176199184864233120

namespace A269270

/-- `A187273(A016825(n))/3` -/
def P4176199184864233120.Spec : Prop :=
  ∀ n, P4176199184864233120.a n = (A269270 (n + 1) : ℚ)

end A269270

/-! ## A269270.P1088471710692150029

`A155988(n)+A060851(n+1)`
-/

namespace A269270.P1088471710692150029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155988 n + A060851 (n + 1)

end

end A269270.P1088471710692150029

namespace A269270

/-- `A155988(n)+A060851(n+1)` -/
def P1088471710692150029.Spec : Prop :=
  ∀ n, P1088471710692150029.a n = A269270 (n + 1)

end A269270

/-! ## A269270.P6695655150503482523

`A212703(n+1)-A008776(n)²`
-/

namespace A269270.P6695655150503482523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212703 (n + 1) - A008776 n ^ 2

end

end A269270.P6695655150503482523

namespace A269270

/-- `A212703(n+1)-A008776(n)²` -/
def P6695655150503482523.Spec : Prop :=
  ∀ n, P6695655150503482523.a n = A269270 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6695655150503482523.correct : P6695655150503482523.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269270] [A269270.P6695655150503482523.a, A269270.P771955795899553641.a] [A008776, A008776.P11088121667404015999.a, A212703, A212703.P4703170789308627958.a]

end A269270

/-! ## A269270.P2995115878744511131

`A229277(2*n+1)+A124647(2*n)`
-/

namespace A269270.P2995115878744511131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229277 (2 * n + 1) + A124647 (2 * n)

end

end A269270.P2995115878744511131

namespace A269270

/-- `A229277(2*n+1)+A124647(2*n)` -/
def P2995115878744511131.Spec : Prop :=
  ∀ n, P2995115878744511131.a n = A269270 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2995115878744511131.correct : P2995115878744511131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269270] [A269270.P2995115878744511131.a, A269270.P771955795899553641.a] [A124647, A124647.P15241135769168499352.a, A229277, A229277.P15013331208665363495.a]

end A269270

/-! ## A269270.P16127461312104782063

`A392331(2*n)+A000244(2*n+1)`
-/

namespace A269270.P16127461312104782063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392331 (2 * n) + A000244 (2 * n + 1)

end

end A269270.P16127461312104782063

namespace A269270

/-- `A392331(2*n)+A000244(2*n+1)` -/
def P16127461312104782063.Spec : Prop :=
  ∀ n, P16127461312104782063.a n = A269270 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16127461312104782063.correct : P16127461312104782063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269270] [A269270.P16127461312104782063.a, A269270.P771955795899553641.a] [A000244, A000244.P17162167222172810417.a, A392331, A392331.P6151116667762879899.a]

end A269270

/-! ## A269270.P4348814354576279103

`A036290(2*n+1)+A027471(2*(n+1))`
-/

namespace A269270.P4348814354576279103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036290 (2 * n + 1) + A027471 (2 * (n + 1))

end

end A269270.P4348814354576279103

namespace A269270

/-- `A036290(2*n+1)+A027471(2*(n+1))` -/
def P4348814354576279103.Spec : Prop :=
  ∀ n, P4348814354576279103.a n = A269270 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4348814354576279103.correct : P4348814354576279103.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269270] [A269270.P4348814354576279103.a, A269270.P771955795899553641.a] [A027471, A027471.P8490952223029099495.a, A036290, A036290.P13464595081009669665.a]

end A269270

/-! ## A269270.P3620438092526594668

`A212697(2*n+1)+A212697(2*n+1)`
-/

namespace A269270.P3620438092526594668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212697 (2 * n + 1) + A212697 (2 * n + 1)

end

end A269270.P3620438092526594668

namespace A269270

/-- `A212697(2*n+1)+A212697(2*n+1)` -/
def P3620438092526594668.Spec : Prop :=
  ∀ n, P3620438092526594668.a n = A269270 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3620438092526594668.correct : P3620438092526594668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269270] [A269270.P3620438092526594668.a, A269270.P771955795899553641.a] [A212697, A212697.P17163374785619925015.a]

end A269270

/-! ## A269270.P4434039310241199877

`A124647(2*n+1)-A081038(2*n+1)`
-/

namespace A269270.P4434039310241199877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124647 (2 * n + 1) - A081038 (2 * n + 1)

end

end A269270.P4434039310241199877

namespace A269270

/-- `A124647(2*n+1)-A081038(2*n+1)` -/
def P4434039310241199877.Spec : Prop :=
  ∀ n, P4434039310241199877.a n = A269270 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4434039310241199877.correct : P4434039310241199877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A269270] [A269270.P4434039310241199877.a, A269270.P771955795899553641.a] [A081038, A081038.P1359929740942902440.a, A124647, A124647.P15241135769168499352.a]

end A269270

/-!
# A269271: Number of n X 3 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269271, there is no canonical definition to state claims against.
-/

/-! ## A269271.P3302719565404314759

`ogf((24+360x)/(1-42x+441x^2))`
-/

namespace A269271.P3302719565404314759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, 360] [1, -42, 441] n

end

end A269271.P3302719565404314759

/-! ## A269271.P17331311471353210169

`8*3^(n+1)*7^(n-1)*(12*(n+1)-5)`
-/

namespace A269271.P17331311471353210169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 * 3 ^ (n + 1) : ℚ) * (7 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((12 * (n + 1) : ℤ) - 5 : ℚ)

end

end A269271.P17331311471353210169

/-! ## A269271.P8411674343917058567

`A269276(∑[n+3]+1)`
-/

namespace A269271.P8411674343917058567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269271.P8411674343917058567

/-!
# A269272: Number of n X 4 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269272, there is no canonical definition to state claims against.
-/

/-! ## A269272.P2644231886080551568

`A269277(2*(1+n))`
-/

namespace A269272.P2644231886080551568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269277 (2 * (1 + n))

end

end A269272.P2644231886080551568

/-! ## A269272.P11609595227120054478

`record[A269277(A013942(1+n))]`
-/

namespace A269272.P11609595227120054478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269277 (A013942 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269272.P11609595227120054478

/-! ## A269272.P16908917963830480306

`A269276(A141214(n+1))`
-/

namespace A269272.P16908917963830480306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (A141214 (n + 1)).toNat

end

end A269272.P16908917963830480306

/-! ## A269272.P13845313007722931128

`A269276(A096376(n+1))`
-/

namespace A269272.P13845313007722931128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (A096376 (n + 1)).toNat

end

end A269272.P13845313007722931128

/-!
# A269273: Number of n X 5 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269273, there is no canonical definition to state claims against.
-/

/-! ## A269273.P2470603310621642967

`A269276(Δ[A264443(n)])`
-/

namespace A269273.P2470603310621642967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (f1 (n + 1) - f1 n).toNat

end

end A269273.P2470603310621642967

/-!
# A269274: Number of nX6 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269274, there is no canonical definition to state claims against.
-/

/-! ## A269274.P4856912162320769612

`A269276(A052905(n+3))`
-/

namespace A269274.P4856912162320769612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (A052905 (n + 3)).toNat

end

end A269274.P4856912162320769612

/-!
# A269275: Number of nX7 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269275, there is no canonical definition to state claims against.
-/

/-! ## A269275.P3882077468724672368

`A269276(eq[6, A193592(n)])`
-/

namespace A269275.P3882077468724672368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269275.P3882077468724672368

/-!
# A269276: T(n,k)=Number of nXk 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269276, there is no canonical definition to state claims against.
-/

/-! ## A269276.P14496135702682928944

`A160124(A053122(n)²)`
-/

namespace A269276.P14496135702682928944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160124 (A053122 n ^ 2).toNat

end

end A269276.P14496135702682928944

/-!
# A269277: Number of 2 X n 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269277, the canonical program `A269277.P13030487684421429539` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269277 has offset 1).

The definition of A269277 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269277.P13030487684421429539

`ogf((108x-144x^2+36x^3)/(1-14x+49x^2))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269277

/-- `ogf((108x-144x^2+36x^3)/(1-14x+49x^2))` -/
def P13030487684421429539.Spec : Prop :=
  ∀ n, P13030487684421429539.a n = A269277 (n + 1)

theorem P13030487684421429539.correct : P13030487684421429539.Spec := by
  intro n
  simp only [A269277, Nat.add_sub_cancel]

end A269277

/-! ## A269277.P258938908783897113

`A269276(∑[n+1]+2)`
-/

namespace A269277.P258938908783897113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A269277.P258938908783897113

namespace A269277

/-- `A269276(∑[n+1]+2)` -/
def P258938908783897113.Spec : Prop :=
  ∀ n, P258938908783897113.a n = A269277 (n + 1)

end A269277

/-! ## A269277.P3134405821265177117

`record[A154990(n+1)*A269276(n+3)]`
-/

namespace A269277.P3134405821265177117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154990 (n + 1) * A269276 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269277.P3134405821265177117

namespace A269277

/-- `record[A154990(n+1)*A269276(n+3)]` -/
def P3134405821265177117.Spec : Prop :=
  ∀ n, P3134405821265177117.a n = A269277 (n + 1)

end A269277

/-!
# A269278: Number of 3 X n 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269278, there is no canonical definition to state claims against.
-/

/-! ## A269278.P10127739935945484921

`A269276(∑[n+2]+4)`
-/

namespace A269278.P10127739935945484921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A269278.P10127739935945484921

/-!
# A269279: Number of 4Xn 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269279, there is no canonical definition to state claims against.
-/

/-! ## A269279.P6356494118414238402

`A269276(A141214(n)+7)`
-/

namespace A269279.P6356494118414238402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (A141214 n + 7).toNat

end

end A269279.P6356494118414238402

/-!
# A269280: Number of 5Xn 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269280, there is no canonical definition to state claims against.
-/

/-! ## A269280.P16243757146276728205

`A269276(A167499(n+3))`
-/

namespace A269280.P16243757146276728205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (A167499 (n + 3)).toNat

end

end A269280.P16243757146276728205

/-!
# A269281: Number of 6Xn 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three exactly once.

The programs for A269281, there is no canonical definition to state claims against.
-/

/-! ## A269281.P16284589098884982836

`A269276(A166136(n+4))`
-/

namespace A269281.P16284589098884982836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269276 (A166136 (n + 4)).toNat

end

end A269281.P16284589098884982836

/-!
# A269283: Number of n X n 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269283, there is no canonical definition to state claims against.
-/

/-! ## A269283.P18022148314296909620

`A269289((n+1)²+n²)`
-/

namespace A269283.P18022148314296909620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 ((n + 1) ^ 2 + n ^ 2)

end

end A269283.P18022148314296909620

/-!
# A269284: Number of n X 3 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269284, there is no canonical definition to state claims against.
-/

/-! ## A269284.P18081155090963593741

`ogf((60-396x)/(1-42x+441x^2))`
-/

namespace A269284.P18081155090963593741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [60, -396] [1, -42, 441] n

end

end A269284.P18081155090963593741

/-! ## A269284.P5498732016330281361

`4*3^(n+1)*7^(n-1)*(24*(n+1)+11)`
-/

namespace A269284.P5498732016330281361
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * 3 ^ (n + 1) : ℚ) * (7 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (24 * (n + 1) + 11 : ℚ)

end

end A269284.P5498732016330281361

/-! ## A269284.P8262406491861410251

`A269289(∑[n+3]+1)`
-/

namespace A269284.P8262406491861410251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A269284.P8262406491861410251

/-!
# A269285: Number of n X 4 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269285, there is no canonical definition to state claims against.
-/

/-! ## A269285.P3587343102178065910

`A269290(2*(1+n))`
-/

namespace A269285.P3587343102178065910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269290 (2 * (1 + n))

end

end A269285.P3587343102178065910

/-! ## A269285.P16159427776946330738

`A269289(∑[n+5]-(n-2))`
-/

namespace A269285.P16159427776946330738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((n : ℤ) - 2)).toNat

end

end A269285.P16159427776946330738

/-! ## A269285.P8106366050603494649

`∏{e}[A000302(n+1), A269290(#)]`
-/

namespace A269285.P8106366050603494649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A269290 (Nat.factorization (f1 n).natAbs p)

end

end A269285.P8106366050603494649

/-!
# A269286: Number of n X 5 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269286, there is no canonical definition to state claims against.
-/

/-! ## A269286.P1300970260035777665

`A269289(∑[n+5]+6)`
-/

namespace A269286.P1300970260035777665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A269286.P1300970260035777665

/-!
# A269287: Number of nX6 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269287, there is no canonical definition to state claims against.
-/

/-! ## A269287.P18095514764546590018

`A269289(eq[5, A193592(n)])`
-/

namespace A269287.P18095514764546590018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269287.P18095514764546590018

/-!
# A269288: Number of nX7 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269288, there is no canonical definition to state claims against.
-/

/-! ## A269288.P15575108361995400323

`A269289(eq[6, A193592(n)])`
-/

namespace A269288.P15575108361995400323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A269288.P15575108361995400323

/-!
# A269289: T(n,k)=Number of nXk 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269289, there is no canonical definition to state claims against.
-/

/-! ## A269289.P11836369096355194909

`A269201(A130749(n)+A062943(n+1))`
-/

namespace A269289.P11836369096355194909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269201 (A130749 n + A062943 (n + 1)).toNat

end

end A269289.P11836369096355194909

/-! ## A269289.P4912925393224498887

`A292156(A330030(n))+A269201(n+1)`
-/

namespace A269289.P4912925393224498887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292156 (A330030 n).toNat + A269201 (n + 1)

end

end A269289.P4912925393224498887

/-!
# A269290: Number of 2 X n 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269290, the canonical program `A269290.P7854199369208374577` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A269290 has offset 1).

The definition of A269290 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A269290.P7854199369208374577

`ogf((16-8x-116x^2+36x^3)/(1-14x+49x^2))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A269290

/-- `ogf((16-8x-116x^2+36x^3)/(1-14x+49x^2))` -/
def P7854199369208374577.Spec : Prop :=
  ∀ n, P7854199369208374577.a n = A269290 (n + 1)

theorem P7854199369208374577.correct : P7854199369208374577.Spec := by
  intro n
  simp only [A269290, Nat.add_sub_cancel]

end A269290

/-! ## A269290.P9523043188754738165

`A269289(∑[n+1]+2)`
-/

namespace A269290.P9523043188754738165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A269290.P9523043188754738165

namespace A269290

/-- `A269289(∑[n+1]+2)` -/
def P9523043188754738165.Spec : Prop :=
  ∀ n, P9523043188754738165.a n = A269290 (n + 1)

end A269290

/-! ## A269290.P7964254960630233609

`record[A269289(A025796(n)+2)]`
-/

namespace A269290.P7964254960630233609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (A025796 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269290.P7964254960630233609

namespace A269290

/-- `record[A269289(A025796(n)+2)]` -/
def P7964254960630233609.Spec : Prop :=
  ∀ n, P7964254960630233609.a n = A269290 (n + 1)

end A269290

/-! ## A269290.P7176924330389903132

`record[A010054(n)*A269289(n+2)]`
-/

namespace A269290.P7176924330389903132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A269289 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269290.P7176924330389903132

namespace A269290

/-- `record[A010054(n)*A269289(n+2)]` -/
def P7176924330389903132.Spec : Prop :=
  ∀ n, P7176924330389903132.a n = A269290 (n + 1)

end A269290

/-! ## A269290.P12240365642676836616

`record[A269289(n+3)/A329066(n)]`
-/

namespace A269290.P12240365642676836616
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A269289 (n + 3) : ℚ) / (A329066 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A269290.P12240365642676836616

namespace A269290

/-- `record[A269289(n+3)/A329066(n)]` -/
def P12240365642676836616.Spec : Prop :=
  ∀ n, P12240365642676836616.a n = (A269290 (n + 1) : ℚ)

end A269290

/-!
# A269291: Number of 3 X n 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269291, there is no canonical definition to state claims against.
-/

/-! ## A269291.P7559681317285617500

`A269289(∑[n+2]+4)`
-/

namespace A269291.P7559681317285617500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A269291.P7559681317285617500

/-!
# A269292: Number of 4Xn 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269292, there is no canonical definition to state claims against.
-/

/-! ## A269292.P16753335205992058704

`A269289(A141214(n)+7)`
-/

namespace A269292.P16753335205992058704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (A141214 n + 7).toNat

end

end A269292.P16753335205992058704

/-!
# A269293: Number of 5Xn 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269293, there is no canonical definition to state claims against.
-/

/-! ## A269293.P8499657667495855126

`A269289(A167499(n+3))`
-/

namespace A269293.P8499657667495855126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (A167499 (n + 3)).toNat

end

end A269293.P8499657667495855126

/-!
# A269294: Number of 6Xn 0..3 arrays with some element plus some horizontally or antidiagonally adjacent neighbor totalling three no more than once.

The programs for A269294, there is no canonical definition to state claims against.
-/

/-! ## A269294.P3318993282890678345

`A269289(A052905(n+2)+11)`
-/

namespace A269294.P3318993282890678345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269289 (A052905 (n + 2) + 11).toNat

end

end A269294.P3318993282890678345

/-!
# A269297: Magic sums of 3 X 3 semimagic squares composed of odd squares.

The programs for A269297, there is no canonical definition to state claims against.
-/

/-! ## A269297.P35520102549073318

`8*A265197(n+1)+3`
-/

namespace A269297.P35520102549073318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A265197 (n + 1) + 3

end

end A269297.P35520102549073318

/-! ## A269297.P13657784594627689696

`A017101(A265197(n+1))`
-/

namespace A269297.P13657784594627689696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017101 (A265197 (n + 1)).toNat

end

end A269297.P13657784594627689696

/-! ## A269297.P14462510222744584399

`A004769(A265197(n+1)-1)`
-/

namespace A269297.P14462510222744584399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004769 (A265197 (n + 1) - 1).toNat

end

end A269297.P14462510222744584399

/-! ## A269297.P2899339607988217231

`A271022(n+1)%(A265197(n+1)-A271020(n+1))`
-/

namespace A269297.P2899339607988217231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A271022 (n + 1)) (A265197 (n + 1) - A271020 (n + 1))

end

end A269297.P2899339607988217231

/-! ## A269297.P5872146917828939077

`A004767(2*A265197(n+1))`
-/

namespace A269297.P5872146917828939077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 (2 * A265197 (n + 1)).toNat

end

end A269297.P5872146917828939077

/-!
# A269298: Central nonzero values of A231599.

The programs for A269298, there is no canonical definition to state claims against.
-/

/-! ## A269298.P6323881290839483492

`A086376(4*n)`
-/

namespace A269298.P6323881290839483492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086376 (4 * n)

end

end A269298.P6323881290839483492

/-! ## A269298.P6257141975480085060

`A160089(4*n)`
-/

namespace A269298.P6257141975480085060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160089 (4 * n)

end

end A269298.P6257141975480085060

/-! ## A269298.P11809842056430279765

`A096491(A155587(n))`
-/

namespace A269298.P11809842056430279765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096491 (A155587 n).toNat

end

end A269298.P11809842056430279765

