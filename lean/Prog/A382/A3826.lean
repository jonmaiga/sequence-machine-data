import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C051
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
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
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A382605: Number of distinct solutions to the problem of folding in half a chain of linked rods of length 1, ..., n.

The programs for A382605, there is no canonical definition to state claims against.
-/

/-! ## A382605.P4134411634854981377

`A144940(n+1)%A158572(n+2)`
-/

namespace A382605.P4134411634854981377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A144940 (n + 1)) (A158572 (n + 2))

end

end A382605.P4134411634854981377

/-! ## A382605.P4948066432351524973

`A276084(∑[∑[A087349(3*(n+1))]])`
-/

namespace A382605.P4948066432351524973
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087349 (3 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276084 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A382605.P4948066432351524973

/-! ## A382605.P6072430245697712924

`A000035(A055999(n))*A323438(A262917(n+1))`
-/

namespace A382605.P6072430245697712924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A055999 n).toNat * A323438 (A262917 (n + 1)).toNat

end

end A382605.P6072430245697712924

/-! ## A382605.P7459017841975742297

`A345021(A058377(n+1))`
-/

namespace A382605.P7459017841975742297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345021 (A058377 (n + 1)).toNat

end

end A382605.P7459017841975742297

/-! ## A382605.P12290781408571820985

`∑{e}[A133949(n+1)%A317440(A385572(n)), #]`
-/

namespace A382605.P12290781408571820985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133949 (n + 1)) (A317440 (A385572 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A382605.P12290781408571820985

/-!
# A382608: Long leg of the unique primitive Pythagorean triple whose inradius is A000045(n) and such that its long leg and its hypotenuse are consecutive natural numbers.

The programs for A382608, the canonical program `A382608.P10117561399595849934` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382608 has offset 0).

The definition of A382608 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382608.P10000304039019360650

`ogf((4x-8x^2-4x^3+4x^4)/(1-3x-x^2+5x^3+x^4-x^5))`
-/

namespace A382608.P10000304039019360650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -8, -4, 4] [1, -3, -1, 5, 1, -1] n

end

end A382608.P10000304039019360650

namespace A382608

/-- `ogf((4x-8x^2-4x^3+4x^4)/(1-3x-x^2+5x^3+x^4-x^5))` -/
def P10000304039019360650.Spec : Prop :=
  ∀ n, P10000304039019360650.a n = A382608 n

end A382608

/-! ## A382608.P10117561399595849934

`4*A033192(n)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A382608

/-- `4*A033192(n)` -/
def P10117561399595849934.Spec : Prop :=
  ∀ n, P10117561399595849934.a n = A382608 n

theorem P10117561399595849934.correct : P10117561399595849934.Spec := by
  intro n
  simp only [A382608]

end A382608

/-! ## A382608.P1271788924073329842

`2*A000045(n)*(A000045(n)+1)`
-/

namespace A382608.P1271788924073329842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 n * (A000045 n + 1)

end

end A382608.P1271788924073329842

namespace A382608

/-- `2*A000045(n)*(A000045(n)+1)` -/
def P1271788924073329842.Spec : Prop :=
  ∀ n, P1271788924073329842.a n = A382608 n

end A382608

/-! ## A382608.P4727092264623662294

`2*A059727(n)`
-/

namespace A382608.P4727092264623662294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A059727 n

end

end A382608.P4727092264623662294

namespace A382608

/-- `2*A059727(n)` -/
def P4727092264623662294.Spec : Prop :=
  ∀ n, P4727092264623662294.a n = A382608 n

end A382608

/-! ## A382608.P6447841148867818741

`4*(A032441(n)-1)`
-/

namespace A382608.P6447841148867818741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A032441 n - 1)

end

end A382608.P6447841148867818741

namespace A382608

/-- `4*(A032441(n)-1)` -/
def P6447841148867818741.Spec : Prop :=
  ∀ n, P6447841148867818741.a n = A382608 n

end A382608

/-! ## A382608.P10243283152869879830

`A095122(n)+A022086(n)`
-/

namespace A382608.P10243283152869879830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095122 n + A022086 n

end

end A382608.P10243283152869879830

namespace A382608

/-- `A095122(n)+A022086(n)` -/
def P10243283152869879830.Spec : Prop :=
  ∀ n, P10243283152869879830.a n = A382608 n

end A382608

/-! ## A382608.P4475309642074993194

`A229912(n)+A000045(n)`
-/

namespace A382608.P4475309642074993194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229912 n + A000045 n

end

end A382608.P4475309642074993194

namespace A382608

/-- `A229912(n)+A000045(n)` -/
def P4475309642074993194.Spec : Prop :=
  ∀ n, P4475309642074993194.a n = A382608 n

end A382608

/-! ## A382608.P13523528072269909957

`A382845(n)+A001588(n)`
-/

namespace A382608.P13523528072269909957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382845 n + A001588 n

end

end A382608.P13523528072269909957

namespace A382608

/-- `A382845(n)+A001588(n)` -/
def P13523528072269909957.Spec : Prop :=
  ∀ n, P13523528072269909957.a n = A382608 n

end A382608

/-! ## A382608.P1536695820690881965

`A382843(n)+A022087(n)`
-/

namespace A382608.P1536695820690881965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382843 n + A022087 n

end

end A382608.P1536695820690881965

namespace A382608

/-- `A382843(n)+A022087(n)` -/
def P1536695820690881965.Spec : Prop :=
  ∀ n, P1536695820690881965.a n = A382608 n

end A382608

/-! ## A382608.P6320933176186036204

`A382308(n)-A001588(n)`
-/

namespace A382608.P6320933176186036204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382308 n - A001588 n

end

end A382608.P6320933176186036204

namespace A382608

/-- `A382308(n)-A001588(n)` -/
def P6320933176186036204.Spec : Prop :=
  ∀ n, P6320933176186036204.a n = A382608 n

end A382608

/-! ## A382608.P10054129723990090316

`A382609(n)-A001611(n)`
-/

namespace A382608.P10054129723990090316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382609 n - A001611 n

end

end A382608.P10054129723990090316

namespace A382608

/-- `A382609(n)-A001611(n)` -/
def P10054129723990090316.Spec : Prop :=
  ∀ n, P10054129723990090316.a n = A382608 n

end A382608

/-! ## A382608.P3698445121349005351

`A001611(n)*A006355(n+1)`
-/

namespace A382608.P3698445121349005351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n * A006355 (n + 1)

end

end A382608.P3698445121349005351

namespace A382608

/-- `A001611(n)*A006355(n+1)` -/
def P3698445121349005351.Spec : Prop :=
  ∀ n, P3698445121349005351.a n = A382608 n

end A382608

/-! ## A382608.P13258854319212652979

`2*A000045(n)*A001611(n)`
-/

namespace A382608.P13258854319212652979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 n * A001611 n

end

end A382608.P13258854319212652979

namespace A382608

/-- `2*A000045(n)*A001611(n)` -/
def P13258854319212652979.Spec : Prop :=
  ∀ n, P13258854319212652979.a n = A382608 n

end A382608

/-! ## A382608.P15463211302123561116

`A000045(n)+A059727(n)+A007598(n)`
-/

namespace A382608.P15463211302123561116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A059727 n + A007598 n)

end

end A382608.P15463211302123561116

namespace A382608

/-- `A000045(n)+A059727(n)+A007598(n)` -/
def P15463211302123561116.Spec : Prop :=
  ∀ n, P15463211302123561116.a n = A382608 n

end A382608

/-! ## A382608.P15015843293386817549

`A000045(n)+A175395(n)+A000045(n)`
-/

namespace A382608.P15015843293386817549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A175395 n + A000045 n)

end

end A382608.P15015843293386817549

namespace A382608

/-- `A000045(n)+A175395(n)+A000045(n)` -/
def P15015843293386817549.Spec : Prop :=
  ∀ n, P15015843293386817549.a n = A382608 n

end A382608

/-! ## A382608.P18202068487514835388

`A000045(n)+A000045(n)*A001588(n)`
-/

namespace A382608.P18202068487514835388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + A000045 n * A001588 n

end

end A382608.P18202068487514835388

namespace A382608

/-- `A000045(n)+A000045(n)*A001588(n)` -/
def P18202068487514835388.Spec : Prop :=
  ∀ n, P18202068487514835388.a n = A382608 n

end A382608

/-! ## A382608.P5017704384565941322

`(A065220(n)+A002062(n))*A001611(n)`
-/

namespace A382608.P5017704384565941322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A065220 n + A002062 n) * A001611 n

end

end A382608.P5017704384565941322

namespace A382608

/-- `(A065220(n)+A002062(n))*A001611(n)` -/
def P5017704384565941322.Spec : Prop :=
  ∀ n, P5017704384565941322.a n = A382608 n

end A382608

/-! ## A382608.P10608632691716335980

`(A157725(n)+A000045(n))*A000045(n)`
-/

namespace A382608.P10608632691716335980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A157725 n + A000045 n) * A000045 n

end

end A382608.P10608632691716335980

namespace A382608

/-- `(A157725(n)+A000045(n))*A000045(n)` -/
def P10608632691716335980.Spec : Prop :=
  ∀ n, P10608632691716335980.a n = A382608 n

end A382608

/-! ## A382608.P9784564606781878036

`A001588(n)*A001611(n)-A001611(n)`
-/

namespace A382608.P9784564606781878036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n * A001611 n - A001611 n

end

end A382608.P9784564606781878036

namespace A382608

/-- `A001588(n)*A001611(n)-A001611(n)` -/
def P9784564606781878036.Spec : Prop :=
  ∀ n, P9784564606781878036.a n = A382608 n

end A382608

/-! ## A382608.P15032097996908751285

`(A187893(n)-A001611(n))*A001611(n)`
-/

namespace A382608.P15032097996908751285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A187893 n - A001611 n) * A001611 n

end

end A382608.P15032097996908751285

namespace A382608

/-- `(A187893(n)-A001611(n))*A001611(n)` -/
def P15032097996908751285.Spec : Prop :=
  ∀ n, P15032097996908751285.a n = A382608 n

end A382608

/-!
# A382609: Semiperimeter of the unique primitive Pythagorean triple whose inradius is A000045(n) and such that its long leg and its hypotenuse are consecutive natural numbers.

The programs for A382609, the canonical program `A382609.P6423727230008733317` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382609 has offset 0).

The definition of A382609 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382609.P12945726066191342632

`ogf((1+2x-16x^2+9x^3+12x^4-6x^5)/(1-4x+2x^2+6x^3-4x^4-2x^5+x^6))`
-/

namespace A382609.P12945726066191342632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -16, 9, 12, -6] [1, -4, 2, 6, -4, -2, 1] n

end

end A382609.P12945726066191342632

namespace A382609

/-- `ogf((1+2x-16x^2+9x^3+12x^4-6x^5)/(1-4x+2x^2+6x^3-4x^4-2x^5+x^6))` -/
def P12945726066191342632.Spec : Prop :=
  ∀ n, P12945726066191342632.a n = A382609 n

end A382609

/-! ## A382609.P6423727230008733317

`(A000045(n)+1)*(2*A000045(n)+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A382609

/-- `(A000045(n)+1)*(2*A000045(n)+1)` -/
def P6423727230008733317.Spec : Prop :=
  ∀ n, P6423727230008733317.a n = A382609 n

theorem P6423727230008733317.correct : P6423727230008733317.Spec := by
  intro n
  simp only [A382609]

end A382609

/-! ## A382609.P2195616595347439028

`A229912(n)+A001588(n)`
-/

namespace A382609.P2195616595347439028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229912 n + A001588 n

end

end A382609.P2195616595347439028

namespace A382609

/-- `A229912(n)+A001588(n)` -/
def P2195616595347439028.Spec : Prop :=
  ∀ n, P2195616595347439028.a n = A382609 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2195616595347439028.correct : P2195616595347439028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382609] [A382609.P2195616595347439028.a, A382609.P6423727230008733317.a] [A000045, A000045.P11838749114346432762.a, A001588, A001588.P17789746109592414280.a, A229912, A229912.P11352936917927614539.a]

end A382609

/-! ## A382609.P2566282098493034121

`A187893(n)+A175395(n)`
-/

namespace A382609.P2566282098493034121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + A175395 n

end

end A382609.P2566282098493034121

namespace A382609

/-- `A187893(n)+A175395(n)` -/
def P2566282098493034121.Spec : Prop :=
  ∀ n, P2566282098493034121.a n = A382609 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2566282098493034121.correct : P2566282098493034121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382609] [A382609.P2566282098493034121.a, A382609.P6423727230008733317.a] [A000045, A000045.P11838749114346432762.a, A175395, A175395.P1994188799197197583.a, A187893, A187893.P11336405958645449488.a]

end A382609

/-! ## A382609.P18403540483273163706

`A382608(n)+A001611(n)`
-/

namespace A382609.P18403540483273163706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382608 n + A001611 n

end

end A382609.P18403540483273163706

namespace A382609

/-- `A382608(n)+A001611(n)` -/
def P18403540483273163706.Spec : Prop :=
  ∀ n, P18403540483273163706.a n = A382609 n

end A382609

/-! ## A382609.P468126946046673992

`A382308(n)-A000045(n)`
-/

namespace A382609.P468126946046673992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382308 n - A000045 n

end

end A382609.P468126946046673992

namespace A382609

/-- `A382308(n)-A000045(n)` -/
def P468126946046673992.Spec : Prop :=
  ∀ n, P468126946046673992.a n = A382609 n

/-- Found by the tactic `unfold_references`. -/
theorem P468126946046673992.correct : P468126946046673992.Spec := by
  intro n
  simp only [A382609, Nat.add_sub_cancel, A382609.P468126946046673992.a, A382609.P6423727230008733317.a, A000045, A000045.P11838749114346432762.a, A382308, A382308.P2156442247495806737.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382609

/-! ## A382609.P512404226550158014

`A001588(n)*A001611(n)`
-/

namespace A382609.P512404226550158014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n * A001611 n

end

end A382609.P512404226550158014

namespace A382609

/-- `A001588(n)*A001611(n)` -/
def P512404226550158014.Spec : Prop :=
  ∀ n, P512404226550158014.a n = A382609 n

end A382609

/-! ## A382609.P8094853055026833396

`A392415(n+1)+A022086(n)`
-/

namespace A382609.P8094853055026833396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392415 (n + 1) + A022086 n

end

end A382609.P8094853055026833396

namespace A382609

/-- `A392415(n+1)+A022086(n)` -/
def P8094853055026833396.Spec : Prop :=
  ∀ n, P8094853055026833396.a n = A382609 n

end A382609

/-! ## A382609.P13147431082398140296

`A001588(n)+A382608(n)-A000045(n)`
-/

namespace A382609.P13147431082398140296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n + (A382608 n - A000045 n)

end

end A382609.P13147431082398140296

namespace A382609

/-- `A001588(n)+A382608(n)-A000045(n)` -/
def P13147431082398140296.Spec : Prop :=
  ∀ n, P13147431082398140296.a n = A382609 n

end A382609

/-! ## A382609.P961926476651827221

`(A001611(n)+A000045(n))*A001611(n)`
-/

namespace A382609.P961926476651827221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001611 n + A000045 n) * A001611 n

end

end A382609.P961926476651827221

namespace A382609

/-- `(A001611(n)+A000045(n))*A001611(n)` -/
def P961926476651827221.Spec : Prop :=
  ∀ n, P961926476651827221.a n = A382609 n

/-- Found by the tactic `unfold_references`. -/
theorem P961926476651827221.correct : P961926476651827221.Spec := by
  intro n
  simp only [A382609, Nat.add_sub_cancel, A382609.P961926476651827221.a, A382609.P6423727230008733317.a, A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382609

/-! ## A382609.P8524854593575615412

`(A187893(n)-A000045(n))*A001611(n)`
-/

namespace A382609.P8524854593575615412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A187893 n - A000045 n) * A001611 n

end

end A382609.P8524854593575615412

namespace A382609

/-- `(A187893(n)-A000045(n))*A001611(n)` -/
def P8524854593575615412.Spec : Prop :=
  ∀ n, P8524854593575615412.a n = A382609 n

end A382609

/-! ## A382609.P18281071781887652364

`A001611(n)+A001611(n)*A006355(n+1)`
-/

namespace A382609.P18281071781887652364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n + A001611 n * A006355 (n + 1)

end

end A382609.P18281071781887652364

namespace A382609

/-- `A001611(n)+A001611(n)*A006355(n+1)` -/
def P18281071781887652364.Spec : Prop :=
  ∀ n, P18281071781887652364.a n = A382609 n

end A382609

/-! ## A382609.P4509127548803425986

`(A212804(n+1)+A001611(n))*A001611(n)`
-/

namespace A382609.P4509127548803425986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A212804 (n + 1) + A001611 n) * A001611 n

end

end A382609.P4509127548803425986

namespace A382609

/-- `(A212804(n+1)+A001611(n))*A001611(n)` -/
def P4509127548803425986.Spec : Prop :=
  ∀ n, P4509127548803425986.a n = A382609 n

end A382609

/-! ## A382609.P6077931936317551511

`C(A006355(n+1)+2, 2)`
-/

namespace A382609.P6077931936317551511
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A006355 (n + 1) + 2).toNat 2

end

end A382609.P6077931936317551511

namespace A382609

/-- `C(A006355(n+1)+2, 2)` -/
def P6077931936317551511.Spec : Prop :=
  ∀ n, (P6077931936317551511.a n : ℤ) = A382609 n

end A382609

/-!
# A382610: Area of the unique primitive Pythagorean triple whose inradius is A000045(n) and such that its long leg and its hypotenuse are consecutive natural numbers.

The programs for A382610, the canonical program `A382610.P14625043378136783450` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382610 has offset 0).

The definition of A382610 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382610.P14102889622228123246

`ogf((6x-30x^2+6x^3+90x^4-36x^5-54x^6+12x^7+6x^8)/(1-6x+2x^2+29x^3-16x^4-40x^5+11x^6+14x^7-2x^8-x^9))`
-/

namespace A382610.P14102889622228123246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, -30, 6, 90, -36, -54, 12, 6] [1, -6, 2, 29, -16, -40, 11, 14, -2, -1] n

end

end A382610.P14102889622228123246

namespace A382610

/-- `ogf((6x-30x^2+6x^3+90x^4-36x^5-54x^6+12x^7+6x^8)/(1-6x+2x^2+29x^3-16x^4-40x^5+11x^6+14x^7-2x^8-x^9))` -/
def P14102889622228123246.Spec : Prop :=
  ∀ n, P14102889622228123246.a n = A382610 n

end A382610

/-! ## A382610.P14625043378136783450

`A000045(n)*(A000045(n)+1)*(2*A000045(n)+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A382610

/-- `A000045(n)*(A000045(n)+1)*(2*A000045(n)+1)` -/
def P14625043378136783450.Spec : Prop :=
  ∀ n, P14625043378136783450.a n = A382610 n

theorem P14625043378136783450.correct : P14625043378136783450.Spec := by
  intro n
  simp only [A382610]

end A382610

/-! ## A382610.P10627127839713340362

`A001588(n)*A059727(n)`
-/

namespace A382610.P10627127839713340362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001588 n * A059727 n

end

end A382610.P10627127839713340362

namespace A382610

/-- `A001588(n)*A059727(n)` -/
def P10627127839713340362.Spec : Prop :=
  ∀ n, P10627127839713340362.a n = A382610 n

end A382610

/-! ## A382610.P16466925755072563350

`A001611(n)*A229912(n)`
-/

namespace A382610.P16466925755072563350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n * A229912 n

end

end A382610.P16466925755072563350

namespace A382610

/-- `A001611(n)*A229912(n)` -/
def P16466925755072563350.Spec : Prop :=
  ∀ n, P16466925755072563350.a n = A382610 n

/-- Found by the tactic `unfold_references`. -/
theorem P16466925755072563350.correct : P16466925755072563350.Spec := by
  intro n
  simp only [A382610, Nat.add_sub_cancel, A382610.P16466925755072563350.a, A382610.P14625043378136783450.a, A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, A229912, A229912.P11352936917927614539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382610

/-! ## A382610.P11302264518395077126

`A000045(n)*A382609(n)`
-/

namespace A382610.P11302264518395077126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A382609 n

end

end A382610.P11302264518395077126

namespace A382610

/-- `A000045(n)*A382609(n)` -/
def P11302264518395077126.Spec : Prop :=
  ∀ n, P11302264518395077126.a n = A382610 n

/-- Found by the tactic `unfold_references`. -/
theorem P11302264518395077126.correct : P11302264518395077126.Spec := by
  intro n
  simp only [A382610, Nat.add_sub_cancel, A382610.P11302264518395077126.a, A382610.P14625043378136783450.a, A000045, A000045.P11838749114346432762.a, A382609, A382609.P6423727230008733317.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382610

/-! ## A382610.P17416806981543894145

`2*A001588(n)*A033192(n)`
-/

namespace A382610.P17416806981543894145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001588 n * A033192 n

end

end A382610.P17416806981543894145

namespace A382610

/-- `2*A001588(n)*A033192(n)` -/
def P17416806981543894145.Spec : Prop :=
  ∀ n, P17416806981543894145.a n = A382610 n

end A382610

/-! ## A382610.P9338195763401332247

`(A382608(n)+A001611(n))*A000045(n)`
-/

namespace A382610.P9338195763401332247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A382608 n + A001611 n) * A000045 n

end

end A382610.P9338195763401332247

namespace A382610

/-- `(A382608(n)+A001611(n))*A000045(n)` -/
def P9338195763401332247.Spec : Prop :=
  ∀ n, P9338195763401332247.a n = A382610 n

end A382610

/-! ## A382610.P4662123528190082980

`A229912(n)+A000045(n)*A229912(n)`
-/

namespace A382610.P4662123528190082980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229912 n + A000045 n * A229912 n

end

end A382610.P4662123528190082980

namespace A382610

/-- `A229912(n)+A000045(n)*A229912(n)` -/
def P4662123528190082980.Spec : Prop :=
  ∀ n, P4662123528190082980.a n = A382610 n

/-- Found by the tactic `unfold_references`. -/
theorem P4662123528190082980.correct : P4662123528190082980.Spec := by
  intro n
  simp only [A382610, Nat.add_sub_cancel, A382610.P4662123528190082980.a, A382610.P14625043378136783450.a, A000045, A000045.P11838749114346432762.a, A229912, A229912.P11352936917927614539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382610

/-! ## A382610.P877788907391776211

`(A382308(n)-A000045(n))*A000045(n)`
-/

namespace A382610.P877788907391776211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A382308 n - A000045 n) * A000045 n

end

end A382610.P877788907391776211

namespace A382610

/-- `(A382308(n)-A000045(n))*A000045(n)` -/
def P877788907391776211.Spec : Prop :=
  ∀ n, P877788907391776211.a n = A382610 n

/-- Found by the tactic `unfold_references`. -/
theorem P877788907391776211.correct : P877788907391776211.Spec := by
  intro n
  simp only [A382610, Nat.add_sub_cancel, A382610.P877788907391776211.a, A382610.P14625043378136783450.a, A000045, A000045.P11838749114346432762.a, A382308, A382308.P2156442247495806737.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382610

/-! ## A382610.P4733816467077684961

`(A382308(n)-A382609(n))*A382609(n)`
-/

namespace A382610.P4733816467077684961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A382308 n - A382609 n) * A382609 n

end

end A382610.P4733816467077684961

namespace A382610

/-- `(A382308(n)-A382609(n))*A382609(n)` -/
def P4733816467077684961.Spec : Prop :=
  ∀ n, P4733816467077684961.a n = A382610 n

/-- Found by the tactic `unfold_references`. -/
theorem P4733816467077684961.correct : P4733816467077684961.Spec := by
  intro n
  simp only [A382610, Nat.add_sub_cancel, A382610.P4733816467077684961.a, A382610.P14625043378136783450.a, A000045, A000045.P11838749114346432762.a, A382308, A382308.P2156442247495806737.a, A382609, A382609.P6423727230008733317.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382610

/-! ## A382610.P3952733440092036044

`A000045(n)*A001588(n)*A001611(n)`
-/

namespace A382610.P3952733440092036044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A001588 n * A001611 n

end

end A382610.P3952733440092036044

namespace A382610

/-- `A000045(n)*A001588(n)*A001611(n)` -/
def P3952733440092036044.Spec : Prop :=
  ∀ n, P3952733440092036044.a n = A382610 n

end A382610

/-!
# A382612: a(n) = n^3 * (n^2 - n + 1).

The programs for A382612, the canonical program `A382612.P15305136820978696030` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382612 has offset 0).

The definition of A382612 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3*(n²-n+1)` (program `A382612.P15305136820978696030`, by `A382612.P15305136820978696030.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382612.P15305136820978696030

`n^3*(n²-n+1)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382612

/-- `n^3*(n²-n+1)` -/
def P15305136820978696030.Spec : Prop :=
  ∀ n, P15305136820978696030.a n = A382612 n

theorem P15305136820978696030.correct : P15305136820978696030.Spec := by
  intro n
  simp only [A382612]

end A382612

/-! ## A382612.P615319300813685099

`ogf((x+18x^2+60x^3+38x^4+3x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A382612.P615319300813685099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 18, 60, 38, 3] [1, -6, 15, -20, 15, -6, 1] n

end

end A382612.P615319300813685099

namespace A382612

/-- `ogf((x+18x^2+60x^3+38x^4+3x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P615319300813685099.Spec : Prop :=
  ∀ n, P615319300813685099.a n = A382612 n

/-- Found by the tactic `generating_function`. -/
theorem P615319300813685099.correct : P615319300813685099.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382612, Nat.add_sub_cancel, A382612.P615319300813685099.a, A382612.P15305136820978696030.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A382612

/-! ## A382612.P13094781815096273441

`lcm((1-n)²+n, n^3)`
-/

namespace A382612.P13094781815096273441
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((1 - (n : ℤ)) ^ 2 + (n : ℤ)) (n ^ 3 : ℤ)

end

end A382612.P13094781815096273441

namespace A382612

/-- `lcm((1-n)²+n, n^3)` -/
def P13094781815096273441.Spec : Prop :=
  ∀ n, (P13094781815096273441.a n : ℤ) = A382612 n

end A382612

/-! ## A382612.P10392709100034593415

`n^3*∑[a(n-1)+2]` with `a(0)=1, a(1)=0`
-/

namespace A382612.P10392709100034593415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A382612.P10392709100034593415

namespace A382612

/-- `n^3*∑[a(n-1)+2]` -/
def P10392709100034593415.Spec : Prop :=
  ∀ n, (P10392709100034593415.a n : ℤ) = A382612 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10392709100034593415.correct : P10392709100034593415.Spec := by
  sequence_tactic Tactics.keepers_merged [A382612] [A382612.P10392709100034593415.f1, A382612.P10392709100034593415.a, A382612.P15305136820978696030.a] []

end A382612

/-! ## A382612.P11158311268882597168

`(Δ[C(n, 2)²]+Δ[C(n, 2)²]²)/(n+1)`
-/

namespace A382612.P11158311268882597168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2 : ℚ) / (n + 1 : ℚ)

end

end A382612.P11158311268882597168

namespace A382612

/-- `(Δ[C(n, 2)²]+Δ[C(n, 2)²]²)/(n+1)` -/
def P11158311268882597168.Spec : Prop :=
  ∀ n, P11158311268882597168.a n = (A382612 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11158311268882597168.correct : P11158311268882597168.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P11158311268882597168.f1, A382612.P11158311268882597168.f2, A382612.P11158311268882597168.a, A382612.P15305136820978696030.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P326072655951700872

`A037250(n)+n²`
-/

namespace A382612.P326072655951700872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037250 n + (n ^ 2 : ℤ)

end

end A382612.P326072655951700872

namespace A382612

/-- `A037250(n)+n²` -/
def P326072655951700872.Spec : Prop :=
  ∀ n, P326072655951700872.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P326072655951700872.correct : P326072655951700872.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P326072655951700872.a, A382612.P15305136820978696030.a, A037250, A037250.P16915158763133105816.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P14732471085699063035

`A085538(n)+n^3`
-/

namespace A382612.P14732471085699063035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085538 n + (n ^ 3 : ℤ)

end

end A382612.P14732471085699063035

namespace A382612

/-- `A085538(n)+n^3` -/
def P14732471085699063035.Spec : Prop :=
  ∀ n, P14732471085699063035.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P14732471085699063035.correct : P14732471085699063035.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P14732471085699063035.a, A382612.P15305136820978696030.a, A085538, A085538.P4728706090558992157.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P6334421445542160779

`A155977(n)-n²²`
-/

namespace A382612.P6334421445542160779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155977 n - ((n ^ 2) ^ 2 : ℤ)

end

end A382612.P6334421445542160779

namespace A382612

/-- `A155977(n)-n²²` -/
def P6334421445542160779.Spec : Prop :=
  ∀ n, P6334421445542160779.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P6334421445542160779.correct : P6334421445542160779.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P6334421445542160779.a, A382612.P15305136820978696030.a, A155977, A155977.P18222476826860172301.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P13612873354754655973

`(A060883(n)-1)/(n+1)`
-/

namespace A382612.P13612873354754655973
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060883 n - 1 : ℚ) / (n + 1 : ℚ)

end

end A382612.P13612873354754655973

namespace A382612

/-- `(A060883(n)-1)/(n+1)` -/
def P13612873354754655973.Spec : Prop :=
  ∀ n, P13612873354754655973.a n = (A382612 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13612873354754655973.correct : P13612873354754655973.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P13612873354754655973.a, A382612.P15305136820978696030.a, A060883, A060883.P9775535391316657163.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P14133454733414620375

`2*A071232(n)/(n+1)`
-/

namespace A382612.P14133454733414620375
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A071232 n : ℚ) / (n + 1 : ℚ)

end

end A382612.P14133454733414620375

namespace A382612

/-- `2*A071232(n)/(n+1)` -/
def P14133454733414620375.Spec : Prop :=
  ∀ n, P14133454733414620375.a n = (A382612 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14133454733414620375.correct : P14133454733414620375.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P14133454733414620375.a, A382612.P15305136820978696030.a, A071232, A071232.P17086031509511629369.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P13344741843098268916

`A062159(n)+A002061(n)`
-/

namespace A382612.P13344741843098268916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062159 n + A002061 n

end

end A382612.P13344741843098268916

namespace A382612

/-- `A062159(n)+A002061(n)` -/
def P13344741843098268916.Spec : Prop :=
  ∀ n, P13344741843098268916.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P13344741843098268916.correct : P13344741843098268916.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P13344741843098268916.a, A382612.P15305136820978696030.a, A002061, A002061.P13016590216674735232.a, A062159, A062159.P693128724581151823.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P12716855016563397355

`A000584(n)-A085537(n)`
-/

namespace A382612.P12716855016563397355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 n - A085537 n

end

end A382612.P12716855016563397355

namespace A382612

/-- `A000584(n)-A085537(n)` -/
def P12716855016563397355.Spec : Prop :=
  ∀ n, P12716855016563397355.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P12716855016563397355.correct : P12716855016563397355.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P12716855016563397355.a, A382612.P15305136820978696030.a, A000584, A000584.P5477385692209315495.a, A085537, A085537.P16655703013365461026.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P16628033213928585584

`A133073(n)-A071253(n)`
-/

namespace A382612.P16628033213928585584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133073 n - A071253 n

end

end A382612.P16628033213928585584

namespace A382612

/-- `A133073(n)-A071253(n)` -/
def P16628033213928585584.Spec : Prop :=
  ∀ n, P16628033213928585584.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P16628033213928585584.correct : P16628033213928585584.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P16628033213928585584.a, A382612.P15305136820978696030.a, A071253, A071253.P8759095852449772691.a, A133073, A133073.P6249455800542436986.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P3353174926798986569

`A135497(n)-A132998(n)`
-/

namespace A382612.P3353174926798986569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135497 n - A132998 n

end

end A382612.P3353174926798986569

namespace A382612

/-- `A135497(n)-A132998(n)` -/
def P3353174926798986569.Spec : Prop :=
  ∀ n, P3353174926798986569.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P3353174926798986569.correct : P3353174926798986569.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P3353174926798986569.a, A382612.P15305136820978696030.a, A132998, A132998.P18407272093021045904.a, A135497, A135497.P15522374803762714202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P2694526874498426797

`A272162(n)-A138849(n+1)`
-/

namespace A382612.P2694526874498426797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272162 n - A138849 (n + 1)

end

end A382612.P2694526874498426797

namespace A382612

/-- `A272162(n)-A138849(n+1)` -/
def P2694526874498426797.Spec : Prop :=
  ∀ n, P2694526874498426797.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P2694526874498426797.correct : P2694526874498426797.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P2694526874498426797.a, A382612.P15305136820978696030.a, A138849, A138849.P7030903616134871999.a, A272162, A272162.P3521161050144454669.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P11764408709840672314

`A000578(n)+n²*A045991(n)`
-/

namespace A382612.P11764408709840672314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n + (n ^ 2 : ℤ) * A045991 n

end

end A382612.P11764408709840672314

namespace A382612

/-- `A000578(n)+n²*A045991(n)` -/
def P11764408709840672314.Spec : Prop :=
  ∀ n, P11764408709840672314.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P11764408709840672314.correct : P11764408709840672314.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P11764408709840672314.a, A382612.P15305136820978696030.a, A000578, A000578.P12162961755414704816.a, A045991, A045991.P16915764248010155243.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P1901516048547369266

`n²+A002522(n)*A045991(n)`
-/

namespace A382612.P1901516048547369266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + A002522 n * A045991 n

end

end A382612.P1901516048547369266

namespace A382612

/-- `n²+A002522(n)*A045991(n)` -/
def P1901516048547369266.Spec : Prop :=
  ∀ n, P1901516048547369266.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P1901516048547369266.correct : P1901516048547369266.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P1901516048547369266.a, A382612.P15305136820978696030.a, A002522, A002522.P3778392011853271743.a, A045991, A045991.P16915764248010155243.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P14182962673568400919

`A005843(n)+A242135(n)+A085538(n)`
-/

namespace A382612.P14182962673568400919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (A242135 n + A085538 n)

end

end A382612.P14182962673568400919

namespace A382612

/-- `A005843(n)+A242135(n)+A085538(n)` -/
def P14182962673568400919.Spec : Prop :=
  ∀ n, P14182962673568400919.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P14182962673568400919.correct : P14182962673568400919.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P14182962673568400919.a, A382612.P15305136820978696030.a, A005843, A005843.P3167286115683555970.a, A085538, A085538.P4728706090558992157.a, A242135, A242135.P980314958597288477.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P3117139012368672361

`A000578(n)+A133073(n)-A100019(n)`
-/

namespace A382612.P3117139012368672361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n + (A133073 n - A100019 n)

end

end A382612.P3117139012368672361

namespace A382612

/-- `A000578(n)+A133073(n)-A100019(n)` -/
def P3117139012368672361.Spec : Prop :=
  ∀ n, P3117139012368672361.a n = A382612 n

/-- Found by the tactic `unfold_references`. -/
theorem P3117139012368672361.correct : P3117139012368672361.Spec := by
  intro n
  simp only [A382612, Nat.add_sub_cancel, A382612.P3117139012368672361.a, A382612.P15305136820978696030.a, A000578, A000578.P12162961755414704816.a, A100019, A100019.P10475415265072854522.a, A133073, A133073.P6249455800542436986.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382612

/-! ## A382612.P7097507650785440473

`A168178(n)+A168178(n)-A000583(n)`
-/

namespace A382612.P7097507650785440473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168178 n + (A168178 n - A000583 n)

end

end A382612.P7097507650785440473

namespace A382612

/-- `A168178(n)+A168178(n)-A000583(n)` -/
def P7097507650785440473.Spec : Prop :=
  ∀ n, P7097507650785440473.a n = A382612 n

end A382612

/-!
# A382613: Expansion of 1/(1 - x*(1 + x)^3)^2.

The programs for A382613, the canonical program `A382613.P8169751564291647511` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382613 has offset 0).

The definition of A382613 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x-5x^2+13x^4+20x^5+15x^6+6x^7+x^8))` (program `A382613.P8169751564291647511`, by `A382613.P8169751564291647511.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382613.P8169751564291647511

`ogf(1/(1-2x-5x^2+13x^4+20x^5+15x^6+6x^7+x^8))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382613

/-- `ogf(1/(1-2x-5x^2+13x^4+20x^5+15x^6+6x^7+x^8))` -/
def P8169751564291647511.Spec : Prop :=
  ∀ n, P8169751564291647511.a n = A382613 n

theorem P8169751564291647511.correct : P8169751564291647511.Spec := by
  intro n
  simp only [A382613]

end A382613

/-! ## A382613.P14387861935844338129

`∑{#}[n, (#+1)*C(3*#, n-#)]`
-/

namespace A382613.P14387861935844338129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) * Nat.choose (3 * k) ((n : ℤ) - (k : ℤ)).toNat

end

end A382613.P14387861935844338129

namespace A382613

/-- `∑{#}[n, (#+1)*C(3*#, n-#)]` -/
def P14387861935844338129.Spec : Prop :=
  ∀ n, (P14387861935844338129.a n : ℤ) = A382613 n

end A382613

/-! ## A382613.P6061592220940351148

`∑{#}[n, A099234(#)*A099234(n-#)]`
-/

namespace A382613.P6061592220940351148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A099234 k * A099234 (n - k)

end

end A382613.P6061592220940351148

namespace A382613

/-- `∑{#}[n, A099234(#)*A099234(n-#)]` -/
def P6061592220940351148.Spec : Prop :=
  ∀ n, P6061592220940351148.a n = A382613 n

end A382613

/-!
# A382614: Expansion of 1/(1 - x*(1 + x)^3)^3.

The programs for A382614, the canonical program `A382614.P12679969491498481725` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382614 has offset 0).

The definition of A382614 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-3x-6x^2+8x^3+33x^4+24x^5-39x^6-108x^7-123x^8-84x^9-36x^10-9x^11-x^12))` (program `A382614.P12679969491498481725`, by `A382614.P12679969491498481725.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382614.P12679969491498481725

`ogf(1/(1-3x-6x^2+8x^3+33x^4+24x^5-39x^6-108x^7-123x^8-84x^9-36x^10-9x^11-x^12))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382614

/-- `ogf(1/(1-3x-6x^2+8x^3+33x^4+24x^5-39x^6-108x^7-123x^8-84x^9-36x^10-9x^11-x^12))` -/
def P12679969491498481725.Spec : Prop :=
  ∀ n, P12679969491498481725.a n = A382614 n

theorem P12679969491498481725.correct : P12679969491498481725.Spec := by
  intro n
  simp only [A382614]

end A382614

/-! ## A382614.P2124985871051385891

`∑{#}[n, C(#+2, 2)*C(3*#, n-#)]`
-/

namespace A382614.P2124985871051385891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (k + 2) 2 * Nat.choose (3 * k) ((n : ℤ) - (k : ℤ)).toNat

end

end A382614.P2124985871051385891

namespace A382614

/-- `∑{#}[n, C(#+2, 2)*C(3*#, n-#)]` -/
def P2124985871051385891.Spec : Prop :=
  ∀ n, (P2124985871051385891.a n : ℤ) = A382614 n

end A382614

/-! ## A382614.P8905881341400823557

`A362125(eq[3, A025581(n)])`
-/

namespace A382614.P8905881341400823557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362125 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A382614.P8905881341400823557

namespace A382614

/-- `A362125(eq[3, A025581(n)])` -/
def P8905881341400823557.Spec : Prop :=
  ∀ n, P8905881341400823557.a n = A382614 n

end A382614

/-!
# A382615: Expansion of 1/(1 - x/(1 - x)^3)^3.

The programs for A382615, the canonical program `A382615.P14208478064414711883` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382615 has offset 0).

The definition of A382615 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9)/(1-12x+57x^2-139x^3+195x^4-174x^5+102x^6-39x^7+9x^8-x^9))` (program `A382615.P14208478064414711883`, by `A382615.P14208478064414711883.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382615.P14208478064414711883

`ogf((1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9)/(1-12x+57x^2-139x^3+195x^4-174x^5+102x^6-39x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382615

/-- `ogf((1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9)/(1-12x+57x^2-139x^3+195x^4-174x^5+102x^6-39x^7+9x^8-x^9))` -/
def P14208478064414711883.Spec : Prop :=
  ∀ n, P14208478064414711883.a n = A382615 n

theorem P14208478064414711883.correct : P14208478064414711883.Spec := by
  intro n
  simp only [A382615]

end A382615

/-!
# A382616: Expansion of 1/(1 - x/(1 - x)^3)^2.

The programs for A382616, the canonical program `A382616.P8335983638765779766` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382616 has offset 0).

The definition of A382616 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-6x+15x^2-20x^3+15x^4-6x^5+x^6)/(1-8x+22x^2-26x^3+17x^4-6x^5+x^6))` (program `A382616.P8335983638765779766`, by `A382616.P8335983638765779766.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382616.P8335983638765779766

`ogf((1-6x+15x^2-20x^3+15x^4-6x^5+x^6)/(1-8x+22x^2-26x^3+17x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382616

/-- `ogf((1-6x+15x^2-20x^3+15x^4-6x^5+x^6)/(1-8x+22x^2-26x^3+17x^4-6x^5+x^6))` -/
def P8335983638765779766.Spec : Prop :=
  ∀ n, P8335983638765779766.a n = A382616 n

theorem P8335983638765779766.correct : P8335983638765779766.Spec := by
  intro n
  simp only [A382616]

end A382616

/-! ## A382616.P11623546524732474263

`∑{#}[n, A052529(#)*A052529(n-#)]`
-/

namespace A382616.P11623546524732474263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A052529 k * A052529 (n - k)

end

end A382616.P11623546524732474263

namespace A382616

/-- `∑{#}[n, A052529(#)*A052529(n-#)]` -/
def P11623546524732474263.Spec : Prop :=
  ∀ n, P11623546524732474263.a n = A382616 n

end A382616

/-!
# A382617: Numbers k such that k = m*(m^2 + 1) where m^2 + 1 is prime.

The programs for A382617, there is no canonical definition to state claims against.
-/

/-! ## A382617.P9446645730098561292

`A005574(n+1)*A002496(n+1)`
-/

namespace A382617.P9446645730098561292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1) * A002496 (n + 1)

end

end A382617.P9446645730098561292

/-! ## A382617.P548101537035996939

`A005574(n+1)^3+A005574(n+1)`
-/

namespace A382617.P548101537035996939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1) ^ 3 + A005574 (n + 1)

end

end A382617.P548101537035996939

/-! ## A382617.P2370709097874111599

`floor(sqrt(A394683(n+1)))`
-/

namespace A382617.P2370709097874111599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A394683 (n + 1))

end

end A382617.P2370709097874111599

/-! ## A382617.P8006212670574108146

`A059793(n)/2*A002496(n+1)`
-/

namespace A382617.P8006212670574108146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059793 n : ℚ) / 2 * (A002496 (n + 1) : ℚ)

end

end A382617.P8006212670574108146

/-! ## A382617.P789839428040955503

`A002496(n+1)+A002496(n+1)*A089593(n+1)`
-/

namespace A382617.P789839428040955503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002496 (n + 1) + A002496 (n + 1) * A089593 (n + 1)

end

end A382617.P789839428040955503

/-! ## A382617.P12677703901052261797

`A002496(n+1)*A090693(n+1)-A002496(n+1)`
-/

namespace A382617.P12677703901052261797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002496 (n + 1) * A090693 (n + 1) - A002496 (n + 1)

end

end A382617.P12677703901052261797

/-! ## A382617.P11078912341360307691

`record[(n+1)*A089120(n+1)]`
-/

namespace A382617.P11078912341360307691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A089120 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382617.P11078912341360307691

/-! ## A382617.P13706903625300536806

`A034262(A005574(n+1))`
-/

namespace A382617.P13706903625300536806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034262 (A005574 (n + 1)).toNat

end

end A382617.P13706903625300536806

/-! ## A382617.P958209258437512996

`eq[1, A053000(n)]*A002496(n+1)`
-/

namespace A382617.P958209258437512996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) * A002496 (n + 1)

end

end A382617.P958209258437512996

/-! ## A382617.P13590770790026961117

`A005574(n+1)*A160457(A090693(n+1))`
-/

namespace A382617.P13590770790026961117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1) * A160457 (A090693 (n + 1)).toNat

end

end A382617.P13590770790026961117

/-!
# A382618: a(n) = 3^(n-2)*(binomial(n,2) + 3*n + 9).

The programs for A382618, the canonical program `A382618.P9245698915621952104` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382618 has offset 0).

The definition of A382618 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A382618.anchor (n : ℕ) : (A382618 n : ℚ) = (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (Nat.choose n 2 + 3 * n + 9 : ℚ)` in `Proof.A382.A382618`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382618.P9245698915621952104

`3^(n-2)*(C(n, 2)+3*n+9)`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382618

/-- `3^(n-2)*(C(n, 2)+3*n+9)` -/
def P9245698915621952104.Spec : Prop :=
  ∀ n, P9245698915621952104.a n = (A382618 n : ℚ)

end A382618

/-! ## A382618.P12414229494640110775

`3^(n-2)*(n²+5*n+18)/2`
-/

namespace A382618.P12414229494640110775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (n ^ 2 + 5 * n + 18 : ℚ) / 2

end

end A382618.P12414229494640110775

namespace A382618

/-- `3^(n-2)*(n²+5*n+18)/2` -/
def P12414229494640110775.Spec : Prop :=
  ∀ n, P12414229494640110775.a n = (A382618 n : ℚ)

end A382618

/-! ## A382618.P15704079142252523631

`∑{#}[2, 3^(n-#)*C(n, #)]`
-/

namespace A382618.P15704079142252523631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ)

end

end A382618.P15704079142252523631

namespace A382618

/-- `∑{#}[2, 3^(n-#)*C(n, #)]` -/
def P15704079142252523631.Spec : Prop :=
  ∀ n, P15704079142252523631.a n = (A382618 n : ℚ)

end A382618

/-! ## A382618.P8417782194995080003

`∑{#}[n, C(n, #)*A072863(#)]`
-/

namespace A382618.P8417782194995080003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A072863 k

end

end A382618.P8417782194995080003

namespace A382618

/-- `∑{#}[n, C(n, #)*A072863(#)]` -/
def P8417782194995080003.Spec : Prop :=
  ∀ n, P8417782194995080003.a n = A382618 n

end A382618

/-! ## A382618.P5898809182538066232

`A081892(n)-3^(n-1)*n`
-/

namespace A382618.P5898809182538066232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081892 n : ℚ) - (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n : ℚ)

end

end A382618.P5898809182538066232

namespace A382618

/-- `A081892(n)-3^(n-1)*n` -/
def P5898809182538066232.Spec : Prop :=
  ∀ n, P5898809182538066232.a n = (A382618 n : ℚ)

end A382618

/-! ## A382618.P359116995372235469

`(A000124(2+n)+5)*3^(n-2)`
-/

namespace A382618.P359116995372235469
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000124 (2 + n) + 5 : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A382618.P359116995372235469

namespace A382618

/-- `(A000124(2+n)+5)*3^(n-2)` -/
def P359116995372235469.Spec : Prop :=
  ∀ n, P359116995372235469.a n = (A382618 n : ℚ)

end A382618

/-! ## A382618.P1461065084647383033

`(A167614(n+2)-n)*3^(n-2)`
-/

namespace A382618.P1461065084647383033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A167614 (n + 2) - (n : ℤ) : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A382618.P1461065084647383033

namespace A382618

/-- `(A167614(n+2)-n)*3^(n-2)` -/
def P1461065084647383033.Spec : Prop :=
  ∀ n, P1461065084647383033.a n = (A382618 n : ℚ)

end A382618

/-! ## A382618.P613579594591009020

`A027471(n+1)+(C(n, 2)/9+1)*3^n`
-/

namespace A382618.P613579594591009020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027471 (n + 1) : ℚ) + ((Nat.choose n 2 : ℚ) / 9 + 1) * (3 ^ n : ℚ)

end

end A382618.P613579594591009020

namespace A382618

/-- `A027471(n+1)+(C(n, 2)/9+1)*3^n` -/
def P613579594591009020.Spec : Prop :=
  ∀ n, P613579594591009020.a n = (A382618 n : ℚ)

end A382618

/-! ## A382618.P43521766506403709

`A081909(n)+A027471(n+1)`
-/

namespace A382618.P43521766506403709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081909 n + A027471 (n + 1)

end

end A382618.P43521766506403709

namespace A382618

/-- `A081909(n)+A027471(n+1)` -/
def P43521766506403709.Spec : Prop :=
  ∀ n, P43521766506403709.a n = A382618 n

end A382618

/-! ## A382618.P6081671710013371771

`A081909(n+1)-2*A081909(n)`
-/

namespace A382618.P6081671710013371771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081909 (n + 1) - 2 * A081909 n

end

end A382618.P6081671710013371771

namespace A382618

/-- `A081909(n+1)-2*A081909(n)` -/
def P6081671710013371771.Spec : Prop :=
  ∀ n, P6081671710013371771.a n = A382618 n

end A382618

/-! ## A382618.P1115233664905993809

`A000302(n)-A384415(n)`
-/

namespace A382618.P1115233664905993809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n - A384415 n

end

end A382618.P1115233664905993809

namespace A382618

/-- `A000302(n)-A384415(n)` -/
def P1115233664905993809.Spec : Prop :=
  ∀ n, P1115233664905993809.a n = A382618 n

end A382618

/-! ## A382618.P9110839232262347496

`A027471(n+1)+A000302(n)-A380024(n)`
-/

namespace A382618.P9110839232262347496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027471 (n + 1) + (A000302 n - A380024 n)

end

end A382618.P9110839232262347496

namespace A382618

/-- `A027471(n+1)+A000302(n)-A380024(n)` -/
def P9110839232262347496.Spec : Prop :=
  ∀ n, P9110839232262347496.a n = A382618 n

end A382618

/-!
# A382621: Lexicographically earliest sequence of distinct positive integers such that if a digit d in the digit stream (ignoring commas) is even, the previous digit is > d.

The programs for A382621, there is no canonical definition to state claims against.
-/

/-! ## A382621.P8840203524244812632

`A382622(n)+a(n-1)` with `a(0)=1`
-/

namespace A382621.P8840203524244812632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A382622 n + a (n - 1)

end

end A382621.P8840203524244812632

/-! ## A382621.P14937419875810719029

`∑[A382622(n+1)]+1-A382622(n+1)`
-/

namespace A382621.P14937419875810719029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 - A382622 (n + 1)

end

end A382621.P14937419875810719029

/-! ## A382621.P7351399444318403488

`xor(char[A328697(n+1)], A353838(n+1))`
-/

namespace A382621.P7351399444318403488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328697 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A353838 (n + 1))

end

end A382621.P7351399444318403488

/-! ## A382621.P395389076528363443

`xor(A087116(A014378(n)), A094759(n+1))`
-/

namespace A382621.P395389076528363443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A087116 (A014378 n).toNat) (A094759 (n + 1))

end

end A382621.P395389076528363443

/-!
# A382622: First differences of A382621.

The programs for A382622, there is no canonical definition to state claims against.
-/

/-! ## A382622.P10132987303050920433

`A382621(n+2)-A382621(n+1)`
-/

namespace A382622.P10132987303050920433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382621 (n + 2) - A382621 (n + 1)

end

end A382622.P10132987303050920433

/-! ## A382622.P10894468020255184878

`Δ[A382621(1+n)]`
-/

namespace A382622.P10894468020255184878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382621 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A382622.P10894468020255184878

/-!
# A382623: Positive integers that contain an even digit d immediately preceded by a digit <= d.

The programs for A382623, there is no canonical definition to state claims against.
-/

/-! ## A382623.P8717141489685131680

`comp[A382624(1+n)-1]+1`
-/

namespace A382623.P8717141489685131680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382624 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A382623.P8717141489685131680

/-! ## A382623.P15747941343685741324

`comp[A382621(n+1)-1]+1`
-/

namespace A382623.P15747941343685741324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382621 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A382623.P15747941343685741324

/-! ## A382623.P8937278827655601893

`lt[A056594(A037808(n+1)^(n+2)), (-1)^n]`
-/

namespace A382623.P8937278827655601893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A037808 (n + 1) ^ (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382623.P8937278827655601893

/-! ## A382623.P14894803413268150684

`eq[A028419(A057979(n+4)), A037808(n+1)]`
-/

namespace A382623.P14894803413268150684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028419 (A057979 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037808 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A382623.P14894803413268150684

/-! ## A382623.P16110180198189054206

`lt[A127539(A037808(n+1)^(n+2)), A033999(n)]`
-/

namespace A382623.P16110180198189054206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127539 (A037808 (n + 1) ^ (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382623.P16110180198189054206

/-!
# A382624: Positive integers such that every even digit except the leftmost is immediately preceded by a larger digit.

The programs for A382624, there is no canonical definition to state claims against.
-/

/-! ## A382624.P9673480530736674547

`comp[A382623(n+1)-1]+1`
-/

namespace A382624.P9673480530736674547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382623 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A382624.P9673480530736674547

/-! ## A382624.P9702967113472474081

`lt[char[A382623(n+1)]*A055998(n+2), n]`
-/

namespace A382624.P9702967113472474081
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382623 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A055998 (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A382624.P9702967113472474081

/-! ## A382624.P16665172883410188758

`eq[1, char[A382621(n+1)]]`
-/

namespace A382624.P16665172883410188758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382621 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A382624.P16665172883410188758

/-! ## A382624.P336157590471780730

`lt[A000007(n), char[A382621(n+1)]]`
-/

namespace A382624.P336157590471780730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382621 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A382624.P336157590471780730

/-! ## A382624.P1610627657781260354

`lt[char[A047842(2*(n+1))], A193582(n)]`
-/

namespace A382624.P1610627657781260354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047842 (2 * (n + 1))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193582 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A382624.P1610627657781260354

/-!
# A382628: Centered hexagonal numbers that are sphenic numbers.

The programs for A382628, the canonical program `A382628.P14994600880805004209` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382628 has offset 1).

The definition of A382628 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A382628.P14994600880805004209

`∩[A154729(n+1), A003215(n)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A382628

/-- `∩[A154729(n+1), A003215(n)]` -/
def P14994600880805004209.Spec : Prop :=
  ∀ n, (P14994600880805004209.a n : ℤ) = A382628 (n + 1)

theorem P14994600880805004209.correct : P14994600880805004209.Spec := by
  intro n
  simp only [A382628, Nat.add_sub_cancel]

end A382628

/-! ## A382628.P13262734178019279831

`∩[A154729(n+1), A007980(n)]`
-/

namespace A382628.P13262734178019279831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154729 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007980 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382628.P13262734178019279831

namespace A382628

/-- `∩[A154729(n+1), A007980(n)]` -/
def P13262734178019279831.Spec : Prop :=
  ∀ n, (P13262734178019279831.a n : ℤ) = A382628 (n + 1)

end A382628

/-! ## A382628.P17477096448880679518

`∩[A154729(n+1), A077043(n)]`
-/

namespace A382628.P17477096448880679518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154729 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077043 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382628.P17477096448880679518

namespace A382628

/-- `∩[A154729(n+1), A077043(n)]` -/
def P17477096448880679518.Spec : Prop :=
  ∀ n, (P17477096448880679518.a n : ℤ) = A382628 (n + 1)

end A382628

/-! ## A382628.P3115448477930339806

`∩[A154729(n+1), A354343(n)]`
-/

namespace A382628.P3115448477930339806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154729 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354343 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382628.P3115448477930339806

namespace A382628

/-- `∩[A154729(n+1), A354343(n)]` -/
def P3115448477930339806.Spec : Prop :=
  ∀ n, (P3115448477930339806.a n : ℤ) = A382628 (n + 1)

end A382628

/-! ## A382628.P3546385148519307961

`∩[A154729(n+1), A159961(n+1)]`
-/

namespace A382628.P3546385148519307961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154729 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382628.P3546385148519307961

namespace A382628

/-- `∩[A154729(n+1), A159961(n+1)]` -/
def P3546385148519307961.Spec : Prop :=
  ∀ n, (P3546385148519307961.a n : ℤ) = A382628 (n + 1)

end A382628

/-! ## A382628.P12617241455858568631

`∩[A154729(n+1), A298125(n+1)]`
-/

namespace A382628.P12617241455858568631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154729 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382628.P12617241455858568631

namespace A382628

/-- `∩[A154729(n+1), A298125(n+1)]` -/
def P12617241455858568631.Spec : Prop :=
  ∀ n, (P12617241455858568631.a n : ℤ) = A382628 (n + 1)

end A382628

/-! ## A382628.P7271630119701156392

`∩[A154729(n+1), A309805(n+1)]`
-/

namespace A382628.P7271630119701156392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154729 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309805 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382628.P7271630119701156392

namespace A382628

/-- `∩[A154729(n+1), A309805(n+1)]` -/
def P7271630119701156392.Spec : Prop :=
  ∀ n, (P7271630119701156392.a n : ℤ) = A382628 (n + 1)

end A382628

/-! ## A382628.P9377900427640806448

`∩[A154729(n+1), A352243(n+1)]`
-/

namespace A382628.P9377900427640806448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154729 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352243 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382628.P9377900427640806448

namespace A382628

/-- `∩[A154729(n+1), A352243(n+1)]` -/
def P9377900427640806448.Spec : Prop :=
  ∀ n, (P9377900427640806448.a n : ℤ) = A382628 (n + 1)

end A382628

/-! ## A382628.P12098268792330705750

`∩[A154729(n+1), A092094(n+4)]`
-/

namespace A382628.P12098268792330705750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154729 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092094 (n + 4)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382628.P12098268792330705750

namespace A382628

/-- `∩[A154729(n+1), A092094(n+4)]` -/
def P12098268792330705750.Spec : Prop :=
  ∀ n, (P12098268792330705750.a n : ℤ) = A382628 (n + 1)

end A382628

/-!
# A382629: Triangle T(n,k), n >= 0, 0 <= k <= n, read by rows, where T(n,k) = (n-k)*T(n-1,k-1) + 2*(k+1)*T(n-1,k) + A102365(n,k) with T(n,k) = 0 if k < 0 or k > n.

The programs for A382629, the canonical program `A382629.P4671971857185896227` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382629 has offset 0).

The definition of A382629 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382629.P4671971857185896227

`(row(n)-col(n))*T(n-1,k-1)+2*(col(n)+1)*T(n-1,k)+A102365(C(row(n)+1, 2)+col(n))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A382629

/-- `(row(n)-col(n))*T(n-1,k-1)+2*(col(n)+1)*T(n-1,k)+A102365(C(row(n)+1, 2)+col(n))` -/
def P4671971857185896227.Spec : Prop :=
  ∀ n, P4671971857185896227.a n = A382629 n

theorem P4671971857185896227.correct : P4671971857185896227.Spec := by
  intro n
  simp only [A382629]

end A382629

/-! ## A382629.P11343828543169557642

`A249421(A325233(n+1))+A062253(n)`
-/

namespace A382629.P11343828543169557642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249421 (A325233 (n + 1)).toNat + A062253 n

end

end A382629.P11343828543169557642

namespace A382629

/-- `A249421(A325233(n+1))+A062253(n)` -/
def P11343828543169557642.Spec : Prop :=
  ∀ n, P11343828543169557642.a n = A382629 n

end A382629

/-!
# A382630: a(n) is the number of ways that n can be written as b+c*d, where b, c and d are positive integers and b < c < d.

The programs for A382630, the canonical program `A382630.P1089145758881786009` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382630 has offset 0).

The definition of A382630 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A382630.P1089145758881786009

`floor(A078152(A028310(n))/2)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A382630

/-- `floor(A078152(A028310(n))/2)` -/
def P1089145758881786009.Spec : Prop :=
  ∀ n, P1089145758881786009.a n = A382630 n

theorem P1089145758881786009.correct : P1089145758881786009.Spec := by
  intro n
  simp only [A382630]

end A382630

/-! ## A382630.P13590721193855885921

`A259361(n)-A110654(A032741(n))`
-/

namespace A382630.P13590721193855885921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 n - A110654 (A032741 n).toNat

end

end A382630.P13590721193855885921

namespace A382630

/-- `A259361(n)-A110654(A032741(n))` -/
def P13590721193855885921.Spec : Prop :=
  ∀ n, P13590721193855885921.a n = A382630 n

end A382630

/-! ## A382630.P10111882626687620961

`∑{p}[∏[A249739(A209543(2*n+1))], n²%#]`
-/

namespace A382630.P10111882626687620961
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249739 (A209543 (2 * n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, n ^ 2 % p

end

end A382630.P10111882626687620961

namespace A382630

/-- `∑{p}[∏[A249739(A209543(2*n+1))], n²%#]` -/
def P10111882626687620961.Spec : Prop :=
  ∀ n, (P10111882626687620961.a n : ℤ) = A382630 n

end A382630

/-! ## A382630.P14157995488098679823

`A333382(A375035(n+1))`
-/

namespace A382630.P14157995488098679823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333382 (A375035 (n + 1)).toNat

end

end A382630.P14157995488098679823

namespace A382630

/-- `A333382(A375035(n+1))` -/
def P14157995488098679823.Spec : Prop :=
  ∀ n, P14157995488098679823.a n = A382630 n

end A382630

/-! ## A382630.P6714609330617457175

`A257994(A243881(n)+A099308(n+1))`
-/

namespace A382630.P6714609330617457175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257994 (A243881 n + A099308 (n + 1)).toNat

end

end A382630.P6714609330617457175

namespace A382630

/-- `A257994(A243881(n)+A099308(n+1))` -/
def P6714609330617457175.Spec : Prop :=
  ∀ n, P6714609330617457175.a n = A382630 n

end A382630

/-!
# A382631: Integers whose binary representation contains exactly four 1's, no two 1's being adjacent.

The programs for A382631, there is no canonical definition to state claims against.
-/

/-! ## A382631.P17733242041875176585

`A048678(A014312(1+n))`
-/

namespace A382631.P17733242041875176585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048678 (A014312 (1 + n)).toNat

end

end A382631.P17733242041875176585

/-! ## A382631.P16786927057560640611

`A003714(A179244(1+n))`
-/

namespace A382631.P16786927057560640611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003714 (A179244 (1 + n)).toNat

end

end A382631.P16786927057560640611

/-! ## A382631.P9627280879345003206

`A379657(A038466(1+n))`
-/

namespace A382631.P9627280879345003206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379657 (A038466 (1 + n)).toNat

end

end A382631.P9627280879345003206

/-! ## A382631.P16787565830565743276

`filter[A014312(n+1), A085357(#)]`
-/

namespace A382631.P16787565830565743276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085357 (f1 j).toNat = 1) n)

end

end A382631.P16787565830565743276

/-! ## A382631.P9228614235425674646

`filter[A043684(n+1), A085357(#)]`
-/

namespace A382631.P9228614235425674646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043684 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085357 (f1 j).toNat = 1) n)

end

end A382631.P9228614235425674646

/-! ## A382631.P14483005794967263849

`filter[A238248(n+1), A085357(#)]`
-/

namespace A382631.P14483005794967263849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238248 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085357 (f1 j).toNat = 1) n)

end

end A382631.P14483005794967263849

/-! ## A382631.P6055355082776572355

`filter[A317295(n+1), A085357(#)]`
-/

namespace A382631.P6055355082776572355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317295 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085357 (f1 j).toNat = 1) n)

end

end A382631.P6055355082776572355

/-! ## A382631.P9780742649130565528

`∩[A014312(n+1), A003714(n)]`
-/

namespace A382631.P9780742649130565528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003714 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382631.P9780742649130565528

/-! ## A382631.P5125470765167231459

`∩[A003714(n), A043684(n+1)]`
-/

namespace A382631.P5125470765167231459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003714 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043684 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382631.P5125470765167231459

/-! ## A382631.P13944496574866336207

`∩[A003714(n), A238248(n+1)]`
-/

namespace A382631.P13944496574866336207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003714 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238248 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382631.P13944496574866336207

/-!
# A382633: a(n) is the least k such that there are exactly n numbers i < k such that phi(i) divides phi(k-i), where phi = A000010.

The programs for A382633, there is no canonical definition to state claims against.
-/

/-! ## A382633.P4314825902116084099

`fo[A070547(n+1)]+1`
-/

namespace A382633.P4314825902116084099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070547 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A382633.P4314825902116084099

/-!
# A382640: a(n) = 90*binomial(n,6) + 90*binomial(n,5) + 54*binomial(n,4) + 24*binomial(n,3) + 9*binomial(n,2) + 3*n + 1.

The programs for A382640, the canonical program `A382640.P13417908478155187188` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382640 has offset 0).

The definition of A382640 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382640.P13417908478155187188

`ogf((1-3x+9x^2-2x^3+21x^4+27x^5+37x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382640

/-- `ogf((1-3x+9x^2-2x^3+21x^4+27x^5+37x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P13417908478155187188.Spec : Prop :=
  ∀ n, P13417908478155187188.a n = A382640 n

theorem P13417908478155187188.correct : P13417908478155187188.Spec := by
  intro n
  simp only [A382640]

end A382640

/-!
# A382641: a(n) = round(c^n), where c is the supergolden ratio A092526.

The programs for A382641, the canonical program `A382641.P13885099359187499510` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382641 has offset 0).

The definition of A382641 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382641.P11826855821997880777

`ogf((1+x^2+x^4-x^8)/(1-x-x^3))`
-/

namespace A382641.P11826855821997880777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, 0, 1, 0, 0, 0, -1] [1, -1, 0, -1] n

end

end A382641.P11826855821997880777

namespace A382641

/-- `ogf((1+x^2+x^4-x^8)/(1-x-x^3))` -/
def P11826855821997880777.Spec : Prop :=
  ∀ n, P11826855821997880777.a n = A382641 n

/-- Found by the tactic `generating_function`. -/
theorem P11826855821997880777.correct : P11826855821997880777.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382641, Nat.add_sub_cancel, A382641.P11826855821997880777.a, A382641.P13885099359187499510.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A382641

/-! ## A382641.P13885099359187499510

`a(n-1)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=7, a(6)=10, a(7)=15, a(8)=21`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382641

/-- `a(n-1)+a(n-3)` -/
def P13885099359187499510.Spec : Prop :=
  ∀ n, (P13885099359187499510.a n : ℤ) = A382641 n

theorem P13885099359187499510.correct : P13885099359187499510.Spec := by
  intro n
  simp only [A382641]

end A382641

/-! ## A382641.P10661561288621862099

`floor(A077868(2*n)/A077868(n))`
-/

namespace A382641.P10661561288621862099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A077868 (2 * n) : ℚ) / (A077868 n : ℚ)⌋

end

end A382641.P10661561288621862099

namespace A382641

/-- `floor(A077868(2*n)/A077868(n))` -/
def P10661561288621862099.Spec : Prop :=
  ∀ n, P10661561288621862099.a n = A382641 n

end A382641

/-! ## A382641.P2807675928597364462

`round(ratio[A080839(n+1)])`
-/

namespace A382641.P2807675928597364462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080839 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A382641.P2807675928597364462

namespace A382641

/-- `round(ratio[A080839(n+1)])` -/
def P2807675928597364462.Spec : Prop :=
  ∀ n, P2807675928597364462.a n = A382641 n

end A382641

/-! ## A382641.P13396676683463751782

`A000194(A327764(n+1))`
-/

namespace A382641.P13396676683463751782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A327764 (n + 1)).toNat

end

end A382641.P13396676683463751782

namespace A382641

/-- `A000194(A327764(n+1))` -/
def P13396676683463751782.Spec : Prop :=
  ∀ n, P13396676683463751782.a n = A382641 n

end A382641

/-!
# A382642: a(n) = Sum_{k=0..n} (binomial(n,k) * binomial(n+k,k))^2 * 2^(n-k).

The programs for A382642, the canonical program `A382642.P18427120677195147250` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382642 has offset 0).

The definition of A382642 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A382642.anchor (n : ℕ) : (A382642 n : ℚ) = ∑ k ∈ Finset.range (n + 1), ((Nat.choose n k * Nat.choose (n + k) k) ^ 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)` in `Proof.A382.A382642`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382642.P18427120677195147250

`∑{#}[n, (C(n, #)*C(n+#, #))²*2^(n-#)]`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382642

/-- `∑{#}[n, (C(n, #)*C(n+#, #))²*2^(n-#)]` -/
def P18427120677195147250.Spec : Prop :=
  ∀ n, P18427120677195147250.a n = (A382642 n : ℚ)

end A382642

/-!
# A382643: Expansion of e.g.f. exp( x/(1-3*x)^(4/3) ).

The programs for A382643, there is no canonical definition to state claims against.
-/

/-! ## A382643.P3542428508135418107

`A328066((2*n+1)^(n-1))`
-/

namespace A382643.P3542428508135418107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328066 (SequenceMachineLib.roundAway ((2 * n + 1 : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat

end

end A382643.P3542428508135418107

/-!
# A382644: Number of king permutations on n elements not beginning with the smallest element.

The programs for A382644, the canonical program `A382644.P6872854875972776054` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382644 has offset 0).

The definition of A382644 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382644.P6872854875972776054

`(n+1)*a(n-1)-(n-3)*(a(n-2)+a(n-3))+(n-2)*a(n-4)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382644

/-- `(n+1)*a(n-1)-(n-3)*(a(n-2)+a(n-3))+(n-2)*a(n-4)` -/
def P6872854875972776054.Spec : Prop :=
  ∀ n, P6872854875972776054.a n = A382644 n

theorem P6872854875972776054.correct : P6872854875972776054.Spec := by
  intro n
  simp only [A382644]

end A382644

/-! ## A382644.P7420802194390856834

`A002464(n)-a(n-1)` with `a(0)=1`
-/

namespace A382644.P7420802194390856834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002464 n - a (n - 1)

end

end A382644.P7420802194390856834

namespace A382644

/-- `A002464(n)-a(n-1)` -/
def P7420802194390856834.Spec : Prop :=
  ∀ n, P7420802194390856834.a n = A382644 n

end A382644

/-! ## A382644.P2227637121095153701

`A001100(∑[abs(1-n)])-a(n-1)` with `a(0)=1`
-/

namespace A382644.P2227637121095153701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001100 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - a (n - 1)

end

end A382644.P2227637121095153701

namespace A382644

/-- `A001100(∑[abs(1-n)])-a(n-1)` -/
def P2227637121095153701.Spec : Prop :=
  ∀ n, P2227637121095153701.a n = A382644 n

end A382644

/-! ## A382644.P12173321841631146827

`A338526(lt[A113413(n), 2])-a(n-1)` with `a(0)=1`
-/

namespace A382644.P12173321841631146827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113413 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A338526 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n) - a (n - 1)

end

end A382644.P12173321841631146827

namespace A382644

/-- `A338526(lt[A113413(n), 2])-a(n-1)` -/
def P12173321841631146827.Spec : Prop :=
  ∀ n, P12173321841631146827.a n = A382644 n

end A382644

/-! ## A382644.P394755404031947733

`A025480(A383407(n)+A382645(n))`
-/

namespace A382644.P394755404031947733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A383407 n + A382645 n).toNat

end

end A382644.P394755404031947733

namespace A382644

/-- `A025480(A383407(n)+A382645(n))` -/
def P394755404031947733.Spec : Prop :=
  ∀ n, P394755404031947733.a n = A382644 n

end A382644

/-!
# A382645: Number of king permutations on n elements not beginning with the smallest element and not ending with the largest element.

The programs for A382645, there is no canonical definition to state claims against.
-/

/-! ## A382645.P18258162462751016781

`A382644(n)-a(n-1)` with `a(0)=1, a(1)=0`
-/

namespace A382645.P18258162462751016781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A382644 n - a (n - 1)

end

end A382645.P18258162462751016781

/-!
# A382648: Expansion of 1/(1 - x*(1 + 4*x)^(1/2))^3.

The programs for A382648, there is no canonical definition to state claims against.
-/

/-! ## A382648.P7201470262876144019

`A353716(A374244(n+1))`
-/

namespace A382648.P7201470262876144019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353716 (A374244 (n + 1)).toNat

end

end A382648.P7201470262876144019

/-! ## A382648.P5074778549879660391

`A090736(2*(n+1))*A335235(A035959(2*n+1))`
-/

namespace A382648.P5074778549879660391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090736 (2 * (n + 1)) * A335235 (A035959 (2 * n + 1)).toNat

end

end A382648.P5074778549879660391

/-!
# A382649: Expansion of 1/(1 - x*(1 + 4*x)^(3/2))^2.

The programs for A382649, there is no canonical definition to state claims against.
-/

/-! ## A382649.P10563562615566539556

`∑{#}[n, A382536(#)*A382536(n-#)]`
-/

namespace A382649.P10563562615566539556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A382536 k * A382536 (n - k)

end

end A382649.P10563562615566539556

/-! ## A382649.P17398502571028809518

`A178953(A214836(n+2))`
-/

namespace A382649.P17398502571028809518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178953 (A214836 (n + 2)).toNat

end

end A382649.P17398502571028809518

/-!
# A382650: Expansion of 1/(1 - x*(1 + 4*x)^(3/2))^3.

The programs for A382650, there is no canonical definition to state claims against.
-/

/-! ## A382650.P10495155472093864998

`A329313(A046165(n))+A298817(2*n+1)`
-/

namespace A382650.P10495155472093864998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329313 (A046165 n).toNat + A298817 (2 * n + 1)

end

end A382650.P10495155472093864998

/-!
# A382651: Number of king permutations on n elements without strict fixed points.

The programs for A382651, there is no canonical definition to state claims against.
-/

/-! ## A382651.P1910576853785315504

`A383040(n)-a(n-1)` with `a(0)=1`
-/

namespace A382651.P1910576853785315504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A383040 n - a (n - 1)

end

end A382651.P1910576853785315504

/-! ## A382651.P18228639480051734709

`A383107(n+1)-A382644(n+1)`
-/

namespace A382651.P18228639480051734709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383107 (n + 1) - A382644 (n + 1)

end

end A382651.P18228639480051734709

/-!
# A382652: Expansion of e.g.f. exp( x/(1-3*x)^(5/3) ).

The programs for A382652, there is no canonical definition to state claims against.
-/

/-! ## A382652.P9770966276014692256

`A065199(A365976(n))+A059968(n)`
-/

namespace A382652.P9770966276014692256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065199 (A365976 n).toNat + A059968 n

end

end A382652.P9770966276014692256

/-!
# A382653: Numbers k such that a regular k-gon (k>=3) cannot be constructed with a compass, straightedge and an angle quinsector.

The programs for A382653, there is no canonical definition to state claims against.
-/

/-! ## A382653.P4137752085190601654

`lt[1, A132740(A225530(n))]`
-/

namespace A382653.P4137752085190601654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132740 (A225530 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A382653.P4137752085190601654

/-! ## A382653.P8128559112650714121

`lt[1, A132740(Δ[A002088(n)])]+1`
-/

namespace A382653.P8128559112650714121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132740 (f3 (n + 1) - f3 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A382653.P8128559112650714121

/-! ## A382653.P12184841499506543237

`lt[1, A132740(A000010(1+n))]+1`
-/

namespace A382653.P12184841499506543237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132740 (A000010 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A382653.P12184841499506543237

/-! ## A382653.P16893965806601521592

`lt[10, A005352(A080400(1+n))]+1`
-/

namespace A382653.P16893965806601521592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005352 (A080400 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A382653.P16893965806601521592

/-! ## A382653.P6660654103753147290

`lt[2, A001221(5*A000010(n+1))]+1`
-/

namespace A382653.P6660654103753147290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (5 * A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A382653.P6660654103753147290

/-!
# A382656: a(n) = L(2*n+1)+4*n+2.

The programs for A382656, the canonical program `A382656.P1214037163921368664` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382656 has offset 0).

The definition of A382656 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382656.P13819131923746529616

`ogf((3-5x-5x^2+3x^3)/(1-5x+8x^2-5x^3+x^4))`
-/

namespace A382656.P13819131923746529616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -5, -5, 3] [1, -5, 8, -5, 1] n

end

end A382656.P13819131923746529616

namespace A382656

/-- `ogf((3-5x-5x^2+3x^3)/(1-5x+8x^2-5x^3+x^4))` -/
def P13819131923746529616.Spec : Prop :=
  ∀ n, P13819131923746529616.a n = A382656 n

/-- Found by the tactic `generating_function`. -/
theorem P13819131923746529616.correct : P13819131923746529616.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382656, Nat.add_sub_cancel, A382656.P13819131923746529616.a, A382656.P1214037163921368664.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A382656

/-! ## A382656.P1214037163921368664

`5*a(n-1)-8*a(n-2)+5*a(n-3)-a(n-4)` with `a(0)=3, a(1)=10, a(2)=21, a(3)=43`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382656

/-- `5*a(n-1)-8*a(n-2)+5*a(n-3)-a(n-4)` -/
def P1214037163921368664.Spec : Prop :=
  ∀ n, P1214037163921368664.a n = A382656 n

theorem P1214037163921368664.correct : P1214037163921368664.Spec := by
  intro n
  simp only [A382656]

end A382656

/-! ## A382656.P10505700997360107619

`A000032(2*n+1)+4*n+2`
-/

namespace A382656.P10505700997360107619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 * n + 1) + (4 * n : ℤ) + 2

end

end A382656.P10505700997360107619

namespace A382656

/-- `A000032(2*n+1)+4*n+2` -/
def P10505700997360107619.Spec : Prop :=
  ∀ n, P10505700997360107619.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10505700997360107619.correct : P10505700997360107619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P10505700997360107619.a, A382656.P1214037163921368664.a] [A000032, A000032.P8352177345629330861.a]

end A382656

/-! ## A382656.P12193960215677338263

`A002878(n)+A016825(n)`
-/

namespace A382656.P12193960215677338263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 n + A016825 n

end

end A382656.P12193960215677338263

namespace A382656

/-- `A002878(n)+A016825(n)` -/
def P12193960215677338263.Spec : Prop :=
  ∀ n, P12193960215677338263.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12193960215677338263.correct : P12193960215677338263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P12193960215677338263.a, A382656.P1214037163921368664.a] [A002878, A002878.P5799880328717481799.a, A016825, A016825.P4712696052905976233.a]

end A382656

/-! ## A382656.P3776875179940529895

`A162483(n)+4*n`
-/

namespace A382656.P3776875179940529895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162483 n + (4 * n : ℤ)

end

end A382656.P3776875179940529895

namespace A382656

/-- `A162483(n)+4*n` -/
def P3776875179940529895.Spec : Prop :=
  ∀ n, P3776875179940529895.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3776875179940529895.correct : P3776875179940529895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P3776875179940529895.a, A382656.P1214037163921368664.a] [A162483, A162483.P3733548346826831576.a]

end A382656

/-! ## A382656.P2593224703439858919

`A248924(2*n+1)+2*n+1`
-/

namespace A382656.P2593224703439858919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248924 (2 * n + 1) + (2 * n + 1 : ℤ)

end

end A382656.P2593224703439858919

namespace A382656

/-- `A248924(2*n+1)+2*n+1` -/
def P2593224703439858919.Spec : Prop :=
  ∀ n, P2593224703439858919.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2593224703439858919.correct : P2593224703439858919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P2593224703439858919.a, A382656.P1214037163921368664.a] [A248924, A248924.P995822908973052193.a, A000032, A000032.P8352177345629330861.a]

end A382656

/-! ## A382656.P935418545274631203

`A054963(n)+A016873(n)`
-/

namespace A382656.P935418545274631203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054963 n + A016873 n

end

end A382656.P935418545274631203

namespace A382656

/-- `A054963(n)+A016873(n)` -/
def P935418545274631203.Spec : Prop :=
  ∀ n, P935418545274631203.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P935418545274631203.correct : P935418545274631203.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P935418545274631203.a, A382656.P1214037163921368664.a] [A016873, A016873.P366335242068170250.a, A054963, A054963.P10641591174337559307.a]

end A382656

/-! ## A382656.P2888327853091390376

`A188378(n)+A016813(n)`
-/

namespace A382656.P2888327853091390376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188378 n + A016813 n

end

end A382656.P2888327853091390376

namespace A382656

/-- `A188378(n)+A016813(n)` -/
def P2888327853091390376.Spec : Prop :=
  ∀ n, P2888327853091390376.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2888327853091390376.correct : P2888327853091390376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P2888327853091390376.a, A382656.P1214037163921368664.a] [A016813, A016813.P15626904835145642280.a, A188378, A188378.P151460169206964493.a, A002878, A002878.P5799880328717481799.a]

end A382656

/-! ## A382656.P17997076697222667986

`A215602(n)+A047522(n+1)`
-/

namespace A382656.P17997076697222667986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215602 n + A047522 (n + 1)

end

end A382656.P17997076697222667986

namespace A382656

/-- `A215602(n)+A047522(n+1)` -/
def P17997076697222667986.Spec : Prop :=
  ∀ n, P17997076697222667986.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17997076697222667986.correct : P17997076697222667986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P17997076697222667986.a, A382656.P1214037163921368664.a] [A047522, A047522.P11200324688418318861.a, A215602, A215602.P476152105316514316.a, A002878, A002878.P5799880328717481799.a]

end A382656

/-! ## A382656.P2933567697227524845

`A256233(n)+A059558(n+1)`
-/

namespace A382656.P2933567697227524845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256233 n + A059558 (n + 1)

end

end A382656.P2933567697227524845

namespace A382656

/-- `A256233(n)+A059558(n+1)` -/
def P2933567697227524845.Spec : Prop :=
  ∀ n, P2933567697227524845.a n = A382656 n

end A382656

/-! ## A382656.P11864953955014489924

`A004767(n)+A001610(2*n)`
-/

namespace A382656.P11864953955014489924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n + A001610 (2 * n)

end

end A382656.P11864953955014489924

namespace A382656

/-- `A004767(n)+A001610(2*n)` -/
def P11864953955014489924.Spec : Prop :=
  ∀ n, P11864953955014489924.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11864953955014489924.correct : P11864953955014489924.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P11864953955014489924.a, A382656.P1214037163921368664.a] [A001610, A001610.P768124038299274592.a, A004767, A004767.P13352534504447192883.a]

end A382656

/-! ## A382656.P5710850616797244850

`A004277(2*n+1)+A002878(n)`
-/

namespace A382656.P5710850616797244850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (2 * n + 1) + A002878 n

end

end A382656.P5710850616797244850

namespace A382656

/-- `A004277(2*n+1)+A002878(n)` -/
def P5710850616797244850.Spec : Prop :=
  ∀ n, P5710850616797244850.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5710850616797244850.correct : P5710850616797244850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P5710850616797244850.a, A382656.P1214037163921368664.a] [A002878, A002878.P5799880328717481799.a, A004277, A004277.P16884561295845951342.a]

end A382656

/-! ## A382656.P4713219928299360597

`A016825(n)+A000032(2*n+1)`
-/

namespace A382656.P4713219928299360597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n + A000032 (2 * n + 1)

end

end A382656.P4713219928299360597

namespace A382656

/-- `A016825(n)+A000032(2*n+1)` -/
def P4713219928299360597.Spec : Prop :=
  ∀ n, P4713219928299360597.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4713219928299360597.correct : P4713219928299360597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P4713219928299360597.a, A382656.P1214037163921368664.a] [A000032, A000032.P8352177345629330861.a, A016825, A016825.P4712696052905976233.a]

end A382656

/-! ## A382656.P14518881362846469129

`A016825(n)+A000204(2*n+1)`
-/

namespace A382656.P14518881362846469129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n + A000204 (2 * n + 1)

end

end A382656.P14518881362846469129

namespace A382656

/-- `A016825(n)+A000204(2*n+1)` -/
def P14518881362846469129.Spec : Prop :=
  ∀ n, P14518881362846469129.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14518881362846469129.correct : P14518881362846469129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P14518881362846469129.a, A382656.P1214037163921368664.a] [A000204, A000204.P16665566879852712575.a, A016825, A016825.P4712696052905976233.a]

end A382656

/-! ## A382656.P17088313740849943714

`A016825(n)+A014217(2*n+1)`
-/

namespace A382656.P17088313740849943714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n + A014217 (2 * n + 1)

end

end A382656.P17088313740849943714

namespace A382656

/-- `A016825(n)+A014217(2*n+1)` -/
def P17088313740849943714.Spec : Prop :=
  ∀ n, P17088313740849943714.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17088313740849943714.correct : P17088313740849943714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P17088313740849943714.a, A382656.P1214037163921368664.a] [A014217, A014217.P8659512784406286938.a, A016825, A016825.P4712696052905976233.a]

end A382656

/-! ## A382656.P7574653458375775799

`A129728(2*(n+1))+A000045(2*n)`
-/

namespace A382656.P7574653458375775799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129728 (2 * (n + 1)) + A000045 (2 * n)

end

end A382656.P7574653458375775799

namespace A382656

/-- `A129728(2*(n+1))+A000045(2*n)` -/
def P7574653458375775799.Spec : Prop :=
  ∀ n, P7574653458375775799.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7574653458375775799.correct : P7574653458375775799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P7574653458375775799.a, A382656.P1214037163921368664.a] [A000045, A000045.P11838749114346432762.a, A129728, A129728.P8023727234725793937.a]

end A382656

/-! ## A382656.P11005747216916996492

`A171734(2*n)+A000032(2*n+1)`
-/

namespace A382656.P11005747216916996492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171734 (2 * n) + A000032 (2 * n + 1)

end

end A382656.P11005747216916996492

namespace A382656

/-- `A171734(2*n)+A000032(2*n+1)` -/
def P11005747216916996492.Spec : Prop :=
  ∀ n, P11005747216916996492.a n = A382656 n

end A382656

/-! ## A382656.P3923998114576438893

`A004277(2*n+1)+A000204(2*n+1)`
-/

namespace A382656.P3923998114576438893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (2 * n + 1) + A000204 (2 * n + 1)

end

end A382656.P3923998114576438893

namespace A382656

/-- `A004277(2*n+1)+A000204(2*n+1)` -/
def P3923998114576438893.Spec : Prop :=
  ∀ n, P3923998114576438893.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3923998114576438893.correct : P3923998114576438893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P3923998114576438893.a, A382656.P1214037163921368664.a] [A000204, A000204.P16665566879852712575.a, A004277, A004277.P16884561295845951342.a]

end A382656

/-! ## A382656.P14127225175920865183

`A005013(2*n+1)+A004277(2*n+1)`
-/

namespace A382656.P14127225175920865183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005013 (2 * n + 1) + A004277 (2 * n + 1)

end

end A382656.P14127225175920865183

namespace A382656

/-- `A005013(2*n+1)+A004277(2*n+1)` -/
def P14127225175920865183.Spec : Prop :=
  ∀ n, P14127225175920865183.a n = A382656 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14127225175920865183.correct : P14127225175920865183.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382656] [A382656.P14127225175920865183.a, A382656.P1214037163921368664.a] [A004277, A004277.P16884561295845951342.a, A005013, A005013.P6578864195411083068.a]

end A382656

/-! ## A382656.P9523053617659263871

`A014217(2*n+1)+A004277(2*n+1)`
-/

namespace A382656.P9523053617659263871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014217 (2 * n + 1) + A004277 (2 * n + 1)

end

end A382656.P9523053617659263871

namespace A382656

/-- `A014217(2*n+1)+A004277(2*n+1)` -/
def P9523053617659263871.Spec : Prop :=
  ∀ n, P9523053617659263871.a n = A382656 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P9523053617659263871.correct : P9523053617659263871.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A382656] [A382656.P9523053617659263871.a, A382656.P1214037163921368664.a] [A004277, A004277.P16884561295845951342.a, A014217, A014217.P8659512784406286938.a]

end A382656

/-!
# A382659: Numbers k such that k < A053669(k)^2 * A380539(k), i.e., k < A382248(k).

The programs for A382659, there is no canonical definition to state claims against.
-/

/-! ## A382659.P17959128947725476507

`lt[n, A382248(n+1)]+1`
-/

namespace A382659.P17959128947725476507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382248 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A382659.P17959128947725476507

/-! ## A382659.P2855869568545317590

`record[A000027(n+1)%A382248(n+1)]`
-/

namespace A382659.P2855869568545317590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (n + 1)) (A382248 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382659.P2855869568545317590

/-! ## A382659.P4361336619285401161

`lt[A144764(n+1)², 3]+1`
-/

namespace A382659.P4361336619285401161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144764 (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A382659.P4361336619285401161

/-! ## A382659.P8152446794613918268

`lt[A144764(n+1)*n, A380845(n+1)]+1`
-/

namespace A382659.P8152446794613918268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144764 (n + 1) * (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380845 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A382659.P8152446794613918268

/-! ## A382659.P2966936117702080135

`lt[A282096(A219204(n+1)), A002413(2*n+1)]`
-/

namespace A382659.P2966936117702080135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282096 (A219204 (n + 1 + 129)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002413 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A382659.P2966936117702080135

/-!
# A382660: The unitary totient function applied to the exponentially odd numbers (A268335).

The programs for A382660, the canonical program `A382660.P13276603593670196303` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382660 has offset 1).

The definition of A382660 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A268335, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A382660.P13276603593670196303

`A047994(A268335(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A382660

/-- `A047994(A268335(n+1))` -/
def P13276603593670196303.Spec : Prop :=
  ∀ n, P13276603593670196303.a n = A382660 (n + 1)

theorem P13276603593670196303.correct : P13276603593670196303.Spec := by
  intro n
  simp only [A382660, Nat.add_sub_cancel]

end A382660

/-! ## A382660.P5528200133960379400

`A382661(1+n)/A366535(n+1)`
-/

namespace A382660.P5528200133960379400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A382661 (1 + n) : ℚ) / (A366535 (n + 1) : ℚ)

end

end A382660.P5528200133960379400

namespace A382660

/-- `A382661(1+n)/A366535(n+1)` -/
def P5528200133960379400.Spec : Prop :=
  ∀ n, P5528200133960379400.a n = (A382660 (n + 1) : ℚ)

end A382660

/-! ## A382660.P1646480229100564517

`A384052(record[A350389(n+1)])`
-/

namespace A382660.P1646480229100564517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350389 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384052 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A382660.P1646480229100564517

namespace A382660

/-- `A384052(record[A350389(n+1)])` -/
def P1646480229100564517.Spec : Prop :=
  ∀ n, P1646480229100564517.a n = A382660 (n + 1)

end A382660

/-! ## A382660.P11016063524933597323

`A307037(eq[1, A331738(n+1)]+1)`
-/

namespace A382660.P11016063524933597323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331738 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307037 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A382660.P11016063524933597323

namespace A382660

/-- `A307037(eq[1, A331738(n+1)]+1)` -/
def P11016063524933597323.Spec : Prop :=
  ∀ n, P11016063524933597323.a n = A382660 (n + 1)

end A382660

/-! ## A382660.P3062923031914903899

`A382661(n+1)/A358346(A268335(n+1))`
-/

namespace A382660.P3062923031914903899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A382661 (n + 1) : ℚ) / (A358346 (A268335 (n + 1)).toNat : ℚ)

end

end A382660.P3062923031914903899

namespace A382660

/-- `A382661(n+1)/A358346(A268335(n+1))` -/
def P3062923031914903899.Spec : Prop :=
  ∀ n, P3062923031914903899.a n = (A382660 (n + 1) : ℚ)

end A382660

/-! ## A382660.P16445865357333613909

`A392085(A374458(n+1))`
-/

namespace A382660.P16445865357333613909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392085 (A374458 (n + 1)).toNat

end

end A382660.P16445865357333613909

namespace A382660

/-- `A392085(A374458(n+1))` -/
def P16445865357333613909.Spec : Prop :=
  ∀ n, P16445865357333613909.a n = A382660 (n + 1)

end A382660

/-!
# A382661: The unitary Jordan totient function applied to the exponentially odd numbers (A268335).

The programs for A382661, the canonical program `A382661.P8563438829571950820` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382661 has offset 1).

The definition of A382661 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A268335, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A382661.P8563438829571950820

`A191414(A268335(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A382661

/-- `A191414(A268335(n+1))` -/
def P8563438829571950820.Spec : Prop :=
  ∀ n, P8563438829571950820.a n = A382661 (n + 1)

theorem P8563438829571950820.correct : P8563438829571950820.Spec := by
  intro n
  simp only [A382661, Nat.add_sub_cancel]

end A382661

/-! ## A382661.P7475283618975773470

`A366535(n+1)*A382660(n+1)`
-/

namespace A382661.P7475283618975773470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366535 (n + 1) * A382660 (n + 1)

end

end A382661.P7475283618975773470

namespace A382661

/-- `A366535(n+1)*A382660(n+1)` -/
def P7475283618975773470.Spec : Prop :=
  ∀ n, P7475283618975773470.a n = A382661 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7475283618975773470.correct : P7475283618975773470.Spec := by
  sequence_tactic Tactics.offset_window_closers [A382661] [A382661.P7475283618975773470.a, A382661.P8563438829571950820.a] []

end A382661

/-! ## A382661.P17097099256082343238

`A047994(A268335(n+1))*A366535(n+1)`
-/

namespace A382661.P17097099256082343238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047994 (A268335 (n + 1)).toNat * A366535 (n + 1)

end

end A382661.P17097099256082343238

namespace A382661

/-- `A047994(A268335(n+1))*A366535(n+1)` -/
def P17097099256082343238.Spec : Prop :=
  ∀ n, P17097099256082343238.a n = A382661 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17097099256082343238.correct : P17097099256082343238.Spec := by
  intro n
  simp only [A382661, Nat.add_sub_cancel, A382661.P17097099256082343238.a, A382661.P8563438829571950820.a, A047994, A047994.P3003493197761739884.a, A191414, A191414.P14543827223812260222.a, A268335, A268335.P4274380777141590488.f1, A268335.P4274380777141590488.f2, A268335.P4274380777141590488.a, A366535, A366535.P17157640204726655223.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A295316, A295316.P1217032388411146580.a, A005361, A005361.P7238185687981551187.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A254503, A254503.P16877197465467938331.a, A000005, A000005.P16091521709108585461.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382661

/-! ## A382661.P7505946240453488233

`A047994(A374458(n+1))`
-/

namespace A382661.P7505946240453488233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047994 (A374458 (n + 1)).toNat

end

end A382661.P7505946240453488233

namespace A382661

/-- `A047994(A374458(n+1))` -/
def P7505946240453488233.Spec : Prop :=
  ∀ n, P7505946240453488233.a n = A382661 (n + 1)

end A382661

/-! ## A382661.P18098087554141224037

`A384054(A268335(n+1)²)`
-/

namespace A382661.P18098087554141224037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384054 (A268335 (n + 1) ^ 2).toNat

end

end A382661.P18098087554141224037

namespace A382661

/-- `A384054(A268335(n+1)²)` -/
def P18098087554141224037.Spec : Prop :=
  ∀ n, P18098087554141224037.a n = A382661 (n + 1)

end A382661

/-! ## A382661.P17727413774193350454

`A385195(A268335(n+1)²)`
-/

namespace A382661.P17727413774193350454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385195 (A268335 (n + 1) ^ 2).toNat

end

end A382661.P17727413774193350454

namespace A382661

/-- `A385195(A268335(n+1)²)` -/
def P17727413774193350454.Spec : Prop :=
  ∀ n, P17727413774193350454.a n = A382661 (n + 1)

end A382661

/-!
# A382662: The unitary totient function applied to the cubefree numbers (A004709).

The programs for A382662, the canonical program `A382662.P17606153397219342384` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382662 has offset 1).

The definition of A382662 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004709, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A382662.P17606153397219342384

`A047994(A004709(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A382662

/-- `A047994(A004709(n+1))` -/
def P17606153397219342384.Spec : Prop :=
  ∀ n, P17606153397219342384.a n = A382662 (n + 1)

theorem P17606153397219342384.correct : P17606153397219342384.Spec := by
  intro n
  simp only [A382662, Nat.add_sub_cancel]

end A382662

/-! ## A382662.P1592720150662322820

`A091732(eq[1, A295657(1+n)]+1)`
-/

namespace A382662.P1592720150662322820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295657 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091732 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A382662.P1592720150662322820

namespace A382662

/-- `A091732(eq[1, A295657(1+n)]+1)` -/
def P1592720150662322820.Spec : Prop :=
  ∀ n, P1592720150662322820.a n = A382662 (n + 1)

end A382662

/-! ## A382662.P12912890055642170514

`A382663(n+1)/A366537(n+1)`
-/

namespace A382662.P12912890055642170514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A382663 (n + 1) : ℚ) / (A366537 (n + 1) : ℚ)

end

end A382662.P12912890055642170514

namespace A382662

/-- `A382663(n+1)/A366537(n+1)` -/
def P12912890055642170514.Spec : Prop :=
  ∀ n, P12912890055642170514.a n = (A382662 (n + 1) : ℚ)

end A382662

/-! ## A382662.P15921761211157665855

`A091732(record[A382902(n+1)])`
-/

namespace A382662.P15921761211157665855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091732 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A382662.P15921761211157665855

namespace A382662

/-- `A091732(record[A382902(n+1)])` -/
def P15921761211157665855.Spec : Prop :=
  ∀ n, P15921761211157665855.a n = A382662 (n + 1)

end A382662

/-! ## A382662.P9995593194255745392

`A091732(record[A007948(n+1)])`
-/

namespace A382662.P9995593194255745392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007948 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091732 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A382662.P9995593194255745392

namespace A382662

/-- `A091732(record[A007948(n+1)])` -/
def P9995593194255745392.Spec : Prop :=
  ∀ n, P9995593194255745392.a n = A382662 (n + 1)

end A382662

/-! ## A382662.P6616522796594983579

`A384051(record[A360539(n+1)])`
-/

namespace A382662.P6616522796594983579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384051 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A382662.P6616522796594983579

namespace A382662

/-- `A384051(record[A360539(n+1)])` -/
def P6616522796594983579.Spec : Prop :=
  ∀ n, P6616522796594983579.a n = A382662 (n + 1)

end A382662

/-! ## A382662.P17005424419790719671

`A392085(A392365(n+1))`
-/

namespace A382662.P17005424419790719671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392085 (A392365 (n + 1)).toNat

end

end A382662.P17005424419790719671

namespace A382662

/-- `A392085(A392365(n+1))` -/
def P17005424419790719671.Spec : Prop :=
  ∀ n, P17005424419790719671.a n = A382662 (n + 1)

end A382662

/-!
# A382663: The unitary Jordan totient function applied to the cubefree numbers (A004709).

The programs for A382663, the canonical program `A382663.P5371014751236149270` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382663 has offset 1).

The definition of A382663 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004709, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A382663.P5371014751236149270

`A191414(A004709(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A382663

/-- `A191414(A004709(n+1))` -/
def P5371014751236149270.Spec : Prop :=
  ∀ n, P5371014751236149270.a n = A382663 (n + 1)

theorem P5371014751236149270.correct : P5371014751236149270.Spec := by
  intro n
  simp only [A382663, Nat.add_sub_cancel]

end A382663

/-! ## A382663.P15887194253345116133

`A366537(n+1)*A382662(n+1)`
-/

namespace A382663.P15887194253345116133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366537 (n + 1) * A382662 (n + 1)

end

end A382663.P15887194253345116133

namespace A382663

/-- `A366537(n+1)*A382662(n+1)` -/
def P15887194253345116133.Spec : Prop :=
  ∀ n, P15887194253345116133.a n = A382663 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15887194253345116133.correct : P15887194253345116133.Spec := by
  sequence_tactic Tactics.offset_window_closers [A382663] [A382663.P15887194253345116133.a, A382663.P5371014751236149270.a] []

end A382663

/-! ## A382663.P12866910451731801445

`A047994(A004709(n+1))*A366537(n+1)`
-/

namespace A382663.P12866910451731801445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047994 (A004709 (n + 1)).toNat * A366537 (n + 1)

end

end A382663.P12866910451731801445

namespace A382663

/-- `A047994(A004709(n+1))*A366537(n+1)` -/
def P12866910451731801445.Spec : Prop :=
  ∀ n, P12866910451731801445.a n = A382663 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12866910451731801445.correct : P12866910451731801445.Spec := by
  intro n
  simp only [A382663, Nat.add_sub_cancel, A382663.P12866910451731801445.a, A382663.P5371014751236149270.a, A004709, A004709.P11605199300458361357.f1, A004709.P11605199300458361357.f2, A004709.P11605199300458361357.a, A047994, A047994.P3003493197761739884.a, A191414, A191414.P14543827223812260222.a, A366537, A366537.P6054453668731544926.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A113061, A113061.P5862643051568124337.f1, A113061.P5862643051568124337.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A010057, A010057.P3441922768549040012.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A384050, A384050.P7808103291810137926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A382663

/-! ## A382663.P1480461902156002622

`A091732(A004709(n+1)²)`
-/

namespace A382663.P1480461902156002622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091732 (A004709 (n + 1) ^ 2).toNat

end

end A382663.P1480461902156002622

namespace A382663

/-- `A091732(A004709(n+1)²)` -/
def P1480461902156002622.Spec : Prop :=
  ∀ n, P1480461902156002622.a n = A382663 (n + 1)

end A382663

/-! ## A382663.P13264706919895790393

`A047994(A392365(n+1))`
-/

namespace A382663.P13264706919895790393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047994 (A392365 (n + 1)).toNat

end

end A382663.P13264706919895790393

namespace A382663

/-- `A047994(A392365(n+1))` -/
def P13264706919895790393.Spec : Prop :=
  ∀ n, P13264706919895790393.a n = A382663 (n + 1)

end A382663

/-!
# A382664: Partial sums of the exponentially odd numbers (A268335).

The programs for A382664, the canonical program `A382664.P5840537722718676398` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382664 has offset 1).

The definition of A382664 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A382664.P5840537722718676398

`∑[A268335(1+n)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A382664

/-- `∑[A268335(1+n)]` -/
def P5840537722718676398.Spec : Prop :=
  ∀ n, P5840537722718676398.a n = A382664 (n + 1)

theorem P5840537722718676398.correct : P5840537722718676398.Spec := by
  intro n
  simp only [A382664, Nat.add_sub_cancel]

end A382664

/-! ## A382664.P5323728871340067053

`∑[sqrt(A374458(1+n))]`
-/

namespace A382664.P5323728871340067053
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A374458 (1 + n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382664.P5323728871340067053

namespace A382664

/-- `∑[sqrt(A374458(1+n))]` -/
def P5323728871340067053.Spec : Prop :=
  ∀ n, P5323728871340067053.a n = (A382664 (n + 1) : ℝ)

end A382664

/-! ## A382664.P8729220628150929661

`∑[record[A331737(1+n)]]`
-/

namespace A382664.P8729220628150929661
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331737 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382664.P8729220628150929661

namespace A382664

/-- `∑[record[A331737(1+n)]]` -/
def P8729220628150929661.Spec : Prop :=
  ∀ n, P8729220628150929661.a n = A382664 (n + 1)

end A382664

/-! ## A382664.P18372333102722706897

`A002035(n)+a(n-1)` with `a(0)=1`
-/

namespace A382664.P18372333102722706897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002035 n + a (n - 1)

end

end A382664.P18372333102722706897

namespace A382664

/-- `A002035(n)+a(n-1)` -/
def P18372333102722706897.Spec : Prop :=
  ∀ n, P18372333102722706897.a n = A382664 (n + 1)

end A382664

/-! ## A382664.P15708943746370816770

`∑[record[A350389(1+n)]]`
-/

namespace A382664.P15708943746370816770
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350389 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382664.P15708943746370816770

namespace A382664

/-- `∑[record[A350389(1+n)]]` -/
def P15708943746370816770.Spec : Prop :=
  ∀ n, P15708943746370816770.a n = A382664 (n + 1)

end A382664

/-! ## A382664.P186360477953004745

`∑[record[A350390(1+n)]]`
-/

namespace A382664.P186360477953004745
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350390 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382664.P186360477953004745

namespace A382664

/-- `∑[record[A350390(1+n)]]` -/
def P186360477953004745.Spec : Prop :=
  ∀ n, P186360477953004745.a n = A382664 (n + 1)

end A382664

/-! ## A382664.P10419585620627262238

`∑[record[A390371(n+1)]]`
-/

namespace A382664.P10419585620627262238
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390371 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382664.P10419585620627262238

namespace A382664

/-- `∑[record[A390371(n+1)]]` -/
def P10419585620627262238.Spec : Prop :=
  ∀ n, P10419585620627262238.a n = A382664 (n + 1)

end A382664

/-! ## A382664.P6848525326092791359

`∑[record[A390867(n+1)]]`
-/

namespace A382664.P6848525326092791359
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390867 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382664.P6848525326092791359

namespace A382664

/-- `∑[record[A390867(n+1)]]` -/
def P6848525326092791359.Spec : Prop :=
  ∀ n, P6848525326092791359.a n = A382664 (n + 1)

end A382664

/-!
# A382665: Number of distinct degree sequences among all connected simple graphs with n vertices whose degrees are consecutive integers.

The programs for A382665, there is no canonical definition to state claims against.
-/

/-! ## A382665.P9357336664572218038

`A032539(A148437(n))`
-/

namespace A382665.P9357336664572218038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032539 (A148437 n).toNat

end

end A382665.P9357336664572218038

/-!
# A382667: Position of the first instance of prime(n), in base 2, in the binary representation of Pi after the binary point.

The programs for A382667, there is no canonical definition to state claims against.
-/

/-! ## A382667.P9424057945191074144

`A178707(A000040(n+1))`
-/

namespace A382667.P9424057945191074144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178707 (A000040 (n + 1)).toNat

end

end A382667.P9424057945191074144

/-! ## A382667.P15887702204054166476

`A178707(Δ[A007504(n)])`
-/

namespace A382667.P15887702204054166476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178707 (f1 (n + 1) - f1 n).toNat

end

end A382667.P15887702204054166476

/-!
# A382668: a(n) = C(n+1) - C(n-1) - 2*C(n-2) where C(n) = A000108(n) are the Catalan numbers.

The programs for A382668, the canonical program `A382668.P12531874329124797350` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382668 has offset 2).

The definition of A382668 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A382668.P12531874329124797350

`A000108(n+3)-A000108(n+1)-2*A000108(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A382668

/-- `A000108(n+3)-A000108(n+1)-2*A000108(n)` -/
def P12531874329124797350.Spec : Prop :=
  ∀ n, P12531874329124797350.a n = A382668 (n + 2)

theorem P12531874329124797350.correct : P12531874329124797350.Spec := by
  intro n
  simp only [A382668, Nat.add_sub_cancel]

end A382668

/-! ## A382668.P4005984746430301458

`A280891(n+2)-2*A000108(n)`
-/

namespace A382668.P4005984746430301458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280891 (n + 2) - 2 * A000108 n

end

end A382668.P4005984746430301458

namespace A382668

/-- `A280891(n+2)-2*A000108(n)` -/
def P4005984746430301458.Spec : Prop :=
  ∀ n, P4005984746430301458.a n = A382668 (n + 2)

end A382668

/-! ## A382668.P16090619132109174360

`A071718(n+1)+A000245(n)-A000108(n)`
-/

namespace A382668.P16090619132109174360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071718 (n + 1) + (A000245 n - A000108 n)

end

end A382668.P16090619132109174360

namespace A382668

/-- `A071718(n+1)+A000245(n)-A000108(n)` -/
def P16090619132109174360.Spec : Prop :=
  ∀ n, P16090619132109174360.a n = A382668 (n + 2)

end A382668

/-! ## A382668.P11876726269412483497

`A005807(n+2)-A067294(n)`
-/

namespace A382668.P11876726269412483497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005807 (n + 2) - A067294 n

end

end A382668.P11876726269412483497

namespace A382668

/-- `A005807(n+2)-A067294(n)` -/
def P11876726269412483497.Spec : Prop :=
  ∀ n, P11876726269412483497.a n = A382668 (n + 2)

end A382668

/-!
# A382670: Numbers k such that a regular k-gon (k>=3) can be constructed with a compass, straightedge and an angle quinsector.

The programs for A382670, there is no canonical definition to state claims against.
-/

/-! ## A382670.P5127378312595765394

`eq[2, A001221(5*A000010(n+1))]+1`
-/

namespace A382670.P5127378312595765394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (5 * A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A382670.P5127378312595765394

/-! ## A382670.P9099457701782551402

`A070994(A077342(n+1)+1)`
-/

namespace A382670.P9099457701782551402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070994 (A077342 (n + 1) + 1).toNat

end

end A382670.P9099457701782551402

/-! ## A382670.P1048380162670825852

`A070994(A077342(n+2))`
-/

namespace A382670.P1048380162670825852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070994 (A077342 (n + 2)).toNat

end

end A382670.P1048380162670825852

/-!
# A382671: a(1) = 1 and thereafter a(n) = a(n-1) + j(n-1) where j(1) = 1 and then j(n) = j(n-1)-1 if a(n) is composite or j(n) = 2*j(n-1) if a(n) is prime.

The programs for A382671, there is no canonical definition to state claims against.
-/

/-! ## A382671.P10239137622746888553

`∑[A334201(A360151(n+1))]+1`
-/

namespace A382671.P10239137622746888553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334201 (A360151 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A382671.P10239137622746888553

/-! ## A382671.P15572505985183132649

`∪[A062709(n), A277034(A277034(n+1))]`
-/

namespace A382671.P15572505985183132649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062709 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277034 (A277034 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A382671.P15572505985183132649

/-!
# A382673: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where A(n,k) = n! * k! * [x^n * y^k] exp(x+y) / (exp(x) + exp(y) - exp(x+y))^3.

The programs for A382673, there is no canonical definition to state claims against.
-/

/-! ## A382673.P15392685295581958040

`A035936(A359313(n))`
-/

namespace A382673.P15392685295581958040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035936 (A359313 n).toNat

end

end A382673.P15392685295581958040

/-! ## A382673.P2020224644294881738

`A279385(A174526(n))`
-/

namespace A382673.P2020224644294881738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279385 (A174526 n).toNat

end

end A382673.P2020224644294881738

/-! ## A382673.P17538276320027753472

`A061266(A022166(n)²)`
-/

namespace A382673.P17538276320027753472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061266 (A022166 n ^ 2).toNat

end

end A382673.P17538276320027753472

/-! ## A382673.P4165933477273782495

`A127260(A022166(n)+1)`
-/

namespace A382673.P4165933477273782495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127260 (A022166 n + 1).toNat

end

end A382673.P4165933477273782495

/-!
# A382674: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where A(n,k) = n! * k! * [x^n * y^k] exp(x+y) / (exp(x) + exp(y) - exp(x+y))^4.

The programs for A382674, there is no canonical definition to state claims against.
-/

/-! ## A382674.P3590066544285212790

`A299485(A176487(n))+A176487(n)`
-/

namespace A382674.P3590066544285212790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299485 (A176487 n).toNat + A176487 n

end

end A382674.P3590066544285212790

/-! ## A382674.P1710867540803028753

`A157177(n)-A165656(A126770(n))`
-/

namespace A382674.P1710867540803028753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157177 n - A165656 (A126770 n).toNat

end

end A382674.P1710867540803028753

/-! ## A382674.P3737172245277730494

`A157177(n)-A151755(A176420(n))`
-/

namespace A382674.P3737172245277730494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157177 n - A151755 (A176420 n).toNat

end

end A382674.P3737172245277730494

/-! ## A382674.P9727804195504738562

`or(A165656(A126770(n)), A272644(n+2))`
-/

namespace A382674.P9727804195504738562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A165656 (A126770 n).toNat) (A272644 (n + 2))

end

end A382674.P9727804195504738562

/-! ## A382674.P7998663501205851537

`or(A167634(A157114(n)), A272644(n+2))`
-/

namespace A382674.P7998663501205851537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A167634 (A157114 n).toNat) (A272644 (n + 2))

end

end A382674.P7998663501205851537

/-!
# A382675: a(n) = 4 - 15 * 2^n + 12 * 3^n.

The programs for A382675, the canonical program `A382675.P17791523391848259414` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382675 has offset 0).

The definition of A382675 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4-15*2^n+12*3^n` (program `A382675.P17791523391848259414`, by `A382675.P17791523391848259414.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382675.P17635651366988691654

`ogf((1+4x+3x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A382675.P17635651366988691654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 3] [1, -6, 11, -6] n

end

end A382675.P17635651366988691654

namespace A382675

/-- `ogf((1+4x+3x^2)/(1-6x+11x^2-6x^3))` -/
def P17635651366988691654.Spec : Prop :=
  ∀ n, P17635651366988691654.a n = A382675 n

/-- Found by the tactic `generating_function`. -/
theorem P17635651366988691654.correct : P17635651366988691654.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382675, Nat.add_sub_cancel, A382675.P17635651366988691654.a, A382675.P17791523391848259414.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A382675

/-! ## A382675.P17791523391848259414

`4-15*2^n+12*3^n`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382675

/-- `4-15*2^n+12*3^n` -/
def P17791523391848259414.Spec : Prop :=
  ∀ n, P17791523391848259414.a n = A382675 n

theorem P17791523391848259414.correct : P17791523391848259414.Spec := by
  intro n
  simp only [A382675]

end A382675

/-! ## A382675.P823763658282402119

`∑[ogf((1+4x+3x^2)/(1-5x+6x^2))]`
-/

namespace A382675.P823763658282402119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 3] [1, -5, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382675.P823763658282402119

namespace A382675

/-- `∑[ogf((1+4x+3x^2)/(1-5x+6x^2))]` -/
def P823763658282402119.Spec : Prop :=
  ∀ n, P823763658282402119.a n = A382675 n

/-- Found by the tactic `keepers_merged`. -/
theorem P823763658282402119.correct : P823763658282402119.Spec := by
  sequence_tactic Tactics.keepers_merged [A382675] [A382675.P823763658282402119.f1, A382675.P823763658282402119.a, A382675.P17791523391848259414.a] []

end A382675

/-! ## A382675.P2498226222806273187

`∑[A281773(n+2)-A281773(n)]`
-/

namespace A382675.P2498226222806273187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281773 (n + 2) - A281773 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382675.P2498226222806273187

namespace A382675

/-- `∑[A281773(n+2)-A281773(n)]` -/
def P2498226222806273187.Spec : Prop :=
  ∀ n, P2498226222806273187.a n = A382675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2498226222806273187.correct : P2498226222806273187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382675] [A382675.P2498226222806273187.f1, A382675.P2498226222806273187.a, A382675.P17791523391848259414.a] [A281773, A281773.P17493314902543766414.a]

end A382675

/-! ## A382675.P16612773019401217422

`∑[A003063(n+3)-A064686(n+1)]`
-/

namespace A382675.P16612773019401217422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003063 (n + 3) - A064686 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382675.P16612773019401217422

namespace A382675

/-- `∑[A003063(n+3)-A064686(n+1)]` -/
def P16612773019401217422.Spec : Prop :=
  ∀ n, P16612773019401217422.a n = A382675 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16612773019401217422.correct : P16612773019401217422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A382675] [A382675.P16612773019401217422.f1, A382675.P16612773019401217422.a, A382675.P17791523391848259414.a] [A003063, A003063.P3137776878251869551.a, A064686, A064686.P7581998241004610186.a]

end A382675

/-!
# A382676: a(n) = Sum_{k=0..n} (k!)^2 * binomial(k+2,2) * Stirling2(n+1,k+1)^2.

The programs for A382676, there is no canonical definition to state claims against.
-/

/-! ## A382676.P3327525810678476268

`A382673(∑[4*n])`
-/

namespace A382676.P3327525810678476268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382673 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A382676.P3327525810678476268

/-! ## A382676.P14187192692905333311

`∑{digits}[n, A382673(A046092(#))]`
-/

namespace A382676.P14187192692905333311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A382673 (A046092 x).toNat).sum

end

end A382676.P14187192692905333311

/-!
# A382677: a(n) = 9 - 28 * 2^n + 20 * 3^n.

The programs for A382677, the canonical program `A382677.P169409270269891668` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382677 has offset 0).

The definition of A382677 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9-28*2^n+20*3^n` (program `A382677.P169409270269891668`, by `A382677.P169409270269891668.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382677.P2556412436309173775

`ogf((1+7x+10x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A382677.P2556412436309173775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, 10] [1, -6, 11, -6] n

end

end A382677.P2556412436309173775

namespace A382677

/-- `ogf((1+7x+10x^2)/(1-6x+11x^2-6x^3))` -/
def P2556412436309173775.Spec : Prop :=
  ∀ n, P2556412436309173775.a n = A382677 n

/-- Found by the tactic `generating_function`. -/
theorem P2556412436309173775.correct : P2556412436309173775.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382677, Nat.add_sub_cancel, A382677.P2556412436309173775.a, A382677.P169409270269891668.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A382677

/-! ## A382677.P169409270269891668

`9-28*2^n+20*3^n`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382677

/-- `9-28*2^n+20*3^n` -/
def P169409270269891668.Spec : Prop :=
  ∀ n, P169409270269891668.a n = A382677 n

theorem P169409270269891668.correct : P169409270269891668.Spec := by
  intro n
  simp only [A382677]

end A382677

/-! ## A382677.P4238073964312337375

`∑[ogf((1+7x+10x^2)/(1-5x+6x^2))]`
-/

namespace A382677.P4238073964312337375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, 10] [1, -5, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382677.P4238073964312337375

namespace A382677

/-- `∑[ogf((1+7x+10x^2)/(1-5x+6x^2))]` -/
def P4238073964312337375.Spec : Prop :=
  ∀ n, P4238073964312337375.a n = A382677 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4238073964312337375.correct : P4238073964312337375.Spec := by
  sequence_tactic Tactics.keepers_merged [A382677] [A382677.P4238073964312337375.f1, A382677.P4238073964312337375.a, A382677.P169409270269891668.a] []

end A382677

/-! ## A382677.P18168541059479448876

`A382674(∑[n+3])`
-/

namespace A382677.P18168541059479448876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382674 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A382677.P18168541059479448876

namespace A382677

/-- `A382674(∑[n+3])` -/
def P18168541059479448876.Spec : Prop :=
  ∀ n, P18168541059479448876.a n = A382677 n

end A382677

/-! ## A382677.P11559649498635113554

`record[A382674(n)/A372254(n+3)]`
-/

namespace A382677.P11559649498635113554
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A382674 n : ℚ) / (A372254 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A382677.P11559649498635113554

namespace A382677

/-- `record[A382674(n)/A372254(n+3)]` -/
def P11559649498635113554.Spec : Prop :=
  ∀ n, P11559649498635113554.a n = (A382677 n : ℚ)

end A382677

/-!
# A382678: a(n) = Sum_{k=0..n} (k!)^2 * binomial(k+3,3) * Stirling2(n+1,k+1)^2.

The programs for A382678, there is no canonical definition to state claims against.
-/

/-! ## A382678.P17192281648925645028

`A382674(∑[4*n])`
-/

namespace A382678.P17192281648925645028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382674 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A382678.P17192281648925645028

/-!
# A382679: a(n) = A381968(A380817(n)).

The programs for A382679, there is no canonical definition to state claims against.
-/

/-! ## A382679.P3974189199662490218

`A056023(A383419(1+n))`
-/

namespace A382679.P3974189199662490218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056023 (A383419 (1 + n)).toNat

end

end A382679.P3974189199662490218

/-! ## A382679.P11995129954989203357

`A383590(A056023(n+1))`
-/

namespace A382679.P11995129954989203357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (A056023 (n + 1)).toNat

end

end A382679.P11995129954989203357

/-! ## A382679.P10223872832324029194

`A381968(A376214(n+1))`
-/

namespace A382679.P10223872832324029194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381968 (A376214 (n + 1)).toNat

end

end A382679.P10223872832324029194

/-! ## A382679.P5501339848630364262

`A376214(A382499(n+1))`
-/

namespace A382679.P5501339848630364262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376214 (A382499 (n + 1)).toNat

end

end A382679.P5501339848630364262

/-! ## A382679.P1513246835671280884

`A383724(A378762(n+1))`
-/

namespace A382679.P1513246835671280884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383724 (A378762 (n + 1)).toNat

end

end A382679.P1513246835671280884

/-! ## A382679.P8478291591486266935

`A380817(A381968(n+1))`
-/

namespace A382679.P8478291591486266935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380817 (A381968 (n + 1)).toNat

end

end A382679.P8478291591486266935

/-! ## A382679.P3993573943734271237

`A382499(A380817(n+1))`
-/

namespace A382679.P3993573943734271237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382499 (A380817 (n + 1)).toNat

end

end A382679.P3993573943734271237

/-! ## A382679.P3099326581947935738

`A382680(A381662(n+1))`
-/

namespace A382679.P3099326581947935738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382680 (A381662 (n + 1)).toNat

end

end A382679.P3099326581947935738

/-! ## A382679.P5585417100322745364

`A383419(A383723(n+1))`
-/

namespace A382679.P5585417100322745364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383419 (A383723 (n + 1)).toNat

end

end A382679.P5585417100322745364

/-! ## A382679.P14169680130773390949

`A383722(A383589(n+1))`
-/

namespace A382679.P14169680130773390949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383722 (A383589 (n + 1)).toNat

end

end A382679.P14169680130773390949

/-! ## A382679.P4525302040510304180

`A383723(A383590(n+1))`
-/

namespace A382679.P4525302040510304180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383723 (A383590 (n + 1)).toNat

end

end A382679.P4525302040510304180

/-! ## A382679.P15070255320032572463

`A378200(A382499(A378200(n+1)))`
-/

namespace A382679.P15070255320032572463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378200 (A382499 (A378200 (n + 1)).toNat).toNat

end

end A382679.P15070255320032572463

/-! ## A382679.P17137462347114124602

`A378684(A381968(A378684(n+1)))`
-/

namespace A382679.P17137462347114124602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378684 (A381968 (A378684 (n + 1)).toNat).toNat

end

end A382679.P17137462347114124602

/-! ## A382679.P15938703597001419916

`A378705(A381968(A378705(n+1)))`
-/

namespace A382679.P15938703597001419916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378705 (A381968 (A378705 (n + 1)).toNat).toNat

end

end A382679.P15938703597001419916

/-! ## A382679.P16919119243258248688

`A379342(A382499(A379342(n+1)))`
-/

namespace A382679.P16919119243258248688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379342 (A382499 (A379342 (n + 1)).toNat).toNat

end

end A382679.P16919119243258248688

/-! ## A382679.P13951229725103905711

`A380245(A382499(A380245(n+1)))`
-/

namespace A382679.P13951229725103905711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380245 (A382499 (A380245 (n + 1)).toNat).toNat

end

end A382679.P13951229725103905711

/-! ## A382679.P6761078780328912105

`A381662(A378762(A383722(n+1)))`
-/

namespace A382679.P6761078780328912105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381662 (A378762 (A383722 (n + 1)).toNat).toNat

end

end A382679.P6761078780328912105

/-! ## A382679.P5232427454515735111

`A382499(n+1)+A378762(n+1)-A056023(n+1)`
-/

namespace A382679.P5232427454515735111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382499 (n + 1) + A378762 (n + 1) - A056023 (n + 1)

end

end A382679.P5232427454515735111

/-! ## A382679.P16972704730485908947

`A383590(n+1)+A376214(n+1)-A383589(n+1)`
-/

namespace A382679.P16972704730485908947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (n + 1) + A376214 (n + 1) - A383589 (n + 1)

end

end A382679.P16972704730485908947

/-! ## A382679.P15156061918338094040

`A382499(n+1)+A381663(n+1)-A379343(n+1)`
-/

namespace A382679.P15156061918338094040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382499 (n + 1) + A381663 (n + 1) - A379343 (n + 1)

end

end A382679.P15156061918338094040

/-!
# A382680: a(n) = A382499(A380817(n)).

The programs for A382680, there is no canonical definition to state claims against.
-/

/-! ## A382680.P8273028203497298049

`A383419(A056023(1+n))`
-/

namespace A382680.P8273028203497298049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383419 (A056023 (1 + n)).toNat

end

end A382680.P8273028203497298049

/-! ## A382680.P7565962187119393255

`A056023(A383590(1+n))`
-/

namespace A382680.P7565962187119393255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056023 (A383590 (1 + n)).toNat

end

end A382680.P7565962187119393255

/-! ## A382680.P10115795330657839074

`A376214(A381968(1+n))`
-/

namespace A382680.P10115795330657839074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376214 (A381968 (1 + n)).toNat

end

end A382680.P10115795330657839074

/-! ## A382680.P6095224558731600558

`A382499(A376214(n+1))`
-/

namespace A382680.P6095224558731600558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382499 (A376214 (n + 1)).toNat

end

end A382680.P6095224558731600558

/-! ## A382680.P17541936095540124285

`A383722(A378762(n+1))`
-/

namespace A382680.P17541936095540124285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383722 (A378762 (n + 1)).toNat

end

end A382680.P17541936095540124285

/-! ## A382680.P1741550533476987840

`A381968(A380817(n+1))`
-/

namespace A382680.P1741550533476987840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381968 (A380817 (n + 1)).toNat

end

end A382680.P1741550533476987840

/-! ## A382680.P17798678729664749751

`A380817(A382499(n+1))`
-/

namespace A382680.P17798678729664749751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380817 (A382499 (n + 1)).toNat

end

end A382680.P17798678729664749751

/-! ## A382680.P13518893470267740058

`A382679(A381662(n+1))`
-/

namespace A382680.P13518893470267740058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382679 (A381662 (n + 1)).toNat

end

end A382680.P13518893470267740058

/-! ## A382680.P3577915557638071169

`A383723(A383419(n+1))`
-/

namespace A382680.P3577915557638071169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383723 (A383419 (n + 1)).toNat

end

end A382680.P3577915557638071169

/-! ## A382680.P18399286089399394273

`A383724(A383589(n+1))`
-/

namespace A382680.P18399286089399394273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383724 (A383589 (n + 1)).toNat

end

end A382680.P18399286089399394273

/-! ## A382680.P4482602957598865853

`A383590(A383723(n+1))`
-/

namespace A382680.P4482602957598865853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (A383723 (n + 1)).toNat

end

end A382680.P4482602957598865853

/-! ## A382680.P6140873128167649926

`A379343(A381968(A378684(n+1)))`
-/

namespace A382680.P6140873128167649926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379343 (A381968 (A378684 (n + 1)).toNat).toNat

end

end A382680.P6140873128167649926

/-! ## A382680.P3392499328382944391

`A378684(A382679(A379343(n+1)))`
-/

namespace A382680.P3392499328382944391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378684 (A382679 (A379343 (n + 1)).toNat).toNat

end

end A382680.P3392499328382944391

/-! ## A382680.P6123424289701205296

`A380200(A383724(A378200(n+1)))`
-/

namespace A382680.P6123424289701205296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380200 (A383724 (A378200 (n + 1)).toNat).toNat

end

end A382680.P6123424289701205296

/-! ## A382680.P3051295258039706138

`A380815(A381968(A380815(n+1)))`
-/

namespace A382680.P3051295258039706138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380815 (A381968 (A380815 (n + 1)).toNat).toNat

end

end A382680.P3051295258039706138

/-! ## A382680.P5519268855894458196

`A383589(A378762(A382679(n+1)))`
-/

namespace A382680.P5519268855894458196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383589 (A378762 (A382679 (n + 1)).toNat).toNat

end

end A382680.P5519268855894458196

/-! ## A382680.P7624860137995942061

`A381663(A382499(A381663(n+1)))`
-/

namespace A382680.P7624860137995942061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381663 (A382499 (A381663 (n + 1)).toNat).toNat

end

end A382680.P7624860137995942061

/-! ## A382680.P12651389075972013991

`A383724(n+1)+A376214(n+1)-A056023(n+1)`
-/

namespace A382680.P12651389075972013991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383724 (n + 1) + A376214 (n + 1) - A056023 (n + 1)

end

end A382680.P12651389075972013991

/-! ## A382680.P5749956029477224038

`A383590(n+1)+A376214(n+1)-A378762(n+1)`
-/

namespace A382680.P5749956029477224038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383590 (n + 1) + A376214 (n + 1) - A378762 (n + 1)

end

end A382680.P5749956029477224038

/-! ## A382680.P10601475897184369677

`A382499(n+1)+A380245(n+1)-A379342(n+1)`
-/

namespace A382680.P10601475897184369677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382499 (n + 1) + A380245 (n + 1) - A379342 (n + 1)

end

end A382680.P10601475897184369677

/-!
# A382682: Number of integer partitions of n with origin-to-boundary graph-distance equal to 3.

The programs for A382682, there is no canonical definition to state claims against.
-/

/-! ## A382682.P7870295336230021537

`A325188(A194963(∑[1+n]))`
-/

namespace A382682.P7870295336230021537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325188 (A194963 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A382682.P7870295336230021537

/-! ## A382682.P1619966378033653732

`∑[A112310(∑[A000579(n)])]`
-/

namespace A382682.P1619966378033653732
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000579 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112310 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382682.P1619966378033653732

/-! ## A382682.P270739764701427553

`∑[∑[A173920(A147210(n+1))]]`
-/

namespace A382682.P270739764701427553
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173920 (A147210 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382682.P270739764701427553

/-!
# A382683: Expansion of (1-x^2) / (1-x-3*x^2+x^3).

The programs for A382683, the canonical program `A382683.P2330308060744285315` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A382683 has offset 0).

The definition of A382683 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-x-3x^2+x^3))` (program `A382683.P2330308060744285315`, by `A382683.P2330308060744285315.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A382683.P2330308060744285315

`ogf((1-x^2)/(1-x-3x^2+x^3))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A382683

/-- `ogf((1-x^2)/(1-x-3x^2+x^3))` -/
def P2330308060744285315.Spec : Prop :=
  ∀ n, P2330308060744285315.a n = A382683 n

theorem P2330308060744285315.correct : P2330308060744285315.Spec := by
  intro n
  simp only [A382683]

end A382683

/-! ## A382683.P17701514449120339941

`3*a(n-2)+a(n-1)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A382683.P17701514449120339941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  3 * a (n - 2) + (a (n - 1) - a (n - 3))

end

end A382683.P17701514449120339941

namespace A382683

/-- `3*a(n-2)+a(n-1)-a(n-3)` -/
def P17701514449120339941.Spec : Prop :=
  ∀ n, P17701514449120339941.a n = A382683 n

/-- Found by the tactic `generating_function`. -/
theorem P17701514449120339941.correct : P17701514449120339941.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382683, Nat.add_sub_cancel, A382683.P17701514449120339941.a, A382683.P2330308060744285315.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A382683

/-! ## A382683.P6144690946797957210

`a(n-1)-(a(n-3)-3*a(n-2))` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A382683.P6144690946797957210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  a (n - 1) - (a (n - 3) - 3 * a (n - 2))

end

end A382683.P6144690946797957210

namespace A382683

/-- `a(n-1)-(a(n-3)-3*a(n-2))` -/
def P6144690946797957210.Spec : Prop :=
  ∀ n, P6144690946797957210.a n = A382683 n

/-- Found by the tactic `generating_function`. -/
theorem P6144690946797957210.correct : P6144690946797957210.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382683, Nat.add_sub_cancel, A382683.P6144690946797957210.a, A382683.P2330308060744285315.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A382683

/-! ## A382683.P12352498160450513482

`A052973(n)+A087955(n)-A087640(n)`
-/

namespace A382683.P12352498160450513482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052973 n + (A087955 n - A087640 n)

end

end A382683.P12352498160450513482

namespace A382683

/-- `A052973(n)+A087955(n)-A087640(n)` -/
def P12352498160450513482.Spec : Prop :=
  ∀ n, P12352498160450513482.a n = A382683 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12352498160450513482.correct : P12352498160450513482.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382683, Nat.add_sub_cancel, A382683.P12352498160450513482.a, A382683.P2330308060744285315.a, A052973, A052973.P1180101383176060526.a, A087640, A087640.P1929482107389768452.a, A087955, A087955.P9460918835038591028.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A382683

/-! ## A382683.P18434992203423743006

`A052973(n)+A087956(n)-A087955(n)`
-/

namespace A382683.P18434992203423743006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052973 n + (A087956 n - A087955 n)

end

end A382683.P18434992203423743006

namespace A382683

/-- `A052973(n)+A087956(n)-A087955(n)` -/
def P18434992203423743006.Spec : Prop :=
  ∀ n, P18434992203423743006.a n = A382683 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18434992203423743006.correct : P18434992203423743006.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382683, Nat.add_sub_cancel, A382683.P18434992203423743006.a, A382683.P2330308060744285315.a, A052973, A052973.P1180101383176060526.a, A087955, A087955.P9460918835038591028.a, A087956, A087956.P8434398680015199315.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A382683

/-! ## A382683.P3374769504217659279

`A052973(n)+A087957(n)-A087956(n)`
-/

namespace A382683.P3374769504217659279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052973 n + (A087957 n - A087956 n)

end

end A382683.P3374769504217659279

namespace A382683

/-- `A052973(n)+A087957(n)-A087956(n)` -/
def P3374769504217659279.Spec : Prop :=
  ∀ n, P3374769504217659279.a n = A382683 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3374769504217659279.correct : P3374769504217659279.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382683, Nat.add_sub_cancel, A382683.P3374769504217659279.a, A382683.P2330308060744285315.a, A052973, A052973.P1180101383176060526.a, A087956, A087956.P8434398680015199315.a, A087957, A087957.P6064242303343854697.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A382683

/-! ## A382683.P4542418429165637674

`A052973(n)+A087958(n)-A087957(n)`
-/

namespace A382683.P4542418429165637674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052973 n + (A087958 n - A087957 n)

end

end A382683.P4542418429165637674

namespace A382683

/-- `A052973(n)+A087958(n)-A087957(n)` -/
def P4542418429165637674.Spec : Prop :=
  ∀ n, P4542418429165637674.a n = A382683 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4542418429165637674.correct : P4542418429165637674.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382683, Nat.add_sub_cancel, A382683.P4542418429165637674.a, A382683.P2330308060744285315.a, A052973, A052973.P1180101383176060526.a, A087957, A087957.P6064242303343854697.a, A087958, A087958.P16216986198877529809.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A382683

/-! ## A382683.P7399084570578663901

`A307464(n+1)+A052973(n)-A125691(n)`
-/

namespace A382683.P7399084570578663901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307464 (n + 1) + (A052973 n - A125691 n)

end

end A382683.P7399084570578663901

namespace A382683

/-- `A307464(n+1)+A052973(n)-A125691(n)` -/
def P7399084570578663901.Spec : Prop :=
  ∀ n, P7399084570578663901.a n = A382683 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7399084570578663901.correct : P7399084570578663901.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382683, Nat.add_sub_cancel, A382683.P7399084570578663901.a, A382683.P2330308060744285315.a, A052973, A052973.P1180101383176060526.a, A125691, A125691.P8948150391295901483.a, A307464, A307464.P12180593080635161911.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -2] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A382683

/-! ## A382683.P8925311708898057315

`Δ[Δ[A307464(n)]]`
-/

namespace A382683.P8925311708898057315
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307464 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A382683.P8925311708898057315

namespace A382683

/-- `Δ[Δ[A307464(n)]]` -/
def P8925311708898057315.Spec : Prop :=
  ∀ n, P8925311708898057315.a n = A382683 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8925311708898057315.correct : P8925311708898057315.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A382683, Nat.add_sub_cancel, A382683.P8925311708898057315.f2, A382683.P8925311708898057315.f1, A382683.P8925311708898057315.a, A382683.P2330308060744285315.a, A307464, A307464.P12180593080635161911.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -1] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, -2] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -2] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -2] [1, -1, -3, 1] [1] [1, -1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A382683

/-! ## A382683.P16586740712311175906

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A302146(#+1)]`
-/

namespace A382683.P16586740712311175906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A302146 (k + 1) : ℚ)

end

end A382683.P16586740712311175906

namespace A382683

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A302146(#+1)]` -/
def P16586740712311175906.Spec : Prop :=
  ∀ n, P16586740712311175906.a n = (A382683 n : ℚ)

end A382683

/-!
# A382685: a(n) is the least integer k requiring any combination of at least n 1's or 2's to build using + and *.

The programs for A382685, there is no canonical definition to state claims against.
-/

/-! ## A382685.P2080816753931390091

`∩[A105356(n+1), A319975(n+1)]`
-/

namespace A382685.P2080816753931390091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105356 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319975 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382685.P2080816753931390091

/-! ## A382685.P3073902971522217945

`∩[A111622(n+1), A319975(n+1)]`
-/

namespace A382685.P3073902971522217945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111622 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319975 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A382685.P3073902971522217945

/-!
# A382691: Alternating sum of the characteristic functions of k-th powers, with k >= 2: characteristic function of squares - c.f. of cubes + c.f. of 4th powers - ... .

The programs for A382691, there is no canonical definition to state claims against.
-/

/-! ## A382691.P10352534390931785360

`Δ[A381042(n)]`
-/

namespace A382691.P10352534390931785360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381042 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A382691.P10352534390931785360

/-! ## A382691.P5142408983006543361

`A381042(1+n)-A381042(n)`
-/

namespace A382691.P5142408983006543361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381042 (1 + n) - A381042 n

end

end A382691.P5142408983006543361

/-! ## A382691.P2107636470907801685

`A357458(gcd(A052409(n+1), A321895(n+1)))`
-/

namespace A382691.P2107636470907801685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357458 (Int.gcd (A052409 (n + 1)) (A321895 (n + 1)))

end

end A382691.P2107636470907801685

/-! ## A382691.P418395291685580431

`A110246(n)%A294338(n+1)`
-/

namespace A382691.P418395291685580431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A110246 n) (A294338 (n + 1))

end

end A382691.P418395291685580431

/-! ## A382691.P6315467653949666874

`and(A088046(n+1), A089723(n+1))-1`
-/

namespace A382691.P6315467653949666874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A088046 (n + 1)) (A089723 (n + 1)) - 1

end

end A382691.P6315467653949666874

/-!
# A382692: a(n) = floor of alternating sum of k-th roots of n, with k >= 2.

The programs for A382692, there is no canonical definition to state claims against.
-/

/-! ## A382692.P8601623328565091191

`fp[(n+2)²/γ]`
-/

namespace A382692.P8601623328565091191
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 : ℝ) / Real.eulerMascheroniConstant

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A382692.P8601623328565091191

/-! ## A382692.P14215927635326263719

`dr(fp[ϕ*(n+2)²+n])`
-/

namespace A382692.P14215927635326263719
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.goldenRatio * ((n + 2) ^ 2 : ℝ) + (n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℤ)

end

end A382692.P14215927635326263719

/-! ## A382692.P443654967220502277

`comp[∑[floor((n+21)/3)+3*n]]-n`
-/

namespace A382692.P443654967220502277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 21 : ℚ) / 3⌋ + (3 * n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A382692.P443654967220502277

/-! ## A382692.P11778559474299372820

`∑[char[A293410(2+n)]]`
-/

namespace A382692.P11778559474299372820
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293410 (2 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382692.P11778559474299372820

/-! ## A382692.P14275263200983635316

`∑[char[∑[A284796(n+3)]]]`
-/

namespace A382692.P14275263200983635316
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284796 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382692.P14275263200983635316

/-! ## A382692.P7810703475489811312

`∑[char[∑[A282107(1+n)+2]]]`
-/

namespace A382692.P7810703475489811312
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282107 (1 + n) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382692.P7810703475489811312

/-! ## A382692.P16543732554475275048

`∑[char[∑[A299411(2*n+3)]]]`
-/

namespace A382692.P16543732554475275048
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299411 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382692.P16543732554475275048

/-! ## A382692.P5046625789813009233

`∑[char[∑[A229785(2*n+5)]]]`
-/

namespace A382692.P5046625789813009233
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229785 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382692.P5046625789813009233

/-! ## A382692.P4633506779549158894

`∑[char[∑[A024352(n+3)]+n²]]`
-/

namespace A382692.P4633506779549158894
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024352 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + (n ^ 2 : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382692.P4633506779549158894

/-! ## A382692.P1870219627987323070

`∑[char[∑[A066343(n+1)+3]+1]]`
-/

namespace A382692.P1870219627987323070
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066343 (n + 1) + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A382692.P1870219627987323070

/-!
# A382693: Number of dense symmetric binary relations on {1,...,n}.

The programs for A382693, there is no canonical definition to state claims against.
-/

/-! ## A382693.P16992171365754420016

`row(A002109(a(n-2)))+1-col(n)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=20`
-/

namespace A382693.P16992171365754420016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 20] fun n a =>
  (SequenceMachineLib.triRow (A002109 (a (n - 2)).toNat).toNat + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)

end

end A382693.P16992171365754420016

/-!
# A382696: Centered pentagonal numbers that are abundant.

The programs for A382696, there is no canonical definition to state claims against.
-/

/-! ## A382696.P18030060893323639696

`filter[A005891(n+2), A378539(#)]`
-/

namespace A382696.P18030060893323639696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378539 (f1 j).toNat = 1) n)

end

end A382696.P18030060893323639696

/-! ## A382696.P1751270375557690178

`filter[A005891(n+2), A294936(#)]`
-/

namespace A382696.P1751270375557690178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294936 (f1 j).toNat = 1) n)

end

end A382696.P1751270375557690178

/-! ## A382696.P10246768048634244094

`filter[A005891(n), A294937(#)]`
-/

namespace A382696.P10246768048634244094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294937 (f1 j).toNat = 1) n)

end

end A382696.P10246768048634244094

/-! ## A382696.P6410466739302557984

`filter[A087099(2*n+1), A294937(#)]`
-/

namespace A382696.P6410466739302557984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087099 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294937 (f1 j).toNat = 1) n)

end

end A382696.P6410466739302557984

/-! ## A382696.P1386293281291315327

`filter[A111712(2*n+1), A294937(#)]`
-/

namespace A382696.P1386293281291315327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111712 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294937 (f1 j).toNat = 1) n)

end

end A382696.P1386293281291315327

/-!
# A382699: First member of the least set of 4 consecutive primes such that the sum of each pair of consecutive primes in this set is a multiple of n.

The programs for A382699, there is no canonical definition to state claims against.
-/

/-! ## A382699.P13005919504709911571

`A133261(a(n-1))` with `a(0)=2, a(1)=3, a(2)=5`
-/

namespace A382699.P13005919504709911571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 5] fun n a =>
  A133261 (a (n - 1)).toNat

end

end A382699.P13005919504709911571

