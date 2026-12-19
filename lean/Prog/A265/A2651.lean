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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A265100: a(n) = 9*A005836(n) + 5, n >= 1.

The programs for A265100, the canonical program `A265100.P11859098700391126980` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265100 has offset 1).

The definition of A265100 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*A005836(n+1)+5` (program `A265100.P11859098700391126980`, by `A265100.P11859098700391126980.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A265100.P11859098700391126980

`9*A005836(n+1)+5`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A265100

/-- `9*A005836(n+1)+5` -/
def P11859098700391126980.Spec : Prop :=
  ∀ n, P11859098700391126980.a n = A265100 (n + 1)

theorem P11859098700391126980.correct : P11859098700391126980.Spec := by
  intro n
  simp only [A265100, Nat.add_sub_cancel]

end A265100

/-! ## A265100.P5887618142313556871

`A265104(n+1)-A085296(n+1)`
-/

namespace A265100.P5887618142313556871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265104 (n + 1) - A085296 (n + 1)

end

end A265100.P5887618142313556871

namespace A265100

/-- `A265104(n+1)-A085296(n+1)` -/
def P5887618142313556871.Spec : Prop :=
  ∀ n, P5887618142313556871.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P9439113043945874760

`3*∑[3*a(∑[n]%n)-3]-1` with `a(0)=2`
-/

namespace A265100.P9439113043945874760
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  3 * f1 ((∑ j ∈ Finset.range (n + 1), f2 j) % n) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A265100.P9439113043945874760

namespace A265100

/-- `3*∑[3*a(∑[n]%n)-3]-1` -/
def P9439113043945874760.Spec : Prop :=
  ∀ n, P9439113043945874760.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P8548222313000944646

`∑[3*a(floor(n/2))-a(n-1)]` with `a(0)=5, a(1)=9`
-/

namespace A265100.P8548222313000944646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 9] fun n f1 =>
  3 * f1 ⌊(n : ℚ) / 2⌋.toNat - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265100.P8548222313000944646

namespace A265100

/-- `∑[3*a(floor(n/2))-a(n-1)]` -/
def P8548222313000944646.Spec : Prop :=
  ∀ n, P8548222313000944646.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P13272085837069752117

`a(n-1)+a(and(n, -n)-1)+4` with `a(0)=5`
-/

namespace A265100.P13272085837069752117
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + a (Int.land (n : ℤ) (-(n : ℤ)) - 1).toNat + 4

end

end A265100.P13272085837069752117

namespace A265100

/-- `a(n-1)+a(and(n, -n)-1)+4` -/
def P13272085837069752117.Spec : Prop :=
  ∀ n, (P13272085837069752117.a n : ℤ) = A265100 (n + 1)

end A265100

/-! ## A265100.P5088809154992883084

`9*(∑[and(n, -n)^log2(3)]+n)/2+5`
-/

namespace A265100.P5088809154992883084
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-(n : ℤ)) : ℝ) ^ (Real.logb 2 (3 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  9 * ((∑ j ∈ Finset.range (n + 1), f1 j + (n : ℝ)) / 2) + 5

end

end A265100.P5088809154992883084

namespace A265100

/-- `9*(∑[and(n, -n)^log2(3)]+n)/2+5` -/
def P5088809154992883084.Spec : Prop :=
  ∀ n, P5088809154992883084.a n = (A265100 (n + 1) : ℝ)

end A265100

/-! ## A265100.P13244958224752695247

`record[-(a(n-2)+a(xor(n, n-2)/2))]` with `a(0)=5, a(1)=3`
-/

namespace A265100.P13244958224752695247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 3] fun n f1 =>
  -(f1 (n - 2) + f1 (SequenceMachineLib.roundAway ((Int.xor (n : ℤ) ((n : ℤ) - 2) : ℚ) / 2)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265100.P13244958224752695247

namespace A265100

/-- `record[-(a(n-2)+a(xor(n, n-2)/2))]` -/
def P13244958224752695247.Spec : Prop :=
  ∀ n, P13244958224752695247.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P9183923161740673306

`2-3*(1-record[3-(a(n-2)+a(xor(n, n-2)/2))])` with `a(0)=2, a(1)=2`
-/

namespace A265100.P9183923161740673306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  3 - (f1 (n - 2) + f1 (SequenceMachineLib.roundAway ((Int.xor (n : ℤ) ((n : ℤ) - 2) : ℚ) / 2)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - 3 * (1 - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A265100.P9183923161740673306

namespace A265100

/-- `2-3*(1-record[3-(a(n-2)+a(xor(n, n-2)/2))])` -/
def P9183923161740673306.Spec : Prop :=
  ∀ n, P9183923161740673306.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P14959793064398541795

`A356426(n+1)+A356426(n+1)+A191107(n+1)`
-/

namespace A265100.P14959793064398541795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356426 (n + 1) + (A356426 (n + 1) + A191107 (n + 1))

end

end A265100.P14959793064398541795

namespace A265100

/-- `A356426(n+1)+A356426(n+1)+A191107(n+1)` -/
def P14959793064398541795.Spec : Prop :=
  ∀ n, P14959793064398541795.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P17880277637425726111

`A356426(2*(n+1))`
-/

namespace A265100.P17880277637425726111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356426 (2 * (n + 1))

end

end A265100.P17880277637425726111

namespace A265100

/-- `A356426(2*(n+1))` -/
def P17880277637425726111.Spec : Prop :=
  ∀ n, P17880277637425726111.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P7903410515566140227

`A089118(Δ[n²])+3`
-/

namespace A265100.P7903410515566140227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089118 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 3

end

end A265100.P7903410515566140227

namespace A265100

/-- `A089118(Δ[n²])+3` -/
def P7903410515566140227.Spec : Prop :=
  ∀ n, P7903410515566140227.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P473478132239680939

`A356426(Δ[n²])+3`
-/

namespace A265100.P473478132239680939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356426 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 3

end

end A265100.P473478132239680939

namespace A265100

/-- `A356426(Δ[n²])+3` -/
def P473478132239680939.Spec : Prop :=
  ∀ n, P473478132239680939.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P175021495420108452

`A191107(2*(n+1))+1`
-/

namespace A265100.P175021495420108452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191107 (2 * (n + 1)) + 1

end

end A265100.P175021495420108452

namespace A265100

/-- `A191107(2*(n+1))+1` -/
def P175021495420108452.Spec : Prop :=
  ∀ n, P175021495420108452.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P10077223681595452486

`A081601(2*(n+1))+2`
-/

namespace A265100.P10077223681595452486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081601 (2 * (n + 1)) + 2

end

end A265100.P10077223681595452486

namespace A265100

/-- `A081601(2*(n+1))+2` -/
def P10077223681595452486.Spec : Prop :=
  ∀ n, P10077223681595452486.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P14982649256366001335

`A074939(2*n+1)+A001285(n)`
-/

namespace A265100.P14982649256366001335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074939 (2 * n + 1) + A001285 n

end

end A265100.P14982649256366001335

namespace A265100

/-- `A074939(2*n+1)+A001285(n)` -/
def P14982649256366001335.Spec : Prop :=
  ∀ n, P14982649256366001335.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P5685188475920296960

`A033159(2*(n+1))+A005823(2*(n+1))`
-/

namespace A265100.P5685188475920296960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033159 (2 * (n + 1)) + A005823 (2 * (n + 1))

end

end A265100.P5685188475920296960

namespace A265100

/-- `A033159(2*(n+1))+A005823(2*(n+1))` -/
def P5685188475920296960.Spec : Prop :=
  ∀ n, P5685188475920296960.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P10017803674807592064

`A055247(2*(n+1))+A004793(2*(n+1))`
-/

namespace A265100.P10017803674807592064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055247 (2 * (n + 1)) + A004793 (2 * (n + 1))

end

end A265100.P10017803674807592064

namespace A265100

/-- `A055247(2*(n+1))+A004793(2*(n+1))` -/
def P10017803674807592064.Spec : Prop :=
  ∀ n, P10017803674807592064.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P5638027910344171271

`A074938(2*n+1)+A001285(2*n+1)`
-/

namespace A265100.P5638027910344171271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074938 (2 * n + 1) + A001285 (2 * n + 1)

end

end A265100.P5638027910344171271

namespace A265100

/-- `A074938(2*n+1)+A001285(2*n+1)` -/
def P5638027910344171271.Spec : Prop :=
  ∀ n, P5638027910344171271.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P5014858950472180025

`A191106(2*(n+1))+A003278(2*(n+1))`
-/

namespace A265100.P5014858950472180025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191106 (2 * (n + 1)) + A003278 (2 * (n + 1))

end

end A265100.P5014858950472180025

namespace A265100

/-- `A191106(2*(n+1))+A003278(2*(n+1))` -/
def P5014858950472180025.Spec : Prop :=
  ∀ n, P5014858950472180025.a n = A265100 (n + 1)

end A265100

/-! ## A265100.P13949970441474783760

`A191106(2*n+1)+A033164(2*n+1)`
-/

namespace A265100.P13949970441474783760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191106 (2 * n + 1) + A033164 (2 * n + 1)

end

end A265100.P13949970441474783760

namespace A265100

/-- `A191106(2*n+1)+A033164(2*n+1)` -/
def P13949970441474783760.Spec : Prop :=
  ∀ n, P13949970441474783760.a n = A265100 (n + 1)

end A265100

/-!
# A265101: a(n) = binomial(6*n + 5, 3*n + 1)/(6*n + 5).

The programs for A265101, the canonical program `A265101.P13614095626522329701` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265101 has offset 0).

The definition of A265101 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A265101.P13614095626522329701

`C(6*n+5, 3*n+1)/(6*n+5)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A265101

/-- `C(6*n+5, 3*n+1)/(6*n+5)` -/
def P13614095626522329701.Spec : Prop :=
  ∀ n, P13614095626522329701.a n = (A265101 n : ℚ)

end A265101

/-! ## A265101.P16953204899751885184

`A050181(1+3*n)`
-/

namespace A265101.P16953204899751885184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050181 (1 + 3 * n)

end

end A265101.P16953204899751885184

namespace A265101

/-- `A050181(1+3*n)` -/
def P16953204899751885184.Spec : Prop :=
  ∀ n, P16953204899751885184.a n = A265101 n

end A265101

/-! ## A265101.P17969776727289471126

`A003441(2+3*n)`
-/

namespace A265101.P17969776727289471126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003441 (2 + 3 * n)

end

end A265101.P17969776727289471126

namespace A265101

/-- `A003441(2+3*n)` -/
def P17969776727289471126.Spec : Prop :=
  ∀ n, P17969776727289471126.a n = A265101 n

end A265101

/-! ## A265101.P11867041429541615931

`A000245(3*n+2)/3`
-/

namespace A265101.P11867041429541615931
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000245 (3 * n + 2) : ℚ) / 3

end

end A265101.P11867041429541615931

namespace A265101

/-- `A000245(3*n+2)/3` -/
def P11867041429541615931.Spec : Prop :=
  ∀ n, P11867041429541615931.a n = (A265101 n : ℚ)

end A265101

/-! ## A265101.P7003198482520735483

`A071724(3*n+2)/3`
-/

namespace A265101.P7003198482520735483
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071724 (3 * n + 2) : ℚ) / 3

end

end A265101.P7003198482520735483

namespace A265101

/-- `A071724(3*n+2)/3` -/
def P7003198482520735483.Spec : Prop :=
  ∀ n, P7003198482520735483.a n = (A265101 n : ℚ)

end A265101

/-! ## A265101.P9032429999942153179

`(A089848(3*n+4)-A089847(3*(n+1)))/2`
-/

namespace A265101.P9032429999942153179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A089848 (3 * n + 4) - A089847 (3 * (n + 1)) : ℚ) / 2

end

end A265101.P9032429999942153179

namespace A265101

/-- `(A089848(3*n+4)-A089847(3*(n+1)))/2` -/
def P9032429999942153179.Spec : Prop :=
  ∀ n, P9032429999942153179.a n = (A265101 n : ℚ)

end A265101

/-! ## A265101.P15599868340533802004

`A037955(A016969(n))/A016969(n)`
-/

namespace A265101.P15599868340533802004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037955 (A016969 n).toNat : ℚ) / (A016969 n : ℚ)

end

end A265101.P15599868340533802004

namespace A265101

/-- `A037955(A016969(n))/A016969(n)` -/
def P15599868340533802004.Spec : Prop :=
  ∀ n, P15599868340533802004.a n = (A265101 n : ℚ)

end A265101

/-!
# A265102: a(n) = binomial(8*n + 6, 4*n + 1)/(8*n + 6).

The programs for A265102, the canonical program `A265102.P3362395254749120905` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265102 has offset 0).

The definition of A265102 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A265102.P3362395254749120905

`C(8*n+6, 4*n+1)/(8*n+6)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A265102

/-- `C(8*n+6, 4*n+1)/(8*n+6)` -/
def P3362395254749120905.Spec : Prop :=
  ∀ n, P3362395254749120905.a n = (A265102 n : ℚ)

end A265102

/-! ## A265102.P641292262697741663

`A003444(4*(1+n))`
-/

namespace A265102.P641292262697741663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003444 (4 * (1 + n))

end

end A265102.P641292262697741663

namespace A265102

/-- `A003444(4*(1+n))` -/
def P641292262697741663.Spec : Prop :=
  ∀ n, P641292262697741663.a n = A265102 n

end A265102

/-! ## A265102.P16628306276308197866

`A050182(4*n+1)`
-/

namespace A265102.P16628306276308197866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050182 (4 * n + 1)

end

end A265102.P16628306276308197866

namespace A265102

/-- `A050182(4*n+1)` -/
def P16628306276308197866.Spec : Prop :=
  ∀ n, P16628306276308197866.a n = A265102 n

end A265102

/-! ## A265102.P5114000325122504140

`A000913(4*n+2)`
-/

namespace A265102.P5114000325122504140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000913 (4 * n + 2)

end

end A265102.P5114000325122504140

namespace A265102

/-- `A000913(4*n+2)` -/
def P5114000325122504140.Spec : Prop :=
  ∀ n, P5114000325122504140.a n = A265102 n

end A265102

/-! ## A265102.P9004718765357484515

`A006078(4*n+3)`
-/

namespace A265102.P9004718765357484515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006078 (4 * n + 3)

end

end A265102.P9004718765357484515

namespace A265102

/-- `A006078(4*n+3)` -/
def P9004718765357484515.Spec : Prop :=
  ∀ n, P9004718765357484515.a n = A265102 n

end A265102

/-!
# A265103: a(n) = binomial(10*n + 7, 5*n + 1)/(10*n + 7).

The programs for A265103, there is no canonical definition to state claims against.
-/

/-! ## A265103.P8214815874052939915

`A050183(4*n+n+1)`
-/

namespace A265103.P8214815874052939915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050183 (4 * n + (n + 1))

end

end A265103.P8214815874052939915

/-! ## A265103.P1421414799894363397

`A306444(A000096(n+4)+6)`
-/

namespace A265103.P1421414799894363397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306444 (A000096 (n + 4) + 6).toNat

end

end A265103.P1421414799894363397

/-!
# A265104: a(n) = A265100(n+1) - 6, n >= 1.

The programs for A265104, the canonical program `A265104.P5308251035994619113` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265104 has offset 1).

The definition of A265104 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A265100(n+2)-6` (program `A265104.P5308251035994619113`, by `A265104.P5308251035994619113.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A265104.P5308251035994619113

`A265100(n+2)-6`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A265104

/-- `A265100(n+2)-6` -/
def P5308251035994619113.Spec : Prop :=
  ∀ n, P5308251035994619113.a n = A265104 (n + 1)

theorem P5308251035994619113.correct : P5308251035994619113.Spec := by
  intro n
  simp only [A265104, Nat.add_sub_cancel]

end A265104

/-! ## A265104.P10993590679157659846

`∑[3*Δ[3*a(floor(n/2))+n]+6]-1` with `a(0)=0`
-/

namespace A265104.P10993590679157659846
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  3 * f2 ⌊(n : ℚ) / 2⌋.toNat + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A265104.P10993590679157659846

namespace A265104

/-- `∑[3*Δ[3*a(floor(n/2))+n]+6]-1` -/
def P10993590679157659846.Spec : Prop :=
  ∀ n, P10993590679157659846.a n = A265104 (n + 1)

end A265104

/-! ## A265104.P14832608074164837161

`A089118(2*(n+1))`
-/

namespace A265104.P14832608074164837161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089118 (2 * (n + 1))

end

end A265104.P14832608074164837161

namespace A265104

/-- `A089118(2*(n+1))` -/
def P14832608074164837161.Spec : Prop :=
  ∀ n, P14832608074164837161.a n = A265104 (n + 1)

end A265104

/-! ## A265104.P12256236819883699285

`A356447(3*(n+1))`
-/

namespace A265104.P12256236819883699285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356447 (3 * (n + 1))

end

end A265104.P12256236819883699285

namespace A265104

/-- `A356447(3*(n+1))` -/
def P12256236819883699285.Spec : Prop :=
  ∀ n, P12256236819883699285.a n = A265104 (n + 1)

end A265104

/-! ## A265104.P1082551411931893320

`A370662(6*(n+1))`
-/

namespace A265104.P1082551411931893320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370662 (6 * (n + 1))

end

end A265104.P1082551411931893320

namespace A265104

/-- `A370662(6*(n+1))` -/
def P1082551411931893320.Spec : Prop :=
  ∀ n, P1082551411931893320.a n = A265104 (n + 1)

end A265104

/-!
# A265105: Triangle T(n,k) of coefficients of q^k in LB_n(12/3), set partitions that avoid 12/3 with lb=k. Related to a restricted divisor function.

The programs for A265105, there is no canonical definition to state claims against.
-/

/-! ## A265105.P15142821260642842058

`A097806(A057728(A186988(n+1)))+A035614(n)`
-/

namespace A265105.P15142821260642842058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097806 (A057728 (A186988 (n + 1)).toNat).toNat + A035614 n

end

end A265105.P15142821260642842058

/-! ## A265105.P11820340713387275274

`A035612(n+1)-A235145(A023607(n))`
-/

namespace A265105.P11820340713387275274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035612 (n + 1) - A235145 (A023607 n).toNat

end

end A265105.P11820340713387275274

/-! ## A265105.P914672650750750618

`A035612(n+1)-A055641(A214938(n))`
-/

namespace A265105.P914672650750750618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035612 (n + 1) - A055641 (A214938 n).toNat

end

end A265105.P914672650750750618

/-! ## A265105.P1385897477665462487

`A035612(n+1)-A102683(A287381(n))`
-/

namespace A265105.P1385897477665462487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035612 (n + 1) - A102683 (A287381 n).toNat

end

end A265105.P1385897477665462487

/-! ## A265105.P13594554861927771397

`A261092(A002574(n+4))+A035614(n)`
-/

namespace A265105.P13594554861927771397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261092 (A002574 (n + 4)).toNat + A035614 n

end

end A265105.P13594554861927771397

/-!
# A265106: Expansion of (x^5-x^4-2*x^3+x^2-x)/(-x^4+x^3-2*x^2+3*x-1).

The programs for A265106, the canonical program `A265106.P3356295856995462225` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265106 has offset 0).

The definition of A265106 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-x^2+2x^3+x^4-x^5)/(1-3x+2x^2-x^3+x^4))` (program `A265106.P3356295856995462225`, by `A265106.P3356295856995462225.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A265106.P3356295856995462225

`ogf((x-x^2+2x^3+x^4-x^5)/(1-3x+2x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A265106

/-- `ogf((x-x^2+2x^3+x^4-x^5)/(1-3x+2x^2-x^3+x^4))` -/
def P3356295856995462225.Spec : Prop :=
  ∀ n, P3356295856995462225.a n = A265106 n

theorem P3356295856995462225.correct : P3356295856995462225.Spec := by
  intro n
  simp only [A265106]

end A265106

/-! ## A265106.P14345330640873408604

`2*a(n-1)+a(n-3)+2` with `a(0)=0, a(1)=1, a(2)=2, a(3)=6, a(4)=16`
-/

namespace A265106.P14345330640873408604
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 6, 16] fun n a =>
  2 * a (n - 1) + a (n - 3) + 2

end

end A265106.P14345330640873408604

namespace A265106

/-- `2*a(n-1)+a(n-3)+2` -/
def P14345330640873408604.Spec : Prop :=
  ∀ n, (P14345330640873408604.a n : ℤ) = A265106 n

/-- Found by the tactic `generating_function`. -/
theorem P14345330640873408604.correct : P14345330640873408604.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A265106, Nat.add_sub_cancel, A265106.P14345330640873408604.a, A265106.P3356295856995462225.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A265106

/-! ## A265106.P6572901352791107424

`A279211(A110052(n))`
-/

namespace A265106.P6572901352791107424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279211 (A110052 n).toNat

end

end A265106.P6572901352791107424

namespace A265106

/-- `A279211(A110052(n))` -/
def P6572901352791107424.Spec : Prop :=
  ∀ n, P6572901352791107424.a n = A265106 n

end A265106

/-! ## A265106.P7141197629324003732

`A033183(Δ[n²]*A308580(n))`
-/

namespace A265106.P7141197629324003732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A308580 n).toNat

end

end A265106.P7141197629324003732

namespace A265106

/-- `A033183(Δ[n²]*A308580(n))` -/
def P7141197629324003732.Spec : Prop :=
  ∀ n, P7141197629324003732.a n = A265106 n

end A265106

/-!
# A265107: Expansion of (2*x^4+x^3+x)/(-x^2-2*x+1).

The programs for A265107, the canonical program `A265107.P13550044395211179461` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265107 has offset 0).

The definition of A265107 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+x^3+2x^4)/(1-2x-x^2))` (program `A265107.P13550044395211179461`, by `A265107.P13550044395211179461.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A265107.P13550044395211179461

`ogf((x+x^3+2x^4)/(1-2x-x^2))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A265107

/-- `ogf((x+x^3+2x^4)/(1-2x-x^2))` -/
def P13550044395211179461.Spec : Prop :=
  ∀ n, P13550044395211179461.a n = A265107 n

theorem P13550044395211179461.correct : P13550044395211179461.Spec := by
  intro n
  simp only [A265107]

end A265107

/-! ## A265107.P11128251971785169295

`2*a(n-1)+a(n-2)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=6, a(4)=16`
-/

namespace A265107.P11128251971785169295
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 6, 16] fun n a =>
  2 * a (n - 1) + a (n - 2)

end

end A265107.P11128251971785169295

namespace A265107

/-- `2*a(n-1)+a(n-2)` -/
def P11128251971785169295.Spec : Prop :=
  ∀ n, (P11128251971785169295.a n : ℤ) = A265107 n

/-- Found by the tactic `generating_function`. -/
theorem P11128251971785169295.correct : P11128251971785169295.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A265107, Nat.add_sub_cancel, A265107.P11128251971785169295.a, A265107.P13550044395211179461.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A265107

/-! ## A265107.P18145818905022686579

`(A078343(n+2)%A000051(2*n))%A078343(n)`
-/

namespace A265107.P18145818905022686579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A078343 (n + 2)) (A000051 (2 * n))) (A078343 n)

end

end A265107.P18145818905022686579

namespace A265107

/-- `(A078343(n+2)%A000051(2*n))%A078343(n)` -/
def P18145818905022686579.Spec : Prop :=
  ∀ n, P18145818905022686579.a n = A265107 n

end A265107

/-! ## A265107.P2779805946244090761

`ceil(A210695(n)/A052937(n))`
-/

namespace A265107.P2779805946244090761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A210695 n : ℚ) / (A052937 n : ℚ)⌉

end

end A265107.P2779805946244090761

namespace A265107

/-- `ceil(A210695(n)/A052937(n))` -/
def P2779805946244090761.Spec : Prop :=
  ∀ n, P2779805946244090761.a n = A265107 n

end A265107

/-! ## A265107.P10821646468484150854

`round(A210695(n)/∑[A001333(n)])`
-/

namespace A265107.P10821646468484150854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A210695 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ))

end

end A265107.P10821646468484150854

namespace A265107

/-- `round(A210695(n)/∑[A001333(n)])` -/
def P10821646468484150854.Spec : Prop :=
  ∀ n, P10821646468484150854.a n = A265107 n

end A265107

/-! ## A265107.P3888225451871771793

`round(A006451(2*n)/A052937(n+1))`
-/

namespace A265107.P3888225451871771793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A006451 (2 * n) : ℚ) / (A052937 (n + 1) : ℚ))

end

end A265107.P3888225451871771793

namespace A265107

/-- `round(A006451(2*n)/A052937(n+1))` -/
def P3888225451871771793.Spec : Prop :=
  ∀ n, P3888225451871771793.a n = A265107 n

end A265107

/-! ## A265107.P10112198190701766013

`A078343(A293754(n+1))%A078343(n)`
-/

namespace A265107.P10112198190701766013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A078343 (A293754 (n + 1)).toNat) (A078343 n)

end

end A265107.P10112198190701766013

namespace A265107

/-- `A078343(A293754(n+1))%A078343(n)` -/
def P10112198190701766013.Spec : Prop :=
  ∀ n, P10112198190701766013.a n = A265107 n

end A265107

/-!
# A265108: The number of n-digit numbers in A264847 (pluritriangular numbers).

The programs for A265108, there is no canonical definition to state claims against.
-/

/-! ## A265108.P11991730312296883128

`A123064(a(n-1)+n)` with `a(0)=0, a(1)=4`
-/

namespace A265108.P11991730312296883128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4] fun n a =>
  A123064 (a (n - 1) + (n : ℤ)).toNat

end

end A265108.P11991730312296883128

/-! ## A265108.P11728387308329017575

`A121855(∑[A323770(n)])`
-/

namespace A265108.P11728387308329017575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323770 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121855 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A265108.P11728387308329017575

/-!
# A265110: Partial row products of table A027746, prime factors with repetition.

The programs for A265110, there is no canonical definition to state claims against.
-/

/-! ## A265110.P16564182376074328641

`A027749(∑[A088806(n+1)!])`
-/

namespace A265110.P16564182376074328641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A088806 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027749 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A265110.P16564182376074328641

/-! ## A265110.P5948188996453712895

`A285904(n+1)-A353472(A001333(n))`
-/

namespace A265110.P5948188996453712895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285904 (n + 1) - A353472 (A001333 n).toNat

end

end A265110.P5948188996453712895

/-! ## A265110.P16894550594595407307

`A285904(n+1)-A285963(A285913(n))`
-/

namespace A265110.P16894550594595407307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285904 (n + 1) - A285963 (A285913 n).toNat

end

end A265110.P16894550594595407307

/-! ## A265110.P18364029366088634789

`A134021(A003016(2*(n+1))*A383385(3*n+4))`
-/

namespace A265110.P18364029366088634789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134021 (A003016 (2 * (n + 1)) * A383385 (3 * n + 4)).toNat

end

end A265110.P18364029366088634789

/-!
# A265111: A rearrangement of the terms of A027746 (seen as flat list) such that adjacent terms are distinct.

The programs for A265111, there is no canonical definition to state claims against.
-/

/-! ## A265111.P14072871925198731152

`ratio[A265125(A123108(2*n))]`
-/

namespace A265111.P14072871925198731152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265125 (A123108 (2 * n)).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A265111.P14072871925198731152

/-! ## A265111.P9944605958100856991

`ratio[A265125(A000267(A002620(n)))]`
-/

namespace A265111.P9944605958100856991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265125 (A000267 (A002620 n).toNat).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A265111.P9944605958100856991

/-! ## A265111.P2727902427287286290

`A265125(n+1)/A265125(A028310(n))`
-/

namespace A265111.P2727902427287286290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A265125 (n + 1) : ℚ) / (A265125 (A028310 n).toNat : ℚ)

end

end A265111.P2727902427287286290

/-! ## A265111.P8628633234519638239

`ratio[A265125(A007318(A000124(n)))]`
-/

namespace A265111.P8628633234519638239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265125 (A007318 (A000124 n).toNat).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A265111.P8628633234519638239

/-! ## A265111.P14435080146996611573

`ratio[A265125(A004736(A133263(n)))]`
-/

namespace A265111.P14435080146996611573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265125 (A004736 (A133263 n).toNat).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A265111.P14435080146996611573

/-!
# A265112: a(n) = A023360(A000040(n)): number of compositions of prime(n) into prime parts.

The programs for A265112, there is no canonical definition to state claims against.
-/

/-! ## A265112.P13905649216207196640

`A023360(A000040(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A265112.P13905649216207196640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023360 (A000040 (n + 1)).toNat

end

end A265112.P13905649216207196640

/-! ## A265112.P7189148835733658858

`A023360(p?[xor(1, n)])`
-/

namespace A265112.P7189148835733658858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023360 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A265112.P7189148835733658858

/-! ## A265112.P13911307628217068607

`A301333(A006005(n+1))`
-/

namespace A265112.P13911307628217068607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301333 (A006005 (n + 1)).toNat

end

end A265112.P13911307628217068607

/-! ## A265112.P2469587268812881845

`A301331(A038614(n+1))`
-/

namespace A265112.P2469587268812881845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301331 (A038614 (n + 1)).toNat

end

end A265112.P2469587268812881845

/-!
# A265113: Primes p such that p and p^2 have the same number of 1's in their binary representations.

The programs for A265113, the canonical program `A265113.P13699448009274336171` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265113 has offset 1).

The definition of A265113 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 585 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A265113.P3816625524485758320

`∩[A077436(n+1), A236514(n+1)]`
-/

namespace A265113.P3816625524485758320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P3816625524485758320

namespace A265113

/-- `∩[A077436(n+1), A236514(n+1)]` -/
def P3816625524485758320.Spec : Prop :=
  ∀ n, (P3816625524485758320.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P13699448009274336171

`p?[A077436(n+1)]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A265113

/-- `p?[A077436(n+1)]` -/
def P13699448009274336171.Spec : Prop :=
  ∀ n, P13699448009274336171.a n = A265113 (n + 1)

theorem P13699448009274336171.correct : P13699448009274336171.Spec := by
  intro n
  simp only [A265113, Nat.add_sub_cancel]

end A265113

/-! ## A265113.P1886553487270176699

`p?[A261586(n+1)+A000007(n)]`
-/

namespace A265113.P1886553487270176699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261586 (n + 1) + A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A265113.P1886553487270176699

namespace A265113

/-- `p?[A261586(n+1)+A000007(n)]` -/
def P1886553487270176699.Spec : Prop :=
  ∀ n, P1886553487270176699.a n = A265113 (n + 1)

end A265113

/-! ## A265113.P13404377980075609803

`p?[A261586(n+1)+A036987(2*n)]`
-/

namespace A265113.P13404377980075609803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261586 (n + 1) + A036987 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A265113.P13404377980075609803

namespace A265113

/-- `p?[A261586(n+1)+A036987(2*n)]` -/
def P13404377980075609803.Spec : Prop :=
  ∀ n, P13404377980075609803.a n = A265113 (n + 1)

end A265113

/-! ## A265113.P875696385799507731

`p?[A000034(A002202(n+1))*A261586(n+1)]`
-/

namespace A265113.P875696385799507731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A002202 (n + 1)).toNat * A261586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A265113.P875696385799507731

namespace A265113

/-- `p?[A000034(A002202(n+1))*A261586(n+1)]` -/
def P875696385799507731.Spec : Prop :=
  ∀ n, P875696385799507731.a n = A265113 (n + 1)

end A265113

/-! ## A265113.P6188123293450712567

`∩[A077436(n+1), A095316(n+1)]`
-/

namespace A265113.P6188123293450712567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095316 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P6188123293450712567

namespace A265113

/-- `∩[A077436(n+1), A095316(n+1)]` -/
def P6188123293450712567.Spec : Prop :=
  ∀ n, (P6188123293450712567.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P13623183963216373330

`∩[A077436(n+1), A095320(n+1)]`
-/

namespace A265113.P13623183963216373330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095320 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P13623183963216373330

namespace A265113

/-- `∩[A077436(n+1), A095320(n+1)]` -/
def P13623183963216373330.Spec : Prop :=
  ∀ n, (P13623183963216373330.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P3897997147190614336

`∩[A077436(n+1), A216884(n+1)]`
-/

namespace A265113.P3897997147190614336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216884 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P3897997147190614336

namespace A265113

/-- `∩[A077436(n+1), A216884(n+1)]` -/
def P3897997147190614336.Spec : Prop :=
  ∀ n, (P3897997147190614336.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P5529951803957395000

`∩[A000040(n+1), A077436(n+1)]`
-/

namespace A265113.P5529951803957395000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P5529951803957395000

namespace A265113

/-- `∩[A000040(n+1), A077436(n+1)]` -/
def P5529951803957395000.Spec : Prop :=
  ∀ n, (P5529951803957395000.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P86387886210888938

`∩[A045319(n+1), A077436(n+1)]`
-/

namespace A265113.P86387886210888938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P86387886210888938

namespace A265113

/-- `∩[A045319(n+1), A077436(n+1)]` -/
def P86387886210888938.Spec : Prop :=
  ∀ n, (P86387886210888938.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P18294434286069885671

`∩[A070159(n+1), A077436(n+1)]`
-/

namespace A265113.P18294434286069885671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P18294434286069885671

namespace A265113

/-- `∩[A070159(n+1), A077436(n+1)]` -/
def P18294434286069885671.Spec : Prop :=
  ∀ n, (P18294434286069885671.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P14551447385306368644

`∩[A077436(n+1), A106118(n+1)]`
-/

namespace A265113.P14551447385306368644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106118 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P14551447385306368644

namespace A265113

/-- `∩[A077436(n+1), A106118(n+1)]` -/
def P14551447385306368644.Spec : Prop :=
  ∀ n, (P14551447385306368644.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P8231376160742760238

`∩[A077436(n+1), A132630(n+1)]`
-/

namespace A265113.P8231376160742760238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132630 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P8231376160742760238

namespace A265113

/-- `∩[A077436(n+1), A132630(n+1)]` -/
def P8231376160742760238.Spec : Prop :=
  ∀ n, (P8231376160742760238.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P13214780366963049041

`∩[A077436(n+1), A136327(n+1)]`
-/

namespace A265113.P13214780366963049041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136327 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P13214780366963049041

namespace A265113

/-- `∩[A077436(n+1), A136327(n+1)]` -/
def P13214780366963049041.Spec : Prop :=
  ∀ n, (P13214780366963049041.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P14643152479156532409

`∩[A077436(n+1), A189710(n+1)]`
-/

namespace A265113.P14643152479156532409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P14643152479156532409

namespace A265113

/-- `∩[A077436(n+1), A189710(n+1)]` -/
def P14643152479156532409.Spec : Prop :=
  ∀ n, (P14643152479156532409.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P440654892908406882

`∩[A077436(n+1), A197636(n+1)]`
-/

namespace A265113.P440654892908406882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P440654892908406882

namespace A265113

/-- `∩[A077436(n+1), A197636(n+1)]` -/
def P440654892908406882.Spec : Prop :=
  ∀ n, (P440654892908406882.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P7680804456397396500

`∩[A077436(n+1), A328232(n+1)]`
-/

namespace A265113.P7680804456397396500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328232 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P7680804456397396500

namespace A265113

/-- `∩[A077436(n+1), A328232(n+1)]` -/
def P7680804456397396500.Spec : Prop :=
  ∀ n, (P7680804456397396500.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P4742761725382053996

`filter[A077436(n+2), A010051(#)]`
-/

namespace A265113.P4742761725382053996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077436 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A265113.P4742761725382053996

namespace A265113

/-- `filter[A077436(n+2), A010051(#)]` -/
def P4742761725382053996.Spec : Prop :=
  ∀ n, P4742761725382053996.a n = A265113 (n + 1)

end A265113

/-! ## A265113.P11752374998007974630

`∩[A236514(n+1), A352084(n+1)]`
-/

namespace A265113.P11752374998007974630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236514 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A265113.P11752374998007974630

namespace A265113

/-- `∩[A236514(n+1), A352084(n+1)]` -/
def P11752374998007974630.Spec : Prop :=
  ∀ n, (P11752374998007974630.a n : ℤ) = A265113 (n + 1)

end A265113

/-! ## A265113.P3484784607440843601

`record[A006530(2*A261586(n+1))]`
-/

namespace A265113.P3484784607440843601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * A261586 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265113.P3484784607440843601

namespace A265113

/-- `record[A006530(2*A261586(n+1))]` -/
def P3484784607440843601.Spec : Prop :=
  ∀ n, P3484784607440843601.a n = A265113 (n + 1)

end A265113

/-!
# A265115: Number of nX3 arrays containing 3 copies of 0..n-1 with row sums equal, column sums equal and full-length antidiagonal sums equal to the short dimension sums.

The programs for A265115, there is no canonical definition to state claims against.
-/

/-! ## A265115.P363055062341087457

`and(∑[A323503(3*n)], A281663(n+1))`
-/

namespace A265115.P363055062341087457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323503 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (A281663 (n + 1))

end

end A265115.P363055062341087457

/-! ## A265115.P7057007865507671946

`A169661(n+1)²%A061807(3*n+1)`
-/

namespace A265115.P7057007865507671946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A169661 (n + 1) ^ 2) (A061807 (3 * n + 1))

end

end A265115.P7057007865507671946

/-! ## A265115.P6061676567643610774

`A077957(n)*A165412(A102376(n))`
-/

namespace A265115.P6061676567643610774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077957 n * A165412 (A102376 n).toNat

end

end A265115.P6061676567643610774

/-!
# A265116: Number of nX4 arrays of permutations of 4 copies of 0..n-1 with row sums equal, column sums equal and full-length antidiagonal sums equal to the short dimension sums.

The programs for A265116, there is no canonical definition to state claims against.
-/

/-! ## A265116.P9613247062567225295

`A265117(A141214(n+1))`
-/

namespace A265116.P9613247062567225295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265117 (A141214 (n + 1)).toNat

end

end A265116.P9613247062567225295

/-!
# A265117: T(n,k)=Number of nXk arrays containing k copies of 0..n-1 with row sums equal, column sums equal and full-length antidiagonal sums equal to the short dimension sums.

The programs for A265117, there is no canonical definition to state claims against.
-/

/-! ## A265117.P4647243930285969946

`A134724(A059300(n)*A370366(n))`
-/

namespace A265117.P4647243930285969946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134724 (A059300 n * A370366 n).toNat

end

end A265117.P4647243930285969946

/-! ## A265117.P12430619311101966578

`A337997(A121314(n)%A112684(n+1))`
-/

namespace A265117.P12430619311101966578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337997 (Int.tmod (A121314 n) (A112684 (n + 1))).toNat

end

end A265117.P12430619311101966578

/-! ## A265117.P17364899654443030404

`A326476(A326476(n)+A007920(4*n+1))`
-/

namespace A265117.P17364899654443030404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326476 (A326476 n + A007920 (4 * n + 1)).toNat

end

end A265117.P17364899654443030404

/-! ## A265117.P16812223581014043672

`and(A020651(A300208(n+1)), A265863(n+1))`
-/

namespace A265117.P16812223581014043672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020651 (A300208 (n + 1)).toNat) (A265863 (n + 1))

end

end A265117.P16812223581014043672

/-! ## A265117.P12443944555355723112

`lcm(A081718(n)^A328807(n+4), A328748(n))`
-/

namespace A265117.P12443944555355723112
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((A081718 n : ℚ) ^ (A328807 (n + 4) : ℤ))) (A328748 n)

end

end A265117.P12443944555355723112

/-!
# A265118: Number of 3Xn arrays containing n copies of 0..3-1 with row sums equal, column sums equal and full-length antidiagonal sums equal to the short dimension sums.

The programs for A265118, there is no canonical definition to state claims against.
-/

/-! ## A265118.P11589981342368714360

`A265117(∑[n+2]+4)`
-/

namespace A265118.P11589981342368714360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265117 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A265118.P11589981342368714360

/-!
# A265119: Number of 4Xn arrays containing n copies of 0..4-1 with row sums equal, column sums equal and full-length antidiagonal sums equal to the short dimension sums.

The programs for A265119, there is no canonical definition to state claims against.
-/

/-! ## A265119.P12325895402771493709

`A265117(A141214(n)+7)`
-/

namespace A265119.P12325895402771493709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265117 (A141214 n + 7).toNat

end

end A265119.P12325895402771493709

/-!
# A265120: Irregular array read by rows: Row n gives the number of elements in the multiplicative group mod n, (Z/nZ, *), that have order d for each divisor d of the exponent of the group.

The programs for A265120, there is no canonical definition to state claims against.
-/

/-! ## A265120.P14937960137564416712

`gcd(A001222(n+2), A278341(A334929(n+4)))`
-/

namespace A265120.P14937960137564416712
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 (n + 2)) (A278341 (A334929 (n + 4)).toNat)

end

end A265120.P14937960137564416712

/-! ## A265120.P6234760105791988127

`gcd(A153651(n+2), A237593(A209417(3*n+1)))`
-/

namespace A265120.P6234760105791988127
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A153651 (n + 2)) (A237593 (A209417 (3 * n + 1)).toNat)

end

end A265120.P6234760105791988127

/-!
# A265122: Binary representation of the n-th iteration of the "Rule 73" elementary cellular automaton starting with a single ON (black) cell.

The programs for A265122, there is no canonical definition to state claims against.
-/

/-! ## A265122.P12873496703914041512

`A007088(A265156(n))`
-/

namespace A265122.P12873496703914041512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A265156 n).toNat

end

end A265122.P12873496703914041512

/-! ## A265122.P6069817487061817305

`A185544(2*A265156(n))`
-/

namespace A265122.P6069817487061817305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A265156 n).toNat

end

end A265122.P6069817487061817305

/-!
# A265124: Integers n such that A002110(n) + A006450(n) is prime.

The programs for A265124, there is no canonical definition to state claims against.
-/

/-! ## A265124.P5525723894761099248

`∑[A250120(A324095(n+4))%A184399(n+1)]`
-/

namespace A265124.P5525723894761099248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A250120 (A324095 (n + 4)).toNat) (A184399 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265124.P5525723894761099248

/-! ## A265124.P4784755301489041163

`lt[A132634(A233583(n+1)), A008474(3*n+1)]`
-/

namespace A265124.P4784755301489041163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132634 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008474 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A265124.P4784755301489041163

/-! ## A265124.P5496076810167727117

`∑[floor(sqrt(A178688(3*(n+1))))]`
-/

namespace A265124.P5496076810167727117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A178688 (3 * (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265124.P5496076810167727117

/-! ## A265124.P17217770659813029697

`or(n+1, A121432(a(n-1))-1)` with `a(0)=1`
-/

namespace A265124.P17217770659813029697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (n + 1 : ℤ) (A121432 (a (n - 1)).toNat - 1)

end

end A265124.P17217770659813029697

/-! ## A265124.P7094113268508458210

`∑[A218452(A098577(n))]`
-/

namespace A265124.P7094113268508458210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218452 (A098577 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265124.P7094113268508458210

/-!
# A265125: Partial products of A265111.

The programs for A265125, there is no canonical definition to state claims against.
-/

/-! ## A265125.P12826881451545062015

`∏[A265111(n+1)]`
-/

namespace A265125.P12826881451545062015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265111 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A265125.P12826881451545062015

/-! ## A265125.P2372667844038795496

`a(n-1)*A265111(A000027(n+1))` with `a(0)=1`
-/

namespace A265125.P2372667844038795496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A265111 (A000027 (n + 1)).toNat

end

end A265125.P2372667844038795496

/-! ## A265125.P11444374351440447312

`a(n-1)*A265111(A008619(2*n))` with `a(0)=1`
-/

namespace A265125.P11444374351440447312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A265111 (A008619 (2 * n)).toNat

end

end A265125.P11444374351440447312

/-! ## A265125.P11991335672180294013

`∏[A265111(A008619(2*n))%A016945(n)]`
-/

namespace A265125.P11991335672180294013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A265111 (A008619 (2 * n)).toNat) (A016945 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A265125.P11991335672180294013

/-! ## A265125.P3305088870629663436

`∏[A020639(A260443(n)²)]`
-/

namespace A265125.P3305088870629663436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A260443 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A265125.P3305088870629663436

/-!
# A265127: a(n) = prime(n) * 2^n.

The programs for A265127, the canonical program `A265127.P15305230278930108679` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265127 has offset 1).

The definition of A265127 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)*2^(n+1)` (program `A265127.P15305230278930108679`, by `A265127.P15305230278930108679.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A265127.P10114735400883052266

`4*A239885(n+1)`
-/

namespace A265127.P10114735400883052266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A239885 (n + 1)

end

end A265127.P10114735400883052266

namespace A265127

/-- `4*A239885(n+1)` -/
def P10114735400883052266.Spec : Prop :=
  ∀ n, P10114735400883052266.a n = A265127 (n + 1)

end A265127

/-! ## A265127.P15305230278930108679

`A000040(n+1)*2^(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A265127

/-- `A000040(n+1)*2^(n+1)` -/
def P15305230278930108679.Spec : Prop :=
  ∀ n, P15305230278930108679.a n = A265127 (n + 1)

theorem P15305230278930108679.correct : P15305230278930108679.Spec := by
  intro n
  simp only [A265127, Nat.add_sub_cancel]

end A265127

/-! ## A265127.P15063015091902908517

`2^(n+1)*p?[comp[n²]]`
-/

namespace A265127.P15063015091902908517
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1) * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A265127.P15063015091902908517

namespace A265127

/-- `2^(n+1)*p?[comp[n²]]` -/
def P15063015091902908517.Spec : Prop :=
  ∀ n, (P15063015091902908517.a n : ℤ) = A265127 (n + 1)

end A265127

/-! ## A265127.P15757238075578314449

`2^(n+1)*record[∑{p}[n+2, #]]`
-/

namespace A265127.P15757238075578314449
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265127.P15757238075578314449

namespace A265127

/-- `2^(n+1)*record[∑{p}[n+2, #]]` -/
def P15757238075578314449.Spec : Prop :=
  ∀ n, (P15757238075578314449.a n : ℤ) = A265127 (n + 1)

end A265127

/-! ## A265127.P12976545662318647204

`2*A110295(n+1)`
-/

namespace A265127.P12976545662318647204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A110295 (n + 1)

end

end A265127.P12976545662318647204

namespace A265127

/-- `2*A110295(n+1)` -/
def P12976545662318647204.Spec : Prop :=
  ∀ n, P12976545662318647204.a n = A265127 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12976545662318647204.correct : P12976545662318647204.Spec := by
  intro n
  simp only [A265127, Nat.add_sub_cancel, A265127.P12976545662318647204.a, A265127.P15305230278930108679.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A110295, A110295.P17507591994782524109.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A265127

/-! ## A265127.P14179388166698257788

`2^n*A100484(n+1)`
-/

namespace A265127.P14179388166698257788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A100484 (n + 1)

end

end A265127.P14179388166698257788

namespace A265127

/-- `2^n*A100484(n+1)` -/
def P14179388166698257788.Spec : Prop :=
  ∀ n, P14179388166698257788.a n = A265127 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14179388166698257788.correct : P14179388166698257788.Spec := by
  intro n
  simp only [A265127, Nat.add_sub_cancel, A265127.P14179388166698257788.a, A265127.P15305230278930108679.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A265127

/-! ## A265127.P16920780337292837850

`2^n*A001747(n+2)`
-/

namespace A265127.P16920780337292837850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001747 (n + 2)

end

end A265127.P16920780337292837850

namespace A265127

/-- `2^n*A001747(n+2)` -/
def P16920780337292837850.Spec : Prop :=
  ∀ n, P16920780337292837850.a n = A265127 (n + 1)

end A265127

/-! ## A265127.P9235916425141313503

`∏[2*ratio[record[A020639(n+1)]]]`
-/

namespace A265127.P9235916425141313503
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((f2 (n + 1) : ℚ) / (f2 n : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A265127.P9235916425141313503

namespace A265127

/-- `∏[2*ratio[record[A020639(n+1)]]]` -/
def P9235916425141313503.Spec : Prop :=
  ∀ n, P9235916425141313503.a n = (A265127 (n + 1) : ℚ)

end A265127

/-! ## A265127.P2943241653272076819

`2^(n+1)*record[A006530(n+2)]`
-/

namespace A265127.P2943241653272076819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265127.P2943241653272076819

namespace A265127

/-- `2^(n+1)*record[A006530(n+2)]` -/
def P2943241653272076819.Spec : Prop :=
  ∀ n, P2943241653272076819.a n = A265127 (n + 1)

end A265127

/-! ## A265127.P9602637531828142861

`2^(n+1)*record[A020639(n+2)]`
-/

namespace A265127.P9602637531828142861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265127.P9602637531828142861

namespace A265127

/-- `2^(n+1)*record[A020639(n+2)]` -/
def P9602637531828142861.Spec : Prop :=
  ∀ n, P9602637531828142861.a n = A265127 (n + 1)

end A265127

/-! ## A265127.P7509636507931058346

`A011782(n)*A062876(n+1)`
-/

namespace A265127.P7509636507931058346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A062876 (n + 1)

end

end A265127.P7509636507931058346

namespace A265127

/-- `A011782(n)*A062876(n+1)` -/
def P7509636507931058346.Spec : Prop :=
  ∀ n, P7509636507931058346.a n = A265127 (n + 1)

end A265127

/-! ## A265127.P5488811370386044316

`lcm(A062876(n+1), A077552(n))`
-/

namespace A265127.P5488811370386044316
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A062876 (n + 1)) (A077552 n)

end

end A265127.P5488811370386044316

namespace A265127

/-- `lcm(A062876(n+1), A077552(n))` -/
def P5488811370386044316.Spec : Prop :=
  ∀ n, (P5488811370386044316.a n : ℤ) = A265127 (n + 1)

end A265127

/-! ## A265127.P8526767601700583297

`A000079(n+1)*A008578(n+2)`
-/

namespace A265127.P8526767601700583297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A008578 (n + 2)

end

end A265127.P8526767601700583297

namespace A265127

/-- `A000079(n+1)*A008578(n+2)` -/
def P8526767601700583297.Spec : Prop :=
  ∀ n, P8526767601700583297.a n = A265127 (n + 1)

end A265127

/-! ## A265127.P5293750871554833992

`A000079(n+1)*A158611(n+3)`
-/

namespace A265127.P5293750871554833992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A158611 (n + 3)

end

end A265127.P5293750871554833992

namespace A265127

/-- `A000079(n+1)*A158611(n+3)` -/
def P5293750871554833992.Spec : Prop :=
  ∀ n, P5293750871554833992.a n = A265127 (n + 1)

end A265127

/-! ## A265127.P692759817302452498

`lcm(A100484(n+1), A151821(n+1))`
-/

namespace A265127.P692759817302452498
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A100484 (n + 1)) (A151821 (n + 1))

end

end A265127.P692759817302452498

namespace A265127

/-- `lcm(A100484(n+1), A151821(n+1))` -/
def P692759817302452498.Spec : Prop :=
  ∀ n, (P692759817302452498.a n : ℤ) = A265127 (n + 1)

end A265127

/-! ## A265127.P5060291641884408682

`A000079(n)*A005843(A000040(n+1))`
-/

namespace A265127.P5060291641884408682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A005843 (A000040 (n + 1)).toNat

end

end A265127.P5060291641884408682

namespace A265127

/-- `A000079(n)*A005843(A000040(n+1))` -/
def P5060291641884408682.Spec : Prop :=
  ∀ n, P5060291641884408682.a n = A265127 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5060291641884408682.correct : P5060291641884408682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265127] [A265127.P5060291641884408682.a, A265127.P15305230278930108679.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000079, A000079.P10855139691139572931.a, A005843, A005843.P3167286115683555970.a]

end A265127

/-! ## A265127.P11305222441918463764

`A000079(n+1)*A007955(A000040(n+1))`
-/

namespace A265127.P11305222441918463764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A007955 (A000040 (n + 1)).toNat

end

end A265127.P11305222441918463764

namespace A265127

/-- `A000079(n+1)*A007955(A000040(n+1))` -/
def P11305222441918463764.Spec : Prop :=
  ∀ n, P11305222441918463764.a n = A265127 (n + 1)

end A265127

/-! ## A265127.P11198938741492577165

`A000079(n+1)*A065855(A065858(n+1))`
-/

namespace A265127.P11198938741492577165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A065855 (A065858 (n + 1)).toNat

end

end A265127.P11198938741492577165

namespace A265127

/-- `A000079(n+1)*A065855(A065858(n+1))` -/
def P11198938741492577165.Spec : Prop :=
  ∀ n, P11198938741492577165.a n = A265127 (n + 1)

end A265127

/-! ## A265127.P2692710276756075865

`A000079(n+1)*A035043(A171015(n+1))`
-/

namespace A265127.P2692710276756075865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A035043 (A171015 (n + 1)).toNat

end

end A265127.P2692710276756075865

namespace A265127

/-- `A000079(n+1)*A035043(A171015(n+1))` -/
def P2692710276756075865.Spec : Prop :=
  ∀ n, P2692710276756075865.a n = A265127 (n + 1)

end A265127

/-! ## A265127.P229537980337311725

`(A008347(n+1)+A008347(n))*A000079(n+1)`
-/

namespace A265127.P229537980337311725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008347 (n + 1) + A008347 n) * A000079 (n + 1)

end

end A265127.P229537980337311725

namespace A265127

/-- `(A008347(n+1)+A008347(n))*A000079(n+1)` -/
def P229537980337311725.Spec : Prop :=
  ∀ n, P229537980337311725.a n = A265127 (n + 1)

end A265127

/-!
# A265128: Nonprimes excluding numbers of the forms 2*p and p^i where p is a prime and i is a positive integer.

The programs for A265128, there is no canonical definition to state claims against.
-/

/-! ## A265128.P10067339880218622738

`comp[A354925(2+n)]`
-/

namespace A265128.P10067339880218622738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354925 (2 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A265128.P10067339880218622738

/-! ## A265128.P5994624835778268914

`lt[A020513(n)+1, A066882(n)²]`
-/

namespace A265128.P5994624835778268914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020513 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066882 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A265128.P5994624835778268914

/-! ## A265128.P3725218219282253325

`comp[∩[A102466(n+1), A285801(n+1)]]`
-/

namespace A265128.P3725218219282253325
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102466 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285801 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A265128.P3725218219282253325

/-! ## A265128.P875495989832809987

`comp[∪[A100484(n+1), A246655(n+1)]]`
-/

namespace A265128.P875495989832809987
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A265128.P875495989832809987

/-! ## A265128.P17696128787546603978

`comp[∪[A001747(n+1), A225657(n+2)]]`
-/

namespace A265128.P17696128787546603978
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225657 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A265128.P17696128787546603978

/-! ## A265128.P4658832598716965765

`lt[A067240(A028310(n)), A065033(n)]`
-/

namespace A265128.P4658832598716965765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067240 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A265128.P4658832598716965765

/-! ## A265128.P6669528881765205703

`lt[A107393(A008587(n)), A066882(n)]`
-/

namespace A265128.P6669528881765205703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (A008587 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066882 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A265128.P6669528881765205703

/-! ## A265128.P3311665606952018608

`lt[A107393(A140680(n)), A066882(n)]`
-/

namespace A265128.P3311665606952018608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (A140680 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066882 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A265128.P3311665606952018608

/-! ## A265128.P15706819745685933787

`lt[A013928(A257088(n)), A092976(n)]`
-/

namespace A265128.P15706819745685933787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013928 (A257088 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092976 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A265128.P15706819745685933787

/-! ## A265128.P18316893372951882281

`lt[A013928(A257088(n)), A225244(n)]`
-/

namespace A265128.P18316893372951882281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013928 (A257088 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225244 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A265128.P18316893372951882281

/-!
# A265129: Triangle read by rows, formed as the sum of the two versions of the natural numbers filling an equilateral triangle.

The programs for A265129, the canonical program `A265129.P7087328658635035247` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265129 has offset 1).

The definition of A265129 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A265129.P7087328658635035247

`(row(n)+1)²+1`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A265129

/-- `(row(n)+1)²+1` -/
def P7087328658635035247.Spec : Prop :=
  ∀ n, (P7087328658635035247.a n : ℤ) = A265129 (n + 1)

theorem P7087328658635035247.correct : P7087328658635035247.Spec := by
  intro n
  simp only [A265129, Nat.add_sub_cancel]

end A265129

/-! ## A265129.P17370455514300828521

`fp[∑[n]]²+1`
-/

namespace A265129.P17370455514300828521
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2 + 1

end

end A265129.P17370455514300828521

namespace A265129

/-- `fp[∑[n]]²+1` -/
def P17370455514300828521.Spec : Prop :=
  ∀ n, (P17370455514300828521.a n : ℤ) = A265129 (n + 1)

end A265129

/-! ## A265129.P3633176012244794811

`fp[C(ceil(sqrt(n)), 2)]`
-/

namespace A265129.P3633176012244794811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈Real.sqrt (n : ℝ)⌉.toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A265129.P3633176012244794811

namespace A265129

/-- `fp[C(ceil(sqrt(n)), 2)]` -/
def P3633176012244794811.Spec : Prop :=
  ∀ n, (P3633176012244794811.a n : ℤ) = A265129 (n + 1)

end A265129

/-! ## A265129.P7900108956773838834

`1+∑[char[∑[n]]]²`
-/

namespace A265129.P7900108956773838834
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A265129.P7900108956773838834

namespace A265129

/-- `1+∑[char[∑[n]]]²` -/
def P7900108956773838834.Spec : Prop :=
  ∀ n, (P7900108956773838834.a n : ℤ) = A265129 (n + 1)

end A265129

/-! ## A265129.P10258133354435757844

`∑[xor(1, 1+T(n-1,k))]` with `a(0)=2, a(1)=3`
-/

namespace A265129.P10258133354435757844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  Nat.xor 1 (1 + SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265129.P10258133354435757844

namespace A265129

/-- `∑[xor(1, 1+T(n-1,k))]` -/
def P10258133354435757844.Spec : Prop :=
  ∀ n, (P10258133354435757844.a n : ℤ) = A265129 (n + 1)

end A265129

/-! ## A265129.P14124168086867913551

`-xor(∑[char[∑[n]]]², -1)`
-/

namespace A265129.P14124168086867913551
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) (-1)

end

end A265129.P14124168086867913551

namespace A265129

/-- `-xor(∑[char[∑[n]]]², -1)` -/
def P14124168086867913551.Spec : Prop :=
  ∀ n, P14124168086867913551.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P8105179172097484970

`abs(row(n)*(row(n)+3)/2-col(n)+n+2)`
-/

namespace A265129.P8105179172097484970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ) + (n + 2 : ℚ)|

end

end A265129.P8105179172097484970

namespace A265129

/-- `abs(row(n)*(row(n)+3)/2-col(n)+n+2)` -/
def P8105179172097484970.Spec : Prop :=
  ∀ n, P8105179172097484970.a n = (A265129 (n + 1) : ℚ)

end A265129

/-! ## A265129.P10780042615802188394

`ceil(row(n)*(row(n)+3)/2-col(n)+2+n)`
-/

namespace A265129.P10780042615802188394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.triRow n * (SequenceMachineLib.triRow n + 3) : ℚ) / 2 - (SequenceMachineLib.triCol n : ℚ) + 2 + (n : ℚ)⌉

end

end A265129.P10780042615802188394

namespace A265129

/-- `ceil(row(n)*(row(n)+3)/2-col(n)+2+n)` -/
def P10780042615802188394.Spec : Prop :=
  ∀ n, P10780042615802188394.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P13171748091401122851

`A002522(fp[∑[n]])`
-/

namespace A265129.P13171748091401122851
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (SequenceMachineLib.nth (fun j => n < f1 j) 0)

end

end A265129.P13171748091401122851

namespace A265129

/-- `A002522(fp[∑[n]])` -/
def P13171748091401122851.Spec : Prop :=
  ∀ n, P13171748091401122851.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P18054365233857438976

`A033638(∑[2*char[∑[n]]])`
-/

namespace A265129.P18054365233857438976
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033638 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A265129.P18054365233857438976

namespace A265129

/-- `A033638(∑[2*char[∑[n]]])` -/
def P18054365233857438976.Spec : Prop :=
  ∀ n, P18054365233857438976.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P6817300005577418540

`A005893(∑[char[∑[n]]])/2`
-/

namespace A265129.P6817300005577418540
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005893 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 2

end

end A265129.P6817300005577418540

namespace A265129

/-- `A005893(∑[char[∑[n]]])/2` -/
def P6817300005577418540.Spec : Prop :=
  ∀ n, P6817300005577418540.a n = (A265129 (n + 1) : ℚ)

end A265129

/-! ## A265129.P16160210044856323442

`max(A133128(n), a(n-1))` with `a(0)=2`
-/

namespace A265129.P16160210044856323442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  max (A133128 n) (a (n - 1))

end

end A265129.P16160210044856323442

namespace A265129

/-- `max(A133128(n), a(n-1))` -/
def P16160210044856323442.Spec : Prop :=
  ∀ n, P16160210044856323442.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P1776165677298667065

`abs(2*n-A185869(n+1))`
-/

namespace A265129.P1776165677298667065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - A185869 (n + 1)|

end

end A265129.P1776165677298667065

namespace A265129

/-- `abs(2*n-A185869(n+1))` -/
def P1776165677298667065.Spec : Prop :=
  ∀ n, P1776165677298667065.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P6557467758792283620

`Δ[(n+1)²-A144216(n+1)]`
-/

namespace A265129.P6557467758792283620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A144216 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A265129.P6557467758792283620

namespace A265129

/-- `Δ[(n+1)²-A144216(n+1)]` -/
def P6557467758792283620.Spec : Prop :=
  ∀ n, P6557467758792283620.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P10174788816785731233

`ceil(sqrt(A002024(n+1)²²+2))`
-/

namespace A265129.P10174788816785731233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((A002024 (n + 1) ^ 2) ^ 2 + 2 : ℝ)⌉

end

end A265129.P10174788816785731233

namespace A265129

/-- `ceil(sqrt(A002024(n+1)²²+2))` -/
def P10174788816785731233.Spec : Prop :=
  ∀ n, P10174788816785731233.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P16932384578698332455

`A000027(round(sqrt(2*n+1))²+1)`
-/

namespace A265129.P16932384578698332455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)) ^ 2 + 1).toNat

end

end A265129.P16932384578698332455

namespace A265129

/-- `A000027(round(sqrt(2*n+1))²+1)` -/
def P16932384578698332455.Spec : Prop :=
  ∀ n, P16932384578698332455.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P11205738850368235238

`A133128(A057944(n))`
-/

namespace A265129.P11205738850368235238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133128 (A057944 n).toNat

end

end A265129.P11205738850368235238

namespace A265129

/-- `A133128(A057944(n))` -/
def P11205738850368235238.Spec : Prop :=
  ∀ n, P11205738850368235238.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P15819610719227500054

`A004202(A057944(n)+1)`
-/

namespace A265129.P15819610719227500054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004202 (A057944 n + 1).toNat

end

end A265129.P15819610719227500054

namespace A265129

/-- `A004202(A057944(n)+1)` -/
def P15819610719227500054.Spec : Prop :=
  ∀ n, P15819610719227500054.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P17593242047910463816

`A013945(A111650(n+1))`
-/

namespace A265129.P17593242047910463816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013945 (A111650 (n + 1)).toNat

end

end A265129.P17593242047910463816

namespace A265129

/-- `A013945(A111650(n+1))` -/
def P17593242047910463816.Spec : Prop :=
  ∀ n, P17593242047910463816.a n = A265129 (n + 1)

end A265129

/-! ## A265129.P9254680654752532470

`A351475(A005145(n+1))`
-/

namespace A265129.P9254680654752532470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351475 (A005145 (n + 1)).toNat

end

end A265129.P9254680654752532470

namespace A265129

/-- `A351475(A005145(n+1))` -/
def P9254680654752532470.Spec : Prop :=
  ∀ n, P9254680654752532470.a n = A265129 (n + 1)

end A265129

/-!
# A265130: Total sum of number of lambda-parking functions, where lambda ranges over all partitions of k into distinct parts with largest part n and n<=k<=n*(n+1)/2.

The programs for A265130, there is no canonical definition to state claims against.
-/

/-! ## A265130.P5645194055605930505

`Δ[A060072(n+1)/round(1/acot(n))]`
-/

namespace A265130.P5645194055605930505
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060072 (n + 1) : ℚ) / (SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (n : ℝ)) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A265130.P5645194055605930505

/-! ## A265130.P17524138089288633010

`Δ[A037205(n)/A028310(n²)]`
-/

namespace A265130.P17524138089288633010
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037205 n : ℚ) / (A028310 (n ^ 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A265130.P17524138089288633010

/-! ## A265130.P17780614672811984828

`Δ[A037205(n)%A058128(n+1)]`
-/

namespace A265130.P17780614672811984828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037205 n) (A058128 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A265130.P17780614672811984828

/-! ## A265130.P8700462055339196160

`Δ[n/(n+1)*A058128(n+1)/A028310(n)]`
-/

namespace A265130.P8700462055339196160
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (n + 1 : ℚ) * (A058128 (n + 1) : ℚ) / (A028310 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A265130.P8700462055339196160

/-! ## A265130.P3943176343139284324

`A060073(n+2)-A060072(n+1)/A028310(n)`
-/

namespace A265130.P3943176343139284324
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060073 (n + 2) : ℚ) - (A060072 (n + 1) : ℚ) / (A028310 n : ℚ)

end

end A265130.P3943176343139284324

/-!
# A265132: Number of nonintersecting (or self-avoiding) rook paths joining opposite corners of an n X n grid that move in 3 or fewer cardinal directions.

The programs for A265132, the canonical program `A265132.P954463809488342362` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265132 has offset 1).

The definition of A265132 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A265132.P954463809488342362

`2*(n+1)^n-C(2*n, n)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A265132

/-- `2*(n+1)^n-C(2*n, n)` -/
def P954463809488342362.Spec : Prop :=
  ∀ n, P954463809488342362.a n = A265132 (n + 1)

theorem P954463809488342362.correct : P954463809488342362.Spec := by
  intro n
  simp only [A265132, Nat.add_sub_cancel]

end A265132

/-! ## A265132.P13546923268530782830

`2*(n+1)^n-A000984(n)`
-/

namespace A265132.P13546923268530782830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) ^ n : ℤ) - A000984 n

end

end A265132.P13546923268530782830

namespace A265132

/-- `2*(n+1)^n-A000984(n)` -/
def P13546923268530782830.Spec : Prop :=
  ∀ n, P13546923268530782830.a n = A265132 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13546923268530782830.correct : P13546923268530782830.Spec := by
  sequence_tactic Tactics.offset_window_closers [A265132] [A265132.P13546923268530782830.a, A265132.P954463809488342362.a] []

end A265132

/-! ## A265132.P14587888041594021404

`abs(C(2*n, n)-2*A055860(n))`
-/

namespace A265132.P14587888041594021404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose (2 * n) n : ℤ) - 2 * A055860 n|

end

end A265132.P14587888041594021404

namespace A265132

/-- `abs(C(2*n, n)-2*A055860(n))` -/
def P14587888041594021404.Spec : Prop :=
  ∀ n, P14587888041594021404.a n = A265132 (n + 1)

end A265132

/-! ## A265132.P5593545781638446481

`2*(n+1)^n-record[A081668(n)]`
-/

namespace A265132.P5593545781638446481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081668 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) ^ n : ℤ) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265132.P5593545781638446481

namespace A265132

/-- `2*(n+1)^n-record[A081668(n)]` -/
def P5593545781638446481.Spec : Prop :=
  ∀ n, P5593545781638446481.a n = A265132 (n + 1)

end A265132

/-! ## A265132.P7793542561288807104

`2*(n+1)^n-record[A126930(n)]`
-/

namespace A265132.P7793542561288807104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126930 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) ^ n : ℤ) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265132.P7793542561288807104

namespace A265132

/-- `2*(n+1)^n-record[A126930(n)]` -/
def P7793542561288807104.Spec : Prop :=
  ∀ n, P7793542561288807104.a n = A265132 (n + 1)

end A265132

/-! ## A265132.P15204797558691900318

`2*(n+1)^n-A056040(A004277(n))`
-/

namespace A265132.P15204797558691900318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) ^ n : ℤ) - A056040 (A004277 n).toNat

end

end A265132.P15204797558691900318

namespace A265132

/-- `2*(n+1)^n-A056040(A004277(n))` -/
def P15204797558691900318.Spec : Prop :=
  ∀ n, P15204797558691900318.a n = A265132 (n + 1)

end A265132

/-! ## A265132.P11992050104352829761

`A000169(n+1)+A000169(n+1)-A000984(n)`
-/

namespace A265132.P11992050104352829761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000169 (n + 1) + (A000169 (n + 1) - A000984 n)

end

end A265132.P11992050104352829761

namespace A265132

/-- `A000169(n+1)+A000169(n+1)-A000984(n)` -/
def P11992050104352829761.Spec : Prop :=
  ∀ n, P11992050104352829761.a n = A265132 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11992050104352829761.correct : P11992050104352829761.Spec := by
  intro n
  simp only [A265132, Nat.add_sub_cancel, A265132.P11992050104352829761.a, A265132.P954463809488342362.a, A000169, A000169.P4048163930515893600.a, A000984, A000984.P7946844122574426130.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A265132

/-! ## A265132.P7400998131674454274

`A000169(n+1)+A000169(n+1)-A081668(2*n)`
-/

namespace A265132.P7400998131674454274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000169 (n + 1) + (A000169 (n + 1) - A081668 (2 * n))

end

end A265132.P7400998131674454274

namespace A265132

/-- `A000169(n+1)+A000169(n+1)-A081668(2*n)` -/
def P7400998131674454274.Spec : Prop :=
  ∀ n, P7400998131674454274.a n = A265132 (n + 1)

end A265132

/-!
# A265133: Beatty sequence for log(2).

The programs for A265133, the canonical program `A265133.P11312818710983088858` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265133 has offset 1).

The definition of A265133 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A265133.P4625762644520977580

`floor(log(2)*(n+1))`
-/

namespace A265133.P4625762644520977580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (2 : ℝ) * (n + 1 : ℝ)⌋

end

end A265133.P4625762644520977580

namespace A265133

/-- `floor(log(2)*(n+1))` -/
def P4625762644520977580.Spec : Prop :=
  ∀ n, P4625762644520977580.a n = A265133 (n + 1)

end A265133

/-! ## A265133.P11312818710983088858

`A059541(n+1)-(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A265133

/-- `A059541(n+1)-(n+1)` -/
def P11312818710983088858.Spec : Prop :=
  ∀ n, P11312818710983088858.a n = A265133 (n + 1)

theorem P11312818710983088858.correct : P11312818710983088858.Spec := by
  intro n
  simp only [A265133, Nat.add_sub_cancel]

end A265133

/-! ## A265133.P6235577129072813474

`∑[dr(Δ[floor(n*log(2))])]`
-/

namespace A265133.P6235577129072813474
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.log (2 : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f2 (n + 1) - f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265133.P6235577129072813474

namespace A265133

/-- `∑[dr(Δ[floor(n*log(2))])]` -/
def P6235577129072813474.Spec : Prop :=
  ∀ n, (P6235577129072813474.a n : ℤ) = A265133 (n + 1)

end A265133

/-! ## A265133.P341175718013203174

`∑[A022933(n)]`
-/

namespace A265133.P341175718013203174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022933 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265133.P341175718013203174

namespace A265133

/-- `∑[A022933(n)]` -/
def P341175718013203174.Spec : Prop :=
  ∀ n, P341175718013203174.a n = A265133 (n + 1)

end A265133

/-! ## A265133.P14065587430894927453

`fp[∑[A022934(n)]]`
-/

namespace A265133.P14065587430894927453
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022934 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A265133.P14065587430894927453

namespace A265133

/-- `fp[∑[A022934(n)]]` -/
def P14065587430894927453.Spec : Prop :=
  ∀ n, (P14065587430894927453.a n : ℤ) = A265133 (n + 1)

end A265133

/-! ## A265133.P11385889446999994885

`fp[A307513(n+1)]`
-/

namespace A265133.P11385889446999994885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307513 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A265133.P11385889446999994885

namespace A265133

/-- `fp[A307513(n+1)]` -/
def P11385889446999994885.Spec : Prop :=
  ∀ n, (P11385889446999994885.a n : ℤ) = A265133 (n + 1)

end A265133

/-! ## A265133.P10171442832208012976

`∑[A000045(Δ[floor(n*log(2))])]`
-/

namespace A265133.P10171442832208012976
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.log (2 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265133.P10171442832208012976

namespace A265133

/-- `∑[A000045(Δ[floor(n*log(2))])]` -/
def P10171442832208012976.Spec : Prop :=
  ∀ n, P10171442832208012976.a n = A265133 (n + 1)

end A265133

/-! ## A265133.P12497523510970179962

`A330214(n+1)-A059548(n+1)`
-/

namespace A265133.P12497523510970179962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330214 (n + 1) - A059548 (n + 1)

end

end A265133.P12497523510970179962

namespace A265133

/-- `A330214(n+1)-A059548(n+1)` -/
def P12497523510970179962.Spec : Prop :=
  ∀ n, P12497523510970179962.a n = A265133 (n + 1)

end A265133

/-! ## A265133.P12432636304958814473

`A059541(n+1)%A000027(n+1)`
-/

namespace A265133.P12432636304958814473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A059541 (n + 1)) (A000027 (n + 1))

end

end A265133.P12432636304958814473

namespace A265133

/-- `A059541(n+1)%A000027(n+1)` -/
def P12432636304958814473.Spec : Prop :=
  ∀ n, P12432636304958814473.a n = A265133 (n + 1)

end A265133

/-! ## A265133.P13240850112193000780

`fp[A373112(n+1)-1]`
-/

namespace A265133.P13240850112193000780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373112 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A265133.P13240850112193000780

namespace A265133

/-- `fp[A373112(n+1)-1]` -/
def P13240850112193000780.Spec : Prop :=
  ∀ n, (P13240850112193000780.a n : ℤ) = A265133 (n + 1)

end A265133

/-! ## A265133.P15877899896850524239

`ceil(log(A000079(n+1)))-1`
-/

namespace A265133.P15877899896850524239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A000079 (n + 1) : ℝ)⌉ - 1

end

end A265133.P15877899896850524239

namespace A265133

/-- `ceil(log(A000079(n+1)))-1` -/
def P15877899896850524239.Spec : Prop :=
  ∀ n, P15877899896850524239.a n = A265133 (n + 1)

end A265133

/-! ## A265133.P5815868419994883685

`fp[floor(log2(exp(n+1)))]`
-/

namespace A265133.P5815868419994883685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (Real.exp (n + 1 : ℝ))⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A265133.P5815868419994883685

namespace A265133

/-- `fp[floor(log2(exp(n+1)))]` -/
def P5815868419994883685.Spec : Prop :=
  ∀ n, (P5815868419994883685.a n : ℤ) = A265133 (n + 1)

end A265133

/-! ## A265133.P4536723016074013590

`∑[char[ceil(log2(cosh(n+1)))]]`
-/

namespace A265133.P4536723016074013590
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Real.cosh (n + 1 : ℝ))⌉

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265133.P4536723016074013590

namespace A265133

/-- `∑[char[ceil(log2(cosh(n+1)))]]` -/
def P4536723016074013590.Spec : Prop :=
  ∀ n, (P4536723016074013590.a n : ℤ) = A265133 (n + 1)

end A265133

/-! ## A265133.P10991658067485152242

`∑[char[ceil(log2(sinh(n+1)))]]`
-/

namespace A265133.P10991658067485152242
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Real.sinh (n + 1 : ℝ))⌉

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265133.P10991658067485152242

namespace A265133

/-- `∑[char[ceil(log2(sinh(n+1)))]]` -/
def P10991658067485152242.Spec : Prop :=
  ∀ n, (P10991658067485152242.a n : ℤ) = A265133 (n + 1)

end A265133

/-! ## A265133.P4661305953663655485

`fp[log2(cosh(n+1))]`
-/

namespace A265133.P4661305953663655485
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Real.cosh (n + 1 : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A265133.P4661305953663655485

namespace A265133

/-- `fp[log2(cosh(n+1))]` -/
def P4661305953663655485.Spec : Prop :=
  ∀ n, (P4661305953663655485.a n : ℤ) = A265133 (n + 1)

end A265133

/-! ## A265133.P17376443672511991583

`fp[log2(sinh(n+1))]`
-/

namespace A265133.P17376443672511991583
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Real.sinh (n + 1 : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A265133.P17376443672511991583

namespace A265133

/-- `fp[log2(sinh(n+1))]` -/
def P17376443672511991583.Spec : Prop :=
  ∀ n, (P17376443672511991583.a n : ℤ) = A265133 (n + 1)

end A265133

/-! ## A265133.P7821683950826331053

`fp[log2(cosh(n))]-1`
-/

namespace A265133.P7821683950826331053
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Real.cosh (n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℤ) - 1

end

end A265133.P7821683950826331053

namespace A265133

/-- `fp[log2(cosh(n))]-1` -/
def P7821683950826331053.Spec : Prop :=
  ∀ n, P7821683950826331053.a n = A265133 (n + 1)

end A265133

/-! ## A265133.P17204511666409695157

`fp[∑[log2(ratio[cosh(n)])]]`
-/

namespace A265133.P17204511666409695157
noncomputable section

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cosh (n : ℝ)

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f3 (n + 1) / f3 n)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A265133.P17204511666409695157

namespace A265133

/-- `fp[∑[log2(ratio[cosh(n)])]]` -/
def P17204511666409695157.Spec : Prop :=
  ∀ n, (P17204511666409695157.a n : ℤ) = A265133 (n + 1)

end A265133

/-!
# A265134: Numbers that are the sum of two distinct nonzero triangular numbers in exactly two ways.

The programs for A265134, there is no canonical definition to state claims against.
-/

/-! ## A265134.P2797534072636659926

`eq[2, A307597(n)]`
-/

namespace A265134.P2797534072636659926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265134.P2797534072636659926

/-! ## A265134.P15184280637701936520

`eq[1, A011864(A053603(n))]`
-/

namespace A265134.P15184280637701936520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011864 (A053603 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265134.P15184280637701936520

/-! ## A265134.P10127748309872769173

`lt[1, A007318(A307597(n)²)]`
-/

namespace A265134.P10127748309872769173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A307597 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265134.P10127748309872769173

/-! ## A265134.P5784014828384502276

`eq[2, A053603(A053603(n)!)]`
-/

namespace A265134.P5784014828384502276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053603 (Nat.factorial (A053603 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265134.P5784014828384502276

/-! ## A265134.P11648981596852572341

`eq[2, A102563(A053603(n)+1)]`
-/

namespace A265134.P11648981596852572341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102563 (A053603 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265134.P11648981596852572341

/-! ## A265134.P16842751255987190406

`eq[2, A103609(A053603(n)+2)]`
-/

namespace A265134.P16842751255987190406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A053603 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265134.P16842751255987190406

/-! ## A265134.P8651940360697693890

`lt[2, A220517(A053603(n)+1)]`
-/

namespace A265134.P8651940360697693890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220517 (A053603 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265134.P8651940360697693890

/-! ## A265134.P15947000032658370790

`lt[1, A007318(A307597(n)+2)]`
-/

namespace A265134.P15947000032658370790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A307597 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265134.P15947000032658370790

/-! ## A265134.P7986788384064994737

`lt[2, A020639(A307597(n)+1)]`
-/

namespace A265134.P7986788384064994737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A307597 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265134.P7986788384064994737

/-! ## A265134.P14273934027773880463

`lt[1, A007318(2*A307597(n))]`
-/

namespace A265134.P14273934027773880463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (2 * A307597 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265134.P14273934027773880463

/-!
# A265135: Numbers that are the sum of two distinct nonzero triangular numbers in more than two ways.

The programs for A265135, there is no canonical definition to state claims against.
-/

/-! ## A265135.P11797661782050160994

`lt[2, A307597(n)]`
-/

namespace A265135.P11797661782050160994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265135.P11797661782050160994

/-! ## A265135.P5481926479816224489

`lt[5, A053603(n)]`
-/

namespace A265135.P5481926479816224489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053603 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265135.P5481926479816224489

/-! ## A265135.P12200391737013504380

`∪[A265136(n+1), A265137(n+1)]`
-/

namespace A265135.P12200391737013504380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265136 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265137 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A265135.P12200391737013504380

/-!
# A265136: Numbers that are the sum of two distinct nonzero triangular numbers in exactly three ways.

The programs for A265136, there is no canonical definition to state claims against.
-/

/-! ## A265136.P16289060211605826160

`eq[3, A307597(n)]`
-/

namespace A265136.P16289060211605826160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265136.P16289060211605826160

/-! ## A265136.P18402642169764877332

`eq[6, A053603(n)]`
-/

namespace A265136.P18402642169764877332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053603 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265136.P18402642169764877332

/-! ## A265136.P5063952943229863907

`filter[A064828(n+1), A267683(#)]`
-/

namespace A265136.P5063952943229863907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064828 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267683 (f1 j).toNat = 1) n)

end

end A265136.P5063952943229863907

/-! ## A265136.P1150165144820065249

`filter[A064828(n+1), A267810(#)]`
-/

namespace A265136.P1150165144820065249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064828 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267810 (f1 j).toNat = 1) n)

end

end A265136.P1150165144820065249

/-! ## A265136.P8095082520911871268

`filter[A064828(n+1), A267813(#)]`
-/

namespace A265136.P8095082520911871268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064828 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267813 (f1 j).toNat = 1) n)

end

end A265136.P8095082520911871268

/-!
# A265137: Numbers that are the sum of two distinct nonzero triangular numbers in more than three ways.

The programs for A265137, there is no canonical definition to state claims against.
-/

/-! ## A265137.P17421658614994024852

`lt[3, A052344(n)]`
-/

namespace A265137.P17421658614994024852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052344 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265137.P17421658614994024852

/-! ## A265137.P13926571108338874624

`lt[3, A307597(n)]`
-/

namespace A265137.P13926571108338874624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265137.P13926571108338874624

/-! ## A265137.P5053217253489635457

`lt[6, A053603(n)]`
-/

namespace A265137.P5053217253489635457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053603 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265137.P5053217253489635457

/-!
# A265138: Numbers that are the sum of two distinct nonzero triangular numbers in exactly four ways.

The programs for A265138, there is no canonical definition to state claims against.
-/

/-! ## A265138.P14181732696573541639

`eq[4, A307597(n)]`
-/

namespace A265138.P14181732696573541639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265138.P14181732696573541639

/-! ## A265138.P13983300099201972852

`eq[3, A103609(A053603(n))]`
-/

namespace A265138.P13983300099201972852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A053603 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265138.P13983300099201972852

/-! ## A265138.P8346149283095575220

`A265137(lt[A290665(n), A270185(n)])`
-/

namespace A265138.P8346149283095575220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290665 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265137 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A265138.P8346149283095575220

/-! ## A265138.P10616741557921336453

`A265137(A238015(n)+A055645(n))`
-/

namespace A265138.P10616741557921336453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265137 (A238015 n + A055645 n).toNat

end

end A265138.P10616741557921336453

/-! ## A265138.P12305045173244695287

`A265137(A043320(n+1))`
-/

namespace A265138.P12305045173244695287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265137 (A043320 (n + 1)).toNat

end

end A265138.P12305045173244695287

/-!
# A265140: Numbers that are the sum of two distinct nonzero triangular numbers in exactly one way.

The programs for A265140, there is no canonical definition to state claims against.
-/

/-! ## A265140.P5393676656422923321

`eq[1, A307597(n)]`
-/

namespace A265140.P5393676656422923321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265140.P5393676656422923321

/-! ## A265140.P2371283399665621364

`lt[1, A339441(n)%3]`
-/

namespace A265140.P2371283399665621364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A339441 n) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A265140.P2371283399665621364

/-! ## A265140.P703017671897457640

`eq[3, or(1, A053603(n))]`
-/

namespace A265140.P703017671897457640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A053603 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265140.P703017671897457640

/-! ## A265140.P14468452022063119911

`lt[abs(1-A307597(n+1)), 1]+1`
-/

namespace A265140.P14468452022063119911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A307597 (n + 1)|

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A265140.P14468452022063119911

/-! ## A265140.P10204715958730196771

`eq[1, A000073(A053603(n))]`
-/

namespace A265140.P10204715958730196771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (A053603 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265140.P10204715958730196771

/-! ## A265140.P6804368290349970441

`eq[2, A000001(A053603(n)²)]`
-/

namespace A265140.P6804368290349970441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000001 (A053603 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265140.P6804368290349970441

/-! ## A265140.P1796955102167168300

`lt[A354006(A307597(n)²), 1]`
-/

namespace A265140.P1796955102167168300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354006 (A307597 n ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A265140.P1796955102167168300

/-! ## A265140.P7916123079378795528

`eq[1, A053603(A053603(n)!)]`
-/

namespace A265140.P7916123079378795528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053603 (Nat.factorial (A053603 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265140.P7916123079378795528

/-! ## A265140.P17654659660449677856

`eq[2, A000010(A053603(n)+1)]`
-/

namespace A265140.P17654659660449677856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A053603 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265140.P17654659660449677856

/-! ## A265140.P15046537115463873688

`eq[3, A020639(A339441(n)+1)]`
-/

namespace A265140.P15046537115463873688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A339441 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265140.P15046537115463873688

/-!
# A265141: Irregular table read by rows: n-th row lists the 9 n-gonal numbers of a 3 X 3 semimagic square with the smallest magic sum. The terms of each row are arranged in the manner shown in A261816.

The programs for A265141, there is no canonical definition to state claims against.
-/

/-! ## A265141.P12929402494199270744

`A061304(3*n+5)*A275109(A084785(n))`
-/

namespace A265141.P12929402494199270744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061304 (3 * n + 5) * A275109 (A084785 n).toNat

end

end A265141.P12929402494199270744

/-!
# A265143: Least positive integer n having only the digits 0 or 1 in base 3, such that the product with A263488(n) also has only digits 0 or 1 in base 3.

The programs for A265143, there is no canonical definition to state claims against.
-/

/-! ## A265143.P17480815477289208658

`A046079(A348612(n+1)+A000078(2*n))`
-/

namespace A265143.P17480815477289208658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046079 (A348612 (n + 1) + A000078 (2 * n)).toNat

end

end A265143.P17480815477289208658

/-!
# A265144: Number of lambda-parking functions of the unique partition lambda with encoding n = Product_{i:lambda} prime(i).

The programs for A265144, there is no canonical definition to state claims against.
-/

/-! ## A265144.P9695703633985858022

`A153452(n+1)+A001222(A181811(n+1))`
-/

namespace A265144.P9695703633985858022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153452 (n + 1) + A001222 (A181811 (n + 1)).toNat

end

end A265144.P9695703633985858022

/-! ## A265144.P11770618312072301032

`A290252(A156552(n+1))+A001222(A181811(n+1))`
-/

namespace A265144.P11770618312072301032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290252 (A156552 (n + 1)).toNat + A001222 (A181811 (n + 1)).toNat

end

end A265144.P11770618312072301032

/-! ## A265144.P11426965726973205536

`A318995(n+1)+A007302(A003546(n+1)^A325166(n+1))`
-/

namespace A265144.P11426965726973205536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318995 (n + 1) + A007302 (SequenceMachineLib.roundAway ((A003546 (n + 1) : ℚ) ^ (A325166 (n + 1) : ℤ))).toNat

end

end A265144.P11426965726973205536

/-! ## A265144.P11690377642937605742

`A153452(n+1)+A087436(A108951(n+1))`
-/

namespace A265144.P11690377642937605742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153452 (n + 1) + A087436 (A108951 (n + 1)).toNat

end

end A265144.P11690377642937605742

/-! ## A265144.P8947709287669177503

`A001222(A189264(n+1)+A000170(n))`
-/

namespace A265144.P8947709287669177503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A189264 (n + 1) + A000170 n).toNat

end

end A265144.P8947709287669177503

/-!
# A265145: Number of lambda-parking functions of the unique strict partition lambda with parts i_1<i_2<...<i_m and encoding n = Product_{j=1..m} prime(i_j-j+1).

The programs for A265145, there is no canonical definition to state claims against.
-/

/-! ## A265145.P9551779018819384949

`A265144(A332462(1+n))`
-/

namespace A265145.P9551779018819384949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265144 (A332462 (1 + n)).toNat

end

end A265145.P9551779018819384949

/-!
# A265146: Triangle T(n,k) in which n-th row lists the parts i_1<i_2<...<i_m of the unique strict partition with encoding n = Product_{j=1..m} prime(i_j-j+1); n>=1, 1<=k<=A001222(n).

The programs for A265146, there is no canonical definition to state claims against.
-/

/-! ## A265146.P771669998902655523

`A241910(n+2)+A112798(n+2)`
-/

namespace A265146.P771669998902655523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241910 (n + 2) + A112798 (n + 2)

end

end A265146.P771669998902655523

/-! ## A265146.P14878232531215681023

`A252464(A265110(2+n))`
-/

namespace A265146.P14878232531215681023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252464 (A265110 (2 + n)).toNat

end

end A265146.P14878232531215681023

/-! ## A265146.P10332275204002366034

`A252736(A265110(2+n))+A112798(n+2)`
-/

namespace A265146.P10332275204002366034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (A265110 (2 + n)).toNat + A112798 (n + 2)

end

end A265146.P10332275204002366034

/-! ## A265146.P11781837393966568528

`A252736(A265110(n+2))+A065770(A027746(n+2))`
-/

namespace A265146.P11781837393966568528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (A265110 (n + 2)).toNat + A065770 (A027746 (n + 2)).toNat

end

end A265146.P11781837393966568528

/-! ## A265146.P10103515349321982480

`A346698(A027746(n+2)²)+A252736(A265110(n+2))`
-/

namespace A265146.P10103515349321982480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346698 (A027746 (n + 2) ^ 2).toNat + A252736 (A265110 (n + 2)).toNat

end

end A265146.P10103515349321982480

/-!
# A265147: a(1) = 2, a(n) = smallest number > a(n-1) such that the concatenation of a(n-1) and a(n) is a square.

The programs for A265147, there is no canonical definition to state claims against.
-/

/-! ## A265147.P5685091490604304630

`A243091(a(n-1))` with `a(0)=2`
-/

namespace A265147.P5685091490604304630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A243091 (a (n - 1)).toNat

end

end A265147.P5685091490604304630

/-!
# A265148: a(1) = 4, a(n) = smallest number > a(n-1) such that the concatenation of a(n-1) and a(n) is a square.

The programs for A265148, there is no canonical definition to state claims against.
-/

/-! ## A265148.P13188255207169081950

`A243091(a(n-1))` with `a(0)=4`
-/

namespace A265148.P13188255207169081950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A243091 (a (n - 1)).toNat

end

end A265148.P13188255207169081950

/-!
# A265149: a(1) = 8, a(n) = smallest number > a(n-1) such that the concatenation of a(n-1) and a(n) is a square.

The programs for A265149, there is no canonical definition to state claims against.
-/

/-! ## A265149.P13920961177738172973

`A243091(a(n-1))` with `a(0)=8`
-/

namespace A265149.P13920961177738172973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  A243091 (a (n - 1)).toNat

end

end A265149.P13920961177738172973

/-!
# A265150: a(1) = 10, a(n) = smallest number > a(n-1) such that the concatenation of a(n-1) and a(n) is a square.

The programs for A265150, there is no canonical definition to state claims against.
-/

/-! ## A265150.P9076457993064102746

`A243091(a(n-1))` with `a(0)=10`
-/

namespace A265150.P9076457993064102746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10] fun n a =>
  A243091 (a (n - 1)).toNat

end

end A265150.P9076457993064102746

/-! ## A265150.P5902706824167904633

`A243093(a(n-1))` with `a(0)=10`
-/

namespace A265150.P5902706824167904633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10] fun n a =>
  A243093 (a (n - 1)).toNat

end

end A265150.P5902706824167904633

/-!
# A265151: a(1) = 11, a(n) = smallest number > a(n-1) such that the concatenation of a(n-1) and a(n) is a square.

The programs for A265151, there is no canonical definition to state claims against.
-/

/-! ## A265151.P3078847087626130919

`A243091(a(n-1))` with `a(0)=11`
-/

namespace A265151.P3078847087626130919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11] fun n a =>
  A243091 (a (n - 1)).toNat

end

end A265151.P3078847087626130919

/-! ## A265151.P8094749588359533570

`A243093(a(n-1))` with `a(0)=11`
-/

namespace A265151.P8094749588359533570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11] fun n a =>
  A243093 (a (n - 1)).toNat

end

end A265151.P8094749588359533570

/-!
# A265152: a(1) = 14, a(n) = smallest number > a(n-1) such that the concatenation of a(n-1) and a(n) is a square.

The programs for A265152, there is no canonical definition to state claims against.
-/

/-! ## A265152.P16253596853722482783

`A243091(a(n-1))` with `a(0)=14`
-/

namespace A265152.P16253596853722482783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [14] fun n a =>
  A243091 (a (n - 1)).toNat

end

end A265152.P16253596853722482783

/-! ## A265152.P16588611026481032928

`A243093(a(n-1))` with `a(0)=14`
-/

namespace A265152.P16588611026481032928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [14] fun n a =>
  A243093 (a (n - 1)).toNat

end

end A265152.P16588611026481032928

/-!
# A265153: a(1) = 15, a(n) = smallest number > a(n-1) such that the concatenation of a(n-1) and a(n) is a square.

The programs for A265153, there is no canonical definition to state claims against.
-/

/-! ## A265153.P13444990080457190388

`A243091(a(n-1))` with `a(0)=15`
-/

namespace A265153.P13444990080457190388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [15] fun n a =>
  A243091 (a (n - 1)).toNat

end

end A265153.P13444990080457190388

/-!
# A265154: a(1) = 16, a(n) = smallest number > a(n-1) such that the concatenation of a(n-1) and a(n) is a square.

The programs for A265154, there is no canonical definition to state claims against.
-/

/-! ## A265154.P17938167140715075974

`A243091(a(n-1))` with `a(0)=16`
-/

namespace A265154.P17938167140715075974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [16] fun n a =>
  A243091 (a (n - 1)).toNat

end

end A265154.P17938167140715075974

/-! ## A265154.P7258081707804702530

`record[A243091(a(A142150(n)))]` with `a(0)=16`
-/

namespace A265154.P7258081707804702530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [16] fun n f1 =>
  A243091 (f1 (A142150 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265154.P7258081707804702530

/-!
# A265156: Decimal representation of the n-th iteration of the "Rule 73" elementary cellular automaton starting with a single ON (black) cell.

The programs for A265156, there is no canonical definition to state claims against.
-/

/-! ## A265156.P15002920854197923435

`or(A000079(n)*A279547(n), A279548(n))`
-/

namespace A265156.P15002920854197923435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000079 n * A279547 n) (A279548 n)

end

end A265156.P15002920854197923435

/-! ## A265156.P9258912860863073762

`A267609(n)%Δ[A004524(A267609(n))]`
-/

namespace A265156.P9258912860863073762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A267609 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A267609 n) (f1 (n + 1) - f1 n)

end

end A265156.P9258912860863073762

/-!
# A265157: Number of 2's in the base-3 representation of 2^n - 1.

The programs for A265157, the canonical program `A265157.P8146945990280447041` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265157 has offset 0).

The definition of A265157 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A265157.P8146945990280447041

`A260683(n)-A000035(n)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A265157

/-- `A260683(n)-A000035(n)` -/
def P8146945990280447041.Spec : Prop :=
  ∀ n, P8146945990280447041.a n = A265157 n

theorem P8146945990280447041.correct : P8146945990280447041.Spec := by
  intro n
  simp only [A265157]

end A265157

/-! ## A265157.P1003084176503301054

`A260683(n)-n%2`
-/

namespace A265157.P1003084176503301054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260683 n - ((n % 2 : ℕ) : ℤ)

end

end A265157.P1003084176503301054

namespace A265157

/-- `A260683(n)-n%2` -/
def P1003084176503301054.Spec : Prop :=
  ∀ n, P1003084176503301054.a n = A265157 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1003084176503301054.correct : P1003084176503301054.Spec := by
  sequence_tactic Tactics.offset_window_closers [A265157] [A265157.P1003084176503301054.a, A265157.P8146945990280447041.a] []

end A265157

/-! ## A265157.P11128535231303965000

`A260683(n)-Δ[A008619(n)]`
-/

namespace A265157.P11128535231303965000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260683 n - (f1 (n + 1) - f1 n)

end

end A265157.P11128535231303965000

namespace A265157

/-- `A260683(n)-Δ[A008619(n)]` -/
def P11128535231303965000.Spec : Prop :=
  ∀ n, P11128535231303965000.a n = A265157 n

end A265157

/-! ## A265157.P17886861577270540938

`A260683(n)-char[A005408(n)]`
-/

namespace A265157.P17886861577270540938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260683 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265157.P17886861577270540938

namespace A265157

/-- `A260683(n)-char[A005408(n)]` -/
def P17886861577270540938.Spec : Prop :=
  ∀ n, P17886861577270540938.a n = A265157 n

end A265157

/-! ## A265157.P16929414880026679451

`A260683(n)+A059841(n)-1`
-/

namespace A265157.P16929414880026679451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260683 n + A059841 n - 1

end

end A265157.P16929414880026679451

namespace A265157

/-- `A260683(n)+A059841(n)-1` -/
def P16929414880026679451.Spec : Prop :=
  ∀ n, P16929414880026679451.a n = A265157 n

/-- Found by the tactic `unfold_references`. -/
theorem P16929414880026679451.correct : P16929414880026679451.Spec := by
  intro n
  simp only [A265157, Nat.add_sub_cancel, A265157.P16929414880026679451.a, A265157.P8146945990280447041.a, A000035, A000035.P2023072528413494694.a, A059841, A059841.P7264174615531153985.a, A260683, A260683.P1450554479988976395.a, A000079, A000079.P10855139691139572931.a, A081603, A081603.P9418366050176887204.a, A053735, A053735.P3640341592284089632.a, A062756, A062756.P3953090966624310992.a, A054861, A054861.P6137810495506521191.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A265157

/-! ## A265157.P8055082340730329709

`A260683(n)-A136409(Δ[or(1, n)])`
-/

namespace A265157.P8055082340730329709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260683 n - A136409 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A265157.P8055082340730329709

namespace A265157

/-- `A260683(n)-A136409(Δ[or(1, n)])` -/
def P8055082340730329709.Spec : Prop :=
  ∀ n, P8055082340730329709.a n = A265157 n

end A265157

/-! ## A265157.P4302310044002010192

`A260683(n)-A077267(Δ[or(1, n+1)])`
-/

namespace A265157.P4302310044002010192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260683 n - A077267 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A265157.P4302310044002010192

namespace A265157

/-- `A260683(n)-A077267(Δ[or(1, n+1)])` -/
def P4302310044002010192.Spec : Prop :=
  ∀ n, P4302310044002010192.a n = A265157 n

end A265157

/-! ## A265157.P711272475487450524

`A260683(n)-Δ[A004526(n)]`
-/

namespace A265157.P711272475487450524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260683 n - (f1 (n + 1) - f1 n)

end

end A265157.P711272475487450524

namespace A265157

/-- `A260683(n)-Δ[A004526(n)]` -/
def P711272475487450524.Spec : Prop :=
  ∀ n, P711272475487450524.a n = A265157 n

end A265157

/-! ## A265157.P5278736529534295332

`A260683(n)-char[A003961(n+1)]`
-/

namespace A265157.P5278736529534295332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260683 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265157.P5278736529534295332

namespace A265157

/-- `A260683(n)-char[A003961(n+1)]` -/
def P5278736529534295332.Spec : Prop :=
  ∀ n, P5278736529534295332.a n = A265157 n

end A265157

/-! ## A265157.P17779318070633714946

`A260683(n)-A014707(2*n)`
-/

namespace A265157.P17779318070633714946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260683 n - A014707 (2 * n)

end

end A265157.P17779318070633714946

namespace A265157

/-- `A260683(n)-A014707(2*n)` -/
def P17779318070633714946.Spec : Prop :=
  ∀ n, P17779318070633714946.a n = A265157 n

end A265157

/-! ## A265157.P619956829201527143

`A260683(n)-A081603(A005836(n+1)+1)`
-/

namespace A265157.P619956829201527143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260683 n - A081603 (A005836 (n + 1) + 1).toNat

end

end A265157.P619956829201527143

namespace A265157

/-- `A260683(n)-A081603(A005836(n+1)+1)` -/
def P619956829201527143.Spec : Prop :=
  ∀ n, P619956829201527143.a n = A265157 n

end A265157

/-! ## A265157.P7880273873701288195

`∑{digits}[1-A004642(n), A073642(#)]`
-/

namespace A265157.P7880273873701288195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A004642 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A073642 x).sum

end

end A265157.P7880273873701288195

namespace A265157

/-- `∑{digits}[1-A004642(n), A073642(#)]` -/
def P7880273873701288195.Spec : Prop :=
  ∀ n, P7880273873701288195.a n = A265157 n

end A265157

/-!
# A265159: Rectangular array A read by upward antidiagonals in which the entry in row n and column k is defined by A(n,k) = 5 + 9*A005836(2^(k - 1)*(2 n - 1)), n,k >= 1.

The programs for A265159, the canonical program `A265159.P15883052362179902397` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265159 has offset 1).

The definition of A265159 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5+9*A005836(2^col(n)*(2*(row(n)-col(n)+1)-1))` (program `A265159.P15883052362179902397`, by `A265159.P15883052362179902397.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A265159.P15883052362179902397

`5+9*A005836(2^col(n)*(2*(row(n)-col(n)+1)-1))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A265159

/-- `5+9*A005836(2^col(n)*(2*(row(n)-col(n)+1)-1))` -/
def P15883052362179902397.Spec : Prop :=
  ∀ n, P15883052362179902397.a n = A265159 (n + 1)

theorem P15883052362179902397.correct : P15883052362179902397.Spec := by
  intro n
  simp only [A265159, Nat.add_sub_cancel]

end A265159

/-! ## A265159.P5181512477784520194

`A265100(A135764(n+1))`
-/

namespace A265159.P5181512477784520194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265100 (A135764 (n + 1)).toNat

end

end A265159.P5181512477784520194

namespace A265159

/-- `A265100(A135764(n+1))` -/
def P5181512477784520194.Spec : Prop :=
  ∀ n, P5181512477784520194.a n = A265159 (n + 1)

end A265159

/-! ## A265159.P12775163522971880684

`A356426(2*A135764(n+1))`
-/

namespace A265159.P12775163522971880684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356426 (2 * A135764 (n + 1)).toNat

end

end A265159.P12775163522971880684

namespace A265159

/-- `A356426(2*A135764(n+1))` -/
def P12775163522971880684.Spec : Prop :=
  ∀ n, P12775163522971880684.a n = A265159 (n + 1)

end A265159

/-! ## A265159.P6577779846598320139

`A003278(4*A135764(n+1))`
-/

namespace A265159.P6577779846598320139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003278 (4 * A135764 (n + 1)).toNat

end

end A265159.P6577779846598320139

namespace A265159

/-- `A003278(4*A135764(n+1))` -/
def P6577779846598320139.Spec : Prop :=
  ∀ n, P6577779846598320139.a n = A265159 (n + 1)

end A265159

/-! ## A265159.P14799966327494685612

`A186776(4*A135764(n+1))`
-/

namespace A265159.P14799966327494685612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186776 (4 * A135764 (n + 1)).toNat

end

end A265159.P14799966327494685612

namespace A265159

/-- `A186776(4*A135764(n+1))` -/
def P14799966327494685612.Spec : Prop :=
  ∀ n, P14799966327494685612.a n = A265159 (n + 1)

end A265159

/-!
# A265160: a(n) = 2^n + prime(n).

The programs for A265160, the canonical program `A265160.P10322053366351731000` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265160 has offset 1).

The definition of A265160 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^(n+1)+A000040(n+1)` (program `A265160.P10322053366351731000`, by `A265160.P10322053366351731000.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A265160.P10322053366351731000

`2^(n+1)+A000040(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A265160

/-- `2^(n+1)+A000040(n+1)` -/
def P10322053366351731000.Spec : Prop :=
  ∀ n, P10322053366351731000.a n = A265160 (n + 1)

theorem P10322053366351731000.correct : P10322053366351731000.Spec := by
  intro n
  simp only [A265160, Nat.add_sub_cancel]

end A265160

/-! ## A265160.P10879582922766651151

`A100484(n+1)+A111209(n+1)`
-/

namespace A265160.P10879582922766651151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) + A111209 (n + 1)

end

end A265160.P10879582922766651151

namespace A265160

/-- `A100484(n+1)+A111209(n+1)` -/
def P10879582922766651151.Spec : Prop :=
  ∀ n, P10879582922766651151.a n = A265160 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10879582922766651151.correct : P10879582922766651151.Spec := by
  intro n
  simp only [A265160, Nat.add_sub_cancel, A265160.P10879582922766651151.a, A265160.P10322053366351731000.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a, A111209, A111209.P11392346751170919078.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A265160

/-! ## A265160.P3948794919903619693

`p?[comp[n²]]+2^(n+1)`
-/

namespace A265160.P3948794919903619693
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 2 ^ (n + 1)

end

end A265160.P3948794919903619693

namespace A265160

/-- `p?[comp[n²]]+2^(n+1)` -/
def P3948794919903619693.Spec : Prop :=
  ∀ n, (P3948794919903619693.a n : ℤ) = A265160 (n + 1)

end A265160

/-! ## A265160.P5864483657783257901

`record[∑{p}[n+2, #]]+2^(n+1)`
-/

namespace A265160.P5864483657783257901
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2 ^ (n + 1)

end

end A265160.P5864483657783257901

namespace A265160

/-- `record[∑{p}[n+2, #]]+2^(n+1)` -/
def P5864483657783257901.Spec : Prop :=
  ∀ n, (P5864483657783257901.a n : ℤ) = A265160 (n + 1)

end A265160

/-! ## A265160.P16179826059869592175

`A008864(n+1)+∑[2^n]`
-/

namespace A265160.P16179826059869592175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A265160.P16179826059869592175

namespace A265160

/-- `A008864(n+1)+∑[2^n]` -/
def P16179826059869592175.Spec : Prop :=
  ∀ n, P16179826059869592175.a n = A265160 (n + 1)

end A265160

/-! ## A265160.P10754512043747237788

`record[A122111(n+2)+n+2]`
-/

namespace A265160.P10754512043747237788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122111 (n + 2) + (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265160.P10754512043747237788

namespace A265160

/-- `record[A122111(n+2)+n+2]` -/
def P10754512043747237788.Spec : Prop :=
  ∀ n, P10754512043747237788.a n = A265160 (n + 1)

end A265160

/-! ## A265160.P3067936477424748204

`Δ[A007504(n)]+2^(n+1)`
-/

namespace A265160.P3067936477424748204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (2 ^ (n + 1) : ℤ)

end

end A265160.P3067936477424748204

namespace A265160

/-- `Δ[A007504(n)]+2^(n+1)` -/
def P3067936477424748204.Spec : Prop :=
  ∀ n, P3067936477424748204.a n = A265160 (n + 1)

end A265160

/-! ## A265160.P5139080416037314258

`A008578(n+2)+2^(n+1)`
-/

namespace A265160.P5139080416037314258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) + (2 ^ (n + 1) : ℤ)

end

end A265160.P5139080416037314258

namespace A265160

/-- `A008578(n+2)+2^(n+1)` -/
def P5139080416037314258.Spec : Prop :=
  ∀ n, P5139080416037314258.a n = A265160 (n + 1)

end A265160

/-! ## A265160.P10778329309279751689

`record[A006530(n+2)]+2^(n+1)`
-/

namespace A265160.P10778329309279751689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (2 ^ (n + 1) : ℤ)

end

end A265160.P10778329309279751689

namespace A265160

/-- `record[A006530(n+2)]+2^(n+1)` -/
def P10778329309279751689.Spec : Prop :=
  ∀ n, P10778329309279751689.a n = A265160 (n + 1)

end A265160

/-! ## A265160.P6931726126302962207

`record[A020639(n+2)]+2^(n+1)`
-/

namespace A265160.P6931726126302962207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (2 ^ (n + 1) : ℤ)

end

end A265160.P6931726126302962207

namespace A265160

/-- `record[A020639(n+2)]+2^(n+1)` -/
def P6931726126302962207.Spec : Prop :=
  ∀ n, P6931726126302962207.a n = A265160 (n + 1)

end A265160

/-! ## A265160.P13089216961459220500

`A048578(n)+A006093(n+1)`
-/

namespace A265160.P13089216961459220500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048578 n + A006093 (n + 1)

end

end A265160.P13089216961459220500

namespace A265160

/-- `A048578(n)+A006093(n+1)` -/
def P13089216961459220500.Spec : Prop :=
  ∀ n, P13089216961459220500.a n = A265160 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13089216961459220500.correct : P13089216961459220500.Spec := by
  intro n
  simp only [A265160, Nat.add_sub_cancel, A265160.P13089216961459220500.a, A265160.P10322053366351731000.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A048578, A048578.P13686089786535013419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A265160

/-! ## A265160.P6493086858031899429

`A126646(n)+A008864(n+1)`
-/

namespace A265160.P6493086858031899429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n + A008864 (n + 1)

end

end A265160.P6493086858031899429

namespace A265160

/-- `A126646(n)+A008864(n+1)` -/
def P6493086858031899429.Spec : Prop :=
  ∀ n, P6493086858031899429.a n = A265160 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6493086858031899429.correct : P6493086858031899429.Spec := by
  intro n
  simp only [A265160, Nat.add_sub_cancel, A265160.P6493086858031899429.a, A265160.P10322053366351731000.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A126646, A126646.P3746310572697910447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A265160

/-! ## A265160.P16096142351054848297

`A198633(n)+A006005(n+1)`
-/

namespace A265160.P16096142351054848297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198633 n + A006005 (n + 1)

end

end A265160.P16096142351054848297

namespace A265160

/-- `A198633(n)+A006005(n+1)` -/
def P16096142351054848297.Spec : Prop :=
  ∀ n, P16096142351054848297.a n = A265160 (n + 1)

end A265160

/-! ## A265160.P7006262652630333776

`A107622(n+1)+A101622(n)`
-/

namespace A265160.P7006262652630333776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107622 (n + 1) + A101622 n

end

end A265160.P7006262652630333776

namespace A265160

/-- `A107622(n+1)+A101622(n)` -/
def P7006262652630333776.Spec : Prop :=
  ∀ n, P7006262652630333776.a n = A265160 (n + 1)

end A265160

/-! ## A265160.P14869013584331551971

`A000040(n+1)+A000079(n+1)`
-/

namespace A265160.P14869013584331551971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + A000079 (n + 1)

end

end A265160.P14869013584331551971

namespace A265160

/-- `A000040(n+1)+A000079(n+1)` -/
def P14869013584331551971.Spec : Prop :=
  ∀ n, P14869013584331551971.a n = A265160 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14869013584331551971.correct : P14869013584331551971.Spec := by
  intro n
  simp only [A265160, Nat.add_sub_cancel, A265160.P14869013584331551971.a, A265160.P10322053366351731000.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A265160

/-! ## A265160.P5963887112047687901

`A028815(n+1)+A000225(n+1)`
-/

namespace A265160.P5963887112047687901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 (n + 1) + A000225 (n + 1)

end

end A265160.P5963887112047687901

namespace A265160

/-- `A028815(n+1)+A000225(n+1)` -/
def P5963887112047687901.Spec : Prop :=
  ∀ n, P5963887112047687901.a n = A265160 (n + 1)

end A265160

/-! ## A265160.P18056348942857936961

`A062777(n+1)+A014193(n+1)`
-/

namespace A265160.P18056348942857936961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062777 (n + 1) + A014193 (n + 1)

end

end A265160.P18056348942857936961

namespace A265160

/-- `A062777(n+1)+A014193(n+1)` -/
def P18056348942857936961.Spec : Prop :=
  ∀ n, P18056348942857936961.a n = A265160 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18056348942857936961.correct : P18056348942857936961.Spec := by
  intro n
  simp only [A265160, Nat.add_sub_cancel, A265160.P18056348942857936961.a, A265160.P10322053366351731000.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A014193, A014193.P13203047333368208104.a, A062777, A062777.P8405652242778700290.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A265160

/-! ## A265160.P18077433692707140854

`A173072(n+1)+A131520(n+1)`
-/

namespace A265160.P18077433692707140854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173072 (n + 1) + A131520 (n + 1)

end

end A265160.P18077433692707140854

namespace A265160

/-- `A173072(n+1)+A131520(n+1)` -/
def P18077433692707140854.Spec : Prop :=
  ∀ n, P18077433692707140854.a n = A265160 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18077433692707140854.correct : P18077433692707140854.Spec := by
  intro n
  simp only [A265160, Nat.add_sub_cancel, A265160.P18077433692707140854.a, A265160.P10322053366351731000.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A131520, A131520.P18113647192679955461.a, A173072, A173072.P15776542700832946734.a, A006127, A006127.P13800088188431216723.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A265160

/-! ## A265160.P7250060422547566013

`A158611(n+3)+A000079(n+1)`
-/

namespace A265160.P7250060422547566013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 3) + A000079 (n + 1)

end

end A265160.P7250060422547566013

namespace A265160

/-- `A158611(n+3)+A000079(n+1)` -/
def P7250060422547566013.Spec : Prop :=
  ∀ n, P7250060422547566013.a n = A265160 (n + 1)

end A265160

/-! ## A265160.P18298224080976355598

`A000040(n+1)-A152166(2*n+1)`
-/

namespace A265160.P18298224080976355598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A152166 (2 * n + 1)

end

end A265160.P18298224080976355598

namespace A265160

/-- `A000040(n+1)-A152166(2*n+1)` -/
def P18298224080976355598.Spec : Prop :=
  ∀ n, P18298224080976355598.a n = A265160 (n + 1)

end A265160

/-!
# A265161: Array A read by upward antidiagonals in which the entry in row n and column k is defined by A(n,k) = (3/2)*(3^k - 1) + A265159(n,k), n,k >= 1.

The programs for A265161, there is no canonical definition to state claims against.
-/

/-! ## A265161.P2383986337873097665

`A089118(2*A135764(n+1))`
-/

namespace A265161.P2383986337873097665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089118 (2 * A135764 (n + 1)).toNat

end

end A265161.P2383986337873097665

/-! ## A265161.P10377983986851625041

`A265159(n+1)+A085296(A135764(n+1))`
-/

namespace A265161.P10377983986851625041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265159 (n + 1) + A085296 (A135764 (n + 1)).toNat

end

end A265161.P10377983986851625041

/-! ## A265161.P10816488528601873810

`A356426(2*A135764(n+1))+A085296(A135764(n+1))`
-/

namespace A265161.P10816488528601873810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356426 (2 * A135764 (n + 1)).toNat + A085296 (A135764 (n + 1)).toNat

end

end A265161.P10816488528601873810

/-! ## A265161.P2030011102044624337

`A085296(A135764(n+1))+A003278(4*A135764(n+1))`
-/

namespace A265161.P2030011102044624337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085296 (A135764 (n + 1)).toNat + A003278 (4 * A135764 (n + 1)).toNat

end

end A265161.P2030011102044624337

/-! ## A265161.P16895154867475400675

`A186776(4*A135764(n+1))+A085296(A135764(n+1))`
-/

namespace A265161.P16895154867475400675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186776 (4 * A135764 (n + 1)).toNat + A085296 (A135764 (n + 1)).toNat

end

end A265161.P16895154867475400675

/-!
# A265164: Sum of the n-th row of the array A265163(n, k).

The programs for A265164, there is no canonical definition to state claims against.
-/

/-! ## A265164.P11293903816784108807

`or(A242003(n+2), A293304(A096224(n+1)))`
-/

namespace A265164.P11293903816784108807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A242003 (n + 2)) (A293304 (A096224 (n + 1)).toNat)

end

end A265164.P11293903816784108807

/-!
# A265165: a(n) = sum of the n-th column of the array A265163(n,k). See Comments for more details.

The programs for A265165, there is no canonical definition to state claims against.
-/

/-! ## A265165.P15659936798455899313

`A002264((3*n-1)*a(n-1)-a(n-2))` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A265165.P15659936798455899313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  A002264 (((3 * n : ℤ) - 1) * a (n - 1) - a (n - 2)).toNat

end

end A265165.P15659936798455899313

/-! ## A265165.P8517491205525051088

`A008647(n*A346747(n))`
-/

namespace A265165.P8517491205525051088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008647 ((n : ℤ) * A346747 n).toNat

end

end A265165.P8517491205525051088

/-! ## A265165.P13099418171275649785

`A219652(ceil((A000670(n)-and(3, n))/4))`
-/

namespace A265165.P13099418171275649785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219652 ⌈(A000670 n - (Nat.land 3 n : ℤ) : ℚ) / 4⌉.toNat

end

end A265165.P13099418171275649785

/-!
# A265166: Numbers n such that 2^n-1 and 5^n-1 are coprime.

The programs for A265166, there is no canonical definition to state claims against.
-/

/-! ## A265166.P9059583277736609453

`eq[1, A214180(1+n)]+1`
-/

namespace A265166.P9059583277736609453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214180 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A265166.P9059583277736609453

/-! ## A265166.P14415503852368371627

`eq[1, A270390(1+n)]+1`
-/

namespace A265166.P14415503852368371627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270390 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A265166.P14415503852368371627

/-! ## A265166.P11049252303132265363

`lt[A214180(n+1), 2]+1`
-/

namespace A265166.P11049252303132265363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214180 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A265166.P11049252303132265363

/-! ## A265166.P13135419047069768400

`filter[2*n+1, A214180(#)]`
-/

namespace A265166.P13135419047069768400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A214180 (f1 j) = 1) n)

end

end A265166.P13135419047069768400

/-! ## A265166.P1750820825715517110

`filter[2*n+1, A270390(#)]`
-/

namespace A265166.P1750820825715517110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A270390 (f1 j) = 1) n)

end

end A265166.P1750820825715517110

/-! ## A265166.P13731820993637006385

`eq[n%2, A270390(or(1, n))]`
-/

namespace A265166.P13731820993637006385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270390 (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A265166.P13731820993637006385

/-! ## A265166.P11268020911248500686

`record[(n+2)/A214180(n+2)]`
-/

namespace A265166.P11268020911248500686
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A214180 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265166.P11268020911248500686

/-! ## A265166.P12753988456716328101

`A004442(eq[1, A214180(n+1)])`
-/

namespace A265166.P12753988456716328101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214180 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A265166.P12753988456716328101

/-! ## A265166.P7862977516266171867

`A097062(eq[1, A214180(n+1)])`
-/

namespace A265166.P7862977516266171867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214180 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097062 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A265166.P7862977516266171867

/-!
# A265167: Number of n X 2 arrays containing 2 copies of 0..n-1 with no equal horizontal or vertical neighbors and new values introduced sequentially from 0.

The programs for A265167, there is no canonical definition to state claims against.
-/

/-! ## A265167.P13103602087123108506

`A264952(n+1)/(n+1)!`
-/

namespace A265167.P13103602087123108506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264952 (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A265167.P13103602087123108506

/-! ## A265167.P11137300583857505289

`A264952(n+1)/Δ[A007489(n)]`
-/

namespace A265167.P11137300583857505289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007489 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264952 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A265167.P11137300583857505289

/-! ## A265167.P17719512741569037201

`A264952(n+1)/record[A123361(n)]`
-/

namespace A265167.P17719512741569037201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123361 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264952 (n + 1) : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ)

end

end A265167.P17719512741569037201

/-! ## A265167.P10403808882305044779

`A264952(n+1)/A000142(n+1)`
-/

namespace A265167.P10403808882305044779
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264952 (n + 1) : ℚ) / (A000142 (n + 1) : ℚ)

end

end A265167.P10403808882305044779

/-! ## A265167.P9837528348367179374

`A325753(∑[1+n])`
-/

namespace A265167.P9837528348367179374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325753 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A265167.P9837528348367179374

/-!
# A265168: Number of n X 3 arrays containing 3 copies of 0..n-1 with no equal horizontal or vertical neighbors and new values introduced sequentially from 0.

The programs for A265168, there is no canonical definition to state claims against.
-/

/-! ## A265168.P1797705721495041954

`A265170(∑[n+3]+1)`
-/

namespace A265168.P1797705721495041954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265170 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A265168.P1797705721495041954

/-! ## A265168.P14318732359295402959

`A264953(n+1)/(n+1)!`
-/

namespace A265168.P14318732359295402959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264953 (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)

end

end A265168.P14318732359295402959

/-! ## A265168.P7459969198248603871

`A264953(n+1)/A253284(∑[n])`
-/

namespace A265168.P7459969198248603871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264953 (n + 1) : ℚ) / (A253284 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A265168.P7459969198248603871

/-! ## A265168.P14656605060159303368

`A264953(n+1)/Δ[A007489(n)]`
-/

namespace A265168.P14656605060159303368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007489 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264953 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A265168.P14656605060159303368

/-!
# A265169: Number of nX4 arrays of permutations of 4 copies of 0..n-1 with no equal horizontal or vertical neighbors and new values introduced sequentially from 0.

The programs for A265169, there is no canonical definition to state claims against.
-/

/-! ## A265169.P17563358722377576512

`A265170(∑[n+4]+3)`
-/

namespace A265169.P17563358722377576512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265170 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A265169.P17563358722377576512

/-! ## A265169.P16510562748613707585

`record[floor(A265170(n+1)/A058876(n+5))]`
-/

namespace A265169.P16510562748613707585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A265170 (n + 1) : ℚ) / (A058876 (n + 5) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265169.P16510562748613707585

/-!
# A265170: T(n,k)=Number of nXk arrays containing k copies of 0..n-1 with no equal horizontal or vertical neighbors and new values introduced sequentially from 0.

The programs for A265170, there is no canonical definition to state claims against.
-/

/-! ## A265170.P13144205718665213219

`A264954(n+1)/A166350(n+1)`
-/

namespace A265170.P13144205718665213219
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264954 (n + 1) : ℚ) / (A166350 (n + 1) : ℚ)

end

end A265170.P13144205718665213219

/-! ## A265170.P318955998234369208

`A264954(n+1)/A002260(n+1)!`
-/

namespace A265170.P318955998234369208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264954 (n + 1) : ℚ) / (Nat.factorial (A002260 (n + 1)).toNat : ℚ)

end

end A265170.P318955998234369208

/-! ## A265170.P4132825382894175018

`A264954(n+1)/A214078(A133819(n+1))`
-/

namespace A265170.P4132825382894175018
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264954 (n + 1) : ℚ) / (A214078 (A133819 (n + 1)).toNat : ℚ)

end

end A265170.P4132825382894175018

/-! ## A265170.P7641378665921684040

`A264954(n+1)/A214078(A002260(n+1)²)`
-/

namespace A265170.P7641378665921684040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264954 (n + 1) : ℚ) / (A214078 (A002260 (n + 1) ^ 2).toNat : ℚ)

end

end A265170.P7641378665921684040

/-! ## A265170.P864344329193135913

`A264954(n+1)/A000142(sqrt(A133819(n+1)))`
-/

namespace A265170.P864344329193135913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264954 (n + 1) : ℚ) / (A000142 (SequenceMachineLib.roundAway (Real.sqrt (A133819 (n + 1) : ℝ))).toNat : ℚ)

end

end A265170.P864344329193135913

/-! ## A265170.P5208854871266223420

`A264954(n+1)/A004736(A038722(n+1))!`
-/

namespace A265170.P5208854871266223420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264954 (n + 1) : ℚ) / (Nat.factorial (A004736 (A038722 (n + 1)).toNat).toNat : ℚ)

end

end A265170.P5208854871266223420

/-!
# A265171: Number of 5Xn arrays containing n copies of 0..5-1 with no equal horizontal or vertical neighbors and new values introduced sequentially from 0.

The programs for A265171, there is no canonical definition to state claims against.
-/

/-! ## A265171.P4518053886761195032

`record[ratio[A264957(A193592(n))]]`
-/

namespace A265171.P4518053886761195032
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264957 (A193592 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265171.P4518053886761195032

/-! ## A265171.P10202974075466083078

`A264957(n+1)/A264957(A027828(n))`
-/

namespace A265171.P10202974075466083078
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264957 (n + 1) : ℚ) / (A264957 (A027828 n).toNat : ℚ)

end

end A265171.P10202974075466083078

/-! ## A265171.P6111546911025671155

`A264957(n+1)/A264957(A065648(n))`
-/

namespace A265171.P6111546911025671155
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264957 (n + 1) : ℚ) / (A264957 (A065648 n).toNat : ℚ)

end

end A265171.P6111546911025671155

/-! ## A265171.P935102788522001024

`A264957(n+1)/A264957(A119329(n))`
-/

namespace A265171.P935102788522001024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264957 (n + 1) : ℚ) / (A264957 (A119329 n).toNat : ℚ)

end

end A265171.P935102788522001024

/-!
# A265172: Binary representation of the n-th iteration of the "Rule 90" elementary cellular automaton starting with a single ON (black) cell.

The programs for A265172, there is no canonical definition to state claims against.
-/

/-! ## A265172.P2871630806783593687

`record[A277917(n)]`
-/

namespace A265172.P2871630806783593687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277917 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265172.P2871630806783593687

/-! ## A265172.P16043308298733989735

`A006943(2*n)`
-/

namespace A265172.P16043308298733989735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006943 (2 * n)

end

end A265172.P16043308298733989735

/-! ## A265172.P8328129938070992486

`record[ceil(A282386(n)/11)]`
-/

namespace A265172.P8328129938070992486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A282386 n : ℚ) / 11⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265172.P8328129938070992486

/-! ## A265172.P9417709267062787231

`record[A282386(n+1)/11]`
-/

namespace A265172.P9417709267062787231
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282386 (n + 1) : ℚ) / 11

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265172.P9417709267062787231

/-! ## A265172.P17158149361586455861

`A006943(A005408(n))/11`
-/

namespace A265172.P17158149361586455861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006943 (A005408 n).toNat : ℚ) / 11

end

end A265172.P17158149361586455861

/-! ## A265172.P2433837389106086253

`record[A006943(A088705(n)+n)]`
-/

namespace A265172.P2433837389106086253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006943 (A088705 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265172.P2433837389106086253

/-! ## A265172.P12876837842641812858

`A006943(A247328(n+1))/11`
-/

namespace A265172.P12876837842641812858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006943 (A247328 (n + 1)).toNat : ℚ) / 11

end

end A265172.P12876837842641812858

/-! ## A265172.P4013949556953264203

`record[gcd(A006943(n+1), A006943(n))]`
-/

namespace A265172.P4013949556953264203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006943 (n + 1)) (A006943 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265172.P4013949556953264203

/-!
# A265173: Number of nX1 0..n*1-1 arrays with upper left zero and lower right n*1-1 and each element differing from its horizontal and vertical neighbors by a power of two.

The programs for A265173, there is no canonical definition to state claims against.
-/

/-! ## A265173.P9118548102882397409

`A265601(∑[n]+1)`
-/

namespace A265173.P9118548102882397409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265601 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A265173.P9118548102882397409

/-! ## A265173.P298637933823524197

`A265494(∑[n]+1)`
-/

namespace A265173.P298637933823524197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265494 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A265173.P298637933823524197

/-! ## A265173.P8452076738608551965

`A265178(∑[n]+1)`
-/

namespace A265173.P8452076738608551965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265178 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A265173.P8452076738608551965

/-! ## A265173.P2507516897216062031

`A265590(∑[n]+1)`
-/

namespace A265173.P2507516897216062031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265590 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A265173.P2507516897216062031

/-! ## A265173.P11034136172319149698

`A265619(∑[n]+1)`
-/

namespace A265173.P11034136172319149698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265619 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A265173.P11034136172319149698

/-!
# A265174: Number of nX2 0..n*2-1 arrays with upper left zero and lower right n*2-1 and each element differing from its horizontal and vertical neighbors by a power of two.

The programs for A265174, there is no canonical definition to state claims against.
-/

/-! ## A265174.P8516421734816101660

`A265178(∑[n+1]+2)`
-/

namespace A265174.P8516421734816101660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265178 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A265174.P8516421734816101660

/-! ## A265174.P9257727068402389594

`record[root(A265178(n+1), A144150(n))]`
-/

namespace A265174.P9257727068402389594
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A265178 (n + 1) : ℝ) ^ (1 / (A144150 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265174.P9257727068402389594

/-! ## A265174.P9439120642200526857

`record[root(A265178(n+1), A307855(n))]`
-/

namespace A265174.P9439120642200526857
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A265178 (n + 1) : ℝ) ^ (1 / (A307855 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265174.P9439120642200526857

/-! ## A265174.P4434357313674747043

`record[gcd(A185158(n+1), A265178(n+1))]`
-/

namespace A265174.P4434357313674747043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A185158 (n + 1)) (A265178 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265174.P4434357313674747043

/-! ## A265174.P8931361727247257032

`record[ratio[A265178(n+1)]*A265601(n+1)]`
-/

namespace A265174.P8931361727247257032
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265178 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ) * (A265601 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265174.P8931361727247257032

/-!
# A265175: Number of nX3 0..n*3-1 arrays with upper left zero and lower right n*3-1 and each element differing from its horizontal and vertical neighbors by a power of two.

The programs for A265175, there is no canonical definition to state claims against.
-/

/-! ## A265175.P6718542057995595387

`A265178(∑[n+2]+4)`
-/

namespace A265175.P6718542057995595387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265178 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A265175.P6718542057995595387

/-!
# A265176: Number of nX4 0..n*4-1 arrays with upper left zero and lower right n*4-1 and each element differing from its horizontal and vertical neighbors by a power of two.

The programs for A265176, there is no canonical definition to state claims against.
-/

/-! ## A265176.P15420189942860716092

`A265178(eq[3, col(n)]+1)`
-/

namespace A265176.P15420189942860716092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265178 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A265176.P15420189942860716092

/-!
# A265177: Number of n X 5 0..n*5-1 arrays with upper left zero and lower right n*5-1 and each element differing from its horizontal and vertical neighbors by a power of two.

The programs for A265177, there is no canonical definition to state claims against.
-/

/-! ## A265177.P384016745289271089

`A265178(A374005(n+1))`
-/

namespace A265177.P384016745289271089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265178 (A374005 (n + 1)).toNat

end

end A265177.P384016745289271089

/-!
# A265184: a(n) = Sum_{k = 0..n} (-1)^k*prime(k)#, where prime(k)# is the prime factorial function.

The programs for A265184, there is no canonical definition to state claims against.
-/

/-! ## A265184.P15015151336207357304

`∑[(-1)^n*∏[eq[n, ∏{d}[n, #]]]]`
-/

namespace A265184.P15015151336207357304
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f5 n), d

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j = f4 j) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265184.P15015151336207357304

/-! ## A265184.P264115997539239101

`∑[∏[eq[n, ∏{d}[n, #]]]/(-1)^n]`
-/

namespace A265184.P264115997539239101
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f5 n), d

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j = f4 j) n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265184.P264115997539239101

/-! ## A265184.P6105724145303492688

`∑[A070918(∑[n])]`
-/

namespace A265184.P6105724145303492688
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070918 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265184.P6105724145303492688

/-! ## A265184.P9007985361021292909

`∑[A002110(n)*(-1)^n]`
-/

namespace A265184.P9007985361021292909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265184.P9007985361021292909

/-! ## A265184.P11098027513842061675

`∑[(-1)^n*A121281(∑[n])]`
-/

namespace A265184.P11098027513842061675
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A121281 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265184.P11098027513842061675

/-! ## A265184.P6371075333216059170

`∑[(-1)^n*A246868(∑[n])]`
-/

namespace A265184.P6371075333216059170
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A246868 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265184.P6371075333216059170

/-! ## A265184.P5396061883732879670

`∑[record[A096334(n)]*(-1)^n]`
-/

namespace A265184.P5396061883732879670
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096334 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265184.P5396061883732879670

/-! ## A265184.P2654325467722912940

`∑[-(a(n-1)*A000040(n))]` with `a(0)=1`
-/

namespace A265184.P2654325467722912940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -(f1 (n - 1) * A000040 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265184.P2654325467722912940

/-!
# A265185: Non-vanishing traces of the powers of the adjacency matrix for the simple Lie algebra B_4: 2 * ((2 + sqrt(2))^n + (2 - sqrt(2))^n).

The programs for A265185, the canonical program `A265185.P13911797425153417806` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265185 has offset 0).

The definition of A265185 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A265185.P6008600066335892824

`ogf((4-8x)/(1-4x+2x^2))`
-/

namespace A265185.P6008600066335892824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -8] [1, -4, 2] n

end

end A265185.P6008600066335892824

namespace A265185

/-- `ogf((4-8x)/(1-4x+2x^2))` -/
def P6008600066335892824.Spec : Prop :=
  ∀ n, P6008600066335892824.a n = A265185 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6008600066335892824.correct : P6008600066335892824.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A265185, Nat.add_sub_cancel, A265185.P6008600066335892824.a, A265185.P13911797425153417806.a, A056236, A056236.P4307867653412060877.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [4, -8] [1, -4, 2] [1] [1, -4, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A265185

/-! ## A265185.P13911797425153417806

`2*A056236(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A265185

/-- `2*A056236(n)` -/
def P13911797425153417806.Spec : Prop :=
  ∀ n, P13911797425153417806.a n = A265185 n

theorem P13911797425153417806.correct : P13911797425153417806.Spec := by
  intro n
  simp only [A265185]

end A265185

/-! ## A265185.P16916009193549311353

`4*A006012(n)`
-/

namespace A265185.P16916009193549311353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A006012 n

end

end A265185.P16916009193549311353

namespace A265185

/-- `4*A006012(n)` -/
def P16916009193549311353.Spec : Prop :=
  ∀ n, P16916009193549311353.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16916009193549311353.correct : P16916009193549311353.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P16916009193549311353.a, A265185.P13911797425153417806.a] [A006012, A006012.P2662888881248971976.a, A056236, A056236.P4307867653412060877.a]

end A265185

/-! ## A265185.P9707483038969533220

`2*2^(2*n)*(cos(π/8)^(2*n)+cos(3*π/8)^(2*n))`
-/

namespace A265185.P9707483038969533220
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * 2 ^ (2 * n) : ℝ) * (Real.cos (Real.pi / 8) ^ (2 * n) + Real.cos (3 * Real.pi / 8) ^ (2 * n))

end

end A265185.P9707483038969533220

namespace A265185

/-- `2*2^(2*n)*(cos(π/8)^(2*n)+cos(3*π/8)^(2*n))` -/
def P9707483038969533220.Spec : Prop :=
  ∀ n, P9707483038969533220.a n = (A265185 n : ℝ)

end A265185

/-! ## A265185.P15218512180112296610

`2*(2*a(n-1)-a(n-2))` with `a(0)=4, a(1)=8`
-/

namespace A265185.P15218512180112296610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 8] fun n a =>
  2 * (2 * a (n - 1) - a (n - 2))

end

end A265185.P15218512180112296610

namespace A265185

/-- `2*(2*a(n-1)-a(n-2))` -/
def P15218512180112296610.Spec : Prop :=
  ∀ n, P15218512180112296610.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15218512180112296610.correct : P15218512180112296610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P15218512180112296610.a, A265185.P13911797425153417806.a] [A056236, A056236.P4307867653412060877.a]

end A265185

/-! ## A265185.P6392076582663135484

`2*((2+sqrt(2))^n+(2-sqrt(2))^n)`
-/

namespace A265185.P6392076582663135484
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * ((2 + Real.sqrt (2 : ℝ)) ^ n + (2 - Real.sqrt (2 : ℝ)) ^ n)

end

end A265185.P6392076582663135484

namespace A265185

/-- `2*((2+sqrt(2))^n+(2-sqrt(2))^n)` -/
def P6392076582663135484.Spec : Prop :=
  ∀ n, P6392076582663135484.a n = (A265185 n : ℝ)

end A265185

/-! ## A265185.P12737702158070918992

`∑[4*A204089(n)]`
-/

namespace A265185.P12737702158070918992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A204089 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265185.P12737702158070918992

namespace A265185

/-- `∑[4*A204089(n)]` -/
def P12737702158070918992.Spec : Prop :=
  ∀ n, P12737702158070918992.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12737702158070918992.correct : P12737702158070918992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P12737702158070918992.f1, A265185.P12737702158070918992.a, A265185.P13911797425153417806.a] [A056236, A056236.P4307867653412060877.a, A204089, A204089.P13946411282974147177.a]

end A265185

/-! ## A265185.P1477235550293986361

`Δ[2*A293067(n+1)]`
-/

namespace A265185.P1477235550293986361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A293067 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A265185.P1477235550293986361

namespace A265185

/-- `Δ[2*A293067(n+1)]` -/
def P1477235550293986361.Spec : Prop :=
  ∀ n, P1477235550293986361.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1477235550293986361.correct : P1477235550293986361.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P1477235550293986361.f1, A265185.P1477235550293986361.a, A265185.P13911797425153417806.a] [A056236, A056236.P4307867653412060877.a, A293067, A293067.P17129522566663133156.a]

end A265185

/-! ## A265185.P293358323935737384

`Δ[4*A087161(n+1)]`
-/

namespace A265185.P293358323935737384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A087161 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A265185.P293358323935737384

namespace A265185

/-- `Δ[4*A087161(n+1)]` -/
def P293358323935737384.Spec : Prop :=
  ∀ n, P293358323935737384.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P293358323935737384.correct : P293358323935737384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P293358323935737384.f1, A265185.P293358323935737384.a, A265185.P13911797425153417806.a] [A056236, A056236.P4307867653412060877.a, A087161, A087161.P2325327063467961189.a]

end A265185

/-! ## A265185.P15669212495693585762

`A162269(n)-A007070(n)`
-/

namespace A265185.P15669212495693585762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162269 n - A007070 n

end

end A265185.P15669212495693585762

namespace A265185

/-- `A162269(n)-A007070(n)` -/
def P15669212495693585762.Spec : Prop :=
  ∀ n, P15669212495693585762.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15669212495693585762.correct : P15669212495693585762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P15669212495693585762.a, A265185.P13911797425153417806.a] [A007070, A007070.P13442380677436507997.a, A056236, A056236.P4307867653412060877.a, A162269, A162269.P14473438648630511739.a]

end A265185

/-! ## A265185.P17903705828256918171

`A163608(n)-A111566(n)`
-/

namespace A265185.P17903705828256918171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163608 n - A111566 n

end

end A265185.P17903705828256918171

namespace A265185

/-- `A163608(n)-A111566(n)` -/
def P17903705828256918171.Spec : Prop :=
  ∀ n, P17903705828256918171.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17903705828256918171.correct : P17903705828256918171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P17903705828256918171.a, A265185.P13911797425153417806.a] [A056236, A056236.P4307867653412060877.a, A111566, A111566.P8945683267204842856.a, A163608, A163608.P1663082391884477451.a]

end A265185

/-! ## A265185.P10185495882130324293

`A162269(n)-A204089(n+1)`
-/

namespace A265185.P10185495882130324293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162269 n - A204089 (n + 1)

end

end A265185.P10185495882130324293

namespace A265185

/-- `A162269(n)-A204089(n+1)` -/
def P10185495882130324293.Spec : Prop :=
  ∀ n, P10185495882130324293.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10185495882130324293.correct : P10185495882130324293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P10185495882130324293.a, A265185.P13911797425153417806.a] [A056236, A056236.P4307867653412060877.a, A162269, A162269.P14473438648630511739.a, A204089, A204089.P13946411282974147177.a]

end A265185

/-! ## A265185.P363233293452321065

`A106731(n)+2*A161941(n)`
-/

namespace A265185.P363233293452321065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106731 n + 2 * A161941 n

end

end A265185.P363233293452321065

namespace A265185

/-- `A106731(n)+2*A161941(n)` -/
def P363233293452321065.Spec : Prop :=
  ∀ n, P363233293452321065.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P363233293452321065.correct : P363233293452321065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P363233293452321065.a, A265185.P13911797425153417806.a] [A056236, A056236.P4307867653412060877.a, A106731, A106731.P2851070938052538552.a, A161941, A161941.P13477428835857928440.a]

end A265185

/-! ## A265185.P17553862090894103012

`A162269(n)-A007068(2*n+1)`
-/

namespace A265185.P17553862090894103012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162269 n - A007068 (2 * n + 1)

end

end A265185.P17553862090894103012

namespace A265185

/-- `A162269(n)-A007068(2*n+1)` -/
def P17553862090894103012.Spec : Prop :=
  ∀ n, P17553862090894103012.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17553862090894103012.correct : P17553862090894103012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P17553862090894103012.a, A265185.P13911797425153417806.a] [A007068, A007068.P13868158098468142425.a, A056236, A056236.P4307867653412060877.a, A162269, A162269.P14473438648630511739.a]

end A265185

/-! ## A265185.P1734749609313859154

`2*A161941(n)-A060995(n+1)`
-/

namespace A265185.P1734749609313859154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A161941 n - A060995 (n + 1)

end

end A265185.P1734749609313859154

namespace A265185

/-- `2*A161941(n)-A060995(n+1)` -/
def P1734749609313859154.Spec : Prop :=
  ∀ n, P1734749609313859154.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1734749609313859154.correct : P1734749609313859154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P1734749609313859154.a, A265185.P13911797425153417806.a] [A056236, A056236.P4307867653412060877.a, A060995, A060995.P18033901739238950703.a, A161941, A161941.P13477428835857928440.a]

end A265185

/-! ## A265185.P2092730797725543934

`A030435(2*n)+A030435(2*n)`
-/

namespace A265185.P2092730797725543934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030435 (2 * n) + A030435 (2 * n)

end

end A265185.P2092730797725543934

namespace A265185

/-- `A030435(2*n)+A030435(2*n)` -/
def P2092730797725543934.Spec : Prop :=
  ∀ n, P2092730797725543934.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2092730797725543934.correct : P2092730797725543934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P2092730797725543934.a, A265185.P13911797425153417806.a] [A030435, A030435.P15210817315268766902.a, A056236, A056236.P4307867653412060877.a]

end A265185

/-! ## A265185.P906601460346636019

`A006012(n)+A056236(n)+A006012(n)`
-/

namespace A265185.P906601460346636019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006012 n + (A056236 n + A006012 n)

end

end A265185.P906601460346636019

namespace A265185

/-- `A006012(n)+A056236(n)+A006012(n)` -/
def P906601460346636019.Spec : Prop :=
  ∀ n, P906601460346636019.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P906601460346636019.correct : P906601460346636019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P906601460346636019.a, A265185.P13911797425153417806.a] [A006012, A006012.P2662888881248971976.a, A056236, A056236.P4307867653412060877.a]

end A265185

/-! ## A265185.P12068992107027122104

`A106731(n)+A163608(n)-A007070(n)`
-/

namespace A265185.P12068992107027122104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106731 n + (A163608 n - A007070 n)

end

end A265185.P12068992107027122104

namespace A265185

/-- `A106731(n)+A163608(n)-A007070(n)` -/
def P12068992107027122104.Spec : Prop :=
  ∀ n, P12068992107027122104.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12068992107027122104.correct : P12068992107027122104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P12068992107027122104.a, A265185.P13911797425153417806.a] [A007070, A007070.P13442380677436507997.a, A056236, A056236.P4307867653412060877.a, A106731, A106731.P2851070938052538552.a, A163608, A163608.P1663082391884477451.a]

end A265185

/-! ## A265185.P9016478198839516485

`A106731(n)+A106731(n)+A056236(n+1)`
-/

namespace A265185.P9016478198839516485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106731 n + (A106731 n + A056236 (n + 1))

end

end A265185.P9016478198839516485

namespace A265185

/-- `A106731(n)+A106731(n)+A056236(n+1)` -/
def P9016478198839516485.Spec : Prop :=
  ∀ n, P9016478198839516485.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9016478198839516485.correct : P9016478198839516485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P9016478198839516485.a, A265185.P13911797425153417806.a] [A056236, A056236.P4307867653412060877.a, A106731, A106731.P2851070938052538552.a]

end A265185

/-! ## A265185.P2913417242502397189

`A106731(n+1)+A162269(n)+A007070(n)`
-/

namespace A265185.P2913417242502397189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106731 (n + 1) + (A162269 n + A007070 n)

end

end A265185.P2913417242502397189

namespace A265185

/-- `A106731(n+1)+A162269(n)+A007070(n)` -/
def P2913417242502397189.Spec : Prop :=
  ∀ n, P2913417242502397189.a n = A265185 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2913417242502397189.correct : P2913417242502397189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A265185] [A265185.P2913417242502397189.a, A265185.P13911797425153417806.a] [A007070, A007070.P13442380677436507997.a, A056236, A056236.P4307867653412060877.a, A106731, A106731.P2851070938052538552.a, A162269, A162269.P14473438648630511739.a]

end A265185

/-!
# A265186: Triangle read by rows giving successive states of cellular automaton generated by "Rule 175" initiated with a single ON (black) cell.

The programs for A265186, the canonical program `A265186.P6783567592415756402` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265186 has offset 0).

The definition of A265186 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A265186.P8306208760292000892

`char[comp[(1+n)²+2]]`
-/

namespace A265186.P8306208760292000892
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 2 + 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A265186.P8306208760292000892

namespace A265186

/-- `char[comp[(1+n)²+2]]` -/
def P8306208760292000892.Spec : Prop :=
  ∀ n, (P8306208760292000892.a n : ℤ) = A265186 n

end A265186

/-! ## A265186.P16017934428479245142

`xor(1, char[(1+n)²+2])`
-/

namespace A265186.P16017934428479245142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 2 + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f1 j = n then 1 else 0)

end

end A265186.P16017934428479245142

namespace A265186

/-- `xor(1, char[(1+n)²+2])` -/
def P16017934428479245142.Spec : Prop :=
  ∀ n, (P16017934428479245142.a n : ℤ) = A265186 n

end A265186

/-! ## A265186.P422743191772360969

`1-char[or(2, (n+1)²)]`
-/

namespace A265186.P422743191772360969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 ((n + 1) ^ 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A265186.P422743191772360969

namespace A265186

/-- `1-char[or(2, (n+1)²)]` -/
def P422743191772360969.Spec : Prop :=
  ∀ n, P422743191772360969.a n = A265186 n

end A265186

/-! ## A265186.P16419746486707456365

`C(2, char[n²+2]*n)`
-/

namespace A265186.P16419746486707456365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 ((if ∃ j, f1 j = n then 1 else 0) * n)

end

end A265186.P16419746486707456365

namespace A265186

/-- `C(2, char[n²+2]*n)` -/
def P16419746486707456365.Spec : Prop :=
  ∀ n, (P16419746486707456365.a n : ℤ) = A265186 n

end A265186

/-! ## A265186.P10288695096244477910

`dr(1-char[(n+1)²+2])`
-/

namespace A265186.P10288695096244477910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A265186.P10288695096244477910

namespace A265186

/-- `dr(1-char[(n+1)²+2])` -/
def P10288695096244477910.Spec : Prop :=
  ∀ n, (P10288695096244477910.a n : ℤ) = A265186 n

end A265186

/-! ## A265186.P15496767139963924410

`1-char[record[(1-n)²+2]]`
-/

namespace A265186.P15496767139963924410
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2 + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265186.P15496767139963924410

namespace A265186

/-- `1-char[record[(1-n)²+2]]` -/
def P15496767139963924410.Spec : Prop :=
  ∀ n, P15496767139963924410.a n = A265186 n

end A265186

/-! ## A265186.P5895127242843487368

`1-Δ[fp[(n+1)²+3]]`
-/

namespace A265186.P5895127242843487368
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A265186.P5895127242843487368

namespace A265186

/-- `1-Δ[fp[(n+1)²+3]]` -/
def P5895127242843487368.Spec : Prop :=
  ∀ n, P5895127242843487368.a n = A265186 n

end A265186

/-! ## A265186.P6783567592415756402

`ceil(∏{d}[n-2, #/(3-2*n)])`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A265186

/-- `ceil(∏{d}[n-2, #/(3-2*n)])` -/
def P6783567592415756402.Spec : Prop :=
  ∀ n, P6783567592415756402.a n = A265186 n

theorem P6783567592415756402.correct : P6783567592415756402.Spec := by
  intro n
  simp only [A265186]

end A265186

/-! ## A265186.P2672648720792701320

`1-char[∑[ogf((3-3x+2x^2)/(1-2x+x^2))]]`
-/

namespace A265186.P2672648720792701320
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -3, 2] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265186.P2672648720792701320

namespace A265186

/-- `1-char[∑[ogf((3-3x+2x^2)/(1-2x+x^2))]]` -/
def P2672648720792701320.Spec : Prop :=
  ∀ n, P2672648720792701320.a n = A265186 n

end A265186

/-! ## A265186.P11064362397579788388

`char[comp[a(n-1)+2*n+1]]` with `a(0)=3`
-/

namespace A265186.P11064362397579788388
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f2 =>
  f2 (n - 1) + (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A265186.P11064362397579788388

namespace A265186

/-- `char[comp[a(n-1)+2*n+1]]` -/
def P11064362397579788388.Spec : Prop :=
  ∀ n, (P11064362397579788388.a n : ℤ) = A265186 n

end A265186

/-! ## A265186.P3711153177983956987

`val(5*(char[n*(n+2)+3]+1)+1, 2)`
-/

namespace A265186.P3711153177983956987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 2) + 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (5 * ((if ∃ j, f1 j = n then 1 else 0) + 1) + 1) 2

end

end A265186.P3711153177983956987

namespace A265186

/-- `val(5*(char[n*(n+2)+3]+1)+1, 2)` -/
def P3711153177983956987.Spec : Prop :=
  ∀ n, (P3711153177983956987.a n : ℤ) = A265186 n

end A265186

/-! ## A265186.P16114083818496168882

`A267635(xor(2, n))`
-/

namespace A265186.P16114083818496168882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267635 (Nat.xor 2 n)

end

end A265186.P16114083818496168882

namespace A265186

/-- `A267635(xor(2, n))` -/
def P16114083818496168882.Spec : Prop :=
  ∀ n, P16114083818496168882.a n = A265186 n

end A265186

/-! ## A265186.P14772776674358250941

`A267621(abs(1-n))`
-/

namespace A265186.P14772776674358250941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267621 |1 - (n : ℤ)|.toNat

end

end A265186.P14772776674358250941

namespace A265186

/-- `A267621(abs(1-n))` -/
def P14772776674358250941.Spec : Prop :=
  ∀ n, P14772776674358250941.a n = A265186 n

end A265186

/-! ## A265186.P7609644549800119519

`1-char[A133128(n)+1]`
-/

namespace A265186.P7609644549800119519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133128 n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265186.P7609644549800119519

namespace A265186

/-- `1-char[A133128(n)+1]` -/
def P7609644549800119519.Spec : Prop :=
  ∀ n, P7609644549800119519.a n = A265186 n

end A265186

/-! ## A265186.P3815304365288125143

`1-char[A008459(n)+2]`
-/

namespace A265186.P3815304365288125143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008459 n + 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265186.P3815304365288125143

namespace A265186

/-- `1-char[A008459(n)+2]` -/
def P3815304365288125143.Spec : Prop :=
  ∀ n, P3815304365288125143.a n = A265186 n

end A265186

/-! ## A265186.P13543302447441645780

`1-char[A082043(n)+2]`
-/

namespace A265186.P13543302447441645780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082043 n + 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265186.P13543302447441645780

namespace A265186

/-- `1-char[A082043(n)+2]` -/
def P13543302447441645780.Spec : Prop :=
  ∀ n, P13543302447441645780.a n = A265186 n

end A265186

/-! ## A265186.P16678200434022384508

`1-char[A253909(n)+2]`
-/

namespace A265186.P16678200434022384508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253909 n + 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265186.P16678200434022384508

namespace A265186

/-- `1-char[A253909(n)+2]` -/
def P16678200434022384508.Spec : Prop :=
  ∀ n, P16678200434022384508.a n = A265186 n

end A265186

/-! ## A265186.P11798789872947630850

`1-char[A005563(n)+3]`
-/

namespace A265186.P11798789872947630850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n + 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265186.P11798789872947630850

namespace A265186

/-- `1-char[A005563(n)+3]` -/
def P11798789872947630850.Spec : Prop :=
  ∀ n, P11798789872947630850.a n = A265186 n

end A265186

/-! ## A265186.P16299776065427777846

`1-char[A267942(n+3)]`
-/

namespace A265186.P16299776065427777846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267942 (n + 3)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265186.P16299776065427777846

namespace A265186

/-- `1-char[A267942(n+3)]` -/
def P16299776065427777846.Spec : Prop :=
  ∀ n, P16299776065427777846.a n = A265186 n

end A265186

/-! ## A265186.P12946263475715617190

`1-char[A027688(n)+n]`
-/

namespace A265186.P12946263475715617190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027688 n + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A265186.P12946263475715617190

namespace A265186

/-- `1-char[A027688(n)+n]` -/
def P12946263475715617190.Spec : Prop :=
  ∀ n, P12946263475715617190.a n = A265186 n

end A265186

/-!
# A265187: Nonnegative m for which 2*floor(m^2/11) = floor(2*m^2/11).

The programs for A265187, the canonical program `A265187.P4262766928689560207` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265187 has offset 1).

The definition of A265187 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A265187.P4280675656768534942

`ogf((x+x^2+2x^3+x^4+x^5+x^6+2x^7+x^8+x^9)/(1-x-x^9+x^10))`
-/

namespace A265187.P4280675656768534942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A265187.P4280675656768534942

namespace A265187

/-- `ogf((x+x^2+2x^3+x^4+x^5+x^6+2x^7+x^8+x^9)/(1-x-x^9+x^10))` -/
def P4280675656768534942.Spec : Prop :=
  ∀ n, P4280675656768534942.a n = A265187 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4280675656768534942.correct : P4280675656768534942.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A265187, Nat.add_sub_cancel, A265187.P4280675656768534942.a, A265187.P4262766928689560207.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 9 = m + 1 by omega, show m + 1 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A265187

/-! ## A265187.P4262766928689560207

`a(n-1)+a(n-9)-a(n-10)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=4, a(4)=5, a(5)=6, a(6)=7, a(7)=9, a(8)=10, a(9)=11`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A265187

/-- `a(n-1)+a(n-9)-a(n-10)` -/
def P4262766928689560207.Spec : Prop :=
  ∀ n, P4262766928689560207.a n = A265187 (n + 1)

theorem P4262766928689560207.correct : P4262766928689560207.Spec := by
  intro n
  simp only [A265187, Nat.add_sub_cancel]

end A265187

/-! ## A265187.P15041340919181753701

`round(11/9*n)`
-/

namespace A265187.P15041340919181753701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((11 : ℚ) / 9 * (n : ℚ))

end

end A265187.P15041340919181753701

namespace A265187

/-- `round(11/9*n)` -/
def P15041340919181753701.Spec : Prop :=
  ∀ n, P15041340919181753701.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P2058710803857613991

`comp[11+a(n-2)]` with `a(0)=-3, a(1)=3`
-/

namespace A265187.P2058710803857613991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-3, 3] fun n f1 =>
  11 + f1 (n - 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A265187.P2058710803857613991

namespace A265187

/-- `comp[11+a(n-2)]` -/
def P2058710803857613991.Spec : Prop :=
  ∀ n, (P2058710803857613991.a n : ℤ) = A265187 (n + 1)

end A265187

/-! ## A265187.P6926747036617247565

`comp[∑[11-a(n-1)]]` with `a(0)=-20, a(1)=1, a(2)=-6`
-/

namespace A265187.P6926747036617247565
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-20, 1, -6] fun n f2 =>
  11 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A265187.P6926747036617247565

namespace A265187

/-- `comp[∑[11-a(n-1)]]` -/
def P6926747036617247565.Spec : Prop :=
  ∀ n, (P6926747036617247565.a n : ℤ) = A265187 (n + 1)

end A265187

/-! ## A265187.P10074686412421643382

`floor(∑[floor(a(n-3))]/3)` with `a(0)=1, a(1)=4, a(2)=3, a(3)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A265187.P10074686412421643382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 3, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3⌋

end

end A265187.P10074686412421643382

namespace A265187

/-- `floor(∑[floor(a(n-3))]/3)` -/
def P10074686412421643382.Spec : Prop :=
  ∀ n, P10074686412421643382.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P171912892217461271

`floor(A017437(n)/9)`
-/

namespace A265187.P171912892217461271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A017437 n : ℚ) / 9⌋

end

end A265187.P171912892217461271

namespace A265187

/-- `floor(A017437(n)/9)` -/
def P171912892217461271.Spec : Prop :=
  ∀ n, P171912892217461271.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P5971086048582807291

`comp[A299647(n+1)]`
-/

namespace A265187.P5971086048582807291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299647 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A265187.P5971086048582807291

namespace A265187

/-- `comp[A299647(n+1)]` -/
def P5971086048582807291.Spec : Prop :=
  ∀ n, (P5971086048582807291.a n : ℤ) = A265187 (n + 1)

end A265187

/-! ## A265187.P9655622326901287189

`comp[A028835(2*(n+1))+n]`
-/

namespace A265187.P9655622326901287189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028835 (2 * (n + 1)) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A265187.P9655622326901287189

namespace A265187

/-- `comp[A028835(2*(n+1))+n]` -/
def P9655622326901287189.Spec : Prop :=
  ∀ n, (P9655622326901287189.a n : ℤ) = A265187 (n + 1)

end A265187

/-! ## A265187.P17774306794389198361

`comp[A005408(n)+comp[A047299(n+1)]]`
-/

namespace A265187.P17774306794389198361
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047299 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n + (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A265187.P17774306794389198361

namespace A265187

/-- `comp[A005408(n)+comp[A047299(n+1)]]` -/
def P17774306794389198361.Spec : Prop :=
  ∀ n, (P17774306794389198361.a n : ℤ) = A265187 (n + 1)

end A265187

/-! ## A265187.P7121138820762098788

`Δ[A011862(n)]+n`
-/

namespace A265187.P7121138820762098788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011862 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A265187.P7121138820762098788

namespace A265187

/-- `Δ[A011862(n)]+n` -/
def P7121138820762098788.Spec : Prop :=
  ∀ n, P7121138820762098788.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P3124114481490514966

`∑[A144596(n+1)]+n`
-/

namespace A265187.P3124114481490514966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144596 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A265187.P3124114481490514966

namespace A265187

/-- `∑[A144596(n+1)]+n` -/
def P3124114481490514966.Spec : Prop :=
  ∀ n, P3124114481490514966.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P3894203113475297844

`A032797(n+3)-3`
-/

namespace A265187.P3894203113475297844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032797 (n + 3) - 3

end

end A265187.P3894203113475297844

namespace A265187

/-- `A032797(n+3)-3` -/
def P3894203113475297844.Spec : Prop :=
  ∀ n, P3894203113475297844.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P4370677539067712252

`A002264(A004523(n+2))+n`
-/

namespace A265187.P4370677539067712252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A004523 (n + 2)).toNat + (n : ℤ)

end

end A265187.P4370677539067712252

namespace A265187

/-- `A002264(A004523(n+2))+n` -/
def P4370677539067712252.Spec : Prop :=
  ∀ n, P4370677539067712252.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P9102543827860939293

`A002264(A154958(2*n))+n`
-/

namespace A265187.P9102543827860939293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A154958 (2 * n)).toNat + (n : ℤ)

end

end A265187.P9102543827860939293

namespace A265187

/-- `A002264(A154958(2*n))+n` -/
def P9102543827860939293.Spec : Prop :=
  ∀ n, P9102543827860939293.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P3215195980949023903

`A002264(A008620(2*n+1))+n`
-/

namespace A265187.P3215195980949023903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A008620 (2 * n + 1)).toNat + (n : ℤ)

end

end A265187.P3215195980949023903

namespace A265187

/-- `A002264(A008620(2*n+1))+n` -/
def P3215195980949023903.Spec : Prop :=
  ∀ n, P3215195980949023903.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P6347805970821230112

`A008615(A285872(2*n+1))+n`
-/

namespace A265187.P6347805970821230112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A285872 (2 * n + 1)).toNat + (n : ℤ)

end

end A265187.P6347805970821230112

namespace A265187

/-- `A008615(A285872(2*n+1))+n` -/
def P6347805970821230112.Spec : Prop :=
  ∀ n, P6347805970821230112.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P13940284457602114074

`2*n-A002264(A260307(2*n))`
-/

namespace A265187.P13940284457602114074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A002264 (A260307 (2 * n)).toNat

end

end A265187.P13940284457602114074

namespace A265187

/-- `2*n-A002264(A260307(2*n))` -/
def P13940284457602114074.Spec : Prop :=
  ∀ n, P13940284457602114074.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P7238970945424682080

`A057367(A004523(2*n+1)+2*n+1)`
-/

namespace A265187.P7238970945424682080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057367 (A004523 (2 * n + 1) + (2 * n + 1 : ℤ)).toNat

end

end A265187.P7238970945424682080

namespace A265187

/-- `A057367(A004523(2*n+1)+2*n+1)` -/
def P7238970945424682080.Spec : Prop :=
  ∀ n, P7238970945424682080.a n = A265187 (n + 1)

end A265187

/-! ## A265187.P6341473975234504858

`A002264(A004773(2*n+1)+n)`
-/

namespace A265187.P6341473975234504858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A004773 (2 * n + 1) + (n : ℤ)).toNat

end

end A265187.P6341473975234504858

namespace A265187

/-- `A002264(A004773(2*n+1)+n)` -/
def P6341473975234504858.Spec : Prop :=
  ∀ n, P6341473975234504858.a n = A265187 (n + 1)

end A265187

/-!
# A265188: Nonnegative m for which 3*floor(m^2/11) = floor(3*m^2/11).

The programs for A265188, the canonical program `A265188.P10025752816625158049` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A265188 has offset 1).

The definition of A265188 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A265188.P264549032312405053

`ogf((x+4x^2+x^3+4x^4+x^5)/(1-x-x^5+x^6))`
-/

namespace A265188.P264549032312405053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 1, 4, 1] [1, -1, 0, 0, 0, -1, 1] n

end

end A265188.P264549032312405053

namespace A265188

/-- `ogf((x+4x^2+x^3+4x^4+x^5)/(1-x-x^5+x^6))` -/
def P264549032312405053.Spec : Prop :=
  ∀ n, P264549032312405053.a n = A265188 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P264549032312405053.correct : P264549032312405053.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A265188, Nat.add_sub_cancel, A265188.P264549032312405053.a, A265188.P10025752816625158049.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A265188

/-! ## A265188.P10025752816625158049

`a(n-1)+a(n-5)-a(n-6)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=6, a(4)=10, a(5)=11`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A265188

/-- `a(n-1)+a(n-5)-a(n-6)` -/
def P10025752816625158049.Spec : Prop :=
  ∀ n, P10025752816625158049.a n = A265188 (n + 1)

theorem P10025752816625158049.correct : P10025752816625158049.Spec := by
  intro n
  simp only [A265188, Nat.add_sub_cancel]

end A265188

/-! ## A265188.P12444334432147456612

`3*round(2*n/5)+n`
-/

namespace A265188.P12444334432147456612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.roundAway (2 * ((n : ℚ) / 5)) + (n : ℤ)

end

end A265188.P12444334432147456612

namespace A265188

/-- `3*round(2*n/5)+n` -/
def P12444334432147456612.Spec : Prop :=
  ∀ n, P12444334432147456612.a n = A265188 (n + 1)

end A265188

/-! ## A265188.P8122631841228058525

`∑[floor(a(n-5))]` with `a(0)=0, a(1)=1, a(2)=4, a(3)=1, a(4)=4, a(5)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A265188.P8122631841228058525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4, 1, 4, 1] fun n f1 =>
  f1 (n - 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265188.P8122631841228058525

namespace A265188

/-- `∑[floor(a(n-5))]` -/
def P8122631841228058525.Spec : Prop :=
  ∀ n, (P8122631841228058525.a n : ℤ) = A265188 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8122631841228058525.correct : P8122631841228058525.Spec := by
  sequence_tactic Tactics.keepers_merged [A265188] [A265188.P8122631841228058525.f1, A265188.P8122631841228058525.a, A265188.P10025752816625158049.a] []

end A265188

/-! ## A265188.P6238417840786196922

`∑[gcd(4, a(n-5))]` with `a(0)=0, a(1)=1, a(2)=4, a(3)=1, a(4)=4, a(5)=1`
-/

namespace A265188.P6238417840786196922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4, 1, 4, 1] fun n f1 =>
  Nat.gcd 4 (f1 (n - 5))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265188.P6238417840786196922

namespace A265188

/-- `∑[gcd(4, a(n-5))]` -/
def P6238417840786196922.Spec : Prop :=
  ∀ n, (P6238417840786196922.a n : ℤ) = A265188 (n + 1)

end A265188

/-! ## A265188.P15840457037075777691

`∑[a(n-5)%5]` with `a(0)=0, a(1)=1, a(2)=4, a(3)=1, a(4)=4, a(5)=1`
-/

namespace A265188.P15840457037075777691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4, 1, 4, 1] fun n f1 =>
  f1 (n - 5) % 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265188.P15840457037075777691

namespace A265188

/-- `∑[a(n-5)%5]` -/
def P15840457037075777691.Spec : Prop :=
  ∀ n, (P15840457037075777691.a n : ℤ) = A265188 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15840457037075777691.correct : P15840457037075777691.Spec := by
  sequence_tactic Tactics.keepers_merged [A265188] [A265188.P15840457037075777691.f1, A265188.P15840457037075777691.a, A265188.P10025752816625158049.a] []

end A265188

/-! ## A265188.P8871070651758912089

`∑[a(n-5)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=4, a(3)=1, a(4)=4, a(5)=1`
-/

namespace A265188.P8871070651758912089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4, 1, 4, 1] fun n f1 =>
  f1 (n - 5) ^ f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A265188.P8871070651758912089

namespace A265188

/-- `∑[a(n-5)^a(n-1)]` -/
def P8871070651758912089.Spec : Prop :=
  ∀ n, (P8871070651758912089.a n : ℤ) = A265188 (n + 1)

end A265188

/-! ## A265188.P15157646036571214809

`eq[A289122(n+1), A289122(n)]`
-/

namespace A265188.P15157646036571214809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289122 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289122 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A265188.P15157646036571214809

namespace A265188

/-- `eq[A289122(n+1), A289122(n)]` -/
def P15157646036571214809.Spec : Prop :=
  ∀ n, (P15157646036571214809.a n : ℤ) = A265188 (n + 1)

end A265188

/-! ## A265188.P3145716897625841629

`A023443(A047534(2*(n+1))-n)`
-/

namespace A265188.P3145716897625841629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A047534 (2 * (n + 1)) - (n : ℤ)).toNat

end

end A265188.P3145716897625841629

namespace A265188

/-- `A023443(A047534(2*(n+1))-n)` -/
def P3145716897625841629.Spec : Prop :=
  ∀ n, P3145716897625841629.a n = A265188 (n + 1)

end A265188

/-! ## A265188.P13751629441058066363

`A008598(n)%A314840(n)`
-/

namespace A265188.P13751629441058066363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008598 n) (A314840 n)

end

end A265188.P13751629441058066363

namespace A265188

/-- `A008598(n)%A314840(n)` -/
def P13751629441058066363.Spec : Prop :=
  ∀ n, P13751629441058066363.a n = A265188 (n + 1)

end A265188

/-! ## A265188.P13410359934889394729

`A008589(n)%A316026(n)`
-/

namespace A265188.P13410359934889394729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008589 n) (A316026 n)

end

end A265188.P13410359934889394729

namespace A265188

/-- `A008589(n)%A316026(n)` -/
def P13410359934889394729.Spec : Prop :=
  ∀ n, P13410359934889394729.a n = A265188 (n + 1)

end A265188

/-! ## A265188.P12605087630065158118

`A008601(n)%A315525(n)`
-/

namespace A265188.P12605087630065158118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008601 n) (A315525 n)

end

end A265188.P12605087630065158118

namespace A265188

/-- `A008601(n)%A315525(n)` -/
def P12605087630065158118.Spec : Prop :=
  ∀ n, P12605087630065158118.a n = A265188 (n + 1)

end A265188

/-! ## A265188.P7436079624453585861

`eq[A310164(n), A310192(n)]`
-/

namespace A265188.P7436079624453585861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310164 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310192 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A265188.P7436079624453585861

namespace A265188

/-- `eq[A310164(n), A310192(n)]` -/
def P7436079624453585861.Spec : Prop :=
  ∀ n, (P7436079624453585861.a n : ℤ) = A265188 (n + 1)

end A265188

/-! ## A265188.P13633687299568971859

`lt[A020639(A312902(n)), 3]`
-/

namespace A265188.P13633687299568971859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A312902 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A265188.P13633687299568971859

namespace A265188

/-- `lt[A020639(A312902(n)), 3]` -/
def P13633687299568971859.Spec : Prop :=
  ∀ n, (P13633687299568971859.a n : ℤ) = A265188 (n + 1)

end A265188

/-! ## A265188.P12563699605525965775

`eq[A311347(n), A312902(n)]`
-/

namespace A265188.P12563699605525965775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311347 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312902 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A265188.P12563699605525965775

namespace A265188

/-- `eq[A311347(n), A312902(n)]` -/
def P12563699605525965775.Spec : Prop :=
  ∀ n, (P12563699605525965775.a n : ℤ) = A265188 (n + 1)

end A265188

/-! ## A265188.P5901784844851435516

`lt[A020639(A313281(n)), 3]`
-/

namespace A265188.P5901784844851435516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A313281 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A265188.P5901784844851435516

namespace A265188

/-- `lt[A020639(A313281(n)), 3]` -/
def P5901784844851435516.Spec : Prop :=
  ∀ n, (P5901784844851435516.a n : ℤ) = A265188 (n + 1)

end A265188

/-! ## A265188.P7721720317435479626

`lt[A020639(A311804(2*n)), 3]`
-/

namespace A265188.P7721720317435479626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A311804 (2 * n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A265188.P7721720317435479626

namespace A265188

/-- `lt[A020639(A311804(2*n)), 3]` -/
def P7721720317435479626.Spec : Prop :=
  ∀ n, (P7721720317435479626.a n : ℤ) = A265188 (n + 1)

end A265188

/-! ## A265188.P14237534073898372137

`A196279(A141694(n))`
-/

namespace A265188.P14237534073898372137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196279 (A141694 n).toNat

end

end A265188.P14237534073898372137

namespace A265188

/-- `A196279(A141694(n))` -/
def P14237534073898372137.Spec : Prop :=
  ∀ n, P14237534073898372137.a n = A265188 (n + 1)

end A265188

/-!
# A265189: Soddy circles: the two circles tangent to each of three mutually tangent circles.

The programs for A265189, there is no canonical definition to state claims against.
-/

/-! ## A265189.P3631129625610484964

`A018300(xor(3, A131260(n+1)))`
-/

namespace A265189.P3631129625610484964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018300 (Int.xor 3 (A131260 (n + 1))).toNat

end

end A265189.P3631129625610484964

/-!
# A265190: Number of nX3 arrays containing 3 copies of 0..n-1 with no equal horizontal or antidiagonal neighbors and new values introduced sequentially from 0.

The programs for A265190, there is no canonical definition to state claims against.
-/

/-! ## A265190.P2262861537235593870

`A265192(∑[n+3]+1)`
-/

namespace A265190.P2262861537235593870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265192 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A265190.P2262861537235593870

/-!
# A265191: Number of nX4 arrays of permutations of 4 copies of 0..n-1 with no equal horizontal or antidiagonal neighbors and new values introduced sequentially from 0.

The programs for A265191, there is no canonical definition to state claims against.
-/

/-! ## A265191.P4098302478887765317

`A265192(A141214(n+1))`
-/

namespace A265191.P4098302478887765317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265192 (A141214 (n + 1)).toNat

end

end A265191.P4098302478887765317

/-!
# A265192: T(n,k)=Number of nXk arrays containing k copies of 0..n-1 with no equal horizontal or antidiagonal neighbors and new values introduced sequentially from 0.

The programs for A265192, there is no canonical definition to state claims against.
-/

/-! ## A265192.P7323679708719897846

`A320353(n)%A002110(A097805(n))`
-/

namespace A265192.P7323679708719897846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A320353 n) (A002110 (A097805 n).toNat)

end

end A265192.P7323679708719897846

/-! ## A265192.P16381683843943857696

`and(A097282(A305752(n)), A269945(n))`
-/

namespace A265192.P16381683843943857696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A097282 (A305752 n).toNat) (A269945 n)

end

end A265192.P16381683843943857696

/-! ## A265192.P10581638498018219000

`and(A345247(A293724(n)), A347306(n+1))`
-/

namespace A265192.P10581638498018219000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A345247 (A293724 n).toNat) (A347306 (n + 1))

end

end A265192.P10581638498018219000

/-! ## A265192.P7983760568088488687

`and(A187186(A263484(3*n+4)), A269945(n))`
-/

namespace A265192.P7983760568088488687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A187186 (A263484 (3 * n + 4)).toNat) (A269945 n)

end

end A265192.P7983760568088488687

/-! ## A265192.P6828601340174547839

`A323591(A286385(2*n+3))+A302953(2^A221971(n))`
-/

namespace A265192.P6828601340174547839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323591 (A286385 (2 * n + 3)).toNat + A302953 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A221971 n : ℤ))).toNat

end

end A265192.P6828601340174547839

/-!
# A265193: Number of 3Xn arrays containing n copies of 0..3-1 with no equal horizontal or antidiagonal neighbors and new values introduced sequentially from 0.

The programs for A265193, there is no canonical definition to state claims against.
-/

/-! ## A265193.P536290760186039022

`A265192(∑[n+2]+4)`
-/

namespace A265193.P536290760186039022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265192 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A265193.P536290760186039022

/-! ## A265193.P12180207955751947038

`record[A265192(A152950(n+1))]`
-/

namespace A265193.P12180207955751947038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265192 (A152950 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265193.P12180207955751947038

/-! ## A265193.P18162623973826282091

`record[gcd(A265192(n+4), A122753(n))]`
-/

namespace A265193.P18162623973826282091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A265192 (n + 4)) (A122753 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265193.P18162623973826282091

/-! ## A265193.P12239474575172213807

`record[A265192(n+5)%A094527(n+4)]`
-/

namespace A265193.P12239474575172213807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A265192 (n + 5)) (A094527 (n + 4))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265193.P12239474575172213807

/-!
# A265194: Number of 4Xn arrays containing n copies of 0..4-1 with no equal horizontal or antidiagonal neighbors and new values introduced sequentially from 0.

The programs for A265194, there is no canonical definition to state claims against.
-/

/-! ## A265194.P4894456533957446751

`A265192(∑[n+3]+7)`
-/

namespace A265194.P4894456533957446751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265192 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A265194.P4894456533957446751

/-! ## A265194.P1997450849718624924

`record[A265192(A167499(n)-1)]`
-/

namespace A265194.P1997450849718624924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265192 (A167499 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265194.P1997450849718624924

/-! ## A265194.P8962835068773952606

`record[A265192(n+5)/A049444(n)]`
-/

namespace A265194.P8962835068773952606
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A265192 (n + 5) : ℚ) / (A049444 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265194.P8962835068773952606

/-!
# A265195: Number of 5Xn arrays containing n copies of 0..5-1 with no equal horizontal or antidiagonal neighbors and new values introduced sequentially from 0.

The programs for A265195, there is no canonical definition to state claims against.
-/

/-! ## A265195.P7937405226245386011

`record[A265192(∑[n]+5)]`
-/

namespace A265195.P7937405226245386011
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265192 (∑ j ∈ Finset.range (n + 1), f2 j + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A265195.P7937405226245386011

/-! ## A265195.P16739168571508923661

`A265192(A167499(n+3))`
-/

namespace A265195.P16739168571508923661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265192 (A167499 (n + 3)).toNat

end

end A265195.P16739168571508923661

/-!
# A265196: Irregular triangle read by rows, where T(n, k) is the coefficient of degree k of the polynomial Product_{j=0..n} (1-x^(3*j+1))*(1-x^(3*j+2)).

The programs for A265196, there is no canonical definition to state claims against.
-/

/-! ## A265196.P12595670472663194256

`A038498(lt[A175056(2*n+3), 2*n])`
-/

namespace A265196.P12595670472663194256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175056 (2 * n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038498 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A265196.P12595670472663194256

/-!
# A265197: Magic sums of 3 X 3 semimagic squares composed of triangular numbers.

The programs for A265197, there is no canonical definition to state claims against.
-/

/-! ## A265197.P372764578669148693

`floor(A269297(n+1)/8)`
-/

namespace A265197.P372764578669148693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A269297 (n + 1) : ℚ) / 8⌋

end

end A265197.P372764578669148693

/-! ## A265197.P15572389604932751779

`A006085(A269297(n+1))`
-/

namespace A265197.P15572389604932751779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006085 (A269297 (n + 1)).toNat

end

end A265197.P15572389604932751779

