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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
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
import Seq.B001.C010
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
import Seq.B002.C008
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
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A129500: a(n) = (A116151(n+1) - A116151(n)) / A002110(n).

The programs for A129500, there is no canonical definition to state claims against.
-/

/-! ## A129500.P13564729364937141983

`(A116151(n+2)-A116151(n+1))/A002110(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129500.P13564729364937141983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116151 (n + 2) - A116151 (n + 1) : ℚ) / (A002110 (n + 1) : ℚ)

end

end A129500.P13564729364937141983

/-! ## A129500.P11670224123288545616

`floor(A116151(n+2)/A002110(n+1))`
-/

namespace A129500.P11670224123288545616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A116151 (n + 2) : ℚ) / (A002110 (n + 1) : ℚ)⌋

end

end A129500.P11670224123288545616

/-! ## A129500.P7005364744076495390

`Δ[A116151(n+1)]/A002110(n+1)`
-/

namespace A129500.P7005364744076495390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116151 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A002110 (n + 1) : ℚ)

end

end A129500.P7005364744076495390

/-!
# A129501: Triangle read by rows: A103994 * A115361 as infinite lower triangular matrices.

The programs for A129501, there is no canonical definition to state claims against.
-/

/-! ## A129501.P14783818826871963396

`A103994(1+n)*A129353(n+1)`
-/

namespace A129501.P14783818826871963396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103994 (1 + n) * A129353 (n + 1)

end

end A129501.P14783818826871963396

/-! ## A129501.P12235409847863548497

`A001511(A010766(n+1))*A103994(n+1)`
-/

namespace A129501.P12235409847863548497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A010766 (n + 1)).toNat * A103994 (n + 1)

end

end A129501.P12235409847863548497

/-! ## A129501.P1003491268666078758

`A001511(A049834(1+n))*A103994(n+1)`
-/

namespace A129501.P1003491268666078758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A049834 (1 + n)).toNat * A103994 (n + 1)

end

end A129501.P1003491268666078758

/-! ## A129501.P13154285222372238256

`A001511(A054531(n+1))*A103994(n+1)`
-/

namespace A129501.P13154285222372238256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A054531 (n + 1)).toNat * A103994 (n + 1)

end

end A129501.P13154285222372238256

/-! ## A129501.P10201261143294265713

`A001511(A051537(n+1))*A103994(n+1)`
-/

namespace A129501.P10201261143294265713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A051537 (n + 1)).toNat * A103994 (n + 1)

end

end A129501.P10201261143294265713

/-!
# A129502: For n=2^k, a(n) = binomial(k + 2, 2), else 0.

The programs for A129502, the canonical program `A129502.P15488364476681640748` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129502 has offset 1).

The definition of A129502 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A104117, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A129502.P15488364476681640748

`∑{d}[n+1, A104117((n+1)/#)*A209229(#)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129502

/-- `∑{d}[n+1, A104117((n+1)/#)*A209229(#)]` -/
def P15488364476681640748.Spec : Prop :=
  ∀ n, P15488364476681640748.a n = A129502 (n + 1)

theorem P15488364476681640748.correct : P15488364476681640748.Spec := by
  intro n
  simp only [A129502, Nat.add_sub_cancel]

end A129502

/-! ## A129502.P1076603220251659018

`Δ[C(ceil(log2(n+1))+2, 3)]`
-/

namespace A129502.P1076603220251659018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (⌈Real.logb 2 (n + 1 : ℝ)⌉ + 2).toNat 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A129502.P1076603220251659018

namespace A129502

/-- `Δ[C(ceil(log2(n+1))+2, 3)]` -/
def P1076603220251659018.Spec : Prop :=
  ∀ n, P1076603220251659018.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P11148051576021613809

`Δ[fp[2^fp[∑[∑[n+1]]]]]`
-/

namespace A129502.P11148051576021613809
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => n < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A129502.P11148051576021613809

namespace A129502

/-- `Δ[fp[2^fp[∑[∑[n+1]]]]]` -/
def P11148051576021613809.Spec : Prop :=
  ∀ n, P11148051576021613809.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P7841169798725584851

`C(val(n+1, 2)+2, 2)*char[2^n-1]`
-/

namespace A129502.P7841169798725584851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.valuation (n + 1) 2 + 2) 2 * (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A129502.P7841169798725584851

namespace A129502

/-- `C(val(n+1, 2)+2, 2)*char[2^n-1]` -/
def P7841169798725584851.Spec : Prop :=
  ∀ n, (P7841169798725584851.a n : ℤ) = A129502 (n + 1)

end A129502

/-! ## A129502.P15369120547776825609

`char[2^n-1]*∑{d}[n+1, val(#, 2)+1]`
-/

namespace A129502.P15369120547776825609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) * (∑ d ∈ Nat.divisors (f2 n), (SequenceMachineLib.valuation d 2 + 1))

end

end A129502.P15369120547776825609

namespace A129502

/-- `char[2^n-1]*∑{d}[n+1, val(#, 2)+1]` -/
def P15369120547776825609.Spec : Prop :=
  ∀ n, (P15369120547776825609.a n : ℤ) = A129502 (n + 1)

end A129502

/-! ## A129502.P449673873530650931

`char[2^n-1]*∏{e}[n+1, C(#+2, 2)]`
-/

namespace A129502.P449673873530650931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) * (∏ p ∈ Nat.primeFactors (f2 n), Nat.choose (Nat.factorization (f2 n) p + 2) 2)

end

end A129502.P449673873530650931

namespace A129502

/-- `char[2^n-1]*∏{e}[n+1, C(#+2, 2)]` -/
def P449673873530650931.Spec : Prop :=
  ∀ n, (P449673873530650931.a n : ℤ) = A129502 (n + 1)

end A129502

/-! ## A129502.P16104853440597266329

`∑{d}[n+1, A317673(#)]`
-/

namespace A129502.P16104853440597266329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A317673 d

end

end A129502.P16104853440597266329

namespace A129502

/-- `∑{d}[n+1, A317673(#)]` -/
def P16104853440597266329.Spec : Prop :=
  ∀ n, P16104853440597266329.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P5757277392792100411

`∑{#}[A104117(n+1), #]`
-/

namespace A129502.P5757277392792100411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104117 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, k

end

end A129502.P5757277392792100411

namespace A129502

/-- `∑{#}[A104117(n+1), #]` -/
def P5757277392792100411.Spec : Prop :=
  ∀ n, (P5757277392792100411.a n : ℤ) = A129502 (n + 1)

end A129502

/-! ## A129502.P16959678372241732944

`Δ[A000292(ceil(log2(n+1)))]`
-/

namespace A129502.P16959678372241732944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 ⌈Real.logb 2 (n + 1 : ℝ)⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129502.P16959678372241732944

namespace A129502

/-- `Δ[A000292(ceil(log2(n+1)))]` -/
def P16959678372241732944.Spec : Prop :=
  ∀ n, P16959678372241732944.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P17986608590404691632

`C(A100995(2*(n+1))+1, 2)`
-/

namespace A129502.P17986608590404691632
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A100995 (2 * (n + 1)) + 1).toNat 2

end

end A129502.P17986608590404691632

namespace A129502

/-- `C(A100995(2*(n+1))+1, 2)` -/
def P17986608590404691632.Spec : Prop :=
  ∀ n, (P17986608590404691632.a n : ℤ) = A129502 (n + 1)

end A129502

/-! ## A129502.P10053779583586257848

`char[2^n-1]*A007425(n+1)`
-/

namespace A129502.P10053779583586257848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A007425 (n + 1)

end

end A129502.P10053779583586257848

namespace A129502

/-- `char[2^n-1]*A007425(n+1)` -/
def P10053779583586257848.Spec : Prop :=
  ∀ n, P10053779583586257848.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P8363492619321100264

`char[2^n-1]*A184389(n+1)`
-/

namespace A129502.P8363492619321100264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A184389 (n + 1)

end

end A129502.P8363492619321100264

namespace A129502

/-- `char[2^n-1]*A184389(n+1)` -/
def P8363492619321100264.Spec : Prop :=
  ∀ n, P8363492619321100264.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P3381562649930213346

`∏{e}[n+1, C(#+2, 2)]*A036987(n)`
-/

namespace A129502.P3381562649930213346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), Nat.choose (Nat.factorization (f1 n) p + 2) 2 : ℕ) : ℤ) * A036987 n

end

end A129502.P3381562649930213346

namespace A129502

/-- `∏{e}[n+1, C(#+2, 2)]*A036987(n)` -/
def P3381562649930213346.Spec : Prop :=
  ∀ n, P3381562649930213346.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P54051450283368161

`char[2^n-1]*A000217(val(n+1, 2)+1)`
-/

namespace A129502.P54051450283368161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A000217 (SequenceMachineLib.valuation (n + 1) 2 + 1)

end

end A129502.P54051450283368161

namespace A129502

/-- `char[2^n-1]*A000217(val(n+1, 2)+1)` -/
def P54051450283368161.Spec : Prop :=
  ∀ n, P54051450283368161.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P3150338765303862349

`A000217(A104117(n+1))`
-/

namespace A129502.P3150338765303862349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A104117 (n + 1)).toNat

end

end A129502.P3150338765303862349

namespace A129502

/-- `A000217(A104117(n+1))` -/
def P3150338765303862349.Spec : Prop :=
  ∀ n, P3150338765303862349.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P13273853545060368608

`A036987(n)*A071018(n)`
-/

namespace A129502.P13273853545060368608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n * A071018 n

end

end A129502.P13273853545060368608

namespace A129502

/-- `A036987(n)*A071018(n)` -/
def P13273853545060368608.Spec : Prop :=
  ∀ n, P13273853545060368608.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P8005476920196595958

`∑{d}[A099894(n), A000005(#)]`
-/

namespace A129502.P8005476920196595958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099894 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000005 d

end

end A129502.P8005476920196595958

namespace A129502

/-- `∑{d}[A099894(n), A000005(#)]` -/
def P8005476920196595958.Spec : Prop :=
  ∀ n, P8005476920196595958.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P10963919042775843264

`∑{d}[A099894(n), A349606(#)]`
-/

namespace A129502.P10963919042775843264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099894 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A349606 d

end

end A129502.P10963919042775843264

namespace A129502

/-- `∑{d}[A099894(n), A349606(#)]` -/
def P10963919042775843264.Spec : Prop :=
  ∀ n, P10963919042775843264.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P14743078465987377961

`A007425(n+1)*A036987(n)`
-/

namespace A129502.P14743078465987377961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007425 (n + 1) * A036987 n

end

end A129502.P14743078465987377961

namespace A129502

/-- `A007425(n+1)*A036987(n)` -/
def P14743078465987377961.Spec : Prop :=
  ∀ n, P14743078465987377961.a n = A129502 (n + 1)

end A129502

/-! ## A129502.P16752091464538486952

`A036987(n)*A067587(n+1)`
-/

namespace A129502.P16752091464538486952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n * A067587 (n + 1)

end

end A129502.P16752091464538486952

namespace A129502

/-- `A036987(n)*A067587(n+1)` -/
def P16752091464538486952.Spec : Prop :=
  ∀ n, P16752091464538486952.a n = A129502 (n + 1)

end A129502

/-!
# A129503: Pascal's Fredholm-Rueppel triangle.

The programs for A129503, there is no canonical definition to state claims against.
-/

/-! ## A129503.P10084398212883307857

`A036987(A002262(n))*A077592(n+1)`
-/

namespace A129503.P10084398212883307857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A002262 n).toNat * A077592 (n + 1)

end

end A129503.P10084398212883307857

/-! ## A129503.P9817486249177717882

`A010055(2*A133819(n+1))*A077592(n+1)`
-/

namespace A129503.P9817486249177717882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010055 (2 * A133819 (n + 1)).toNat * A077592 (n + 1)

end

end A129503.P9817486249177717882

/-! ## A129503.P17129556061603457062

`C(A077592(n+1), A285425(n+1)²)`
-/

namespace A129503.P17129556061603457062
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A077592 (n + 1)).toNat (A285425 (n + 1) ^ 2).toNat

end

end A129503.P17129556061603457062

/-! ## A129503.P10444350709667019885

`A036987(A002262(n))*A343658(n+1)`
-/

namespace A129503.P10444350709667019885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A002262 n).toNat * A343658 (n + 1)

end

end A129503.P10444350709667019885

/-! ## A129503.P12958474211341016618

`A036987(A144328(n+1))*A343658(n+1)`
-/

namespace A129503.P12958474211341016618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (A144328 (n + 1)).toNat * A343658 (n + 1)

end

end A129503.P12958474211341016618

/-! ## A129503.P16296763338544587125

`A077592(n+1)*A209229(A051129(n+1))`
-/

namespace A129503.P16296763338544587125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077592 (n + 1) * A209229 (A051129 (n + 1)).toNat

end

end A129503.P16296763338544587125

/-! ## A129503.P3574292976955863806

`A209229(A051129(n+1))*A343658(n+1)`
-/

namespace A129503.P3574292976955863806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (A051129 (n + 1)).toNat * A343658 (n + 1)

end

end A129503.P3574292976955863806

/-!
# A129504: Row sums of triangle A129503.

The programs for A129504, there is no canonical definition to state claims against.
-/

/-! ## A129504.P18121377506935274465

`A003056(A011782(n)+∑[A008859(n)])`
-/

namespace A129504.P18121377506935274465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008859 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A011782 n + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A129504.P18121377506935274465

/-! ## A129504.P16999633272316107670

`∑[row(A024417(2^n))]`
-/

namespace A129504.P16999633272316107670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A024417 (2 ^ n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129504.P16999633272316107670

/-! ## A129504.P1145978259536373493

`A000194(A067988(n))`
-/

namespace A129504.P1145978259536373493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A067988 n).toNat

end

end A129504.P1145978259536373493

/-! ## A129504.P13194666321803231360

`∑[A316846(A000598(n))]`
-/

namespace A129504.P13194666321803231360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316846 (A000598 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129504.P13194666321803231360

/-! ## A129504.P11544441312887564517

`A003059(A202192(n+1))`
-/

namespace A129504.P11544441312887564517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (A202192 (n + 1)).toNat

end

end A129504.P11544441312887564517

/-!
# A129505: Number of permutations of 2n-1 objects with exactly n cycles.

The programs for A129505, there is no canonical definition to state claims against.
-/

/-! ## A129505.P17468997539749291324

`A094638(∑[4*n]+1)`
-/

namespace A129505.P17468997539749291324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094638 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A129505.P17468997539749291324

/-! ## A129505.P1907914603410544220

`abs(A008276(A001844(n)))`
-/

namespace A129505.P1907914603410544220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008276 (A001844 n).toNat|

end

end A129505.P1907914603410544220

/-! ## A129505.P15342452684737111860

`abs(A008276(∑[A008574(n)]))`
-/

namespace A129505.P15342452684737111860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008276 (∑ j ∈ Finset.range (n + 1), f1 j).toNat|

end

end A129505.P15342452684737111860

/-! ## A129505.P1967233467668031992

`abs(A008276(A016813(∑[n])))`
-/

namespace A129505.P1967233467668031992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008276 (A016813 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat|

end

end A129505.P1967233467668031992

/-! ## A129505.P14242019175671214636

`A008276(A001844(n))*A033999(n)`
-/

namespace A129505.P14242019175671214636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008276 (A001844 n).toNat * A033999 n

end

end A129505.P14242019175671214636

/-!
# A129506: Number of partitions of a {2n-1}-set into n nonempty subsets.

The programs for A129506, the canonical program `A129506.P17404873243389414831` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129506 has offset 1).

The definition of A129506 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A008277, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A129506.P17404873243389414831

`A008277(C(2*(n+1)-1, 2)+n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129506

/-- `A008277(C(2*(n+1)-1, 2)+n+1)` -/
def P17404873243389414831.Spec : Prop :=
  ∀ n, P17404873243389414831.a n = A129506 (n + 1)

theorem P17404873243389414831.correct : P17404873243389414831.Spec := by
  intro n
  simp only [A129506, Nat.add_sub_cancel]

end A129506

/-! ## A129506.P14808168457564899326

`A343278(Δ[n²])`
-/

namespace A129506.P14808168457564899326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343278 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A129506.P14808168457564899326

namespace A129506

/-- `A343278(Δ[n²])` -/
def P14808168457564899326.Spec : Prop :=
  ∀ n, P14808168457564899326.a n = A129506 (n + 1)

end A129506

/-! ## A129506.P349869833986486228

`A156363(∑[n]+n)`
-/

namespace A129506.P349869833986486228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156363 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A129506.P349869833986486228

namespace A129506

/-- `A156363(∑[n]+n)` -/
def P349869833986486228.Spec : Prop :=
  ∀ n, P349869833986486228.a n = A129506 (n + 1)

end A129506

/-! ## A129506.P3643652255304454708

`record[A343278(n*n%2)]`
-/

namespace A129506.P3643652255304454708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343278 (n * (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129506.P3643652255304454708

namespace A129506

/-- `record[A343278(n*n%2)]` -/
def P3643652255304454708.Spec : Prop :=
  ∀ n, P3643652255304454708.a n = A129506 (n + 1)

end A129506

/-! ## A129506.P11059254382262590314

`A048993(2*(n+1)²)`
-/

namespace A129506.P11059254382262590314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048993 (2 * (n + 1) ^ 2)

end

end A129506.P11059254382262590314

namespace A129506

/-- `A048993(2*(n+1)²)` -/
def P11059254382262590314.Spec : Prop :=
  ∀ n, P11059254382262590314.a n = A129506 (n + 1)

end A129506

/-!
# A129507: G.f.: (1+x+x^2-sqrt(1+2x+3x^2-2x^3+x^4))*2.

The programs for A129507, there is no canonical definition to state claims against.
-/

/-! ## A129507.P9150888014912148608

`A129509(n)*4`
-/

namespace A129507.P9150888014912148608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129509 n * 4

end

end A129507.P9150888014912148608

/-! ## A129507.P4931644994460384842

`4*(A154272(1+n)-A239466(n))`
-/

namespace A129507.P4931644994460384842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A154272 (1 + n) - A239466 n)

end

end A129507.P4931644994460384842

/-! ## A129507.P17812362127663855444

`4*(A019590(A052938(n))-A239466(n))`
-/

namespace A129507.P17812362127663855444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A019590 (A052938 n).toNat - A239466 n)

end

end A129507.P17812362127663855444

/-! ## A129507.P8182769661921740343

`4*(abs(A015325(A163985(n)))-A239466(n))`
-/

namespace A129507.P8182769661921740343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (|A015325 (A163985 n).toNat| - A239466 n)

end

end A129507.P8182769661921740343

/-! ## A129507.P16677408982273857992

`4*A049347(A189320(n+1))*A239466(n)`
-/

namespace A129507.P16677408982273857992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A049347 (A189320 (n + 1)).toNat * A239466 n)

end

end A129507.P16677408982273857992

/-! ## A129507.P11442846648577473521

`A129509(n)/(A233583(n+1)/A004277(n))²`
-/

namespace A129507.P11442846648577473521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129509 n : ℚ) / ((A233583 (n + 1) : ℚ) / (A004277 n : ℚ)) ^ 2

end

end A129507.P11442846648577473521

/-! ## A129507.P10674543705757201876

`4*(A000007(A012265(n))-A239466(n))`
-/

namespace A129507.P10674543705757201876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A000007 (A012265 n).toNat - A239466 n)

end

end A129507.P10674543705757201876

/-! ## A129507.P13352901918937479875

`4*(A010054(A052905(n))-A239466(n))`
-/

namespace A129507.P13352901918937479875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A010054 (A052905 n).toNat - A239466 n)

end

end A129507.P13352901918937479875

/-!
# A129508: Numbers k such that 3 and 5 do not divide binomial(2*k, k).

The programs for A129508, there is no canonical definition to state claims against.
-/

/-! ## A129508.P15010976975939837438

`record[abs(A117966(A196748(1+n)))]`
-/

namespace A129508.P15010976975939837438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117966 (A196748 (1 + n)).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129508.P15010976975939837438

/-! ## A129508.P2259348624618156747

`record[A117966(A196748(n+1))*A260196(n)]`
-/

namespace A129508.P2259348624618156747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 (A196748 (n + 1)).toNat * A260196 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129508.P2259348624618156747

/-! ## A129508.P16894951472367204756

`eq[A060372(n), A309991(n)]`
-/

namespace A129508.P16894951472367204756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060372 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309991 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A129508.P16894951472367204756

/-! ## A129508.P4540648717555414696

`eq[A060374(n), A309991(n)]`
-/

namespace A129508.P4540648717555414696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060374 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309991 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A129508.P4540648717555414696

/-!
# A129509: G.f.: (1+x+x^2-sqrt(1+2x+3x^2-2x^3+x^4))/2.

The programs for A129509, there is no canonical definition to state claims against.
-/

/-! ## A129509.P12696737697622142793

`A129507(n)/4`
-/

namespace A129509.P12696737697622142793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129507 n : ℚ) / 4

end

end A129509.P12696737697622142793

/-! ## A129509.P4920596560561355576

`A154272(1+n)-A239466(n)`
-/

namespace A129509.P4920596560561355576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (1 + n) - A239466 n

end

end A129509.P4920596560561355576

/-! ## A129509.P5622229037160586099

`A019590(A052938(n))-A239466(n)`
-/

namespace A129509.P5622229037160586099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (A052938 n).toNat - A239466 n

end

end A129509.P5622229037160586099

/-! ## A129509.P14991295283524211649

`abs(A015325(A163985(n)))-A239466(n)`
-/

namespace A129509.P14991295283524211649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A015325 (A163985 n).toNat| - A239466 n

end

end A129509.P14991295283524211649

/-! ## A129509.P1145540202739242215

`A049347(A189320(n+1))*A239466(n)`
-/

namespace A129509.P1145540202739242215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A189320 (n + 1)).toNat * A239466 n

end

end A129509.P1145540202739242215

/-! ## A129509.P15255801442142677928

`A049347(A189320(n+1)+1)-A239466(n)`
-/

namespace A129509.P15255801442142677928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A189320 (n + 1) + 1).toNat - A239466 n

end

end A129509.P15255801442142677928

/-! ## A129509.P1620570006802137328

`A015325(n)*A015325(A163985(n))-A239466(n)`
-/

namespace A129509.P1620570006802137328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015325 n * A015325 (A163985 n).toNat - A239466 n

end

end A129509.P1620570006802137328

/-! ## A129509.P16858499975799747457

`A000007(A012265(n))-A239466(n)`
-/

namespace A129509.P16858499975799747457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A012265 n).toNat - A239466 n

end

end A129509.P16858499975799747457

/-! ## A129509.P5164881693703571049

`A010054(A052905(n))-A239466(n)`
-/

namespace A129509.P5164881693703571049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A052905 n).toNat - A239466 n

end

end A129509.P5164881693703571049

/-! ## A129509.P12213897659755243379

`-(A239466(n)%A096647(n))`
-/

namespace A129509.P12213897659755243379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.tmod (A239466 n) (A096647 n)

end

end A129509.P12213897659755243379

/-!
# A129510: Number of distinct differences between pairs of distinct divisors of n.

The programs for A129510, there is no canonical definition to state claims against.
-/

/-! ## A129510.P13352206495992539132

`A260152(A187829(n+1))-A000005(n+1)`
-/

namespace A129510.P13352206495992539132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260152 (A187829 (n + 1)).toNat - A000005 (n + 1)

end

end A129510.P13352206495992539132

/-! ## A129510.P13807224333353366430

`A046523(n+1)-A334540(A187829(n+1))`
-/

namespace A129510.P13807224333353366430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (n + 1) - A334540 (A187829 (n + 1)).toNat

end

end A129510.P13807224333353366430

/-! ## A129510.P9186642921537298832

`A260152(A187829(n+1))-(∑{d}[n+1, 1-A000010(#)]+n+1)`
-/

namespace A129510.P9186642921537298832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260152 (A187829 (n + 1)).toNat - (∑ d ∈ Nat.divisors (f1 n), (1 - A000010 d) + (n + 1 : ℤ))

end

end A129510.P9186642921537298832

/-! ## A129510.P15634952630688161702

`A260152(A187829(n+1))-(∑{d}[n+1, 1-#]+A000203(n+1))`
-/

namespace A129510.P15634952630688161702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260152 (A187829 (n + 1)).toNat - (∑ d ∈ Nat.divisors (f1 n), (1 - (d : ℤ)) + A000203 (n + 1))

end

end A129510.P15634952630688161702

/-! ## A129510.P2433520504794183756

`A213725(A229339(3*n+5))+1-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+n`
-/

namespace A129510.P2433520504794183756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213725 (A229339 (3 * n + 5)).toNat : ℚ) + (1 - (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + (n : ℚ))

end

end A129510.P2433520504794183756

/-!
# A129511: Numbers such that all differences between distinct divisors occur exactly once.

The programs for A129511, there is no canonical definition to state claims against.
-/

/-! ## A129511.P2156318633334170751

`comp[A129512(n+1)-1]+1`
-/

namespace A129511.P2156318633334170751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129512 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A129511.P2156318633334170751

/-! ## A129511.P12918357484338615662

`comp[∪[A129512(1+n), A008588(n)]]`
-/

namespace A129511.P12918357484338615662
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129512 (1 + n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A129511.P12918357484338615662

/-! ## A129511.P1339318438704618912

`eq[0, A398435(n+1)]+1`
-/

namespace A129511.P1339318438704618912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398435 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A129511.P1339318438704618912

/-! ## A129511.P10686207769548127548

`eq[1, A398577(n+1)]+1`
-/

namespace A129511.P10686207769548127548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398577 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A129511.P10686207769548127548

/-! ## A129511.P13995915884482729877

`lt[A398435(1+n), 1]+1`
-/

namespace A129511.P13995915884482729877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398435 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A129511.P13995915884482729877

/-! ## A129511.P4702664213934458073

`eq[A066446(n+1), A129510(n+1)]+1`
-/

namespace A129511.P4702664213934458073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066446 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129510 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A129511.P4702664213934458073

/-! ## A129511.P15253986888556506644

`eq[A000005(n+1), A399469(n+1)]+1`
-/

namespace A129511.P15253986888556506644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399469 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A129511.P15253986888556506644

/-! ## A129511.P14681681583935605155

`eq[1, A399470(n+1)]+1`
-/

namespace A129511.P14681681583935605155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399470 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A129511.P14681681583935605155

/-!
# A129512: Numbers with at least two pairs of distinct divisors having equal differences.

The programs for A129512, there is no canonical definition to state claims against.
-/

/-! ## A129512.P242525253472806220

`lt[1, A398577(n+1)]+1`
-/

namespace A129512.P242525253472806220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398577 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A129512.P242525253472806220

/-! ## A129512.P1470088448454710248

`lt[0, sqrt(A398435(n+1))]+1`
-/

namespace A129512.P1470088448454710248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A398435 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n + 1

end

end A129512.P1470088448454710248

/-! ## A129512.P2808683799207308991

`lt[A129510(n+1), A066446(n+1)]+1`
-/

namespace A129512.P2808683799207308991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129510 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066446 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A129512.P2808683799207308991

/-! ## A129512.P7834268128071840533

`lt[A398434(n+1), A000005(n+1)]+1`
-/

namespace A129512.P7834268128071840533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398434 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A129512.P7834268128071840533

/-! ## A129512.P16610550008835784834

`lt[1, A399470(n+1)]+1`
-/

namespace A129512.P16610550008835784834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399470 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A129512.P16610550008835784834

/-!
# A129513: Slowest increasing sequence that starts with 2 and has property that multiplying two consecutive terms gives a number which does not share a digit with either of the two terms.

The programs for A129513, there is no canonical definition to state claims against.
-/

/-! ## A129513.P14464290315771723465

`∑[A124432(A094544(n))]+1`
-/

namespace A129513.P14464290315771723465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124432 (A094544 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A129513.P14464290315771723465

/-! ## A129513.P14438075840842677822

`A040285(Δ[A286834(n)])+n`
-/

namespace A129513.P14438075840842677822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286834 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040285 (f1 (n + 1) - f1 n).toNat + (n : ℤ)

end

end A129513.P14438075840842677822

/-! ## A129513.P7687595184414691754

`∑[A373948(A046802(n+4))]+1`
-/

namespace A129513.P7687595184414691754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373948 (A046802 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A129513.P7687595184414691754

/-! ## A129513.P5893004011267732686

`∑[A186726(A007318(3*n))]+1`
-/

namespace A129513.P5893004011267732686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186726 (A007318 (3 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A129513.P5893004011267732686

/-! ## A129513.P10210230250966688566

`A024646(n)+A020639(A208902(n+1))`
-/

namespace A129513.P10210230250966688566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024646 n + A020639 (A208902 (n + 1)).toNat

end

end A129513.P10210230250966688566

/-!
# A129514: a(n) = gcd(Sum_{k|n} k, Sum_{1<k<n, k does not divide n} k) = gcd(sigma(n), n(n+1)/2 - sigma(n)) = gcd(sigma(n), n(n+1)/2), where sigma(n) = A000203(n).

The programs for A129514, the canonical program `A129514.P17916488608116186945` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129514 has offset 1).

The definition of A129514 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(A000203(n+1), (n+1)*(n+2)/2)` (program `A129514.P17916488608116186945`, by `A129514.P17916488608116186945.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129514.P17916488608116186945

`gcd(A000203(n+1), (n+1)*(n+2)/2)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129514

/-- `gcd(A000203(n+1), (n+1)*(n+2)/2)` -/
def P17916488608116186945.Spec : Prop :=
  ∀ n, (P17916488608116186945.a n : ℤ) = A129514 (n + 1)

theorem P17916488608116186945.correct : P17916488608116186945.Spec := by
  intro n
  simp only [A129514, Nat.add_sub_cancel]

end A129514

/-! ## A129514.P13412763010479496650

`gcd(A000203(n+1), (n+1)*(n+2)/2-A000203(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129514.P13412763010479496650
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (n + 1)) (SequenceMachineLib.roundAway (((n + 1) * (n + 2) : ℚ) / 2 - (A000203 (n + 1) : ℚ)))

end

end A129514.P13412763010479496650

namespace A129514

/-- `gcd(A000203(n+1), (n+1)*(n+2)/2-A000203(n+1))` -/
def P13412763010479496650.Spec : Prop :=
  ∀ n, (P13412763010479496650.a n : ℤ) = A129514 (n + 1)

end A129514

/-! ## A129514.P13630473343154663300

`gcd(∑[1+n], ∑{d}[n+1, #])`
-/

namespace A129514.P13630473343154663300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (∑ d ∈ Nat.divisors (f2 n), d)

end

end A129514.P13630473343154663300

namespace A129514

/-- `gcd(∑[1+n], ∑{d}[n+1, #])` -/
def P13630473343154663300.Spec : Prop :=
  ∀ n, (P13630473343154663300.a n : ℤ) = A129514 (n + 1)

end A129514

/-! ## A129514.P6365660571895223143

`gcd(C(n+2, 2)+∑{d}[n+1, #], C(n+2, 2))`
-/

namespace A129514.P6365660571895223143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.choose (n + 2) 2 + ∑ d ∈ Nat.divisors (f1 n), d) (Nat.choose (n + 2) 2)

end

end A129514.P6365660571895223143

namespace A129514

/-- `gcd(C(n+2, 2)+∑{d}[n+1, #], C(n+2, 2))` -/
def P6365660571895223143.Spec : Prop :=
  ∀ n, (P6365660571895223143.a n : ℤ) = A129514 (n + 1)

end A129514

/-! ## A129514.P6165321818573947160

`gcd(∑{d}[n+1, #], A253145(n))`
-/

namespace A129514.P6165321818573947160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A253145 n)

end

end A129514.P6165321818573947160

namespace A129514

/-- `gcd(∑{d}[n+1, #], A253145(n))` -/
def P6165321818573947160.Spec : Prop :=
  ∀ n, (P6165321818573947160.a n : ℤ) = A129514 (n + 1)

end A129514

/-! ## A129514.P15739388488734907800

`gcd(∑[1+n], Δ[A160664(n)])`
-/

namespace A129514.P15739388488734907800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (f2 (n + 1) - f2 n)

end

end A129514.P15739388488734907800

namespace A129514

/-- `gcd(∑[1+n], Δ[A160664(n)])` -/
def P15739388488734907800.Spec : Prop :=
  ∀ n, (P15739388488734907800.a n : ℤ) = A129514 (n + 1)

end A129514

/-! ## A129514.P2996879893431887963

`gcd(C(n+2, 2), A024816(n+1))`
-/

namespace A129514.P2996879893431887963
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.choose (n + 2) 2 : ℤ) (A024816 (n + 1))

end

end A129514.P2996879893431887963

namespace A129514

/-- `gcd(C(n+2, 2), A024816(n+1))` -/
def P2996879893431887963.Spec : Prop :=
  ∀ n, (P2996879893431887963.a n : ℤ) = A129514 (n + 1)

end A129514

/-! ## A129514.P9114524181885724073

`gcd(∑[n]+1+n, A088580(n+1)-1)`
-/

namespace A129514.P9114524181885724073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ j ∈ Finset.range (n + 1), f1 j + 1 + n : ℕ) : ℤ) (A088580 (n + 1) - 1)

end

end A129514.P9114524181885724073

namespace A129514

/-- `gcd(∑[n]+1+n, A088580(n+1)-1)` -/
def P9114524181885724073.Spec : Prop :=
  ∀ n, (P9114524181885724073.a n : ℤ) = A129514 (n + 1)

end A129514

/-! ## A129514.P7913439073573380273

`gcd(Δ[A160664(n)], A253145(n))`
-/

namespace A129514.P7913439073573380273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A253145 n)

end

end A129514.P7913439073573380273

namespace A129514

/-- `gcd(Δ[A160664(n)], A253145(n))` -/
def P7913439073573380273.Spec : Prop :=
  ∀ n, (P7913439073573380273.a n : ℤ) = A129514 (n + 1)

end A129514

/-! ## A129514.P6672256389992158668

`gcd(A089594(n+1), A143348(n+1))`
-/

namespace A129514.P6672256389992158668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A089594 (n + 1)) (A143348 (n + 1))

end

end A129514.P6672256389992158668

namespace A129514

/-- `gcd(A089594(n+1), A143348(n+1))` -/
def P6672256389992158668.Spec : Prop :=
  ∀ n, (P6672256389992158668.a n : ℤ) = A129514 (n + 1)

end A129514

/-!
# A129515: Numbers m such that binomial(2*m, m) has the same prime factors as binomial(2*k, k) for some k > m.

The programs for A129515, there is no canonical definition to state claims against.
-/

/-! ## A129515.P9541819912538765770

`A331586(n+1)/A040000(A005009(n))`
-/

namespace A129515.P9541819912538765770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331586 (n + 1) : ℚ) / (A040000 (A005009 n).toNat : ℚ)

end

end A129515.P9541819912538765770

/-! ## A129515.P17690718622342011172

`A331586(n+1)/A000005(A070858(n+1))`
-/

namespace A129515.P17690718622342011172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331586 (n + 1) : ℚ) / (A000005 (A070858 (n + 1)).toNat : ℚ)

end

end A129515.P17690718622342011172

/-! ## A129515.P11383321477494007824

`A331586(n+1)/A000005(A252170(n+1))`
-/

namespace A129515.P11383321477494007824
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331586 (n + 1) : ℚ) / (A000005 (A252170 (n + 1)).toNat : ℚ)

end

end A129515.P11383321477494007824

/-! ## A129515.P4034616797333087754

`A331586(n+1)/A331580(A000040(2*(n+1)))`
-/

namespace A129515.P4034616797333087754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331586 (n + 1) : ℚ) / (A331580 (A000040 (2 * (n + 1))).toNat : ℚ)

end

end A129515.P4034616797333087754

/-!
# A129516: Numbers k such that k divides (k-1)!! - 1.

The programs for A129516, there is no canonical definition to state claims against.
-/

/-! ## A129516.P8693956721772611363

`eq[A126868(n+1), A002828(A000120(n)²)]+1`
-/

namespace A129516.P8693956721772611363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126868 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (A000120 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A129516.P8693956721772611363

/-! ## A129516.P14174234156662172226

`eq[A126868(n+1), A002828(A007953(n)²)]+1`
-/

namespace A129516.P14174234156662172226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126868 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (A007953 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A129516.P14174234156662172226

/-! ## A129516.P12998854965411029547

`eq[A126868(n+1), A002828(n²)]+1`
-/

namespace A129516.P12998854965411029547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126868 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (n ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A129516.P12998854965411029547

/-! ## A129516.P11089523041183105897

`record[gcd(A006882(n)+1, n+3)]`
-/

namespace A129516.P11089523041183105897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006882 n + 1) (n + 3 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129516.P11089523041183105897

/-! ## A129516.P16323823048763720930

`record[A196047(A163102(n)+2)]`
-/

namespace A129516.P16323823048763720930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196047 (A163102 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129516.P16323823048763720930

/-!
# A129517: Odd primes p such that p divides (p-1)!!-1.

The programs for A129517, there is no canonical definition to state claims against.
-/

/-! ## A129517.P9888011619062374806

`p?[A002145(n+1)+A282035(n+1)%2]`
-/

namespace A129517.P9888011619062374806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1) + Int.tmod (A282035 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129517.P9888011619062374806

/-! ## A129517.P10235102188664804796

`p?[A282036(n+1)%2*A002145(n+1)]`
-/

namespace A129517.P10235102188664804796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A282036 (n + 1)) 2 * A002145 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129517.P10235102188664804796

/-! ## A129517.P437162764005190078

`A065091(eq[A057427(n), A260297(n+1)])`
-/

namespace A129517.P437162764005190078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260297 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A129517.P437162764005190078

/-! ## A129517.P10246950921770029042

`record[A006530(A260178(n+5)+1)]`
-/

namespace A129517.P10246950921770029042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A260178 (n + 5) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129517.P10246950921770029042

/-! ## A129517.P4722484612550656591

`record[A008472(A260178(n+5)+1)]`
-/

namespace A129517.P4722484612550656591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A260178 (n + 5) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129517.P4722484612550656591

/-! ## A129517.P5899853866192926589

`p?[A129516(n+3)]`
-/

namespace A129517.P5899853866192926589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129517.P5899853866192926589

/-! ## A129517.P13353792585309571638

`∩[2*n+1, A129516(n+2)]`
-/

namespace A129517.P13353792585309571638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129517.P13353792585309571638

/-! ## A129517.P2549655789616716165

`filter[A129516(n+1), A324903(#)]`
-/

namespace A129517.P2549655789616716165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324903 (f1 j).toNat = 1) n)

end

end A129517.P2549655789616716165

/-! ## A129517.P1887027970513504391

`filter[A129516(n+1), A353638(#)]`
-/

namespace A129517.P1887027970513504391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353638 (f1 j).toNat = 1) n)

end

end A129517.P1887027970513504391

/-! ## A129517.P16978206111417989653

`∩[A129516(n+1), A140826(n+1)]`
-/

namespace A129517.P16978206111417989653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140826 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129517.P16978206111417989653

/-! ## A129517.P14048473294018868231

`∩[A129516(n+1), A339907(n+1)]`
-/

namespace A129517.P14048473294018868231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339907 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129517.P14048473294018868231

/-! ## A129517.P8369028283359519605

`filter[A129516(n+1), A257531(#)]`
-/

namespace A129517.P8369028283359519605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257531 (f1 j).toNat = 1) n)

end

end A129517.P8369028283359519605

/-! ## A129517.P11861543104293458736

`filter[A129516(n+1), A324908(#)]`
-/

namespace A129517.P11861543104293458736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324908 (f1 j).toNat = 1) n)

end

end A129517.P11861543104293458736

/-! ## A129517.P15395304007541542975

`filter[A129516(n+1), A340373(#)]`
-/

namespace A129517.P15395304007541542975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340373 (f1 j).toNat = 1) n)

end

end A129517.P15395304007541542975

/-! ## A129517.P12085725859909018337

`filter[A129516(n+1), A347523(#)]`
-/

namespace A129517.P12085725859909018337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A347523 (f1 j).toNat = 1) n)

end

end A129517.P12085725859909018337

/-! ## A129517.P2604438357991343668

`filter[A129516(n+1), A348327(#)]`
-/

namespace A129517.P2604438357991343668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A348327 (f1 j).toNat = 1) n)

end

end A129517.P2604438357991343668

/-! ## A129517.P5366663944383631834

`filter[A129516(n+1), A353558(#)]`
-/

namespace A129517.P5366663944383631834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353558 (f1 j).toNat = 1) n)

end

end A129517.P5366663944383631834

/-! ## A129517.P14948892201968734715

`filter[A129516(n+1), A353670(#)]`
-/

namespace A129517.P14948892201968734715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353670 (f1 j).toNat = 1) n)

end

end A129517.P14948892201968734715

/-! ## A129517.P5880663810776893991

`filter[A129516(n+2), A039982(#)]`
-/

namespace A129517.P5880663810776893991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A039982 (f1 j).toNat = 1) n)

end

end A129517.P5880663810776893991

/-! ## A129517.P15765511989718205144

`∩[A129516(n+1), A339911(n+1)]`
-/

namespace A129517.P15765511989718205144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129516 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339911 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129517.P15765511989718205144

/-!
# A129518: Numbers k > 2 such that k divides (k-2)!! - 1 and (k-3)!! - 1.

The programs for A129518, there is no canonical definition to state claims against.
-/

/-! ## A129518.P17076908977565928580

`A260298(2+n)`
-/

namespace A129518.P17076908977565928580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260298 (2 + n)

end

end A129518.P17076908977565928580

/-! ## A129518.P14384353093640361868

`record[A007912(2*n+3)+2]`
-/

namespace A129518.P14384353093640361868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007912 (2 * n + 3) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129518.P14384353093640361868

/-! ## A129518.P2459807843831787945

`A000040(A260299(2+n))`
-/

namespace A129518.P2459807843831787945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A260299 (2 + n)).toNat

end

end A129518.P2459807843831787945

/-! ## A129518.P1694933042603716452

`record[A007912(A004767(n))]+2`
-/

namespace A129518.P1694933042603716452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007912 (A004767 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2

end

end A129518.P1694933042603716452

/-! ## A129518.P10066224578139940800

`p?[A006005(A260299(n+1))]`
-/

namespace A129518.P10066224578139940800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A260299 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129518.P10066224578139940800

/-! ## A129518.P18374701093623989407

`record[A260298(A126759(xor(1, n)))]`
-/

namespace A129518.P18374701093623989407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260298 (A126759 (Nat.xor 1 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129518.P18374701093623989407

/-! ## A129518.P14054857746950657752

`A008578(A260299(n+2)+1)`
-/

namespace A129518.P14054857746950657752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A260299 (n + 2) + 1).toNat

end

end A129518.P14054857746950657752

/-! ## A129518.P3521582929437116202

`A158611(A260299(n+2)+2)`
-/

namespace A129518.P3521582929437116202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A260299 (n + 2) + 2).toNat

end

end A129518.P3521582929437116202

/-! ## A129518.P15497368231826990965

`eq[A000035(n), A214054(n+1)]`
-/

namespace A129518.P15497368231826990965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214054 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A129518.P15497368231826990965

/-! ## A129518.P793983362885239634

`eq[A007877(n), A214054(n+1)]`
-/

namespace A129518.P793983362885239634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007877 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214054 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A129518.P793983362885239634

/-!
# A129519: First differences of the binomial transform of the distinct partition numbers (A000009).

The programs for A129519, there is no canonical definition to state claims against.
-/

/-! ## A129519.P10267253879329117358

`abs(Δ[A266232(abs(1-n))])`
-/

namespace A129519.P10267253879329117358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266232 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A129519.P10267253879329117358

/-! ## A129519.P13507752561107725536

`∑{#}[n, C(n, #)*A025147(#)]`
-/

namespace A129519.P13507752561107725536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A025147 k

end

end A129519.P13507752561107725536

/-! ## A129519.P12884640799422388657

`∑{#}[n+1, C(n+1, #)*A270144(#)]`
-/

namespace A129519.P12884640799422388657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A270144 k

end

end A129519.P12884640799422388657

/-! ## A129519.P2163255272124337244

`A000931(3*(n+1))-A117599(A185264(3*n+2))`
-/

namespace A129519.P2163255272124337244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (3 * (n + 1)) - A117599 (A185264 (3 * n + 2)).toNat

end

end A129519.P2163255272124337244

/-! ## A129519.P13218202728631172088

`A024417(A142586(n)-A174605(n))`
-/

namespace A129519.P13218202728631172088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A142586 n - A174605 n).toNat

end

end A129519.P13218202728631172088

/-!
# A129520: Orders of symmetric groups associated with the exceptional groups G2, F4, E6, E7, E7.5, E8, E9 (or better? E11): A_3, S_3, A_4, S_5, "? ", A_5, S_5.

The programs for A129520, there is no canonical definition to state claims against.
-/

/-! ## A129520.P8681908110095896231

`record[A096115(2*(n+2))]`
-/

namespace A129520.P8681908110095896231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096115 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129520.P8681908110095896231

/-!
# A129521: Numbers of the form p*q, p and q prime with q=2*p-1.

The programs for A129521, the canonical program `A129521.P13111143158558173698` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129521 has offset 1).

The definition of A129521 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005382, A005383, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A129521.P13111143158558173698

`A005382(n+1)*A005383(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A129521

/-- `A005382(n+1)*A005383(n+1)` -/
def P13111143158558173698.Spec : Prop :=
  ∀ n, P13111143158558173698.a n = A129521 (n + 1)

theorem P13111143158558173698.correct : P13111143158558173698.Spec := by
  intro n
  simp only [A129521, Nat.add_sub_cancel]

end A129521

/-! ## A129521.P17126878056813486697

`C(A077068(1+n), 2)`
-/

namespace A129521.P17126878056813486697
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A077068 (1 + n)).toNat 2

end

end A129521.P17126878056813486697

namespace A129521

/-- `C(A077068(1+n), 2)` -/
def P17126878056813486697.Spec : Prop :=
  ∀ n, (P17126878056813486697.a n : ℤ) = A129521 (n + 1)

end A129521

/-! ## A129521.P15978797971379455376

`C(1+A005383(n+1), 2)`
-/

namespace A129521.P15978797971379455376
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A005383 (n + 1)).toNat 2

end

end A129521.P15978797971379455376

namespace A129521

/-- `C(1+A005383(n+1), 2)` -/
def P15978797971379455376.Spec : Prop :=
  ∀ n, (P15978797971379455376.a n : ℤ) = A129521 (n + 1)

end A129521

/-! ## A129521.P141669347736306261

`C(A089965(1+n)+2, 2)`
-/

namespace A129521.P141669347736306261
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A089965 (1 + n) + 2).toNat 2

end

end A129521.P141669347736306261

namespace A129521

/-- `C(A089965(1+n)+2, 2)` -/
def P141669347736306261.Spec : Prop :=
  ∀ n, (P141669347736306261.a n : ℤ) = A129521 (n + 1)

end A129521

/-! ## A129521.P17376760230715891535

`C(2*A005382(n+1), 2)`
-/

namespace A129521.P17376760230715891535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * A005382 (n + 1)).toNat 2

end

end A129521.P17376760230715891535

namespace A129521

/-- `C(2*A005382(n+1), 2)` -/
def P17376760230715891535.Spec : Prop :=
  ∀ n, (P17376760230715891535.a n : ℤ) = A129521 (n + 1)

end A129521

/-! ## A129521.P3893724911985840419

`(A089965(n+1)+1)*A005382(n+1)`
-/

namespace A129521.P3893724911985840419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A089965 (n + 1) + 1) * A005382 (n + 1)

end

end A129521.P3893724911985840419

namespace A129521

/-- `(A089965(n+1)+1)*A005382(n+1)` -/
def P3893724911985840419.Spec : Prop :=
  ∀ n, P3893724911985840419.a n = A129521 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3893724911985840419.correct : P3893724911985840419.Spec := by
  intro n
  simp only [A129521, Nat.add_sub_cancel, A129521.P3893724911985840419.a, A129521.P13111143158558173698.a, A005382, A005382.P6052769528681184091.f1, A005382.P6052769528681184091.f2, A005382.P6052769528681184091.a, A005383, A005383.P14491179252099632441.a, A089965, A089965.P14211704364200362511.a, A232667, A232667.P15325416728092359477.f1, A232667.P15325416728092359477.f2, A232667.P15325416728092359477.a, A234999, A234999.P3604876205550161988.f1, A234999.P3604876205550161988.a, A027697, A027697.P8971640768606976312.f1, A027697.P8971640768606976312.f2, A027697.P8971640768606976312.a, A027699, A027699.P13565929154440483330.f1, A027699.P13565929154440483330.a, A068080, A068080.P15022809947655922069.f1, A068080.P15022809947655922069.f2, A068080.P15022809947655922069.a, A000010, A000010.P4673923239450215316.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A027705, A027705.P11345454911343154343.a, A027707, A027707.P15810114307957499977.a, A093688, A093688.P16553081961736122512.f1, A093688.P16553081961736122512.f2, A093688.P16553081961736122512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129521

/-! ## A129521.P6202646505898126650

`(A351875(n+1)+1)*A005383(n+1)`
-/

namespace A129521.P6202646505898126650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A351875 (n + 1) + 1) * A005383 (n + 1)

end

end A129521.P6202646505898126650

namespace A129521

/-- `(A351875(n+1)+1)*A005383(n+1)` -/
def P6202646505898126650.Spec : Prop :=
  ∀ n, P6202646505898126650.a n = A129521 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6202646505898126650.correct : P6202646505898126650.Spec := by
  intro n
  simp only [A129521, Nat.add_sub_cancel, A129521.P6202646505898126650.a, A129521.P13111143158558173698.a, A005382, A005382.P6052769528681184091.f1, A005382.P6052769528681184091.f2, A005382.P6052769528681184091.a, A005383, A005383.P14491179252099632441.a, A351875, A351875.P8085341493502060080.a, A232667, A232667.P15325416728092359477.f1, A232667.P15325416728092359477.f2, A232667.P15325416728092359477.a, A234999, A234999.P3604876205550161988.f1, A234999.P3604876205550161988.a, A027697, A027697.P8971640768606976312.f1, A027697.P8971640768606976312.f2, A027697.P8971640768606976312.a, A027699, A027699.P13565929154440483330.f1, A027699.P13565929154440483330.a, A068080, A068080.P15022809947655922069.f1, A068080.P15022809947655922069.f2, A068080.P15022809947655922069.a, A000010, A000010.P4673923239450215316.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A027705, A027705.P11345454911343154343.a, A027707, A027707.P15810114307957499977.a, A093688, A093688.P16553081961736122512.f1, A093688.P16553081961736122512.f2, A093688.P16553081961736122512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129521

/-! ## A129521.P12197735783010590289

`(A077068(n+1)-1)*A005382(n+1)`
-/

namespace A129521.P12197735783010590289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A077068 (n + 1) - 1) * A005382 (n + 1)

end

end A129521.P12197735783010590289

namespace A129521

/-- `(A077068(n+1)-1)*A005382(n+1)` -/
def P12197735783010590289.Spec : Prop :=
  ∀ n, P12197735783010590289.a n = A129521 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12197735783010590289.correct : P12197735783010590289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129521] [A129521.P12197735783010590289.a, A129521.P13111143158558173698.a] [A005382, A005382.P6052769528681184091.f1, A005382.P6052769528681184091.f2, A005382.P6052769528681184091.a, A005383, A005383.P14491179252099632441.a, A077068, A077068.P1223850379431236608.a, A232667, A232667.P15325416728092359477.f1, A232667.P15325416728092359477.f2, A232667.P15325416728092359477.a, A234999, A234999.P3604876205550161988.f1, A234999.P3604876205550161988.a, A027697, A027697.P8971640768606976312.f1, A027697.P8971640768606976312.f2, A027697.P8971640768606976312.a, A027699, A027699.P13565929154440483330.f1, A027699.P13565929154440483330.a, A068080, A068080.P15022809947655922069.f1, A068080.P15022809947655922069.f2, A068080.P15022809947655922069.a, A000010, A000010.P4673923239450215316.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A027705, A027705.P11345454911343154343.a, A027707, A027707.P15810114307957499977.a, A093688, A093688.P16553081961736122512.f1, A093688.P16553081961736122512.f2, A093688.P16553081961736122512.a]

end A129521

/-! ## A129521.P5710408957848326183

`A005383(n+1)/2*A077068(n+1)`
-/

namespace A129521.P5710408957848326183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005383 (n + 1) : ℚ) / 2 * (A077068 (n + 1) : ℚ)

end

end A129521.P5710408957848326183

namespace A129521

/-- `A005383(n+1)/2*A077068(n+1)` -/
def P5710408957848326183.Spec : Prop :=
  ∀ n, P5710408957848326183.a n = (A129521 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5710408957848326183.correct : P5710408957848326183.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129521] [A129521.P5710408957848326183.a, A129521.P13111143158558173698.a] [A005382, A005382.P6052769528681184091.f1, A005382.P6052769528681184091.f2, A005382.P6052769528681184091.a, A005383, A005383.P14491179252099632441.a, A077068, A077068.P1223850379431236608.a, A232667, A232667.P15325416728092359477.f1, A232667.P15325416728092359477.f2, A232667.P15325416728092359477.a, A234999, A234999.P3604876205550161988.f1, A234999.P3604876205550161988.a, A027697, A027697.P8971640768606976312.f1, A027697.P8971640768606976312.f2, A027697.P8971640768606976312.a, A027699, A027699.P13565929154440483330.f1, A027699.P13565929154440483330.a, A068080, A068080.P15022809947655922069.f1, A068080.P15022809947655922069.f2, A068080.P15022809947655922069.a, A000010, A000010.P4673923239450215316.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A027705, A027705.P11345454911343154343.a, A027707, A027707.P15810114307957499977.a, A093688, A093688.P16553081961736122512.f1, A093688.P16553081961736122512.f2, A093688.P16553081961736122512.a]

end A129521

/-! ## A129521.P18415302393279381877

`(A351875(n+1)+A005382(n+1))*A005382(n+1)`
-/

namespace A129521.P18415302393279381877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A351875 (n + 1) + A005382 (n + 1)) * A005382 (n + 1)

end

end A129521.P18415302393279381877

namespace A129521

/-- `(A351875(n+1)+A005382(n+1))*A005382(n+1)` -/
def P18415302393279381877.Spec : Prop :=
  ∀ n, P18415302393279381877.a n = A129521 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18415302393279381877.correct : P18415302393279381877.Spec := by
  intro n
  simp only [A129521, Nat.add_sub_cancel, A129521.P18415302393279381877.a, A129521.P13111143158558173698.a, A005382, A005382.P6052769528681184091.f1, A005382.P6052769528681184091.f2, A005382.P6052769528681184091.a, A005383, A005383.P14491179252099632441.a, A351875, A351875.P8085341493502060080.a, A232667, A232667.P15325416728092359477.f1, A232667.P15325416728092359477.f2, A232667.P15325416728092359477.a, A234999, A234999.P3604876205550161988.f1, A234999.P3604876205550161988.a, A027697, A027697.P8971640768606976312.f1, A027697.P8971640768606976312.f2, A027697.P8971640768606976312.a, A027699, A027699.P13565929154440483330.f1, A027699.P13565929154440483330.a, A068080, A068080.P15022809947655922069.f1, A068080.P15022809947655922069.f2, A068080.P15022809947655922069.a, A000010, A000010.P4673923239450215316.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A027705, A027705.P11345454911343154343.a, A027707, A027707.P15810114307957499977.a, A093688, A093688.P16553081961736122512.f1, A093688.P16553081961736122512.f2, A093688.P16553081961736122512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129521

/-! ## A129521.P5067534018021595400

`(A340509(n+1)-A005382(n+1))*A005382(n+1)`
-/

namespace A129521.P5067534018021595400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A340509 (n + 1) - A005382 (n + 1)) * A005382 (n + 1)

end

end A129521.P5067534018021595400

namespace A129521

/-- `(A340509(n+1)-A005382(n+1))*A005382(n+1)` -/
def P5067534018021595400.Spec : Prop :=
  ∀ n, P5067534018021595400.a n = A129521 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5067534018021595400.correct : P5067534018021595400.Spec := by
  intro n
  simp only [A129521, Nat.add_sub_cancel, A129521.P5067534018021595400.a, A129521.P13111143158558173698.a, A005382, A005382.P6052769528681184091.f1, A005382.P6052769528681184091.f2, A005382.P6052769528681184091.a, A005383, A005383.P14491179252099632441.a, A340509, A340509.P8307359629526885014.a, A232667, A232667.P15325416728092359477.f1, A232667.P15325416728092359477.f2, A232667.P15325416728092359477.a, A234999, A234999.P3604876205550161988.f1, A234999.P3604876205550161988.a, A027697, A027697.P8971640768606976312.f1, A027697.P8971640768606976312.f2, A027697.P8971640768606976312.a, A027699, A027699.P13565929154440483330.f1, A027699.P13565929154440483330.a, A068080, A068080.P15022809947655922069.f1, A068080.P15022809947655922069.f2, A068080.P15022809947655922069.a, A000010, A000010.P4673923239450215316.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A027705, A027705.P11345454911343154343.a, A027707, A027707.P15810114307957499977.a, A093688, A093688.P16553081961736122512.f1, A093688.P16553081961736122512.f2, A093688.P16553081961736122512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129521

/-! ## A129521.P7495504199527744668

`(A340509(n+1)-A005383(n+1))*A005383(n+1)`
-/

namespace A129521.P7495504199527744668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A340509 (n + 1) - A005383 (n + 1)) * A005383 (n + 1)

end

end A129521.P7495504199527744668

namespace A129521

/-- `(A340509(n+1)-A005383(n+1))*A005383(n+1)` -/
def P7495504199527744668.Spec : Prop :=
  ∀ n, P7495504199527744668.a n = A129521 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7495504199527744668.correct : P7495504199527744668.Spec := by
  intro n
  simp only [A129521, Nat.add_sub_cancel, A129521.P7495504199527744668.a, A129521.P13111143158558173698.a, A005382, A005382.P6052769528681184091.f1, A005382.P6052769528681184091.f2, A005382.P6052769528681184091.a, A005383, A005383.P14491179252099632441.a, A340509, A340509.P8307359629526885014.a, A232667, A232667.P15325416728092359477.f1, A232667.P15325416728092359477.f2, A232667.P15325416728092359477.a, A234999, A234999.P3604876205550161988.f1, A234999.P3604876205550161988.a, A027697, A027697.P8971640768606976312.f1, A027697.P8971640768606976312.f2, A027697.P8971640768606976312.a, A027699, A027699.P13565929154440483330.f1, A027699.P13565929154440483330.a, A068080, A068080.P15022809947655922069.f1, A068080.P15022809947655922069.f2, A068080.P15022809947655922069.a, A000010, A000010.P4673923239450215316.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A027705, A027705.P11345454911343154343.a, A027707, A027707.P15810114307957499977.a, A093688, A093688.P16553081961736122512.f1, A093688.P16553081961736122512.f2, A093688.P16553081961736122512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129521

/-! ## A129521.P1211000556713737399

`C(A079147(n+2)+1, 2)`
-/

namespace A129521.P1211000556713737399
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A079147 (n + 2) + 1).toNat 2

end

end A129521.P1211000556713737399

namespace A129521

/-- `C(A079147(n+2)+1, 2)` -/
def P1211000556713737399.Spec : Prop :=
  ∀ n, (P1211000556713737399.a n : ℤ) = A129521 (n + 1)

end A129521

/-! ## A129521.P16122142482175473413

`∩[A124000(n+1), A231814(n+1)]`
-/

namespace A129521.P16122142482175473413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124000 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129521.P16122142482175473413

namespace A129521

/-- `∩[A124000(n+1), A231814(n+1)]` -/
def P16122142482175473413.Spec : Prop :=
  ∀ n, (P16122142482175473413.a n : ℤ) = A129521 (n + 1)

end A129521

/-! ## A129521.P16404579056920655502

`∩[A124000(n+1), A265395(n+1)]`
-/

namespace A129521.P16404579056920655502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124000 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129521.P16404579056920655502

namespace A129521

/-- `∩[A124000(n+1), A265395(n+1)]` -/
def P16404579056920655502.Spec : Prop :=
  ∀ n, (P16404579056920655502.a n : ℤ) = A129521 (n + 1)

end A129521

/-! ## A129521.P6313237896669833903

`∩[A068443(n+1), A231814(n+1)]`
-/

namespace A129521.P6313237896669833903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068443 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231814 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129521.P6313237896669833903

namespace A129521

/-- `∩[A068443(n+1), A231814(n+1)]` -/
def P6313237896669833903.Spec : Prop :=
  ∀ n, (P6313237896669833903.a n : ℤ) = A129521 (n + 1)

end A129521

/-! ## A129521.P11073707838234210512

`∩[A068443(n+1), A265395(n+1)]`
-/

namespace A129521.P11073707838234210512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068443 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129521.P11073707838234210512

namespace A129521

/-- `∩[A068443(n+1), A265395(n+1)]` -/
def P11073707838234210512.Spec : Prop :=
  ∀ n, (P11073707838234210512.a n : ℤ) = A129521 (n + 1)

end A129521

/-! ## A129521.P14108486926253883687

`C(p?[A164977(n+1)]+1, 2)`
-/

namespace A129521.P14108486926253883687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164977 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1).toNat 2

end

end A129521.P14108486926253883687

namespace A129521

/-- `C(p?[A164977(n+1)]+1, 2)` -/
def P14108486926253883687.Spec : Prop :=
  ∀ n, (P14108486926253883687.a n : ℤ) = A129521 (n + 1)

end A129521

/-! ## A129521.P6224552293159791031

`p?[A057920(n+1)]/2*A077068(n+1)`
-/

namespace A129521.P6224552293159791031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057920 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 2 * (A077068 (n + 1) : ℚ)

end

end A129521.P6224552293159791031

namespace A129521

/-- `p?[A057920(n+1)]/2*A077068(n+1)` -/
def P6224552293159791031.Spec : Prop :=
  ∀ n, P6224552293159791031.a n = (A129521 (n + 1) : ℚ)

end A129521

/-! ## A129521.P11439315156542825053

`A077068(n+1)/2*p?[A348659(n+1)]`
-/

namespace A129521.P11439315156542825053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348659 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077068 (n + 1) : ℚ) / 2 * (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ)

end

end A129521.P11439315156542825053

namespace A129521

/-- `A077068(n+1)/2*p?[A348659(n+1)]` -/
def P11439315156542825053.Spec : Prop :=
  ∀ n, P11439315156542825053.a n = (A129521 (n + 1) : ℚ)

end A129521

/-!
# A129523: Numbers of the form 2^j +- 2^i for 0 <= i < j, in ascending order.

The programs for A129523, the canonical program `A129523.P10195343047113366737` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129523 has offset 1).

The definition of A129523 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129523.P10195343047113366737

`∪[A048645(n+1), A175332(n+1)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A129523

/-- `∪[A048645(n+1), A175332(n+1)]` -/
def P10195343047113366737.Spec : Prop :=
  ∀ n, (P10195343047113366737.a n : ℤ) = A129523 (n + 1)

theorem P10195343047113366737.correct : P10195343047113366737.Spec := by
  intro n
  simp only [A129523, Nat.add_sub_cancel]

end A129523

/-! ## A129523.P4733799883880740356

`∪[A098354(n+1)-A130328(n), A089633(n)+1]`
-/

namespace A129523.P4733799883880740356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098354 (n + 1) - A130328 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089633 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A129523.P4733799883880740356

namespace A129523

/-- `∪[A098354(n+1)-A130328(n), A089633(n)+1]` -/
def P4733799883880740356.Spec : Prop :=
  ∀ n, (P4733799883880740356.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P5091864440357053562

`∩[A171987(n+1), A295235(n+1)]`
-/

namespace A129523.P5091864440357053562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295235 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129523.P5091864440357053562

namespace A129523

/-- `∩[A171987(n+1), A295235(n+1)]` -/
def P5091864440357053562.Spec : Prop :=
  ∀ n, (P5091864440357053562.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P8005464964446615225

`∩[A171987(n+1), A333762(n+1)]`
-/

namespace A129523.P8005464964446615225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129523.P8005464964446615225

namespace A129523

/-- `∩[A171987(n+1), A333762(n+1)]` -/
def P8005464964446615225.Spec : Prop :=
  ∀ n, (P8005464964446615225.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P2589343484873690831

`∩[A057890(n+1), A171987(n+1)]`
-/

namespace A129523.P2589343484873690831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129523.P2589343484873690831

namespace A129523

/-- `∩[A057890(n+1), A171987(n+1)]` -/
def P2589343484873690831.Spec : Prop :=
  ∀ n, (P2589343484873690831.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P17117792258522456683

`∩[A161604(n+1), A171987(n+1)]`
-/

namespace A129523.P17117792258522456683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161604 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129523.P17117792258522456683

namespace A129523

/-- `∩[A161604(n+1), A171987(n+1)]` -/
def P17117792258522456683.Spec : Prop :=
  ∀ n, (P17117792258522456683.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P1316819888765629548

`∩[A164707(n+1), A171987(n+1)]`
-/

namespace A129523.P1316819888765629548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164707 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129523.P1316819888765629548

namespace A129523

/-- `∩[A164707(n+1), A171987(n+1)]` -/
def P1316819888765629548.Spec : Prop :=
  ∀ n, (P1316819888765629548.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P14727974205405395015

`∩[A171987(n+1), A391585(n+1)]`
-/

namespace A129523.P14727974205405395015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391585 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129523.P14727974205405395015

namespace A129523

/-- `∩[A171987(n+1), A391585(n+1)]` -/
def P14727974205405395015.Spec : Prop :=
  ∀ n, (P14727974205405395015.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P5299787821530804124

`record[A057889(A171987(n+1))]`
-/

namespace A129523.P5299787821530804124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057889 (A171987 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129523.P5299787821530804124

namespace A129523

/-- `record[A057889(A171987(n+1))]` -/
def P5299787821530804124.Spec : Prop :=
  ∀ n, P5299787821530804124.a n = A129523 (n + 1)

end A129523

/-! ## A129523.P6975531904508912396

`lt[A020951(n), 2]+1`
-/

namespace A129523.P6975531904508912396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020951 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A129523.P6975531904508912396

namespace A129523

/-- `lt[A020951(n), 2]+1` -/
def P6975531904508912396.Spec : Prop :=
  ∀ n, (P6975531904508912396.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P686521731772736330

`lt[A280737(n+1), 2]+1`
-/

namespace A129523.P686521731772736330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280737 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A129523.P686521731772736330

namespace A129523

/-- `lt[A280737(n+1), 2]+1` -/
def P686521731772736330.Spec : Prop :=
  ∀ n, (P686521731772736330.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P9877026704153542976

`eq[A002487(n), A215467(n)]`
-/

namespace A129523.P9877026704153542976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215467 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A129523.P9877026704153542976

namespace A129523

/-- `eq[A002487(n), A215467(n)]` -/
def P9877026704153542976.Spec : Prop :=
  ∀ n, (P9877026704153542976.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P10846650721386100040

`eq[A069010(n), A277325(n)]`
-/

namespace A129523.P10846650721386100040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277325 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A129523.P10846650721386100040

namespace A129523

/-- `eq[A069010(n), A277325(n)]` -/
def P10846650721386100040.Spec : Prop :=
  ∀ n, (P10846650721386100040.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P2140322404543162691

`eq[A215467(n), A281392(n)]`
-/

namespace A129523.P2140322404543162691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215467 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281392 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A129523.P2140322404543162691

namespace A129523

/-- `eq[A215467(n), A281392(n)]` -/
def P2140322404543162691.Spec : Prop :=
  ∀ n, (P2140322404543162691.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P11763540024376871394

`eq[1, A171565(A053646(n+1))]+1`
-/

namespace A129523.P11763540024376871394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171565 (A053646 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A129523.P11763540024376871394

namespace A129523

/-- `eq[1, A171565(A053646(n+1))]+1` -/
def P11763540024376871394.Spec : Prop :=
  ∀ n, (P11763540024376871394.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P7792934140238355458

`eq[A002487(n), A070940(A028310(n))]`
-/

namespace A129523.P7792934140238355458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070940 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A129523.P7792934140238355458

namespace A129523

/-- `eq[A002487(n), A070940(A028310(n))]` -/
def P7792934140238355458.Spec : Prop :=
  ∀ n, (P7792934140238355458.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P1181803375245715754

`eq[A000035(A100994(n+1)), A020951(n)]+1`
-/

namespace A129523.P1181803375245715754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A100994 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020951 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A129523.P1181803375245715754

namespace A129523

/-- `eq[A000035(A100994(n+1)), A020951(n)]+1` -/
def P1181803375245715754.Spec : Prop :=
  ∀ n, (P1181803375245715754.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P14549458154276850723

`eq[2, A103391(A103391(n+1)-A037800(n))]`
-/

namespace A129523.P14549458154276850723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (A103391 (n + 1) - A037800 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A129523.P14549458154276850723

namespace A129523

/-- `eq[2, A103391(A103391(n+1)-A037800(n))]` -/
def P14549458154276850723.Spec : Prop :=
  ∀ n, (P14549458154276850723.a n : ℤ) = A129523 (n + 1)

end A129523

/-! ## A129523.P17038225448946373368

`lt[A284272(n), A303776(2*n-A005187(n))]`
-/

namespace A129523.P17038225448946373368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284272 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303776 ((2 * n : ℤ) - A005187 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A129523.P17038225448946373368

namespace A129523

/-- `lt[A284272(n), A303776(2*n-A005187(n))]` -/
def P17038225448946373368.Spec : Prop :=
  ∀ n, (P17038225448946373368.a n : ℤ) = A129523 (n + 1)

end A129523

/-!
# A129524: Number of unlabeled digraphs on n vertices such that every vertex has outdegree 2.

The programs for A129524, there is no canonical definition to state claims against.
-/

/-! ## A129524.P15253687821068566045

`A048475(A015083(n))`
-/

namespace A129524.P15253687821068566045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048475 (A015083 n).toNat

end

end A129524.P15253687821068566045

/-! ## A129524.P17049473530488540441

`A002265(A206830(n)+A206801(n))`
-/

namespace A129524.P17049473530488540441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A206830 n + A206801 n).toNat

end

end A129524.P17049473530488540441

/-!
# A129525: Numbers k such that all the digits of k^3 are distinct.

The programs for A129525, there is no canonical definition to state claims against.
-/

/-! ## A129525.P11225758977821143217

`∩[A052047(n+1), A052063(n+2)]`
-/

namespace A129525.P11225758977821143217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052047 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052063 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129525.P11225758977821143217

/-! ## A129525.P9613329228107725924

`∩[A052047(n+1), A052083(n+2)]`
-/

namespace A129525.P9613329228107725924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052047 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052083 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129525.P9613329228107725924

/-! ## A129525.P10363990002250540248

`∩[A052063(n+1), A052083(n+2)]`
-/

namespace A129525.P10363990002250540248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052063 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052083 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129525.P10363990002250540248

/-! ## A129525.P3680527152196369781

`∩[comp[A052051(n+1)], A052047(n+2)]`
-/

namespace A129525.P3680527152196369781
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052051 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052047 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A129525.P3680527152196369781

/-! ## A129525.P5295788521923047391

`∩[∑[A356936(3*n+5)], A052047(n+1)]`
-/

namespace A129525.P5295788521923047391
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356936 (3 * n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052047 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A129525.P5295788521923047391

/-!
# A129526: Number of n-bead two-color bracelets with 00 prohibited.

The programs for A129526, the canonical program `A129526.P8986766805854963432` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129526 has offset 2).

The definition of A129526 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000358, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A129526.P8986766805854963432

`(A000358(n+2)+A000045(floor((n+2)/2)+2))/2`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A129526

/-- `(A000358(n+2)+A000045(floor((n+2)/2)+2))/2` -/
def P8986766805854963432.Spec : Prop :=
  ∀ n, P8986766805854963432.a n = (A129526 (n + 2) : ℚ)

end A129526

/-! ## A129526.P9340867862977473432

`1+A032278(2+n)`
-/

namespace A129526.P9340867862977473432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A032278 (2 + n)

end

end A129526.P9340867862977473432

namespace A129526

/-- `1+A032278(2+n)` -/
def P9340867862977473432.Spec : Prop :=
  ∀ n, P9340867862977473432.a n = A129526 (n + 2)

end A129526

/-! ## A129526.P17237291192416850869

`A032277(2+n)+char[2*n]`
-/

namespace A129526.P17237291192416850869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032277 (2 + n) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A129526.P17237291192416850869

namespace A129526

/-- `A032277(2+n)+char[2*n]` -/
def P17237291192416850869.Spec : Prop :=
  ∀ n, P17237291192416850869.a n = A129526 (n + 2)

end A129526

/-! ## A129526.P12443281441107525415

`A059841(n)+A032277(n+2)`
-/

namespace A129526.P12443281441107525415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n + A032277 (n + 2)

end

end A129526.P12443281441107525415

namespace A129526

/-- `A059841(n)+A032277(n+2)` -/
def P12443281441107525415.Spec : Prop :=
  ∀ n, P12443281441107525415.a n = A129526 (n + 2)

end A129526

/-! ## A129526.P12009082397324002498

`A033999(n)+A032277(n+2)+A000035(n)`
-/

namespace A129526.P12009082397324002498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + (A032277 (n + 2) + A000035 n)

end

end A129526.P12009082397324002498

namespace A129526

/-- `A033999(n)+A032277(n+2)+A000035(n)` -/
def P12009082397324002498.Spec : Prop :=
  ∀ n, P12009082397324002498.a n = A129526 (n + 2)

end A129526

/-!
# A129527: a(2n) = a(n) + 2n, a(2n+1) = 2n + 1.

The programs for A129527, the canonical program `A129527.P5368177933726619759` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129527 has offset 0).

The definition of A129527 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129527.P5368177933726619759

`n+a(∑[n]%n)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129527

/-- `n+a(∑[n]%n)` -/
def P5368177933726619759.Spec : Prop :=
  ∀ n, (P5368177933726619759.a n : ℤ) = A129527 n

theorem P5368177933726619759.correct : P5368177933726619759.Spec := by
  intro n
  simp only [A129527]

end A129527

/-! ## A129527.P8152513323222089585

`∑{d}[and(n, -n), n/#]`
-/

namespace A129527.P8152513323222089585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (n : ℚ) / (d : ℚ)

end

end A129527.P8152513323222089585

namespace A129527

/-- `∑{d}[and(n, -n), n/#]` -/
def P8152513323222089585.Spec : Prop :=
  ∀ n, P8152513323222089585.a n = (A129527 n : ℚ)

end A129527

/-! ## A129527.P7689530317834847406

`∑{d}[or(n, -n), n/#]`
-/

namespace A129527.P7689530317834847406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(n : ℤ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (n : ℚ) / (d : ℚ)

end

end A129527.P7689530317834847406

namespace A129527

/-- `∑{d}[or(n, -n), n/#]` -/
def P7689530317834847406.Spec : Prop :=
  ∀ n, P7689530317834847406.a n = (A129527 n : ℚ)

end A129527

/-! ## A129527.P6772614444386754933

`a(C(n, 2)%n)+n` with `a(0)=0`
-/

namespace A129527.P6772614444386754933
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (Nat.choose n 2 % n) + n

end

end A129527.P6772614444386754933

namespace A129527

/-- `a(C(n, 2)%n)+n` -/
def P6772614444386754933.Spec : Prop :=
  ∀ n, (P6772614444386754933.a n : ℤ) = A129527 n

end A129527

/-! ## A129527.P17480293342189393910

`n+a(n-gcd(n, ∑[n]))` with `a(0)=0`
-/

namespace A129527.P17480293342189393910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  n + a (n - Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A129527.P17480293342189393910

namespace A129527

/-- `n+a(n-gcd(n, ∑[n]))` -/
def P17480293342189393910.Spec : Prop :=
  ∀ n, (P17480293342189393910.a n : ℤ) = A129527 n

end A129527

/-! ## A129527.P15054876263446368113

`n+a(n-lcm(2, n)/2)` with `a(0)=0`
-/

namespace A129527.P15054876263446368113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  n + a (SequenceMachineLib.roundAway ((n : ℚ) - (Nat.lcm 2 n : ℚ) / 2)).toNat

end

end A129527.P15054876263446368113

namespace A129527

/-- `n+a(n-lcm(2, n)/2)` -/
def P15054876263446368113.Spec : Prop :=
  ∀ n, (P15054876263446368113.a n : ℤ) = A129527 n

end A129527

/-! ## A129527.P12080465245022465301

`a(∑[floor(n/2)/(-1)^n])+n` with `a(0)=0`
-/

namespace A129527.P12080465245022465301
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℚ) / 2⌋ : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat + n

end

end A129527.P12080465245022465301

namespace A129527

/-- `a(∑[floor(n/2)/(-1)^n])+n` -/
def P12080465245022465301.Spec : Prop :=
  ∀ n, (P12080465245022465301.a n : ℤ) = A129527 n

end A129527

/-! ## A129527.P3534545631951196684

`a(floor(n/2))+n-a(floor(n/2))*n%2` with `a(0)=0`
-/

namespace A129527.P3534545631951196684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ) - a ⌊(n : ℚ) / 2⌋.toNat * ((n % 2 : ℕ) : ℤ)

end

end A129527.P3534545631951196684

namespace A129527

/-- `a(floor(n/2))+n-a(floor(n/2))*n%2` -/
def P3534545631951196684.Spec : Prop :=
  ∀ n, P3534545631951196684.a n = A129527 n

end A129527

/-! ## A129527.P421204958970973181

`∑{d}[n, A062570(#)]`
-/

namespace A129527.P421204958970973181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062570 d

end

end A129527.P421204958970973181

namespace A129527

/-- `∑{d}[n, A062570(#)]` -/
def P421204958970973181.Spec : Prop :=
  ∀ n, P421204958970973181.a n = A129527 n

end A129527

/-! ## A129527.P9343950616902192134

`∑{d}[n, A000010(2*#)]`
-/

namespace A129527.P9343950616902192134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 (2 * d)

end

end A129527.P9343950616902192134

namespace A129527

/-- `∑{d}[n, A000010(2*#)]` -/
def P9343950616902192134.Spec : Prop :=
  ∀ n, P9343950616902192134.a n = A129527 n

end A129527

/-! ## A129527.P17330308242551920333

`∑{d}[n, #-A176095(#)]`
-/

namespace A129527.P17330308242551920333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((d : ℤ) - A176095 d)

end

end A129527.P17330308242551920333

namespace A129527

/-- `∑{d}[n, #-A176095(#)]` -/
def P17330308242551920333.Spec : Prop :=
  ∀ n, P17330308242551920333.a n = A129527 n

end A129527

/-! ## A129527.P7779306940564708483

`∑{d}[n, A209229(n/#)*#]`
-/

namespace A129527.P7779306940564708483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A209229 (SequenceMachineLib.roundAway ((n : ℚ) / (d : ℚ))).toNat * (d : ℤ)

end

end A129527.P7779306940564708483

namespace A129527

/-- `∑{d}[n, A209229(n/#)*#]` -/
def P7779306940564708483.Spec : Prop :=
  ∀ n, P7779306940564708483.a n = A129527 n

end A129527

/-! ## A129527.P14140058175782742536

`A331739(A028310(n))+n`
-/

namespace A129527.P14140058175782742536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331739 (A028310 n).toNat + (n : ℤ)

end

end A129527.P14140058175782742536

namespace A129527

/-- `A331739(A028310(n))+n` -/
def P14140058175782742536.Spec : Prop :=
  ∀ n, P14140058175782742536.a n = A129527 n

end A129527

/-! ## A129527.P14057347813406632975

`A004277(n)-A000265(A004277(n))`
-/

namespace A129527.P14057347813406632975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n - A000265 (A004277 n).toNat

end

end A129527.P14057347813406632975

namespace A129527

/-- `A004277(n)-A000265(A004277(n))` -/
def P14057347813406632975.Spec : Prop :=
  ∀ n, P14057347813406632975.a n = A129527 n

end A129527

/-! ## A129527.P10281017121959767873

`A004275(n+1)-A000265(A028310(n))`
-/

namespace A129527.P10281017121959767873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (n + 1) - A000265 (A028310 n).toNat

end

end A129527.P10281017121959767873

namespace A129527

/-- `A004275(n+1)-A000265(A028310(n))` -/
def P10281017121959767873.Spec : Prop :=
  ∀ n, P10281017121959767873.a n = A129527 n

end A129527

/-! ## A129527.P15917132310334406919

`A055945(A030101(n))+A055945(n)+n`
-/

namespace A129527.P15917132310334406919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055945 (A030101 n).toNat + (A055945 n + (n : ℤ))

end

end A129527.P15917132310334406919

namespace A129527

/-- `A055945(A030101(n))+A055945(n)+n` -/
def P15917132310334406919.Spec : Prop :=
  ∀ n, P15917132310334406919.a n = A129527 n

end A129527

/-! ## A129527.P18111814969342396724

`2*n-A030101(A030101(n))`
-/

namespace A129527.P18111814969342396724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A030101 (A030101 n).toNat

end

end A129527.P18111814969342396724

namespace A129527

/-- `2*n-A030101(A030101(n))` -/
def P18111814969342396724.Spec : Prop :=
  ∀ n, P18111814969342396724.a n = A129527 n

end A129527

/-! ## A129527.P1761612830186456615

`2*n-A081431(A081432(n))`
-/

namespace A129527.P1761612830186456615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A081431 (A081432 n).toNat

end

end A129527.P1761612830186456615

namespace A129527

/-- `2*n-A081431(A081432(n))` -/
def P1761612830186456615.Spec : Prop :=
  ∀ n, P1761612830186456615.a n = A129527 n

end A129527

/-! ## A129527.P9105777200814090962

`n-A030101(A057889(n))+n`
-/

namespace A129527.P9105777200814090962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A030101 (A057889 n).toNat + (n : ℤ)

end

end A129527.P9105777200814090962

namespace A129527

/-- `n-A030101(A057889(n))+n` -/
def P9105777200814090962.Spec : Prop :=
  ∀ n, P9105777200814090962.a n = A129527 n

end A129527

/-! ## A129527.P2327992699240677899

`A005408(n)-(A030101(A030101(n))+1)`
-/

namespace A129527.P2327992699240677899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - (A030101 (A030101 n).toNat + 1)

end

end A129527.P2327992699240677899

namespace A129527

/-- `A005408(n)-(A030101(A030101(n))+1)` -/
def P2327992699240677899.Spec : Prop :=
  ∀ n, P2327992699240677899.a n = A129527 n

end A129527

/-!
# A129528: Number of Dyck paths such that the sum of the peak-abscissae is n.

The programs for A129528, there is no canonical definition to state claims against.
-/

/-! ## A129528.P8128037914785016206

`Δ[A237830((4*a(n-1))%2+n)]` with `a(0)=0`
-/

namespace A129528.P8128037914785016206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A237830 (Int.tmod (4 * f1 (n - 1)) 2 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129528.P8128037914785016206

/-! ## A129528.P16403546851496645329

`Δ[A237830(and(a(n-2)+3, -2)%2+n)]` with `a(0)=0, a(1)=1`
-/

namespace A129528.P16403546851496645329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  A237830 (Int.tmod (Int.land (f1 (n - 2) + 3) (-2)) 2 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129528.P16403546851496645329

/-! ## A129528.P10869978709724095113

`Δ[A237830(A028310(n))]+floor(acot(n))`
-/

namespace A129528.P10869978709724095113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237830 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A129528.P10869978709724095113

/-! ## A129528.P7422987402533430403

`A000007(n)+Δ[A237830(A028310(n))]`
-/

namespace A129528.P7422987402533430403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237830 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A129528.P7422987402533430403

/-! ## A129528.P4778087643275283262

`Δ[A237830(A028310(n))+A040000(n)]`
-/

namespace A129528.P4778087643275283262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237830 (A028310 n).toNat + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129528.P4778087643275283262

/-! ## A129528.P2805765097624477692

`Δ[A237830(A028310(n))+A057427(n)]`
-/

namespace A129528.P2805765097624477692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237830 (A028310 n).toNat + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129528.P2805765097624477692

/-! ## A129528.P823702883926910301

`Δ[A237830(A028310(n))-A054977(n)]`
-/

namespace A129528.P823702883926910301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237830 (A028310 n).toNat - A054977 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129528.P823702883926910301

/-! ## A129528.P18059111931173197162

`Δ[A237830(A028310(n))+A000040(n+1)%2]`
-/

namespace A129528.P18059111931173197162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237830 (A028310 n).toNat + Int.tmod (A000040 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129528.P18059111931173197162

/-! ## A129528.P8228903749183660445

`Δ[A237830((2^n)%2+n)]+floor(acot(n))`
-/

namespace A129528.P8228903749183660445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237830 (2 ^ n % 2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A129528.P8228903749183660445

/-!
# A129530: a(n) = (1/2)*n*(n-1)*3^(n-1).

The programs for A129530, the canonical program `A129530.P15859394819639315620` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129530 has offset 0).

The definition of A129530 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1/2*n*(n-1)*3^(n-1)` (program `A129530.P8866697627972139697`, by `A129530.P8866697627972139697.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129530.P8866697627972139697

`1/2*n*(n-1)*3^(n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129530.P8866697627972139697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (n : ℚ) * ((n : ℤ) - 1 : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A129530.P8866697627972139697

namespace A129530

/-- `1/2*n*(n-1)*3^(n-1)` -/
def P8866697627972139697.Spec : Prop :=
  ∀ n, P8866697627972139697.a n = (A129530 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P8866697627972139697.correct : P8866697627972139697.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A129530, Nat.add_sub_cancel, A129530.P8866697627972139697.a, A129530.P15859394819639315620.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A129530, Nat.add_sub_cancel, A129530.P8866697627972139697.a, A129530.P15859394819639315620.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A129530

/-! ## A129530.P11491213572508687328

`ogf(3x^2/(1-9x+27x^2-27x^3))`
-/

namespace A129530.P11491213572508687328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3] [1, -9, 27, -27] n

end

end A129530.P11491213572508687328

namespace A129530

/-- `ogf(3x^2/(1-9x+27x^2-27x^3))` -/
def P11491213572508687328.Spec : Prop :=
  ∀ n, P11491213572508687328.a n = A129530 n

/-- Found by the tactic `generating_function`. -/
theorem P11491213572508687328.correct : P11491213572508687328.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129530, Nat.add_sub_cancel, A129530.P11491213572508687328.a, A129530.P15859394819639315620.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A129530

/-! ## A129530.P15859394819639315620

`9*a(n-1)-27*a(n-2)+27*a(n-3)` with `a(0)=0, a(1)=0, a(2)=3`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129530

/-- `9*a(n-1)-27*a(n-2)+27*a(n-3)` -/
def P15859394819639315620.Spec : Prop :=
  ∀ n, P15859394819639315620.a n = A129530 n

theorem P15859394819639315620.correct : P15859394819639315620.Spec := by
  intro n
  simp only [A129530]

end A129530

/-! ## A129530.P2885114864839997177

`3^(n-1)*C(n, 2)`
-/

namespace A129530.P2885114864839997177
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (Nat.choose n 2 : ℚ)

end

end A129530.P2885114864839997177

namespace A129530

/-- `3^(n-1)*C(n, 2)` -/
def P2885114864839997177.Spec : Prop :=
  ∀ n, P2885114864839997177.a n = (A129530 n : ℚ)

end A129530

/-! ## A129530.P2621471269946331714

`C(n, 2)/3*3^n`
-/

namespace A129530.P2621471269946331714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℚ) / 3 * (3 ^ n : ℚ)

end

end A129530.P2621471269946331714

namespace A129530

/-- `C(n, 2)/3*3^n` -/
def P2621471269946331714.Spec : Prop :=
  ∀ n, P2621471269946331714.a n = (A129530 n : ℚ)

end A129530

/-! ## A129530.P4424702073850027965

`∑{#}[n-1, #*3^(n-1)]`
-/

namespace A129530.P4424702073850027965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A129530.P4424702073850027965

namespace A129530

/-- `∑{#}[n-1, #*3^(n-1)]` -/
def P4424702073850027965.Spec : Prop :=
  ∀ n, P4424702073850027965.a n = (A129530 n : ℚ)

end A129530

/-! ## A129530.P3170175384442718930

`A069515(n)+a(n-1)` with `a(0)=0`
-/

namespace A129530.P3170175384442718930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A069515 n + a (n - 1)

end

end A129530.P3170175384442718930

namespace A129530

/-- `A069515(n)+a(n-1)` -/
def P3170175384442718930.Spec : Prop :=
  ∀ n, P3170175384442718930.a n = A129530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3170175384442718930.correct : P3170175384442718930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129530] [A129530.P3170175384442718930.a, A129530.P15859394819639315620.a] [A069515, A069515.P13378998557004900445.a]

end A129530

/-! ## A129530.P15668812884771465299

`A084900(n)-A383136(n)`
-/

namespace A129530.P15668812884771465299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084900 n - A383136 n

end

end A129530.P15668812884771465299

namespace A129530

/-- `A084900(n)-A383136(n)` -/
def P15668812884771465299.Spec : Prop :=
  ∀ n, P15668812884771465299.a n = A129530 n

end A129530

/-! ## A129530.P17937089997556523299

`A036068(n)-A027471(n+2)`
-/

namespace A129530.P17937089997556523299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036068 n - A027471 (n + 2)

end

end A129530.P17937089997556523299

namespace A129530

/-- `A036068(n)-A027471(n+2)` -/
def P17937089997556523299.Spec : Prop :=
  ∀ n, P17937089997556523299.a n = A129530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17937089997556523299.correct : P17937089997556523299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129530] [A129530.P17937089997556523299.a, A129530.P15859394819639315620.a] [A027471, A027471.P8490952223029099495.a, A036068, A036068.P896442951730299409.a]

end A129530

/-! ## A129530.P3245855239173322202

`A080420(n)-(A027471(n+1)+A027471(n+2))`
-/

namespace A129530.P3245855239173322202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080420 n - (A027471 (n + 1) + A027471 (n + 2))

end

end A129530.P3245855239173322202

namespace A129530

/-- `A080420(n)-(A027471(n+1)+A027471(n+2))` -/
def P3245855239173322202.Spec : Prop :=
  ∀ n, P3245855239173322202.a n = A129530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3245855239173322202.correct : P3245855239173322202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129530] [A129530.P3245855239173322202.a, A129530.P15859394819639315620.a] [A027471, A027471.P8490952223029099495.a, A080420, A080420.P7331864155194613154.a]

end A129530

/-! ## A129530.P8085931482954684555

`3^n*C(n, 2)/3`
-/

namespace A129530.P8085931482954684555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ n * Nat.choose n 2 : ℚ) / 3

end

end A129530.P8085931482954684555

namespace A129530

/-- `3^n*C(n, 2)/3` -/
def P8085931482954684555.Spec : Prop :=
  ∀ n, P8085931482954684555.a n = (A129530 n : ℚ)

end A129530

/-! ## A129530.P9211591959270819961

`round(3^n*A000217(abs(1-n))/3)`
-/

namespace A129530.P9211591959270819961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((3 ^ n : ℤ) * A000217 |1 - (n : ℤ)|.toNat : ℚ) / 3)

end

end A129530.P9211591959270819961

namespace A129530

/-- `round(3^n*A000217(abs(1-n))/3)` -/
def P9211591959270819961.Spec : Prop :=
  ∀ n, P9211591959270819961.a n = A129530 n

end A129530

/-! ## A129530.P17098935798278713339

`A086951(n)-A084900(n)`
-/

namespace A129530.P17098935798278713339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086951 n - A084900 n

end

end A129530.P17098935798278713339

namespace A129530

/-- `A086951(n)-A084900(n)` -/
def P17098935798278713339.Spec : Prop :=
  ∀ n, P17098935798278713339.a n = A129530 n

end A129530

/-! ## A129530.P10009921631719279188

`∑[A069515(n+1)]-A069515(n+1)`
-/

namespace A129530.P10009921631719279188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069515 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A069515 (n + 1)

end

end A129530.P10009921631719279188

namespace A129530

/-- `∑[A069515(n+1)]-A069515(n+1)` -/
def P10009921631719279188.Spec : Prop :=
  ∀ n, P10009921631719279188.a n = A129530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10009921631719279188.correct : P10009921631719279188.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129530] [A129530.P10009921631719279188.f1, A129530.P10009921631719279188.a, A129530.P15859394819639315620.a] [A069515, A069515.P13378998557004900445.a]

end A129530

/-! ## A129530.P17003222420684940551

`A027472(n+3)-(A383136(n+1)+A027471(n+1))`
-/

namespace A129530.P17003222420684940551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027472 (n + 3) - (A383136 (n + 1) + A027471 (n + 1))

end

end A129530.P17003222420684940551

namespace A129530

/-- `A027472(n+3)-(A383136(n+1)+A027471(n+1))` -/
def P17003222420684940551.Spec : Prop :=
  ∀ n, P17003222420684940551.a n = A129530 n

end A129530

/-! ## A129530.P15589564077642044287

`A027472(n+3)-(A069515(n+1)+A027471(n+2))`
-/

namespace A129530.P15589564077642044287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027472 (n + 3) - (A069515 (n + 1) + A027471 (n + 2))

end

end A129530.P15589564077642044287

namespace A129530

/-- `A027472(n+3)-(A069515(n+1)+A027471(n+2))` -/
def P15589564077642044287.Spec : Prop :=
  ∀ n, P15589564077642044287.a n = A129530 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15589564077642044287.correct : P15589564077642044287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129530] [A129530.P15589564077642044287.a, A129530.P15859394819639315620.a] [A027471, A027471.P8490952223029099495.a, A027472, A027472.P10528694330442229026.a, A069515, A069515.P13378998557004900445.a]

end A129530

/-! ## A129530.P17350935742608534335

`A128797(n)/6`
-/

namespace A129530.P17350935742608534335
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128797 n : ℚ) / 6

end

end A129530.P17350935742608534335

namespace A129530

/-- `A128797(n)/6` -/
def P17350935742608534335.Spec : Prop :=
  ∀ n, P17350935742608534335.a n = (A129530 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P17350935742608534335.correct : P17350935742608534335.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A129530, Nat.add_sub_cancel, A129530.P17350935742608534335.a, A129530.P15859394819639315620.a, A128797, A128797.P16414781802524646076.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A129530, Nat.add_sub_cancel, A129530.P17350935742608534335.a, A129530.P15859394819639315620.a, A128797, A128797.P16414781802524646076.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A129530

/-! ## A129530.P4772576098866494302

`A000302(n+1)-(A380249(n+1)+A027471(n+1))`
-/

namespace A129530.P4772576098866494302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (n + 1) - (A380249 (n + 1) + A027471 (n + 1))

end

end A129530.P4772576098866494302

namespace A129530

/-- `A000302(n+1)-(A380249(n+1)+A027471(n+1))` -/
def P4772576098866494302.Spec : Prop :=
  ∀ n, P4772576098866494302.a n = A129530 n

end A129530

/-! ## A129530.P1313573706068527728

`A005061(n+1)-(A380024(n+1)+A027471(n+1))`
-/

namespace A129530.P1313573706068527728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 (n + 1) - (A380024 (n + 1) + A027471 (n + 1))

end

end A129530.P1313573706068527728

namespace A129530

/-- `A005061(n+1)-(A380024(n+1)+A027471(n+1))` -/
def P1313573706068527728.Spec : Prop :=
  ∀ n, P1313573706068527728.a n = A129530 n

end A129530

/-!
# A129532: a(n) = 3*n*(n-1)*4^(n-2).

The programs for A129532, the canonical program `A129532.P2710296928401358278` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129532 has offset 0).

The definition of A129532 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A129532.anchor (n : ℕ) : (A129532 n : ℚ) = ((3 * n : ℤ) * ((n : ℤ) - 1) : ℚ) * (4 : ℚ) ^ ((n : ℤ) - 2 : ℤ)` in `Proof.A129.A129532`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129532.P16160759665545859691

`ogf(6x^2/(1-12x+48x^2-64x^3))`
-/

namespace A129532.P16160759665545859691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 6] [1, -12, 48, -64] n

end

end A129532.P16160759665545859691

namespace A129532

/-- `ogf(6x^2/(1-12x+48x^2-64x^3))` -/
def P16160759665545859691.Spec : Prop :=
  ∀ n, P16160759665545859691.a n = A129532 n

end A129532

/-! ## A129532.P2710296928401358278

`3*n*(n-1)*4^(n-2)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129532

/-- `3*n*(n-1)*4^(n-2)` -/
def P2710296928401358278.Spec : Prop :=
  ∀ n, P2710296928401358278.a n = (A129532 n : ℚ)

end A129532

/-! ## A129532.P7544799877151244622

`12*a(n-1)-48*a(n-2)+64*a(n-3)` with `a(0)=0, a(1)=0, a(2)=6`
-/

namespace A129532.P7544799877151244622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 6] fun n a =>
  12 * a (n - 1) - 48 * a (n - 2) + 64 * a (n - 3)

end

end A129532.P7544799877151244622

namespace A129532

/-- `12*a(n-1)-48*a(n-2)+64*a(n-3)` -/
def P7544799877151244622.Spec : Prop :=
  ∀ n, P7544799877151244622.a n = A129532 n

end A129532

/-! ## A129532.P14898272848670977029

`6*A052780(n)/2`
-/

namespace A129532.P14898272848670977029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 * A052780 n : ℚ) / 2

end

end A129532.P14898272848670977029

namespace A129532

/-- `6*A052780(n)/2` -/
def P14898272848670977029.Spec : Prop :=
  ∀ n, P14898272848670977029.a n = (A129532 n : ℚ)

end A129532

/-! ## A129532.P13526968488981163558

`C(n, 2)*Δ[A011782(n)²]/2`
-/

namespace A129532.P13526968488981163558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose n 2 : ℤ) * (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A129532.P13526968488981163558

namespace A129532

/-- `C(n, 2)*Δ[A011782(n)²]/2` -/
def P13526968488981163558.Spec : Prop :=
  ∀ n, P13526968488981163558.a n = (A129532 n : ℚ)

end A129532

/-! ## A129532.P3215547813391656945

`Δ[A052780(n)]-A002699(n)`
-/

namespace A129532.P3215547813391656945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052780 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A002699 n

end

end A129532.P3215547813391656945

namespace A129532

/-- `Δ[A052780(n)]-A002699(n)` -/
def P3215547813391656945.Spec : Prop :=
  ∀ n, P3215547813391656945.a n = A129532 n

end A129532

/-! ## A129532.P4454259802185871006

`A001815(n)*A003945(n)/2`
-/

namespace A129532.P4454259802185871006
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001815 n * A003945 n : ℚ) / 2

end

end A129532.P4454259802185871006

namespace A129532

/-- `A001815(n)*A003945(n)/2` -/
def P4454259802185871006.Spec : Prop :=
  ∀ n, P4454259802185871006.a n = (A129532 n : ℚ)

end A129532

/-!
# A129533: Array read by antidiagonals: T(n,k) = binomial(n+1,2)*binomial(n+k,n+1) for 0 <= k <= n.

The programs for A129533, the canonical program `A129533.P12020785103797227653` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129533 has offset 0).

The definition of A129533 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(col(n)+1, 2)*C(col(n)+row(n)-col(n), col(n)+1)` (program `A129533.P12020785103797227653`, by `A129533.P12020785103797227653.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129533.P17424998805094989923

`1/2*col(n)*(col(n)+1)*C(row(n), col(n)+1)`
-/

namespace A129533.P17424998805094989923
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (SequenceMachineLib.triCol n : ℚ) * (SequenceMachineLib.triCol n + 1 : ℚ) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n + 1) : ℚ)

end

end A129533.P17424998805094989923

namespace A129533

/-- `1/2*col(n)*(col(n)+1)*C(row(n), col(n)+1)` -/
def P17424998805094989923.Spec : Prop :=
  ∀ n, P17424998805094989923.a n = (A129533 n : ℚ)

end A129533

/-! ## A129533.P12020785103797227653

`C(col(n)+1, 2)*C(col(n)+row(n)-col(n), col(n)+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129533

/-- `C(col(n)+1, 2)*C(col(n)+row(n)-col(n), col(n)+1)` -/
def P12020785103797227653.Spec : Prop :=
  ∀ n, (P12020785103797227653.a n : ℤ) = A129533 n

theorem P12020785103797227653.correct : P12020785103797227653.Spec := by
  intro n
  simp only [A129533]

end A129533

/-! ## A129533.P9456885563148333151

`C(row(n)-col(n)+1, 2)*C(row(n)-col(n)+col(n), row(n)-col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129533.P9456885563148333151
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat 2 * Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + (SequenceMachineLib.triCol n : ℤ)).toNat ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat

end

end A129533.P9456885563148333151

namespace A129533

/-- `C(row(n)-col(n)+1, 2)*C(row(n)-col(n)+col(n), row(n)-col(n)+1)` -/
def P9456885563148333151.Spec : Prop :=
  ∀ n, (P9456885563148333151.a n : ℤ) = A129533 n

end A129533

/-! ## A129533.P4187069884271217003

`floor(A155864(n)/2)`
-/

namespace A129533.P4187069884271217003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155864 n : ℚ) / 2⌋

end

end A129533.P4187069884271217003

namespace A129533

/-- `floor(A155864(n)/2)` -/
def P4187069884271217003.Spec : Prop :=
  ∀ n, P4187069884271217003.a n = A129533 n

end A129533

/-! ## A129533.P2143675475008933935

`col(n)*row(n)/2*A071919(n)`
-/

namespace A129533.P2143675475008933935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n * SequenceMachineLib.triRow n : ℚ) / 2 * (A071919 n : ℚ)

end

end A129533.P2143675475008933935

namespace A129533

/-- `col(n)*row(n)/2*A071919(n)` -/
def P2143675475008933935.Spec : Prop :=
  ∀ n, P2143675475008933935.a n = (A129533 n : ℚ)

end A129533

/-! ## A129533.P12110312474350282985

`A004247(n)*C(row(n), col(n))/2`
-/

namespace A129533.P12110312474350282985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004247 n * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) : ℚ) / 2

end

end A129533.P12110312474350282985

namespace A129533

/-- `A004247(n)*C(row(n), col(n))/2` -/
def P12110312474350282985.Spec : Prop :=
  ∀ n, P12110312474350282985.a n = (A129533 n : ℚ)

end A129533

/-! ## A129533.P10738246013852941487

`A004526(A155864(n))`
-/

namespace A129533.P10738246013852941487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A155864 n).toNat

end

end A129533.P10738246013852941487

namespace A129533

/-- `A004526(A155864(n))` -/
def P10738246013852941487.Spec : Prop :=
  ∀ n, P10738246013852941487.a n = A129533 n

end A129533

/-! ## A129533.P15637410156223279720

`A004524(A155864(n)+1)`
-/

namespace A129533.P15637410156223279720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A155864 n + 1).toNat

end

end A129533.P15637410156223279720

namespace A129533

/-- `A004524(A155864(n)+1)` -/
def P15637410156223279720.Spec : Prop :=
  ∀ n, P15637410156223279720.a n = A129533 n

end A129533

/-! ## A129533.P10418100264502506400

`A089196(A155864(n)+1)`
-/

namespace A129533.P10418100264502506400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089196 (A155864 n + 1).toNat

end

end A129533.P10418100264502506400

namespace A129533

/-- `A089196(A155864(n)+1)` -/
def P10418100264502506400.Spec : Prop :=
  ∀ n, P10418100264502506400.a n = A129533 n

end A129533

/-! ## A129533.P10139703608626005984

`A249122(A155864(n)+1)`
-/

namespace A129533.P10139703608626005984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249122 (A155864 n + 1).toNat

end

end A129533.P10139703608626005984

namespace A129533

/-- `A249122(A155864(n)+1)` -/
def P10139703608626005984.Spec : Prop :=
  ∀ n, P10139703608626005984.a n = A129533 n

end A129533

/-!
# A129534: Triangle read by rows: T(n,k) = number of permutations p of 1,...,n, with min(|p(i)-p(i-1)|, i=2..n) = k (n>=2, k>=1).

The programs for A129534, there is no canonical definition to state claims against.
-/

/-! ## A129534.P1557053500443283673

`lcm(2, p?[A180192(n)])`
-/

namespace A129534.P1557053500443283673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180192 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A129534.P1557053500443283673

/-!
# A129535: Number of permutations of 1,...,n with at least one pair of adjacent consecutive entries (i.e., of the form k(k+1) or (k+1)k), n >= 2.

The programs for A129535, there is no canonical definition to state claims against.
-/

/-! ## A129535.P11399599467894514917

`(n+2)!-A002464(n+2)`
-/

namespace A129535.P11399599467894514917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 2) : ℤ) - A002464 (n + 2)

end

end A129535.P11399599467894514917

/-! ## A129535.P5520060151120039241

`∏[n+2]-A001100(∑[n+1]+1)`
-/

namespace A129535.P5520060151120039241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A001100 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

end

end A129535.P5520060151120039241

/-! ## A129535.P428282571675595125

`∑{#}[n, (-1)^#*(n+1-#)!*2*A104698(C(n+1, 2)+#)]`
-/

namespace A129535.P428282571675595125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.factorial ((n + 1 : ℤ) - (k : ℤ)).toNat : ℤ) * 2 * A104698 (Nat.choose (n + 1) 2 + k)

end

end A129535.P428282571675595125

/-! ## A129535.P14080415486945565583

`A000142(n+2)-A002464(n+2)`
-/

namespace A129535.P14080415486945565583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 2) - A002464 (n + 2)

end

end A129535.P14080415486945565583

/-! ## A129535.P3217236852808439478

`record[A129534(n+2)]`
-/

namespace A129535.P3217236852808439478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129534 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129535.P3217236852808439478

/-!
# A129537: Prime numbers p of the form p=x^2+y^3 such that there exist three other prime numbers q,r,s such q=abs(x^2-y^3) ; r=x^3+y^2 ; s=abs(x^3-y^2); x > y.

The programs for A129537, there is no canonical definition to state claims against.
-/

/-! ## A129537.P5240060011137135923

`A130474(A100587(n+1)+A047836(n+2))`
-/

namespace A129537.P5240060011137135923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130474 (A100587 (n + 1) + A047836 (n + 2)).toNat

end

end A129537.P5240060011137135923

/-!
# A129538: a(n) = smallest positive integer such that lcm(a(1), a(2), ..., a(n)) is a multiple of the n-th triangular number n(n+1)/2.

The programs for A129538, there is no canonical definition to state claims against.
-/

/-! ## A129538.P4546719359412510449

`lcm(2, A100994(2+n))/2`
-/

namespace A129538.P4546719359412510449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A100994 (2 + n)) : ℚ) / 2

end

end A129538.P4546719359412510449

/-! ## A129538.P5531674953784626543

`gcd(∑[1+n], A000015(n+2))`
-/

namespace A129538.P5531674953784626543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A000015 (n + 2))

end

end A129538.P5531674953784626543

/-! ## A129538.P15135921412076165553

`A100994(A153152(1+n))`
-/

namespace A129538.P15135921412076165553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100994 (A153152 (1 + n)).toNat

end

end A129538.P15135921412076165553

/-! ## A129538.P15960653144805723643

`A026741(A100994(n+2))`
-/

namespace A129538.P15960653144805723643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A100994 (n + 2)).toNat

end

end A129538.P15960653144805723643

/-! ## A129538.P14913836786000287152

`A004525(lcm(2, A100994(n+2)))`
-/

namespace A129538.P14913836786000287152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (Int.lcm 2 (A100994 (n + 2)))

end

end A129538.P14913836786000287152

/-! ## A129538.P15190068228769834611

`A014963(n+2)^A023645(n+2)`
-/

namespace A129538.P15190068228769834611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014963 (n + 2) : ℚ) ^ (A023645 (n + 2) : ℤ)

end

end A129538.P15190068228769834611

/-! ## A129538.P14003984060457989717

`A014963(n+2)^A046079(n+2)`
-/

namespace A129538.P14003984060457989717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014963 (n + 2) : ℚ) ^ (A046079 (n + 2) : ℤ)

end

end A129538.P14003984060457989717

/-! ## A129538.P3346032275288511169

`gcd(A145051(n+1), A244063(n+2))`
-/

namespace A129538.P3346032275288511169
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A145051 (n + 1)) (A244063 (n + 2))

end

end A129538.P3346032275288511169

/-! ## A129538.P14585807096332755275

`A145051(n+1)^(A001221(n+2)!%2)`
-/

namespace A129538.P14585807096332755275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145051 (n + 1) ^ (Nat.factorial (A001221 (n + 2)).toNat % 2)

end

end A129538.P14585807096332755275

/-! ## A129538.P781485060362239241

`A014963(n+2)^A001222((n+2)/gcd(2, n))`
-/

namespace A129538.P781485060362239241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014963 (n + 2) : ℚ) ^ (A001222 (SequenceMachineLib.roundAway ((n + 2 : ℚ) / (Nat.gcd 2 n : ℚ))).toNat : ℤ)

end

end A129538.P781485060362239241

/-!
# A129539: Composite numbers to composite powers.

The programs for A129539, there is no canonical definition to state claims against.
-/

/-! ## A129539.P14253144024046971180

`A144548(n+3)²`
-/

namespace A129539.P14253144024046971180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144548 (n + 3) ^ 2

end

end A129539.P14253144024046971180

/-! ## A129539.P9018905366355745992

`A002620(2*A144548(n+3))`
-/

namespace A129539.P9018905366355745992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A144548 (n + 3)).toNat

end

end A129539.P9018905366355745992

/-! ## A129539.P4348971449148923229

`∩[A036967(n+1), A223456(n+1)²]`
-/

namespace A129539.P4348971449148923229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223456 (n + 1) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129539.P4348971449148923229

/-!
# A129540: Triangular numbers T such that T+10 is the next prime after T.

The programs for A129540, there is no canonical definition to state claims against.
-/

/-! ## A129540.P1842260794902912336

`C(A129546(n+1)+1, 2)`
-/

namespace A129540.P1842260794902912336
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A129546 (n + 1) + 1).toNat 2

end

end A129540.P1842260794902912336

/-! ## A129540.P2018630486814628336

`A000217(A129546(n+1))`
-/

namespace A129540.P2018630486814628336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A129546 (n + 1)).toNat

end

end A129540.P2018630486814628336

/-! ## A129540.P12006862665680364904

`A161680(A129546(n+1)+1)`
-/

namespace A129540.P12006862665680364904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (A129546 (n + 1) + 1).toNat

end

end A129540.P12006862665680364904

/-! ## A129540.P5586916534756397513

`A253145(A129546(n+1)-1)`
-/

namespace A129540.P5586916534756397513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 (A129546 (n + 1) - 1).toNat

end

end A129540.P5586916534756397513

/-! ## A129540.P16030167252529051941

`A160791(2*A129546(n+1))`
-/

namespace A129540.P16030167252529051941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160791 (2 * A129546 (n + 1)).toNat

end

end A129540.P16030167252529051941

/-!
# A129541: Primes of the form p^2 + q^2 + A007918(p + q) - p - q, where p and q are consecutive primes.

The programs for A129541, there is no canonical definition to state claims against.
-/

/-! ## A129541.P1691538633481768009

`p?[A098084(n+1)+A069484(n+1)]`
-/

namespace A129541.P1691538633481768009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098084 (n + 1) + A069484 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129541.P1691538633481768009

/-! ## A129541.P13420878243249101039

`p?[A069484(n+1)+A007920(A011974(n+2))]`
-/

namespace A129541.P13420878243249101039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069484 (n + 1) + A007920 (A011974 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129541.P13420878243249101039

/-!
# A129542: Number of isolated primes < 10^n.

The programs for A129542, there is no canonical definition to state claims against.
-/

/-! ## A129542.P16746228539716856593

`A006880(n+1)-2*A007508(n+1)+1`
-/

namespace A129542.P16746228539716856593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - 2 * A007508 (n + 1) + 1

end

end A129542.P16746228539716856593

/-! ## A129542.P665292030494081293

`A006880(n+1)-A167874(n+1)`
-/

namespace A129542.P665292030494081293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006880 (n + 1) - A167874 (n + 1)

end

end A129542.P665292030494081293

/-! ## A129542.P15425901382794948436

`∑[A006879(n+1)]-A167874(n+1)`
-/

namespace A129542.P15425901382794948436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006879 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A167874 (n + 1)

end

end A129542.P15425901382794948436

/-! ## A129542.P10715351375394224041

`A122121(A004277(n+1))-A167874(n+1)`
-/

namespace A129542.P10715351375394224041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122121 (A004277 (n + 1)).toNat - A167874 (n + 1)

end

end A129542.P10715351375394224041

/-!
# A129543: Gray code ordering of the prime numbers.

The programs for A129543, the canonical program `A129543.P9396367169730864309` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129543 has offset 0).

The definition of A129543 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129543.P9396367169730864309

`A000040(1+A003188(n))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129543

/-- `A000040(1+A003188(n))` -/
def P9396367169730864309.Spec : Prop :=
  ∀ n, P9396367169730864309.a n = A129543 n

theorem P9396367169730864309.correct : P9396367169730864309.Spec := by
  intro n
  simp only [A129543]

end A129543

/-! ## A129543.P9872266701801822526

`A000040(1+xor(floor(n/2), n))`
-/

namespace A129543.P9872266701801822526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + Int.xor ⌊(n : ℚ) / 2⌋ (n : ℤ)).toNat

end

end A129543.P9872266701801822526

namespace A129543

/-- `A000040(1+xor(floor(n/2), n))` -/
def P9872266701801822526.Spec : Prop :=
  ∀ n, P9872266701801822526.a n = A129543 n

end A129543

/-! ## A129543.P887767955619188399

`A008578(2+xor(floor(n/2), n))`
-/

namespace A129543.P887767955619188399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (2 + Int.xor ⌊(n : ℚ) / 2⌋ (n : ℤ)).toNat

end

end A129543.P887767955619188399

namespace A129543

/-- `A008578(2+xor(floor(n/2), n))` -/
def P887767955619188399.Spec : Prop :=
  ∀ n, P887767955619188399.a n = A129543 n

end A129543

/-! ## A129543.P14564982894543759708

`A182986(2+xor(floor(n/2), n))`
-/

namespace A129543.P14564982894543759708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (2 + Int.xor ⌊(n : ℚ) / 2⌋ (n : ℤ)).toNat

end

end A129543.P14564982894543759708

namespace A129543

/-- `A182986(2+xor(floor(n/2), n))` -/
def P14564982894543759708.Spec : Prop :=
  ∀ n, P14564982894543759708.a n = A129543 n

end A129543

/-! ## A129543.P15541396916652798139

`A158611(3+xor(floor(n/2), n))`
-/

namespace A129543.P15541396916652798139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (3 + Int.xor ⌊(n : ℚ) / 2⌋ (n : ℤ)).toNat

end

end A129543.P15541396916652798139

namespace A129543

/-- `A158611(3+xor(floor(n/2), n))` -/
def P15541396916652798139.Spec : Prop :=
  ∀ n, P15541396916652798139.a n = A129543 n

end A129543

/-! ## A129543.P1029748070875131432

`sqrt(A001248(xor(n, floor(n/2))+1))`
-/

namespace A129543.P1029748070875131432
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋ + 1).toNat : ℝ)

end

end A129543.P1029748070875131432

namespace A129543

/-- `sqrt(A001248(xor(n, floor(n/2))+1))` -/
def P1029748070875131432.Spec : Prop :=
  ∀ n, P1029748070875131432.a n = (A129543 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1029748070875131432.correct : P1029748070875131432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129543] [A129543.P1029748070875131432.a, A129543.P9396367169730864309.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A003188, A003188.P10544524695508875182.a]

end A129543

/-! ## A129543.P16825149912375241097

`A006093(xor(n, floor(n/2))+1)+1`
-/

namespace A129543.P16825149912375241097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (Int.xor (n : ℤ) ⌊(n : ℚ) / 2⌋ + 1).toNat + 1

end

end A129543.P16825149912375241097

namespace A129543

/-- `A006093(xor(n, floor(n/2))+1)+1` -/
def P16825149912375241097.Spec : Prop :=
  ∀ n, P16825149912375241097.a n = A129543 n

/-- Found by the tactic `unfold_references`. -/
theorem P16825149912375241097.correct : P16825149912375241097.Spec := by
  intro n
  simp only [A129543, Nat.add_sub_cancel, A129543.P16825149912375241097.a, A129543.P9396367169730864309.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A003188, A003188.P10544524695508875182.a, A006093, A006093.P2906174024863549003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129543

/-! ## A129543.P17731791338492672469

`A109763(xor(n, 2*n+1)+1)`
-/

namespace A129543.P17731791338492672469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109763 (Nat.xor n (2 * n + 1) + 1)

end

end A129543.P17731791338492672469

namespace A129543

/-- `A109763(xor(n, 2*n+1)+1)` -/
def P17731791338492672469.Spec : Prop :=
  ∀ n, P17731791338492672469.a n = A129543 n

end A129543

/-! ## A129543.P1313708867682683476

`p?[A209259(A003188(n))]`
-/

namespace A129543.P1313708867682683476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209259 (A003188 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129543.P1313708867682683476

namespace A129543

/-- `p?[A209259(A003188(n))]` -/
def P1313708867682683476.Spec : Prop :=
  ∀ n, P1313708867682683476.a n = A129543 n

end A129543

/-! ## A129543.P6733466598933880444

`A003188(A338524(A105081(A054429(A054429(n+1)))))`
-/

namespace A129543.P6733466598933880444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (A338524 (A105081 (A054429 (A054429 (n + 1)).toNat).toNat).toNat).toNat

end

end A129543.P6733466598933880444

namespace A129543

/-- `A003188(A338524(A105081(A054429(A054429(n+1)))))` -/
def P6733466598933880444.Spec : Prop :=
  ∀ n, P6733466598933880444.a n = A129543 n

end A129543

/-!
# A129544: Nonnegative values x of solutions (x, y) to the Diophantine equation x^2+(x+137)^2 = y^2.

The programs for A129544, the canonical program `A129544.P8306618410759895818` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129544 has offset 1).

The definition of A129544 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129544.P8306618410759895818

`ogf((115x+21x^2+275x^3-65x^4-7x^5-65x^6)/(1-x-6x^3+6x^4+x^6-x^7))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129544

/-- `ogf((115x+21x^2+275x^3-65x^4-7x^5-65x^6)/(1-x-6x^3+6x^4+x^6-x^7))` -/
def P8306618410759895818.Spec : Prop :=
  ∀ n, P8306618410759895818.a n = A129544 (n + 1)

theorem P8306618410759895818.correct : P8306618410759895818.Spec := by
  intro n
  simp only [A129544, Nat.add_sub_cancel]

end A129544

/-! ## A129544.P10912459912144591918

`A185394(n+1)+A118120(n)-A129289(n+1)`
-/

namespace A129544.P10912459912144591918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185394 (n + 1) + (A118120 n - A129289 (n + 1))

end

end A129544.P10912459912144591918

namespace A129544

/-- `A185394(n+1)+A118120(n)-A129289(n+1)` -/
def P10912459912144591918.Spec : Prop :=
  ∀ n, P10912459912144591918.a n = A129544 (n + 1)

end A129544

/-! ## A129544.P3544296128192257589

`A185394(n+1)+A118120(n)-A207078(3*n+1)/7`
-/

namespace A129544.P3544296128192257589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185394 (n + 1) + A118120 n : ℚ) - (A207078 (3 * n + 1) : ℚ) / 7

end

end A129544.P3544296128192257589

namespace A129544

/-- `A185394(n+1)+A118120(n)-A207078(3*n+1)/7` -/
def P3544296128192257589.Spec : Prop :=
  ∀ n, P3544296128192257589.a n = (A129544 (n + 1) : ℚ)

end A129544

/-!
# A129545: Triangular numbers T such that T+1 is a prime.

The programs for A129545, there is no canonical definition to state claims against.
-/

/-! ## A129545.P8345175330192686064

`A055469(n+1)-1`
-/

namespace A129545.P8345175330192686064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055469 (n + 1) - 1

end

end A129545.P8345175330192686064

/-! ## A129545.P1196870730911643012

`A000217(A067186(n+1))`
-/

namespace A129545.P1196870730911643012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A067186 (n + 1)).toNat

end

end A129545.P1196870730911643012

/-! ## A129545.P17862667707025425324

`floor(A110873(n+1)/8)`
-/

namespace A129545.P17862667707025425324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A110873 (n + 1) : ℚ) / 8⌋

end

end A129545.P17862667707025425324

/-! ## A129545.P1204199811096434594

`C(1+A067186(n+1), 2)`
-/

namespace A129545.P1204199811096434594
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + A067186 (n + 1)).toNat 2

end

end A129545.P1204199811096434594

/-! ## A129545.P5777578458030644391

`(A110873(1+n)+7)/8-1`
-/

namespace A129545.P5777578458030644391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110873 (1 + n) + 7 : ℚ) / 8 - 1

end

end A129545.P5777578458030644391

/-! ## A129545.P3641586801707957349

`C(1+floor(A110872(n+1)/2), 2)`
-/

namespace A129545.P3641586801707957349
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + ⌊(A110872 (n + 1) : ℚ) / 2⌋).toNat 2

end

end A129545.P3641586801707957349

/-! ## A129545.P1635952343945241744

`∪[A188382(n+1), A285790(n+1)]-1`
-/

namespace A129545.P1635952343945241744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285790 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A129545.P1635952343945241744

/-! ## A129545.P10249285203644497726

`record[A118680(1+n)]-1`
-/

namespace A129545.P10249285203644497726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118680 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 1

end

end A129545.P10249285203644497726

/-! ## A129545.P2520299250606949067

`A001971(A110872(n+1))`
-/

namespace A129545.P2520299250606949067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001971 (A110872 (n + 1)).toNat

end

end A129545.P2520299250606949067

/-! ## A129545.P6553230744480806975

`A110660(2*A067186(n+1))/2`
-/

namespace A129545.P6553230744480806975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110660 (2 * A067186 (n + 1)).toNat : ℚ) / 2

end

end A129545.P6553230744480806975

/-! ## A129545.P18213264659654668412

`p?[∑[n]+1]-1`
-/

namespace A129545.P18213264659654668412
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 1

end

end A129545.P18213264659654668412

/-! ## A129545.P16696959389193173302

`abs(1-p?[C(n, 2)+1])`
-/

namespace A129545.P16696959389193173302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ)|

end

end A129545.P16696959389193173302

/-! ## A129545.P11517079722634119529

`∑{d}[p?[C(n, 2)+1], #]-2`
-/

namespace A129545.P11517079722634119529
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - 2

end

end A129545.P11517079722634119529

/-! ## A129545.P1848379292443633492

`∏{p}[p?[C(n, 2)+1], #-1]`
-/

namespace A129545.P1848379292443633492
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1)

end

end A129545.P1848379292443633492

/-! ## A129545.P1475876849017478561

`abs(1-p?[a(n-1)+n])` with `a(0)=1`
-/

namespace A129545.P1475876849017478561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ)|

end

end A129545.P1475876849017478561

/-! ## A129545.P17701694820970956283

`abs(1-p?[A000124(n)])`
-/

namespace A129545.P17701694820970956283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)|

end

end A129545.P17701694820970956283

/-! ## A129545.P16569264510983285524

`record[p?[A241807(n)]-1]`
-/

namespace A129545.P16569264510983285524
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241807 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129545.P16569264510983285524

/-!
# A129546: Numbers k such that T(k)+10 is the next prime after T(k), where T(k) = A000217(k).

The programs for A129546, the canonical program `A129546.P12413915237248930736` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129546 has offset 1).

The definition of A129546 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 433 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129546.P12413915237248930736

`eq[10, A075402(A028310(n))]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A129546

/-- `eq[10, A075402(A028310(n))]` -/
def P12413915237248930736.Spec : Prop :=
  ∀ n, (P12413915237248930736.a n : ℤ) = A129546 (n + 1)

theorem P12413915237248930736.correct : P12413915237248930736.Spec := by
  intro n
  simp only [A129546, Nat.add_sub_cancel]

end A129546

/-! ## A129546.P11786918347494646056

`A065475(eq[10, A075402(n+1)])`
-/

namespace A129546.P11786918347494646056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075402 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A129546.P11786918347494646056

namespace A129546

/-- `A065475(eq[10, A075402(n+1)])` -/
def P11786918347494646056.Spec : Prop :=
  ∀ n, P11786918347494646056.a n = A129546 (n + 1)

end A129546

/-! ## A129546.P6019744756611425188

`eq[10, A075402(A233583(n+1))]`
-/

namespace A129546.P6019744756611425188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075402 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A129546.P6019744756611425188

namespace A129546

/-- `eq[10, A075402(A233583(n+1))]` -/
def P6019744756611425188.Spec : Prop :=
  ∀ n, (P6019744756611425188.a n : ℤ) = A129546 (n + 1)

end A129546

/-! ## A129546.P17345386308983545485

`floor(sqrt(2*A129540(n+1)))`
-/

namespace A129546.P17345386308983545485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (2 * A129540 (n + 1))

end

end A129546.P17345386308983545485

namespace A129546

/-- `floor(sqrt(2*A129540(n+1)))` -/
def P17345386308983545485.Spec : Prop :=
  ∀ n, P17345386308983545485.a n = A129546 (n + 1)

end A129546

/-! ## A129546.P13735810782409237327

`A080098(A129540(n+1))`
-/

namespace A129546.P13735810782409237327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080098 (A129540 (n + 1)).toNat

end

end A129546.P13735810782409237327

namespace A129546

/-- `A080098(A129540(n+1))` -/
def P13735810782409237327.Spec : Prop :=
  ∀ n, P13735810782409237327.a n = A129546 (n + 1)

end A129546

/-!
# A129547: a(n)= n! - (n-1)!! - a(n-1), with a(1)=1!-0!!=0.

The programs for A129547, there is no canonical definition to state claims against.
-/

/-! ## A129547.P7110869370561769807

`A127111(n)-a(n-1)` with `a(0)=0`
-/

namespace A129547.P7110869370561769807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A127111 n - a (n - 1)

end

end A129547.P7110869370561769807

/-! ## A129547.P4612041884866904587

`abs(∑[A038608(A127111(n))])`
-/

namespace A129547.P4612041884866904587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (A127111 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A129547.P4612041884866904587

/-!
# A129548: Measures of entanglement in 3-qbits.

The programs for A129548, the canonical program `A129548.P13309890101718839522` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129548 has offset 0).

The definition of A129548 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129548.P13309890101718839522

`ogf((1-x+2x^2-x^3+x^4)/(1-2x-4x^2+10x^3+5x^4-20x^5+20x^7-5x^8-10x^9+4x^10+2x^11-x^12))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129548

/-- `ogf((1-x+2x^2-x^3+x^4)/(1-2x-4x^2+10x^3+5x^4-20x^5+20x^7-5x^8-10x^9+4x^10+2x^11-x^12))` -/
def P13309890101718839522.Spec : Prop :=
  ∀ n, P13309890101718839522.a n = A129548 n

theorem P13309890101718839522.correct : P13309890101718839522.Spec := by
  intro n
  simp only [A129548]

end A129548

/-! ## A129548.P2542562975087608923

`∑[A081284(2*A028242(n))]`
-/

namespace A129548.P2542562975087608923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081284 (2 * A028242 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129548.P2542562975087608923

namespace A129548

/-- `∑[A081284(2*A028242(n))]` -/
def P2542562975087608923.Spec : Prop :=
  ∀ n, P2542562975087608923.a n = A129548 n

end A129548

/-! ## A129548.P2316669512161396546

`∑[A081284(A005843(A028242(n)))]`
-/

namespace A129548.P2316669512161396546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081284 (A005843 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129548.P2316669512161396546

namespace A129548

/-- `∑[A081284(A005843(A028242(n)))]` -/
def P2316669512161396546.Spec : Prop :=
  ∀ n, P2316669512161396546.a n = A129548 n

end A129548

/-! ## A129548.P4448063964790854542

`∑[A081284(A028242(n)+A028242(n))]`
-/

namespace A129548.P4448063964790854542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081284 (A028242 n + A028242 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129548.P4448063964790854542

namespace A129548

/-- `∑[A081284(A028242(n)+A028242(n))]` -/
def P4448063964790854542.Spec : Prop :=
  ∀ n, P4448063964790854542.a n = A129548 n

end A129548

/-!
# A129549: Dimension of space of measures of entanglement that are homogeneous of degree 2n, for the case of four qubits.

The programs for A129549, there is no canonical definition to state claims against.
-/

/-! ## A129549.P2031439391695641768

`A332588(a(n-1))+n-2` with `a(0)=1, a(1)=3`
-/

namespace A129549.P2031439391695641768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A332588 (a (n - 1)).toNat + ((n : ℤ) - 2)

end

end A129549.P2031439391695641768

/-!
# A129550: Number of real polynomial invariants for the action of 4 copies of U(2) on the fourth tensor power of C^2.

The programs for A129550, there is no canonical definition to state claims against.
-/

/-! ## A129550.P12530478956878149000

`A033781(A342906(n+2)-A174195(n))`
-/

namespace A129550.P12530478956878149000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033781 (A342906 (n + 2) - A174195 n).toNat

end

end A129550.P12530478956878149000

/-!
# A129551: Number of ways to place n+2 queens and 2 pawns on an n X n board so that no two queens attack each other.

The programs for A129551, there is no canonical definition to state claims against.
-/

/-! ## A129551.P9560950366246277217

`A325954(A000110(n)-A051450(n+1)+n²)`
-/

namespace A129551.P9560950366246277217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325954 (A000110 n - A051450 (n + 1) + (n ^ 2 : ℤ)).toNat

end

end A129551.P9560950366246277217

/-! ## A129551.P13771435502693611563

`and(A213784(n+1), A243700(A241704(n+1)+1))`
-/

namespace A129551.P13771435502693611563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A213784 (n + 1)) (A243700 (A241704 (n + 1) + 1).toNat)

end

end A129551.P13771435502693611563

/-! ## A129551.P4642882746699338020

`A059995((A010054(n+2)-floor(A002663(n)/3))²)`
-/

namespace A129551.P4642882746699338020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 ((A010054 (n + 2) - ⌊(A002663 n : ℚ) / 3⌋) ^ 2).toNat

end

end A129551.P4642882746699338020

/-!
# A129552: Number of ways to place n+2 queens and 2 pawns on an n X n board so that no two queens attack each other (symmetric solutions count only once).

The programs for A129552, there is no canonical definition to state claims against.
-/

/-! ## A129552.P4732306020774558114

`∑[A270805(A109537(n))]`
-/

namespace A129552.P4732306020774558114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270805 (A109537 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129552.P4732306020774558114

/-! ## A129552.P16540652829267120677

`∑[A329625(A326467(comp[3*n]))]`
-/

namespace A129552.P16540652829267120677
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329625 (A326467 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129552.P16540652829267120677

/-! ## A129552.P14499311345433218023

`A025443(A128566(n)+A007318(n))`
-/

namespace A129552.P14499311345433218023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025443 (A128566 n + A007318 n).toNat

end

end A129552.P14499311345433218023

/-! ## A129552.P5217770887803976076

`A088688(n)%A178334(A001250(n))`
-/

namespace A129552.P5217770887803976076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088688 n) (A178334 (A001250 n).toNat)

end

end A129552.P5217770887803976076

/-! ## A129552.P10258781969240231318

`A027870(A332930(n)+A000005(3*n+2))`
-/

namespace A129552.P10258781969240231318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027870 (A332930 n + A000005 (3 * n + 2)).toNat

end

end A129552.P10258781969240231318

/-!
# A129553: Number of ways to place n+3 queens and 3 pawns on an n X n board so that no two queens attack each other.

The programs for A129553, there is no canonical definition to state claims against.
-/

/-! ## A129553.P6011618953960890763

`and(A023467(n), A025462(A000110(n)))`
-/

namespace A129553.P6011618953960890763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A023467 n) (A025462 (A000110 n).toNat)

end

end A129553.P6011618953960890763

/-! ## A129553.P7836003495018140499

`and(A001034(A041971(n)), A038385(n))`
-/

namespace A129553.P7836003495018140499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001034 (A041971 n).toNat) (A038385 n)

end

end A129553.P7836003495018140499

/-! ## A129553.P8747444687923611759

`A308957(n)*A381552(A079955(2*n))`
-/

namespace A129553.P8747444687923611759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308957 n * A381552 (A079955 (2 * n)).toNat

end

end A129553.P8747444687923611759

/-! ## A129553.P9846213823739831573

`A043450(A007496(n+2))-A043450(n+1)`
-/

namespace A129553.P9846213823739831573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043450 (A007496 (n + 2)).toNat - A043450 (n + 1)

end

end A129553.P9846213823739831573

/-! ## A129553.P16772641666323702059

`A048594(2*n+1)%A390689(A000108(n))`
-/

namespace A129553.P16772641666323702059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048594 (2 * n + 1)) (A390689 (A000108 n).toNat)

end

end A129553.P16772641666323702059

/-!
# A129554: Number of ways to place n+3 queens and 3 pawns on an n X n board so that no two queens attack each other (symmetric solutions count only once).

The programs for A129554, there is no canonical definition to state claims against.
-/

/-! ## A129554.P12990375007599997117

`C(A028829(C(n, 7)), 2)`
-/

namespace A129554.P12990375007599997117
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A028829 (Nat.choose n 7)).toNat 2

end

end A129554.P12990375007599997117

/-! ## A129554.P8711806223686783284

`A333222(∑[floor(n/6)]!)`
-/

namespace A129554.P8711806223686783284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333222 (Nat.factorial (∑ j ∈ Finset.range (n + 1), f1 j).toNat)

end

end A129554.P8711806223686783284

/-! ## A129554.P4331727560991840170

`A045914(floor(C(n, 4)/23)+1)`
-/

namespace A129554.P4331727560991840170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045914 (⌊(Nat.choose n 4 : ℚ) / 23⌋ + 1).toNat

end

end A129554.P4331727560991840170

/-! ## A129554.P13489033109454016285

`A170889(A218630(n))`
-/

namespace A129554.P13489033109454016285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170889 (A218630 n).toNat

end

end A129554.P13489033109454016285

/-! ## A129554.P2832984033870580881

`A210716(A302347(n))`
-/

namespace A129554.P2832984033870580881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210716 (A302347 n).toNat

end

end A129554.P2832984033870580881

/-!
# A129555: A054523 * A129372.

The programs for A129555, the canonical program `A129555.P10731277908238591797` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129555 has offset 0).

The definition of A129555 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129555.P6575520999691896666

`lcm(2, A126988(n+1))/2`
-/

namespace A129555.P6575520999691896666
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A126988 (n + 1)) : ℚ) / 2

end

end A129555.P6575520999691896666

namespace A129555

/-- `lcm(2, A126988(n+1))/2` -/
def P6575520999691896666.Spec : Prop :=
  ∀ n, P6575520999691896666.a n = (A129555 n : ℚ)

end A129555

/-! ## A129555.P5426861218051295735

`lcm(2*(n+1), A127446(n+1))/(2*(n+1))`
-/

namespace A129555.P5426861218051295735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (2 * (n + 1) : ℤ) (A127446 (n + 1)) : ℚ) / (2 * (n + 1) : ℚ)

end

end A129555.P5426861218051295735

namespace A129555

/-- `lcm(2*(n+1), A127446(n+1))/(2*(n+1))` -/
def P5426861218051295735.Spec : Prop :=
  ∀ n, P5426861218051295735.a n = (A129555 n : ℚ)

end A129555

/-! ## A129555.P10731277908238591797

`A026741(A126988(1+n))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A129555

/-- `A026741(A126988(1+n))` -/
def P10731277908238591797.Spec : Prop :=
  ∀ n, P10731277908238591797.a n = A129555 n

theorem P10731277908238591797.correct : P10731277908238591797.Spec := by
  intro n
  simp only [A129555]

end A129555

/-! ## A129555.P12009550196708730043

`A030065(2*A126988(n+1))`
-/

namespace A129555.P12009550196708730043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030065 (2 * A126988 (n + 1)).toNat

end

end A129555.P12009550196708730043

namespace A129555

/-- `A030065(2*A126988(n+1))` -/
def P12009550196708730043.Spec : Prop :=
  ∀ n, P12009550196708730043.a n = A129555 n

end A129555

/-! ## A129555.P14632650642560142766

`A173234(2*A126988(n+1))`
-/

namespace A129555.P14632650642560142766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173234 (2 * A126988 (n + 1)).toNat

end

end A129555.P14632650642560142766

namespace A129555

/-- `A173234(2*A126988(n+1))` -/
def P14632650642560142766.Spec : Prop :=
  ∀ n, P14632650642560142766.a n = A129555 n

end A129555

/-! ## A129555.P9311207361871796141

`A026730(4*A126988(n+1))`
-/

namespace A129555.P9311207361871796141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026730 (4 * A126988 (n + 1)).toNat

end

end A129555.P9311207361871796141

namespace A129555

/-- `A026730(4*A126988(n+1))` -/
def P9311207361871796141.Spec : Prop :=
  ∀ n, P9311207361871796141.a n = A129555 n

end A129555

/-! ## A129555.P2117449937379747723

`A126988(n+1)/gcd(2, A010766(n+1))`
-/

namespace A129555.P2117449937379747723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126988 (n + 1) : ℚ) / (Int.gcd 2 (A010766 (n + 1)) : ℚ)

end

end A129555.P2117449937379747723

namespace A129555

/-- `A126988(n+1)/gcd(2, A010766(n+1))` -/
def P2117449937379747723.Spec : Prop :=
  ∀ n, P2117449937379747723.a n = (A129555 n : ℚ)

end A129555

/-! ## A129555.P12895330875738224739

`A143119(A120913(n+1))`
-/

namespace A129555.P12895330875738224739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143119 (A120913 (n + 1)).toNat

end

end A129555.P12895330875738224739

namespace A129555

/-- `A143119(A120913(n+1))` -/
def P12895330875738224739.Spec : Prop :=
  ∀ n, P12895330875738224739.a n = A129555 n

end A129555

/-!
# A129556: Numbers k such that the k-th centered pentagonal number A005891(k) = (5k^2 + 5k + 2)/2 is a square.

The programs for A129556, the canonical program `A129556.P6471837384351776912` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129556 has offset 1).

The definition of A129556 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129556.P16622845978545554251

`ogf((2x+19x^2-2x^3-x^4)/(1-x-38x^2+38x^3+x^4-x^5))`
-/

namespace A129556.P16622845978545554251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 19, -2, -1] [1, -1, -38, 38, 1, -1] n

end

end A129556.P16622845978545554251

namespace A129556

/-- `ogf((2x+19x^2-2x^3-x^4)/(1-x-38x^2+38x^3+x^4-x^5))` -/
def P16622845978545554251.Spec : Prop :=
  ∀ n, P16622845978545554251.a n = A129556 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16622845978545554251.correct : P16622845978545554251.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129556, Nat.add_sub_cancel, A129556.P16622845978545554251.a, A129556.P6471837384351776912.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A129556

/-! ## A129556.P6471837384351776912

`38*a(n-2)-a(n-4)+18` with `a(0)=0, a(1)=2, a(2)=21, a(3)=95`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129556

/-- `38*a(n-2)-a(n-4)+18` -/
def P6471837384351776912.Spec : Prop :=
  ∀ n, P6471837384351776912.a n = A129556 (n + 1)

theorem P6471837384351776912.correct : P6471837384351776912.Spec := by
  intro n
  simp only [A129556, Nat.add_sub_cancel]

end A129556

/-! ## A129556.P11328335466682148630

`(A221874(n+1)-1)/2`
-/

namespace A129556.P11328335466682148630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221874 (n + 1) - 1 : ℚ) / 2

end

end A129556.P11328335466682148630

namespace A129556

/-- `(A221874(n+1)-1)/2` -/
def P11328335466682148630.Spec : Prop :=
  ∀ n, P11328335466682148630.a n = (A129556 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11328335466682148630.correct : P11328335466682148630.Spec := by
  intro n
  simp only [A129556, Nat.add_sub_cancel, A129556.P11328335466682148630.a, A129556.P6471837384351776912.a, A221874, A221874.P16110993488221044620.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129556

/-! ## A129556.P2590605061318225577

`A254332(1+n)-1`
-/

namespace A129556.P2590605061318225577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254332 (1 + n) - 1

end

end A129556.P2590605061318225577

namespace A129556

/-- `A254332(1+n)-1` -/
def P2590605061318225577.Spec : Prop :=
  ∀ n, P2590605061318225577.a n = A129556 (n + 1)

end A129556

/-! ## A129556.P15428574615534576805

`floor(A221874(n+1)/2)`
-/

namespace A129556.P15428574615534576805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A221874 (n + 1) : ℚ) / 2⌋

end

end A129556.P15428574615534576805

namespace A129556

/-- `floor(A221874(n+1)/2)` -/
def P15428574615534576805.Spec : Prop :=
  ∀ n, P15428574615534576805.a n = A129556 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15428574615534576805.correct : P15428574615534576805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129556] [A129556.P15428574615534576805.a, A129556.P6471837384351776912.a] [A221874, A221874.P16110993488221044620.a]

end A129556

/-! ## A129556.P17482588706436436466

`(A031150(A047346(n+1))-1)/2`
-/

namespace A129556.P17482588706436436466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031150 (A047346 (n + 1)).toNat - 1 : ℚ) / 2

end

end A129556.P17482588706436436466

namespace A129556

/-- `(A031150(A047346(n+1))-1)/2` -/
def P17482588706436436466.Spec : Prop :=
  ∀ n, P17482588706436436466.a n = (A129556 (n + 1) : ℚ)

end A129556

/-! ## A129556.P9326379825733481333

`(A295334(A047241(n+1))-1)/2`
-/

namespace A129556.P9326379825733481333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295334 (A047241 (n + 1)).toNat - 1 : ℚ) / 2

end

end A129556.P9326379825733481333

namespace A129556

/-- `(A295334(A047241(n+1))-1)/2` -/
def P9326379825733481333.Spec : Prop :=
  ∀ n, P9326379825733481333.a n = (A129556 (n + 1) : ℚ)

end A129556

/-!
# A129557: Numbers k > 0 such that k^2 is a centered pentagonal number (A005891).

The programs for A129557, the canonical program `A129557.P6482594984299663953` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129557 has offset 1).

The definition of A129557 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129557.P16512330892194871084

`ogf((1+4x-4x^2-x^3)/(1-38x^2+x^4))`
-/

namespace A129557.P16512330892194871084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -4, -1] [1, 0, -38, 0, 1] n

end

end A129557.P16512330892194871084

namespace A129557

/-- `ogf((1+4x-4x^2-x^3)/(1-38x^2+x^4))` -/
def P16512330892194871084.Spec : Prop :=
  ∀ n, P16512330892194871084.a n = A129557 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16512330892194871084.correct : P16512330892194871084.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129557, Nat.add_sub_cancel, A129557.P16512330892194871084.a, A129557.P6482594984299663953.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A129557

/-! ## A129557.P6482594984299663953

`38*a(n-2)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=34, a(3)=151`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129557

/-- `38*a(n-2)-a(n-4)` -/
def P6482594984299663953.Spec : Prop :=
  ∀ n, P6482594984299663953.a n = A129557 (n + 1)

theorem P6482594984299663953.correct : P6482594984299663953.Spec := by
  intro n
  simp only [A129557, Nat.add_sub_cancel]

end A129557

/-! ## A129557.P17077117847601311792

`(A005667(n+1)-(-1)^(n+1)*A005667(n))/4`
-/

namespace A129557.P17077117847601311792
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005667 (n + 1) - (-1) ^ (n + 1) * A005667 n : ℚ) / 4

end

end A129557.P17077117847601311792

namespace A129557

/-- `(A005667(n+1)-(-1)^(n+1)*A005667(n))/4` -/
def P17077117847601311792.Spec : Prop :=
  ∀ n, P17077117847601311792.a n = (A129557 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17077117847601311792.correct : P17077117847601311792.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129557] [A129557.P17077117847601311792.a, A129557.P6482594984299663953.a] [A005667, A005667.P11209746265413363693.a]

end A129557

/-! ## A129557.P18424252654870033522

`sqrt((5*A129556(n+1)²+5*A129556(n+1)+2)/2)`
-/

namespace A129557.P18424252654870033522
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((5 * A129556 (n + 1) ^ 2 + 5 * A129556 (n + 1) + 2 : ℚ) / 2 : ℝ)

end

end A129557.P18424252654870033522

namespace A129557

/-- `sqrt((5*A129556(n+1)²+5*A129556(n+1)+2)/2)` -/
def P18424252654870033522.Spec : Prop :=
  ∀ n, P18424252654870033522.a n = (A129557 (n + 1) : ℝ)

end A129557

/-! ## A129557.P7311092035077506568

`A116559(A092259(n+1))/2`
-/

namespace A129557.P7311092035077506568
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116559 (A092259 (n + 1)).toNat : ℚ) / 2

end

end A129557.P7311092035077506568

namespace A129557

/-- `A116559(A092259(n+1))/2` -/
def P7311092035077506568.Spec : Prop :=
  ∀ n, P7311092035077506568.a n = (A129557 (n + 1) : ℚ)

end A129557

/-! ## A129557.P456737031416240685

`∑[A116559(A008458(n)+A000035(n))]`
-/

namespace A129557.P456737031416240685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116559 (A008458 n + A000035 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129557.P456737031416240685

namespace A129557

/-- `∑[A116559(A008458(n)+A000035(n))]` -/
def P456737031416240685.Spec : Prop :=
  ∀ n, P456737031416240685.a n = A129557 (n + 1)

end A129557

/-! ## A129557.P14549721317771239571

`sqrt(A254333(n+1))`
-/

namespace A129557.P14549721317771239571
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A254333 (n + 1) : ℝ)

end

end A129557.P14549721317771239571

namespace A129557

/-- `sqrt(A254333(n+1))` -/
def P14549721317771239571.Spec : Prop :=
  ∀ n, P14549721317771239571.a n = (A129557 (n + 1) : ℝ)

end A129557

/-! ## A129557.P6502911356355758724

`gcd(A253411(n+1), A254333(n+1))`
-/

namespace A129557.P6502911356355758724
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A253411 (n + 1)) (A254333 (n + 1))

end

end A129557.P6502911356355758724

namespace A129557

/-- `gcd(A253411(n+1), A254333(n+1))` -/
def P6502911356355758724.Spec : Prop :=
  ∀ n, (P6502911356355758724.a n : ℤ) = A129557 (n + 1)

end A129557

/-! ## A129557.P17676312067676889295

`root(A254333(n+1), A034444(A034444(n+1)))`
-/

namespace A129557.P17676312067676889295
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A254333 (n + 1) : ℝ) ^ (1 / (A034444 (A034444 (n + 1)).toNat : ℝ))

end

end A129557.P17676312067676889295

namespace A129557

/-- `root(A254333(n+1), A034444(A034444(n+1)))` -/
def P17676312067676889295.Spec : Prop :=
  ∀ n, P17676312067676889295.a n = (A129557 (n + 1) : ℝ)

end A129557

/-!
# A129558: A054523 * A129360.

The programs for A129558, the canonical program `A129558.P8312074485780016787` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129558 has offset 1).

The definition of A129558 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129558.P8312074485780016787

`A007431(2*lcm(2, A126988(n+1)))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A129558

/-- `A007431(2*lcm(2, A126988(n+1)))` -/
def P8312074485780016787.Spec : Prop :=
  ∀ n, P8312074485780016787.a n = A129558 (n + 1)

theorem P8312074485780016787.correct : P8312074485780016787.Spec := by
  intro n
  simp only [A129558, Nat.add_sub_cancel]

end A129558

/-! ## A129558.P15679440788954790494

`A000120(A168019(n)^A023416(n))`
-/

namespace A129558.P15679440788954790494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (SequenceMachineLib.roundAway ((A168019 n : ℚ) ^ (A023416 n : ℤ))).toNat

end

end A129558.P15679440788954790494

namespace A129558

/-- `A000120(A168019(n)^A023416(n))` -/
def P15679440788954790494.Spec : Prop :=
  ∀ n, P15679440788954790494.a n = A129558 (n + 1)

end A129558

/-! ## A129558.P18261123242467856559

`A004718(A168019(n)^A023416(n))`
-/

namespace A129558.P18261123242467856559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 (SequenceMachineLib.roundAway ((A168019 n : ℚ) ^ (A023416 n : ℤ))).toNat

end

end A129558.P18261123242467856559

namespace A129558

/-- `A004718(A168019(n)^A023416(n))` -/
def P18261123242467856559.Spec : Prop :=
  ∀ n, P18261123242467856559.a n = A129558 (n + 1)

end A129558

/-! ## A129558.P17328374382373707255

`A159195(A385666(n+1))`
-/

namespace A129558.P17328374382373707255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159195 (A385666 (n + 1)).toNat

end

end A129558.P17328374382373707255

namespace A129558

/-- `A159195(A385666(n+1))` -/
def P17328374382373707255.Spec : Prop :=
  ∀ n, P17328374382373707255.a n = A129558 (n + 1)

end A129558

/-! ## A129558.P11993171871619634495

`A385665(A101318(n+1))`
-/

namespace A129558.P11993171871619634495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385665 (A101318 (n + 1)).toNat

end

end A129558.P11993171871619634495

namespace A129558

/-- `A385665(A101318(n+1))` -/
def P11993171871619634495.Spec : Prop :=
  ∀ n, P11993171871619634495.a n = A129558 (n + 1)

end A129558

/-!
# A129559: Triangle read by rows: A054523 * A115361 as infinite lower triangular matrices.

The programs for A129559, the canonical program `A129559.P13162806888516698489` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129559 has offset 1).

The definition of A129559 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129559.P13162806888516698489

`(2-A129372(n+1))*A054523(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A129559

/-- `(2-A129372(n+1))*A054523(n+1)` -/
def P13162806888516698489.Spec : Prop :=
  ∀ n, P13162806888516698489.a n = A129559 (n + 1)

theorem P13162806888516698489.correct : P13162806888516698489.Spec := by
  intro n
  simp only [A129559, Nat.add_sub_cancel]

end A129559

/-! ## A129559.P14218715379646023643

`gcd(2, A010766(n+1))*A054523(n+1)`
-/

namespace A129559.P14218715379646023643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A010766 (n + 1)) : ℤ) * A054523 (n + 1)

end

end A129559.P14218715379646023643

namespace A129559

/-- `gcd(2, A010766(n+1))*A054523(n+1)` -/
def P14218715379646023643.Spec : Prop :=
  ∀ n, P14218715379646023643.a n = A129559 (n + 1)

end A129559

/-! ## A129559.P7918907634659412626

`A051731(1+n)*A062570(A010766(n+1))`
-/

namespace A129559.P7918907634659412626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (1 + n) * A062570 (A010766 (n + 1)).toNat

end

end A129559.P7918907634659412626

namespace A129559

/-- `A051731(1+n)*A062570(A010766(n+1))` -/
def P7918907634659412626.Spec : Prop :=
  ∀ n, P7918907634659412626.a n = A129559 (n + 1)

end A129559

/-! ## A129559.P12141354318998182853

`A051731(n+1)*A062570(A049834(n+1))`
-/

namespace A129559.P12141354318998182853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A062570 (A049834 (n + 1)).toNat

end

end A129559.P12141354318998182853

namespace A129559

/-- `A051731(n+1)*A062570(A049834(n+1))` -/
def P12141354318998182853.Spec : Prop :=
  ∀ n, P12141354318998182853.a n = A129559 (n + 1)

end A129559

/-! ## A129559.P1497751956683327688

`A000010(2*A010766(n+1))*A051731(n+1)`
-/

namespace A129559.P1497751956683327688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 * A010766 (n + 1)).toNat * A051731 (n + 1)

end

end A129559.P1497751956683327688

namespace A129559

/-- `A000010(2*A010766(n+1))*A051731(n+1)` -/
def P1497751956683327688.Spec : Prop :=
  ∀ n, P1497751956683327688.a n = A129559 (n + 1)

end A129559

/-! ## A129559.P6008073201450406032

`A000010(2*A054531(n+1))*A051731(n+1)`
-/

namespace A129559.P6008073201450406032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (2 * A054531 (n + 1)).toNat * A051731 (n + 1)

end

end A129559.P6008073201450406032

namespace A129559

/-- `A000010(2*A054531(n+1))*A051731(n+1)` -/
def P6008073201450406032.Spec : Prop :=
  ∀ n, P6008073201450406032.a n = A129559 (n + 1)

end A129559

/-! ## A129559.P5033486379371966889

`lcm(A000010(2*A010766(n+1)), A054523(n+1))`
-/

namespace A129559.P5033486379371966889
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000010 (2 * A010766 (n + 1)).toNat) (A054523 (n + 1))

end

end A129559.P5033486379371966889

namespace A129559

/-- `lcm(A000010(2*A010766(n+1)), A054523(n+1))` -/
def P5033486379371966889.Spec : Prop :=
  ∀ n, (P5033486379371966889.a n : ℤ) = A129559 (n + 1)

end A129559

/-!
# A129560: A054523 * A128174.

The programs for A129560, there is no canonical definition to state claims against.
-/

/-! ## A129560.P5602876093936072526

`A130313(n+1)-T(n-1,k)` with `a(0)=1`
-/

namespace A129560.P5602876093936072526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A130313 (n + 1) - SequenceMachineLib.triUp a n

end

end A129560.P5602876093936072526

/-! ## A129560.P1799709265078674015

`A054523(n+1)+T(n-2,k)` with `a(0)=1`
-/

namespace A129560.P1799709265078674015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054523 (n + 1) + SequenceMachineLib.triUp2 a n

end

end A129560.P1799709265078674015

/-! ## A129560.P4916490334890935397

`A130028(n+1)+A011727(A289943(n+1))`
-/

namespace A129560.P4916490334890935397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130028 (n + 1) + A011727 (A289943 (n + 1)).toNat

end

end A129560.P4916490334890935397

/-! ## A129560.P7737653598810689682

`or(A016389(A000217(n)), A130028(n+1))`
-/

namespace A129560.P7737653598810689682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A016389 (A000217 n).toNat) (A130028 (n + 1))

end

end A129560.P7737653598810689682

/-! ## A129560.P11562514592750632483

`or(A107846(A059078(n)), A130028(n+1))`
-/

namespace A129560.P11562514592750632483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A107846 (A059078 n).toNat) (A130028 (n + 1))

end

end A129560.P11562514592750632483

/-!
# A129561: A054523 * A115369.

The programs for A129561, there is no canonical definition to state claims against.
-/

/-! ## A129561.P16395699172685516040

`A051731(n+1)*A326305(A010766(n+1))`
-/

namespace A129561.P16395699172685516040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A326305 (A010766 (n + 1)).toNat

end

end A129561.P16395699172685516040

/-! ## A129561.P16269956634315534628

`A051731(n+1)*A326305(A049834(n+1))`
-/

namespace A129561.P16269956634315534628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A326305 (A049834 (n + 1)).toNat

end

end A129561.P16269956634315534628

/-! ## A129561.P3097997077462769775

`A051731(n+1)*A326305(A051537(n+1))`
-/

namespace A129561.P3097997077462769775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A326305 (A051537 (n + 1)).toNat

end

end A129561.P3097997077462769775

/-! ## A129561.P3464066760919172360

`A051731(n+1)*A326305(A054531(n+1))`
-/

namespace A129561.P3464066760919172360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A326305 (A054531 (n + 1)).toNat

end

end A129561.P3464066760919172360

/-! ## A129561.P4267838233788520645

`A051731(n+1)*A326305(A234575(n+1))`
-/

namespace A129561.P4267838233788520645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (n + 1) * A326305 (A234575 (n + 1)).toNat

end

end A129561.P4267838233788520645

/-! ## A129561.P5307694910348117415

`A129559(n+1)%A054084(A010766(n+1))`
-/

namespace A129561.P5307694910348117415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A129559 (n + 1)) (A054084 (A010766 (n + 1)).toNat)

end

end A129561.P5307694910348117415

/-! ## A129561.P8108996056214530491

`lcm(A048272(A010766(n+1)), A129691(n+1))`
-/

namespace A129561.P8108996056214530491
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A048272 (A010766 (n + 1)).toNat) (A129691 (n + 1))

end

end A129561.P8108996056214530491

/-! ## A129561.P15849392268534861357

`A326305(A054531(n+1))%A050490(A126988(n+1))`
-/

namespace A129561.P15849392268534861357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A326305 (A054531 (n + 1)).toNat) (A050490 (A126988 (n + 1)).toNat)

end

end A129561.P15849392268534861357

/-!
# A129563: Primes not in a certain recursively defined set of primes.

The programs for A129563, there is no canonical definition to state claims against.
-/

/-! ## A129563.P11330506669285576979

`p?[floor(n/6)*A212287(n+1)]`
-/

namespace A129563.P11330506669285576979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋ * A212287 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129563.P11330506669285576979

/-! ## A129563.P15547956766466708262

`p?[A008618(A318720(n+1))]`
-/

namespace A129563.P15547956766466708262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (A318720 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129563.P15547956766466708262

/-!
# A129564: A129360 * A000012.

The programs for A129564, there is no canonical definition to state claims against.
-/

/-! ## A129564.P16282671158860807414

`A129569(A131406(1+n)+n)`
-/

namespace A129564.P16282671158860807414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129569 (A131406 (1 + n) + (n : ℤ)).toNat

end

end A129564.P16282671158860807414

/-! ## A129564.P13206910411355775779

`A129569(n+1)+A129569(n+2)`
-/

namespace A129564.P13206910411355775779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129569 (n + 1) + A129569 (n + 2)

end

end A129564.P13206910411355775779

/-! ## A129564.P6108524998816886717

`A129569(∑[char[∑[n]]]²+2*n+2)`
-/

namespace A129564.P6108524998816886717
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129569 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + 2 * n + 2)

end

end A129564.P6108524998816886717

/-! ## A129564.P897265650400344226

`A036987(A127057(n+1)%A218522(n+1))`
-/

namespace A129564.P897265650400344226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (Int.tmod (A127057 (n + 1)) (A218522 (n + 1))).toNat

end

end A129564.P897265650400344226

/-! ## A129564.P16257405089339098185

`A040000(A122908(n))-A129572(n+1)`
-/

namespace A129564.P16257405089339098185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A122908 n).toNat - A129572 (n + 1)

end

end A129564.P16257405089339098185

/-! ## A129564.P6968984382632620453

`A264048(A331145(n+1))`
-/

namespace A129564.P6968984382632620453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264048 (A331145 (n + 1)).toNat

end

end A129564.P6968984382632620453

/-!
# A129565: A115359 * A000012 as infinite lower triangular matrices.

The programs for A129565, the canonical program `A129565.P14022927602953015065` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129565 has offset 1).

The definition of A129565 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129565.P7250063785641323582

`T(n-2,k-1)^T(n-1,k)` with `a(0)=1`
-/

namespace A129565.P7250063785641323582
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n ^ SequenceMachineLib.triUp a n

end

end A129565.P7250063785641323582

namespace A129565

/-- `T(n-2,k-1)^T(n-1,k)` -/
def P7250063785641323582.Spec : Prop :=
  ∀ n, (P7250063785641323582.a n : ℤ) = A129565 (n + 1)

end A129565

/-! ## A129565.P14022927602953015065

`C(T(n-2,k-1), T(n-1,k))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129565

/-- `C(T(n-2,k-1), T(n-1,k))` -/
def P14022927602953015065.Spec : Prop :=
  ∀ n, (P14022927602953015065.a n : ℤ) = A129565 (n + 1)

theorem P14022927602953015065.correct : P14022927602953015065.Spec := by
  intro n
  simp only [A129565, Nat.add_sub_cancel]

end A129565

/-! ## A129565.P1894572861758323709

`gcd(1-T(n-1,k), T(n-2,k-1))` with `a(0)=1`
-/

namespace A129565.P1894572861758323709
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.gcd (1 - ((SequenceMachineLib.triUp a n : ℕ) : ℤ)) ((SequenceMachineLib.triUp2Left a n : ℕ) : ℤ)

end

end A129565.P1894572861758323709

namespace A129565

/-- `gcd(1-T(n-1,k), T(n-2,k-1))` -/
def P1894572861758323709.Spec : Prop :=
  ∀ n, (P1894572861758323709.a n : ℤ) = A129565 (n + 1)

end A129565

/-! ## A129565.P14382144891353860609

`or(1-T(n-1,k), T(n-2,k-1))` with `a(0)=1`
-/

namespace A129565.P14382144891353860609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (1 - SequenceMachineLib.triUp a n) (SequenceMachineLib.triUp2Left a n)

end

end A129565.P14382144891353860609

namespace A129565

/-- `or(1-T(n-1,k), T(n-2,k-1))` -/
def P14382144891353860609.Spec : Prop :=
  ∀ n, P14382144891353860609.a n = A129565 (n + 1)

end A129565

/-! ## A129565.P11600703830642552924

`1-T(n-1,k)*a(T(n-2,k-1))` with `a(0)=1`
-/

namespace A129565.P11600703830642552924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - SequenceMachineLib.triUp a n * a (SequenceMachineLib.triUp2Left a n).toNat

end

end A129565.P11600703830642552924

namespace A129565

/-- `1-T(n-1,k)*a(T(n-2,k-1))` -/
def P11600703830642552924.Spec : Prop :=
  ∀ n, P11600703830642552924.a n = A129565 (n + 1)

end A129565

/-! ## A129565.P6966278071566963106

`a(T(n-1,k)*a(T(n-2,k-1)))` with `a(0)=1, a(1)=0`
-/

namespace A129565.P6966278071566963106
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (SequenceMachineLib.triUp a n * a (SequenceMachineLib.triUp2Left a n))

end

end A129565.P6966278071566963106

namespace A129565

/-- `a(T(n-1,k)*a(T(n-2,k-1)))` -/
def P6966278071566963106.Spec : Prop :=
  ∀ n, (P6966278071566963106.a n : ℤ) = A129565 (n + 1)

end A129565

/-! ## A129565.P15419703834356034767

`T(n-2,k-1)^T(n-1,k+1)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A129565.P15419703834356034767
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 1, 1] fun n a =>
  SequenceMachineLib.triUp2Left a n ^ SequenceMachineLib.triUpRight a n

end

end A129565.P15419703834356034767

namespace A129565

/-- `T(n-2,k-1)^T(n-1,k+1)` -/
def P15419703834356034767.Spec : Prop :=
  ∀ n, (P15419703834356034767.a n : ℤ) = A129565 (n + 1)

end A129565

/-! ## A129565.P15757966608985163019

`(T(n-2,k-1)-1)*T(n-1,k)+1` with `a(0)=1`
-/

namespace A129565.P15757966608985163019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp2Left a n - 1) * SequenceMachineLib.triUp a n + 1

end

end A129565.P15757966608985163019

namespace A129565

/-- `(T(n-2,k-1)-1)*T(n-1,k)+1` -/
def P15757966608985163019.Spec : Prop :=
  ∀ n, P15757966608985163019.a n = A129565 (n + 1)

end A129565

/-! ## A129565.P17494583133157959349

`1-(1-T(n-2,k-1))*T(n-1,k)` with `a(0)=1`
-/

namespace A129565.P17494583133157959349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 - SequenceMachineLib.triUp2Left a n) * SequenceMachineLib.triUp a n

end

end A129565.P17494583133157959349

namespace A129565

/-- `1-(1-T(n-2,k-1))*T(n-1,k)` -/
def P17494583133157959349.Spec : Prop :=
  ∀ n, P17494583133157959349.a n = A129565 (n + 1)

end A129565

/-! ## A129565.P15437007574121317124

`lcm(T(n-1,k), T(n-2,k-1))+1-T(n-1,k)` with `a(0)=1`
-/

namespace A129565.P15437007574121317124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm (SequenceMachineLib.triUp a n) (SequenceMachineLib.triUp2Left a n) + 1 : ℤ) - SequenceMachineLib.triUp a n

end

end A129565.P15437007574121317124

namespace A129565

/-- `lcm(T(n-1,k), T(n-2,k-1))+1-T(n-1,k)` -/
def P15437007574121317124.Spec : Prop :=
  ∀ n, P15437007574121317124.a n = A129565 (n + 1)

end A129565

/-! ## A129565.P17006680954198220259

`∑[char[n*ceil(n/2)]]%2`
-/

namespace A129565.P17006680954198220259
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℚ) / 2⌉

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 2

end

end A129565.P17006680954198220259

namespace A129565

/-- `∑[char[n*ceil(n/2)]]%2` -/
def P17006680954198220259.Spec : Prop :=
  ∀ n, (P17006680954198220259.a n : ℤ) = A129565 (n + 1)

end A129565

/-! ## A129565.P418778554558488677

`and(1, ∑[char[n*ceil(n/2)]])`
-/

namespace A129565.P418778554558488677
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℚ) / 2⌉

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A129565.P418778554558488677

namespace A129565

/-- `and(1, ∑[char[n*ceil(n/2)]])` -/
def P418778554558488677.Spec : Prop :=
  ∀ n, (P418778554558488677.a n : ℤ) = A129565 (n + 1)

end A129565

/-! ## A129565.P9248615069783520553

`and(1, ∑[char[n*round(n/2)]])²`
-/

namespace A129565.P9248615069783520553
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * SequenceMachineLib.roundAway ((n : ℚ) / 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A129565.P9248615069783520553

namespace A129565

/-- `and(1, ∑[char[n*round(n/2)]])²` -/
def P9248615069783520553.Spec : Prop :=
  ∀ n, (P9248615069783520553.a n : ℤ) = A129565 (n + 1)

end A129565

/-! ## A129565.P17278803804550701757

`C(comp[n*Δ[n²]], comp[2*n²])`
-/

namespace A129565.P17278803804550701757
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) (SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n)

end

end A129565.P17278803804550701757

namespace A129565

/-- `C(comp[n*Δ[n²]], comp[2*n²])` -/
def P17278803804550701757.Spec : Prop :=
  ∀ n, (P17278803804550701757.a n : ℤ) = A129565 (n + 1)

end A129565

/-! ## A129565.P5946064290087731768

`ceil(ceil(sqrt(8*(n+1)))²%8/7)`
-/

namespace A129565.P5946064290087731768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.tmod (⌈Real.sqrt (8 * (n + 1) : ℝ)⌉ ^ 2) 8 : ℚ) / 7⌉

end

end A129565.P5946064290087731768

namespace A129565

/-- `ceil(ceil(sqrt(8*(n+1)))²%8/7)` -/
def P5946064290087731768.Spec : Prop :=
  ∀ n, P5946064290087731768.a n = A129565 (n + 1)

end A129565

/-! ## A129565.P18319411649972459721

`xor(a(n-1), char[n*ceil(n/2)])` with `a(0)=1`
-/

namespace A129565.P18319411649972459721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℚ) / 2⌉

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (a (n - 1)) (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A129565.P18319411649972459721

namespace A129565

/-- `xor(a(n-1), char[n*ceil(n/2)])` -/
def P18319411649972459721.Spec : Prop :=
  ∀ n, (P18319411649972459721.a n : ℤ) = A129565 (n + 1)

end A129565

/-! ## A129565.P16979816369624177127

`abs(a(n-1)-char[n*ceil(n/2)])` with `a(0)=1`
-/

namespace A129565.P16979816369624177127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℚ) / 2⌉

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |a (n - 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)|

end

end A129565.P16979816369624177127

namespace A129565

/-- `abs(a(n-1)-char[n*ceil(n/2)])` -/
def P16979816369624177127.Spec : Prop :=
  ∀ n, P16979816369624177127.a n = A129565 (n + 1)

end A129565

/-! ## A129565.P15336714223644487108

`(a(n-1)-char[n*ceil(n/2)])²` with `a(0)=1`
-/

namespace A129565.P15336714223644487108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℚ) / 2⌉

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)) ^ 2

end

end A129565.P15336714223644487108

namespace A129565

/-- `(a(n-1)-char[n*ceil(n/2)])²` -/
def P15336714223644487108.Spec : Prop :=
  ∀ n, P15336714223644487108.a n = A129565 (n + 1)

end A129565

/-! ## A129565.P12687296824892308008

`1-T(row(n)-1, (T(n-1,k)+1)*col(n))` with `a(0)=1`
-/

namespace A129565.P12687296824892308008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triUp a n + 1) * (SequenceMachineLib.triCol n : ℤ))

end

end A129565.P12687296824892308008

namespace A129565

/-- `1-T(row(n)-1, (T(n-1,k)+1)*col(n))` -/
def P12687296824892308008.Spec : Prop :=
  ∀ n, P12687296824892308008.a n = A129565 (n + 1)

end A129565

/-! ## A129565.P17032381422738114311

`1-T(row(n)*T(n-1,k)-1, 2*col(n))` with `a(0)=1`
-/

namespace A129565.P17032381422738114311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUp a n - 1) (2 * SequenceMachineLib.triCol n : ℤ)

end

end A129565.P17032381422738114311

namespace A129565

/-- `1-T(row(n)*T(n-1,k)-1, 2*col(n))` -/
def P17032381422738114311.Spec : Prop :=
  ∀ n, P17032381422738114311.a n = A129565 (n + 1)

end A129565

/-!
# A129566: A007318 * A129565.

The programs for A129566, there is no canonical definition to state claims against.
-/

/-! ## A129566.P9326008940269173070

`A014473(n)+A001227(A109767(n))`
-/

namespace A129566.P9326008940269173070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + A001227 (A109767 n).toNat

end

end A129566.P9326008940269173070

/-!
# A129567: a(n) = number of positive divisors of the denominator of the n-th harmonic number H(n) = Sum_{k=1..n} 1/k.

The programs for A129567, the canonical program `A129567.P3074375712733796166` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129567 has offset 1).

The definition of A129567 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129567.P3074375712733796166

`A000005(A002805(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A129567

/-- `A000005(A002805(n+1))` -/
def P3074375712733796166.Spec : Prop :=
  ∀ n, P3074375712733796166.a n = A129567 (n + 1)

theorem P3074375712733796166.correct : P3074375712733796166.Spec := by
  intro n
  simp only [A129567, Nat.add_sub_cancel]

end A129567

/-! ## A129567.P2928400525089596610

`∏{e}[A002805(1+n), #+1]`
-/

namespace A129567.P2928400525089596610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002805 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A129567.P2928400525089596610

namespace A129567

/-- `∏{e}[A002805(1+n), #+1]` -/
def P2928400525089596610.Spec : Prop :=
  ∀ n, (P2928400525089596610.a n : ℤ) = A129567 (n + 1)

end A129567

/-! ## A129567.P1782857510785847128

`∏{e}[A231693(n+1), #+1]`
-/

namespace A129567.P1782857510785847128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231693 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A129567.P1782857510785847128

namespace A129567

/-- `∏{e}[A231693(n+1), #+1]` -/
def P1782857510785847128.Spec : Prop :=
  ∀ n, (P1782857510785847128.a n : ℤ) = A129567 (n + 1)

end A129567

/-! ## A129567.P5458590167468382981

`∏{e}[sqrt(A103931(n+1)), #+1]`
-/

namespace A129567.P5458590167468382981
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A103931 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, (Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p + 1)

end

end A129567.P5458590167468382981

namespace A129567

/-- `∏{e}[sqrt(A103931(n+1)), #+1]` -/
def P5458590167468382981.Spec : Prop :=
  ∀ n, (P5458590167468382981.a n : ℤ) = A129567 (n + 1)

end A129567

/-! ## A129567.P1832246011190031635

`∏{e}[A213999(∑[n+2]-1), #+1]`
-/

namespace A129567.P1832246011190031635
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213999 (∑ j ∈ Finset.range (n + 1), f2 j - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A129567.P1832246011190031635

namespace A129567

/-- `∏{e}[A213999(∑[n+2]-1), #+1]` -/
def P1832246011190031635.Spec : Prop :=
  ∀ n, (P1832246011190031635.a n : ℤ) = A129567 (n + 1)

end A129567

/-!
# A129568: a(n) is the number of positive divisors of the numerator of the n-th harmonic number H(n) = Sum_{k=1..n} 1/k.

The programs for A129568, the canonical program `A129568.P17056387709866541555` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129568 has offset 1).

The definition of A129568 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129568.P17056387709866541555

`A000005(A001008(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A129568

/-- `A000005(A001008(n+1))` -/
def P17056387709866541555.Spec : Prop :=
  ∀ n, P17056387709866541555.a n = A129568 (n + 1)

theorem P17056387709866541555.correct : P17056387709866541555.Spec := by
  intro n
  simp only [A129568, Nat.add_sub_cancel]

end A129568

/-! ## A129568.P9213643017814572593

`∏{e}[A001008(n+1)%Δ[A304792(n)²], #+1]`
-/

namespace A129568.P9213643017814572593
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304792 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001008 (n + 1)) (f2 (n + 1) - f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A129568.P9213643017814572593

namespace A129568

/-- `∏{e}[A001008(n+1)%Δ[A304792(n)²], #+1]` -/
def P9213643017814572593.Spec : Prop :=
  ∀ n, (P9213643017814572593.a n : ℤ) = A129568 (n + 1)

end A129568

/-!
# A129569: A129360 * A128174.

The programs for A129569, there is no canonical definition to state claims against.
-/

/-! ## A129569.P4955975837197179027

`A129564(n)-a(n-1)` with `a(0)=1`
-/

namespace A129569.P4955975837197179027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A129564 n - a (n - 1)

end

end A129569.P4955975837197179027

/-! ## A129569.P2826504396035943463

`comp[∑[4*n]]%2*A129564(n+1)`
-/

namespace A129569.P2826504396035943463
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % 2 : ℕ) : ℤ) * A129564 (n + 1)

end

end A129569.P2826504396035943463

/-! ## A129569.P10367460761293518416

`A128174(n+1)*A129564(n+1)`
-/

namespace A129569.P10367460761293518416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128174 (n + 1) * A129564 (n + 1)

end

end A129569.P10367460761293518416

/-! ## A129569.P11917198682144316199

`A027199(n+1)%A040000(A342770(n))`
-/

namespace A129569.P11917198682144316199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027199 (n + 1)) (A040000 (A342770 n).toNat)

end

end A129569.P11917198682144316199

/-! ## A129569.P7536373843092493933

`A116652(A342770(n))%2`
-/

namespace A129569.P7536373843092493933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A116652 (A342770 n).toNat) 2

end

end A129569.P7536373843092493933

/-! ## A129569.P269559226210248719

`and(A129564(n+1), A135814(n))`
-/

namespace A129569.P269559226210248719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A129564 (n + 1)) (A135814 n)

end

end A129569.P269559226210248719

/-!
# A129570: A007318 * A129360.

The programs for A129570, there is no canonical definition to state claims against.
-/

/-! ## A129570.P3585238404999019703

`A145515(n)-Δ[A000005(A111820(n))]`
-/

namespace A129570.P3585238404999019703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A111820 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145515 n - (f1 (n + 1) - f1 n)

end

end A129570.P3585238404999019703

/-! ## A129570.P18073569934434399514

`A096751(n)-Δ[A007814(2^A278984(n+1))]`
-/

namespace A129570.P18073569934434399514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A278984 (n + 1) : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096751 n - (f1 (n + 1) - f1 n)

end

end A129570.P18073569934434399514

/-! ## A129570.P10830920919378941608

`A028326(n)-A115726(A051532(A193791(n)))`
-/

namespace A129570.P10830920919378941608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - A115726 (A051532 (A193791 n).toNat).toNat

end

end A129570.P10830920919378941608

/-!
# A129571: A129360 * A007318.

The programs for A129571, there is no canonical definition to state claims against.
-/

/-! ## A129571.P5743037405598023013

`A129564(n+1)+A014081(A059328(n))`
-/

namespace A129571.P5743037405598023013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129564 (n + 1) + A014081 (A059328 n).toNat

end

end A129571.P5743037405598023013

/-! ## A129571.P7218503838131591775

`A007318(n)-A288926(A157727(n))`
-/

namespace A129571.P7218503838131591775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A288926 (A157727 n).toNat

end

end A129571.P7218503838131591775

/-! ## A129571.P16538753533870762455

`A007318(n)-A316867(A139547(n)²)`
-/

namespace A129571.P16538753533870762455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A316867 (A139547 n ^ 2).toNat

end

end A129571.P16538753533870762455

/-! ## A129571.P2283047585282349002

`xor(A007318(n), A284817(A075499(n+2)))`
-/

namespace A129571.P2283047585282349002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A007318 n) (A284817 (A075499 (n + 2)).toNat)

end

end A129571.P2283047585282349002

/-! ## A129571.P12926029956291196352

`(A131060(n)+2)/3-A288926(A157727(n))`
-/

namespace A129571.P12926029956291196352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131060 n + 2 : ℚ) / 3 - (A288926 (A157727 n).toNat : ℚ)

end

end A129571.P12926029956291196352

/-!
# A129572: A129372 * A097806.

The programs for A129572, the canonical program `A129572.P323978587708688268` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129572 has offset 1).

The definition of A129572 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129572.P8885241102518953055

`Δ[A129372(1+n)]^A025581(n)`
-/

namespace A129572.P8885241102518953055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129372 (1 + n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A025581 n : ℤ)

end

end A129572.P8885241102518953055

namespace A129572

/-- `Δ[A129372(1+n)]^A025581(n)` -/
def P8885241102518953055.Spec : Prop :=
  ∀ n, P8885241102518953055.a n = (A129572 (n + 1) : ℚ)

end A129572

/-! ## A129572.P12930550900633796075

`Δ[A129372(1+n)]^A051933(n)`
-/

namespace A129572.P12930550900633796075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129372 (1 + n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A051933 n : ℤ)

end

end A129572.P12930550900633796075

namespace A129572

/-- `Δ[A129372(1+n)]^A051933(n)` -/
def P12930550900633796075.Spec : Prop :=
  ∀ n, P12930550900633796075.a n = (A129572 (n + 1) : ℚ)

end A129572

/-! ## A129572.P2389553654638180620

`Δ[A129372(1+n)]^A091435(n)`
-/

namespace A129572.P2389553654638180620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129372 (1 + n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A091435 n : ℤ)

end

end A129572.P2389553654638180620

namespace A129572

/-- `Δ[A129372(1+n)]^A091435(n)` -/
def P2389553654638180620.Spec : Prop :=
  ∀ n, P2389553654638180620.a n = (A129572 (n + 1) : ℚ)

end A129572

/-! ## A129572.P323978587708688268

`A097806(gcd(n, Δ[A129372(n+1)]))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129572

/-- `A097806(gcd(n, Δ[A129372(n+1)]))` -/
def P323978587708688268.Spec : Prop :=
  ∀ n, P323978587708688268.a n = A129572 (n + 1)

theorem P323978587708688268.correct : P323978587708688268.Spec := by
  intro n
  simp only [A129572, Nat.add_sub_cancel]

end A129572

/-! ## A129572.P17866152627162214313

`A129372(A128174(n+2)+n+1)`
-/

namespace A129572.P17866152627162214313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129372 (A128174 (n + 2) + (n + 1 : ℤ)).toNat

end

end A129572.P17866152627162214313

namespace A129572

/-- `A129372(A128174(n+2)+n+1)` -/
def P17866152627162214313.Spec : Prop :=
  ∀ n, P17866152627162214313.a n = A129572 (n + 1)

end A129572

/-! ## A129572.P2965805773365694368

`A129573(2-A128174(n+1)+n)`
-/

namespace A129572.P2965805773365694368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129573 (2 - A128174 (n + 1) + (n : ℤ)).toNat

end

end A129572.P2965805773365694368

namespace A129572

/-- `A129573(2-A128174(n+1)+n)` -/
def P2965805773365694368.Spec : Prop :=
  ∀ n, P2965805773365694368.a n = A129572 (n + 1)

end A129572

/-! ## A129572.P1019603998844970978

`max(A129372(n+1), A129372(n+2))`
-/

namespace A129572.P1019603998844970978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A129372 (n + 1)) (A129372 (n + 2))

end

end A129572.P1019603998844970978

namespace A129572

/-- `max(A129372(n+1), A129372(n+2))` -/
def P1019603998844970978.Spec : Prop :=
  ∀ n, P1019603998844970978.a n = A129572 (n + 1)

end A129572

/-! ## A129572.P6860386623492161602

`A129372(gcd(2, A130026(n))+n)`
-/

namespace A129572.P6860386623492161602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129372 (Int.gcd 2 (A130026 n) + n)

end

end A129572.P6860386623492161602

namespace A129572

/-- `A129372(gcd(2, A130026(n))+n)` -/
def P6860386623492161602.Spec : Prop :=
  ∀ n, P6860386623492161602.a n = A129572 (n + 1)

end A129572

/-!
# A129573: Triangle read by rows: A097806 * A129372 as infinite lower triangular matrices.

The programs for A129573, the canonical program `A129573.P3231894619646471260` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129573 has offset 1).

The definition of A129573 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129573.P12584423871343551668

`C(A385674(n)+1, 2)%2`
-/

namespace A129573.P12584423871343551668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A385674 n + 1).toNat 2 % 2

end

end A129573.P12584423871343551668

namespace A129573

/-- `C(A385674(n)+1, 2)%2` -/
def P12584423871343551668.Spec : Prop :=
  ∀ n, (P12584423871343551668.a n : ℤ) = A129573 (n + 1)

end A129573

/-! ## A129573.P3231894619646471260

`C(2, 2+A030111(n+1)%A046854(n))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129573

/-- `C(2, 2+A030111(n+1)%A046854(n))` -/
def P3231894619646471260.Spec : Prop :=
  ∀ n, (P3231894619646471260.a n : ℤ) = A129573 (n + 1)

theorem P3231894619646471260.correct : P3231894619646471260.Spec := by
  intro n
  simp only [A129573, Nat.add_sub_cancel]

end A129573

/-! ## A129573.P14345061609223705397

`A000007(A030111(n+1)%A046854(n))`
-/

namespace A129573.P14345061609223705397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (Int.tmod (A030111 (n + 1)) (A046854 n)).toNat

end

end A129573.P14345061609223705397

namespace A129573

/-- `A000007(A030111(n+1)%A046854(n))` -/
def P14345061609223705397.Spec : Prop :=
  ∀ n, P14345061609223705397.a n = A129573 (n + 1)

end A129573

/-! ## A129573.P7156909799498588358

`A061316(A385674(n))%2`
-/

namespace A129573.P7156909799498588358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A061316 (A385674 n).toNat) 2

end

end A129573.P7156909799498588358

namespace A129573

/-- `A061316(A385674(n))%2` -/
def P7156909799498588358.Spec : Prop :=
  ∀ n, P7156909799498588358.a n = A129573 (n + 1)

end A129573

/-! ## A129573.P9278939659384177677

`A021913(A172119(n)+1)`
-/

namespace A129573.P9278939659384177677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021913 (A172119 n + 1).toNat

end

end A129573.P9278939659384177677

namespace A129573

/-- `A021913(A172119(n)+1)` -/
def P9278939659384177677.Spec : Prop :=
  ∀ n, P9278939659384177677.a n = A129573 (n + 1)

end A129573

/-! ## A129573.P5326343507800491816

`A133872(A172119(n)-1)`
-/

namespace A129573.P5326343507800491816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 (A172119 n - 1).toNat

end

end A129573.P5326343507800491816

namespace A129573

/-- `A133872(A172119(n)-1)` -/
def P5326343507800491816.Spec : Prop :=
  ∀ n, P5326343507800491816.a n = A129573 (n + 1)

end A129573

/-! ## A129573.P16738299896301035382

`A131078(2*A172119(n))`
-/

namespace A129573.P16738299896301035382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131078 (2 * A172119 n).toNat

end

end A129573.P16738299896301035382

namespace A129573

/-- `A131078(2*A172119(n))` -/
def P16738299896301035382.Spec : Prop :=
  ∀ n, P16738299896301035382.a n = A129573 (n + 1)

end A129573

/-! ## A129573.P8568862177306215505

`A014707(or(4, A172119(n)))`
-/

namespace A129573.P8568862177306215505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014707 (Int.lor 4 (A172119 n)).toNat

end

end A129573.P8568862177306215505

namespace A129573

/-- `A014707(or(4, A172119(n)))` -/
def P8568862177306215505.Spec : Prop :=
  ∀ n, P8568862177306215505.a n = A129573 (n + 1)

end A129573

/-!
# A129574: Number of odd divisors of n plus the number of odd divisors of n - 1.

The programs for A129574, the canonical program `A129574.P17473948637287950129` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129574 has offset 1).

The definition of A129574 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129574.P4870621039431343723

`A040000(n)+A069283(n)+A069283(n+1)`
-/

namespace A129574.P4870621039431343723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + (A069283 n + A069283 (n + 1))

end

end A129574.P4870621039431343723

namespace A129574

/-- `A040000(n)+A069283(n)+A069283(n+1)` -/
def P4870621039431343723.Spec : Prop :=
  ∀ n, P4870621039431343723.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P12952986597676201542

`A001227(n+1)+A054843(n)-A010054(n)`
-/

namespace A129574.P12952986597676201542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) + (A054843 n - A010054 n)

end

end A129574.P12952986597676201542

namespace A129574

/-- `A001227(n+1)+A054843(n)-A010054(n)` -/
def P12952986597676201542.Spec : Prop :=
  ∀ n, P12952986597676201542.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P12431739994725423502

`A001227(1+n)+A056549(n)-A056548(n)`
-/

namespace A129574.P12431739994725423502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (1 + n) + (A056549 n - A056548 n)

end

end A129574.P12431739994725423502

namespace A129574

/-- `A001227(1+n)+A056549(n)-A056548(n)` -/
def P12431739994725423502.Spec : Prop :=
  ∀ n, P12431739994725423502.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P2591790450774214825

`A026741(A054844(n+1))+∑{d}[n, A000035(#)]`
-/

namespace A129574.P2591790450774214825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A054844 (n + 1)).toNat + ∑ d ∈ Nat.divisors (f1 n), A000035 d

end

end A129574.P2591790450774214825

namespace A129574

/-- `A026741(A054844(n+1))+∑{d}[n, A000035(#)]` -/
def P2591790450774214825.Spec : Prop :=
  ∀ n, P2591790450774214825.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P15039841142316208154

`∑{d}[A006530(n+1), A001227(n+1-A001221(#))]`
-/

namespace A129574.P15039841142316208154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A001227 ((n + 1 : ℤ) - A001221 d).toNat

end

end A129574.P15039841142316208154

namespace A129574

/-- `∑{d}[A006530(n+1), A001227(n+1-A001221(#))]` -/
def P15039841142316208154.Spec : Prop :=
  ∀ n, P15039841142316208154.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P2724577899314915406

`A320003(A008458(n+1))+A320003(A008458(n))`
-/

namespace A129574.P2724577899314915406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320003 (A008458 (n + 1)).toNat + A320003 (A008458 n).toNat

end

end A129574.P2724577899314915406

namespace A129574

/-- `A320003(A008458(n+1))+A320003(A008458(n))` -/
def P2724577899314915406.Spec : Prop :=
  ∀ n, P2724577899314915406.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P10607296197545684643

`∑{d}[A008578(n+1), A001227(n+1-A001222(#))]`
-/

namespace A129574.P10607296197545684643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A001227 ((n + 1 : ℤ) - A001222 d).toNat

end

end A129574.P10607296197545684643

namespace A129574

/-- `∑{d}[A008578(n+1), A001227(n+1-A001222(#))]` -/
def P10607296197545684643.Spec : Prop :=
  ∀ n, P10607296197545684643.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P11507901658440965470

`A091954(A092535(n+1))+A001227(n+1)`
-/

namespace A129574.P11507901658440965470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091954 (A092535 (n + 1)).toNat + A001227 (n + 1)

end

end A129574.P11507901658440965470

namespace A129574

/-- `A091954(A092535(n+1))+A001227(n+1)` -/
def P11507901658440965470.Spec : Prop :=
  ∀ n, P11507901658440965470.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P17473948637287950129

`A091954(2*(n+1))+A091954(A092535(n+1))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129574

/-- `A091954(2*(n+1))+A091954(A092535(n+1))` -/
def P17473948637287950129.Spec : Prop :=
  ∀ n, P17473948637287950129.a n = A129574 (n + 1)

theorem P17473948637287950129.correct : P17473948637287950129.Spec := by
  intro n
  simp only [A129574, Nat.add_sub_cancel]

end A129574

/-! ## A129574.P4195091360548656096

`A299480(2*n+1)+A299480(A004281(n+1))`
-/

namespace A129574.P4195091360548656096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299480 (2 * n + 1) + A299480 (A004281 (n + 1)).toNat

end

end A129574.P4195091360548656096

namespace A129574

/-- `A299480(2*n+1)+A299480(A004281(n+1))` -/
def P4195091360548656096.Spec : Prop :=
  ∀ n, P4195091360548656096.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P12009682491723147596

`A091954(2*(n+1))+A091954(A028310(2*n))`
-/

namespace A129574.P12009682491723147596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091954 (2 * (n + 1)) + A091954 (A028310 (2 * n)).toNat

end

end A129574.P12009682491723147596

namespace A129574

/-- `A091954(2*(n+1))+A091954(A028310(2*n))` -/
def P12009682491723147596.Spec : Prop :=
  ∀ n, P12009682491723147596.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P3091330779065055592

`A069283(n)+A266722(2*n)+A069283(n+1)`
-/

namespace A129574.P3091330779065055592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069283 n + (A266722 (2 * n) + A069283 (n + 1))

end

end A129574.P3091330779065055592

namespace A129574

/-- `A069283(n)+A266722(2*n)+A069283(n+1)` -/
def P3091330779065055592.Spec : Prop :=
  ∀ n, P3091330779065055592.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P8227748532930915070

`A091954(2*(n+1))+A032741(4*n)-A032741(2*n)`
-/

namespace A129574.P8227748532930915070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091954 (2 * (n + 1)) + (A032741 (4 * n) - A032741 (2 * n))

end

end A129574.P8227748532930915070

namespace A129574

/-- `A091954(2*(n+1))+A032741(4*n)-A032741(2*n)` -/
def P8227748532930915070.Spec : Prop :=
  ∀ n, P8227748532930915070.a n = A129574 (n + 1)

end A129574

/-! ## A129574.P14337483660690302797

`A001227(n+1)+A001227(A008574(n))%A008574(n)`
-/

namespace A129574.P14337483660690302797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1) + Int.tmod (A001227 (A008574 n).toNat) (A008574 n)

end

end A129574.P14337483660690302797

namespace A129574

/-- `A001227(n+1)+A001227(A008574(n))%A008574(n)` -/
def P14337483660690302797.Spec : Prop :=
  ∀ n, P14337483660690302797.a n = A129574 (n + 1)

end A129574

/-!
# A129575: Exponential abundant numbers: integers k for which A126164(k) > k, or equivalently for which A051377(k) > 2k.

The programs for A129575, there is no canonical definition to state claims against.
-/

/-! ## A129575.P14020625340853708923

`∪[A383693(n+1), A391085(n+1)]`
-/

namespace A129575.P14020625340853708923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383693 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A129575.P14020625340853708923

/-! ## A129575.P10387538521318469497

`∪[A321146(n+1), A321206(n+1)]`
-/

namespace A129575.P10387538521318469497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321146 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321206 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A129575.P10387538521318469497

/-! ## A129575.P17911238446305801792

`∪[A321206(1+n), A336680(n+1)]`
-/

namespace A129575.P17911238446305801792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321206 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336680 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A129575.P17911238446305801792

/-! ## A129575.P3421815161208538648

`∪[A321206(n+1), A383693(n+1)]`
-/

namespace A129575.P3421815161208538648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321206 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383693 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A129575.P3421815161208538648

/-! ## A129575.P1624430331732052708

`∪[A321206(n+1), A383697(n+1)]`
-/

namespace A129575.P1624430331732052708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321206 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383697 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A129575.P1624430331732052708

/-! ## A129575.P16254482659492925687

`∪[A321206(n+1), A391427(n+1)]`
-/

namespace A129575.P16254482659492925687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321206 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391427 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A129575.P16254482659492925687

/-!
# A129576: Expansion of phi(x) * chi(x) * psi(-x^3) in powers of x where phi(), chi(), psi() are Ramanujan theta functions.

The programs for A129576, the canonical program `A129576.P4189880678848016889` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129576 has offset 0).

The definition of A129576 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A096936, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A129576.P4189880678848016889

`A096936(3*n+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A129576

/-- `A096936(3*n+1)` -/
def P4189880678848016889.Spec : Prop :=
  ∀ n, P4189880678848016889.a n = A129576 n

theorem P4189880678848016889.correct : P4189880678848016889.Spec := by
  intro n
  simp only [A129576]

end A129576

/-! ## A129576.P2049863647794876665

`A112298(3*n+1)`
-/

namespace A129576.P2049863647794876665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112298 (3 * n + 1)

end

end A129576.P2049863647794876665

namespace A129576

/-- `A112298(3*n+1)` -/
def P2049863647794876665.Spec : Prop :=
  ∀ n, P2049863647794876665.a n = A129576 n

end A129576

/-! ## A129576.P1246935787698272584

`abs(A122861(n))`
-/

namespace A129576.P1246935787698272584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A122861 n|

end

end A129576.P1246935787698272584

namespace A129576

/-- `abs(A122861(n))` -/
def P1246935787698272584.Spec : Prop :=
  ∀ n, P1246935787698272584.a n = A129576 n

end A129576

/-! ## A129576.P15796204678984069461

`abs(A115979(3*n+1))`
-/

namespace A129576.P15796204678984069461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A115979 (3 * n + 1)|

end

end A129576.P15796204678984069461

namespace A129576

/-- `abs(A115979(3*n+1))` -/
def P15796204678984069461.Spec : Prop :=
  ∀ n, P15796204678984069461.a n = A129576 n

end A129576

/-! ## A129576.P13319247065246535662

`A033716(3*n+1)/2`
-/

namespace A129576.P13319247065246535662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033716 (3 * n + 1) : ℚ) / 2

end

end A129576.P13319247065246535662

namespace A129576

/-- `A033716(3*n+1)/2` -/
def P13319247065246535662.Spec : Prop :=
  ∀ n, P13319247065246535662.a n = (A129576 n : ℚ)

end A129576

/-! ## A129576.P13265532508958148501

`3^(n%2)*A033687(n)`
-/

namespace A129576.P13265532508958148501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n % 2) : ℤ) * A033687 n

end

end A129576.P13265532508958148501

namespace A129576

/-- `3^(n%2)*A033687(n)` -/
def P13265532508958148501.Spec : Prop :=
  ∀ n, P13265532508958148501.a n = A129576 n

end A129576

/-! ## A129576.P2643049218518816729

`A010684(n)*A033687(n)`
-/

namespace A129576.P2643049218518816729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A033687 n

end

end A129576.P2643049218518816729

namespace A129576

/-- `A010684(n)*A033687(n)` -/
def P2643049218518816729.Spec : Prop :=
  ∀ n, P2643049218518816729.a n = A129576 n

end A129576

/-! ## A129576.P3632522892061894927

`A033687(n)*A053381(n)`
-/

namespace A129576.P3632522892061894927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033687 n * A053381 n

end

end A129576.P3632522892061894927

namespace A129576

/-- `A033687(n)*A053381(n)` -/
def P3632522892061894927.Spec : Prop :=
  ∀ n, P3632522892061894927.a n = A129576 n

end A129576

/-! ## A129576.P12841544087071351551

`A033687(n)*A056753(n)`
-/

namespace A129576.P12841544087071351551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033687 n * A056753 n

end

end A129576.P12841544087071351551

namespace A129576

/-- `A033687(n)*A056753(n)` -/
def P12841544087071351551.Spec : Prop :=
  ∀ n, P12841544087071351551.a n = A129576 n

end A129576

/-! ## A129576.P12662773122408409136

`A033999(n)*A122861(n)`
-/

namespace A129576.P12662773122408409136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A122861 n

end

end A129576.P12662773122408409136

namespace A129576

/-- `A033999(n)*A122861(n)` -/
def P12662773122408409136.Spec : Prop :=
  ∀ n, P12662773122408409136.a n = A129576 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12662773122408409136.correct : P12662773122408409136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129576] [A129576.P12662773122408409136.a, A129576.P4189880678848016889.a] [A033999, A033999.P17703899380244199787.a, A096936, A096936.P4269923552205250814.a, A122861, A122861.P10229164081842870848.a, A002324, A002324.P17421748272452344756.a, A010684, A010684.P11440423886746696901.a, A115979, A115979.P10695303619460681874.a, A001817, A001817.P17940584816690005999.f1, A001817.P17940584816690005999.a, A001822, A001822.P12628064604584355435.f1, A001822.P12628064604584355435.a]

end A129576

/-! ## A129576.P9471774095446018457

`A176563(n)*A227696(n)`
-/

namespace A129576.P9471774095446018457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176563 n * A227696 n

end

end A129576.P9471774095446018457

namespace A129576

/-- `A176563(n)*A227696(n)` -/
def P9471774095446018457.Spec : Prop :=
  ∀ n, P9471774095446018457.a n = A129576 n

end A129576

/-! ## A129576.P8418113385461576066

`A005882(n)/A176040(n)`
-/

namespace A129576.P8418113385461576066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005882 n : ℚ) / (A176040 n : ℚ)

end

end A129576.P8418113385461576066

namespace A129576

/-- `A005882(n)/A176040(n)` -/
def P8418113385461576066.Spec : Prop :=
  ∀ n, P8418113385461576066.a n = (A129576 n : ℚ)

end A129576

/-! ## A129576.P7858284974400940836

`gcd(A000038(n), A122861(n))`
-/

namespace A129576.P7858284974400940836
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A122861 n)

end

end A129576.P7858284974400940836

namespace A129576

/-- `gcd(A000038(n), A122861(n))` -/
def P7858284974400940836.Spec : Prop :=
  ∀ n, (P7858284974400940836.a n : ℤ) = A129576 n

end A129576

/-! ## A129576.P11422823089609692067

`lcm(A001492(n), A122861(n))`
-/

namespace A129576.P11422823089609692067
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001492 n) (A122861 n)

end

end A129576.P11422823089609692067

namespace A129576

/-- `lcm(A001492(n), A122861(n))` -/
def P11422823089609692067.Spec : Prop :=
  ∀ n, (P11422823089609692067.a n : ℤ) = A129576 n

end A129576

/-! ## A129576.P5090196147020171933

`A033687(n)*A037227(n+1)`
-/

namespace A129576.P5090196147020171933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033687 n * A037227 (n + 1)

end

end A129576.P5090196147020171933

namespace A129576

/-- `A033687(n)*A037227(n+1)` -/
def P5090196147020171933.Spec : Prop :=
  ∀ n, P5090196147020171933.a n = A129576 n

end A129576

/-! ## A129576.P12707449107812724851

`A033687(n)*A038712(n+1)`
-/

namespace A129576.P12707449107812724851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033687 n * A038712 (n + 1)

end

end A129576.P12707449107812724851

namespace A129576

/-- `A033687(n)*A038712(n+1)` -/
def P12707449107812724851.Spec : Prop :=
  ∀ n, P12707449107812724851.a n = A129576 n

end A129576

/-! ## A129576.P13358412132304085281

`A033687(n)*A090740(n+1)`
-/

namespace A129576.P13358412132304085281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033687 n * A090740 (n + 1)

end

end A129576.P13358412132304085281

namespace A129576

/-- `A033687(n)*A090740(n+1)` -/
def P13358412132304085281.Spec : Prop :=
  ∀ n, P13358412132304085281.a n = A129576 n

end A129576

/-! ## A129576.P3828601492625176519

`A033687(n)*A094603(n+1)`
-/

namespace A129576.P3828601492625176519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033687 n * A094603 (n + 1)

end

end A129576.P3828601492625176519

namespace A129576

/-- `A033687(n)*A094603(n+1)` -/
def P3828601492625176519.Spec : Prop :=
  ∀ n, P3828601492625176519.a n = A129576 n

end A129576

/-! ## A129576.P11165386598556077850

`A033687(n)*A112132(n+1)`
-/

namespace A129576.P11165386598556077850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033687 n * A112132 (n + 1)

end

end A129576.P11165386598556077850

namespace A129576

/-- `A033687(n)*A112132(n+1)` -/
def P11165386598556077850.Spec : Prop :=
  ∀ n, P11165386598556077850.a n = A129576 n

end A129576

/-! ## A129576.P16146381483530528327

`A033687(n)*A115364(n+1)`
-/

namespace A129576.P16146381483530528327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033687 n * A115364 (n + 1)

end

end A129576.P16146381483530528327

namespace A129576

/-- `A033687(n)*A115364(n+1)` -/
def P16146381483530528327.Spec : Prop :=
  ∀ n, P16146381483530528327.a n = A129576 n

end A129576

/-!
# A129577: Triangle, read by rows, defined by T(n,k) = T(n-1,k) + T(n,k-1) for nk>0, where T(n,0) = T(n-1,0) + T(n-1,n-1) and T(n,n) = T(n,n-1) for n>0 with T(0,0)=1.

The programs for A129577, there is no canonical definition to state claims against.
-/

/-! ## A129577.P10878001193978166239

`a(n-1)+T(n-1,k)` with `a(0)=1, a(1)=1`
-/

namespace A129577.P10878001193978166239
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + SequenceMachineLib.triUp a n

end

end A129577.P10878001193978166239

/-! ## A129577.P10451846547639960141

`T(n-1,k)-floor(-a(n-1))` with `a(0)=1, a(1)=1, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A129577.P10451846547639960141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUp a n - (-a (n - 1))

end

end A129577.P10451846547639960141

/-! ## A129577.P12019589931426595415

`a(n-1)-(T(n-1,k)-2*T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A129577.P12019589931426595415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - (SequenceMachineLib.triUp a n - 2 * SequenceMachineLib.triUp a n)

end

end A129577.P12019589931426595415

/-! ## A129577.P12506908659221531840

`T(n-1,k)+a(A023443(n))` with `a(0)=1, a(1)=1`
-/

namespace A129577.P12506908659221531840
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp a n + a (A023443 n).toNat

end

end A129577.P12506908659221531840

/-! ## A129577.P5595020844088613511

`T(n-1,k)+a(A289207(1+n))` with `a(0)=1, a(1)=1`
-/

namespace A129577.P5595020844088613511
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp a n + a (A289207 (1 + n)).toNat

end

end A129577.P5595020844088613511

/-!
# A129578: Column 0 of triangle A129577.

The programs for A129578, there is no canonical definition to state claims against.
-/

/-! ## A129578.P12545535960828793043

`A129577(∑[n])`
-/

namespace A129578.P12545535960828793043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129577 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A129578.P12545535960828793043

/-!
# A129579: Main diagonal of triangle A129577.

The programs for A129579, there is no canonical definition to state claims against.
-/

/-! ## A129579.P17986784202544878857

`ceil(A091768(n)/2)`
-/

namespace A129579.P17986784202544878857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A091768 n : ℚ) / 2⌉

end

end A129579.P17986784202544878857

/-! ## A129579.P17001087291231127178

`A091768(n)/A040000(n)`
-/

namespace A129579.P17001087291231127178
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091768 n : ℚ) / (A040000 n : ℚ)

end

end A129579.P17001087291231127178

/-! ## A129579.P7293976526425415887

`A091768(n)/gcd(2, A045891(n+3))`
-/

namespace A129579.P7293976526425415887
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091768 n : ℚ) / (Int.gcd 2 (A045891 (n + 3)) : ℚ)

end

end A129579.P7293976526425415887

/-! ## A129579.P6931636034515129057

`A010051(3*(n+1))+floor(A091768(n)/2)`
-/

namespace A129579.P6931636034515129057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (3 * (n + 1)) + ⌊(A091768 n : ℚ) / 2⌋

end

end A129579.P6931636034515129057

/-! ## A129579.P12952168159181478227

`A091768(n)/A020639(A008458(n))`
-/

namespace A129579.P12952168159181478227
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091768 n : ℚ) / (A020639 (A008458 n).toNat : ℚ)

end

end A129579.P12952168159181478227

/-! ## A129579.P9673801729947540255

`A091768(n)/A020639(A312330(n))`
-/

namespace A129579.P9673801729947540255
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091768 n : ℚ) / (A020639 (A312330 n).toNat : ℚ)

end

end A129579.P9673801729947540255

/-! ## A129579.P4188973824674754959

`A091768(n)/A055027(A008000(n))`
-/

namespace A129579.P4188973824674754959
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091768 n : ℚ) / (A055027 (A008000 n).toNat : ℚ)

end

end A129579.P4188973824674754959

/-!
# A129580: Row sums of triangle A129577.

The programs for A129580, there is no canonical definition to state claims against.
-/

/-! ## A129580.P9697612608290423766

`Δ[floor(A091768(n)/2)]`
-/

namespace A129580.P9697612608290423766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A091768 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129580.P9697612608290423766

/-! ## A129580.P2713153642788655095

`Δ[A129579(n)]^floor(root(n, n+1))`
-/

namespace A129580.P2713153642788655095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129579 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (⌊(n : ℝ) ^ (1 / (n + 1 : ℝ))⌋ : ℤ)

end

end A129580.P2713153642788655095

/-! ## A129580.P14429677789738586829

`A000007(n)+Δ[A129579(n)]`
-/

namespace A129580.P14429677789738586829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A129580.P14429677789738586829

/-! ## A129580.P396764894367557025

`Δ[A129579(n)+A040000(n)]`
-/

namespace A129580.P396764894367557025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129579 n + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129580.P396764894367557025

/-! ## A129580.P17906296459199223912

`Δ[A129579(n)+A057427(n)]`
-/

namespace A129580.P17906296459199223912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129579 n + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129580.P17906296459199223912

/-!
# A129581: Number of labeled prime graphs with respect to the Cartesian multiplication of graphs.

The programs for A129581, there is no canonical definition to state claims against.
-/

/-! ## A129581.P1108682500988352139

`A125746(C(2^n, n+1))`
-/

namespace A129581.P1108682500988352139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125746 (Nat.choose (2 ^ n) (n + 1))

end

end A129581.P1108682500988352139

/-!
# A129582: Number of unlabeled prime graphs with respect to the Cartesian multiplication of graphs with n vertices.

The programs for A129582, there is no canonical definition to state claims against.
-/

/-! ## A129582.P2179886423001477982

`A000027(A001349(n+1))-A106828(n)`
-/

namespace A129582.P2179886423001477982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A001349 (n + 1)).toNat - A106828 n

end

end A129582.P2179886423001477982

/-! ## A129582.P2480541383983419418

`A338228(A001349(n+1))+dr(1-char[n²-1])`
-/

namespace A129582.P2480541383983419418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338228 (A001349 (n + 1)).toNat + (SequenceMachineLib.digitalRoot (1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)) : ℤ)

end

end A129582.P2480541383983419418

/-! ## A129582.P4915728321674819700

`A076328(n+1)-A054845(A003500(n))`
-/

namespace A129582.P4915728321674819700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076328 (n + 1) - A054845 (A003500 n).toNat

end

end A129582.P4915728321674819700

/-!
# A129583: Number of labeled bi-point-determining graphs with n vertices.

The programs for A129583, there is no canonical definition to state claims against.
-/

/-! ## A129583.P10219982351703555941

`A088262(a(n-1)+1)+1` with `a(0)=1, a(1)=1, a(2)=0, a(3)=0`
-/

namespace A129583.P10219982351703555941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0, 0] fun n a =>
  A088262 (a (n - 1) + 1).toNat + 1

end

end A129583.P10219982351703555941

/-! ## A129583.P16552687902405846778

`A383900(A187430(n))`
-/

namespace A129583.P16552687902405846778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383900 (A187430 n).toNat

end

end A129583.P16552687902405846778

/-!
# A129584: Number of unlabeled bi-point-determining graphs: graphs in which no two vertices have the same neighborhoods or the same augmented neighborhoods (the augmented neighborhood of a vertex is the neighborhood of the vertex union the vertex itself).

The programs for A129584, there is no canonical definition to state claims against.
-/

/-! ## A129584.P11880068032272709951

`A017909(eq[1, A274531(n+1)])`
-/

namespace A129584.P11880068032272709951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017909 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A129584.P11880068032272709951

/-! ## A129584.P10298911415421959491

`xor(A024493(n+1), A330344(n+1))`
-/

namespace A129584.P10298911415421959491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A024493 (n + 1)) (A330344 (n + 1))

end

end A129584.P10298911415421959491

/-! ## A129584.P14263179053277593647

`A008676(xor(floor(3^(n-1)), A056986(n+1)))`
-/

namespace A129584.P14263179053277593647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (Int.xor ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ (A056986 (n + 1))).toNat

end

end A129584.P14263179053277593647

/-!
# A129585: Number of labeled connected bi-point-determining graphs with n vertices (see A129583).

The programs for A129585, there is no canonical definition to state claims against.
-/

/-! ## A129585.P537740375711153690

`∏{digits}[A058151(∑[or(1, n)]+n), #]`
-/

namespace A129585.P537740375711153690
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058151 (∑ j ∈ Finset.range (n + 1), f2 j + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).prod

end

end A129585.P537740375711153690

/-! ## A129585.P10009600160739765363

`A322387(2^n)+round(cos(n%6))`
-/

namespace A129585.P10009600160739765363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322387 (2 ^ n) + SequenceMachineLib.roundAway (Real.cos ((n % 6 : ℕ) : ℝ))

end

end A129585.P10009600160739765363

/-!
# A129586: Number of unlabeled connected bi-point-determining graphs (see A129583).

The programs for A129586, there is no canonical definition to state claims against.
-/

/-! ## A129586.P7234764106585423583

`A008647(7*A323843(n))`
-/

namespace A129586.P7234764106585423583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008647 (7 * A323843 n).toNat

end

end A129586.P7234764106585423583

/-! ## A129586.P16550132451650710509

`A238690(A058338(n))-n`
-/

namespace A129586.P16550132451650710509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238690 (A058338 n).toNat - (n : ℤ)

end

end A129586.P16550132451650710509

/-! ## A129586.P4762748082041577348

`A265359(A245149(∑[∑[n]]))`
-/

namespace A129586.P4762748082041577348
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265359 (A245149 (∑ j ∈ Finset.range (n + 1), f1 j + 10)).toNat

end

end A129586.P4762748082041577348

/-!
# A129588: Expansion of q^-1 * theta_2(q)^4 in powers of q^2.

The programs for A129588, the canonical program `A129588.P12646106946499544468` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129588 has offset 0).

The definition of A129588 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129588.P12646106946499544468

`16*A008438(n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129588

/-- `16*A008438(n)` -/
def P12646106946499544468.Spec : Prop :=
  ∀ n, P12646106946499544468.a n = A129588 n

theorem P12646106946499544468.correct : P12646106946499544468.Spec := by
  intro n
  simp only [A129588]

end A129588

/-! ## A129588.P10166036535465165980

`16*A000203(2*n+1)`
-/

namespace A129588.P10166036535465165980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A000203 (2 * n + 1)

end

end A129588.P10166036535465165980

namespace A129588

/-- `16*A000203(2*n+1)` -/
def P10166036535465165980.Spec : Prop :=
  ∀ n, P10166036535465165980.a n = A129588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10166036535465165980.correct : P10166036535465165980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129588] [A129588.P10166036535465165980.a, A129588.P12646106946499544468.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008438, A008438.P15910146822394179905.a]

end A129588

/-! ## A129588.P8547057328410162493

`16*∑{d}[Δ[n²], #]`
-/

namespace A129588.P8547057328410162493
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 * (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A129588.P8547057328410162493

namespace A129588

/-- `16*∑{d}[Δ[n²], #]` -/
def P8547057328410162493.Spec : Prop :=
  ∀ n, (P8547057328410162493.a n : ℤ) = A129588 n

end A129588

/-! ## A129588.P13303603322002007234

`∑{d}[2*n+1, 16*#]`
-/

namespace A129588.P13303603322002007234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), 16 * d

end

end A129588.P13303603322002007234

namespace A129588

/-- `∑{d}[2*n+1, 16*#]` -/
def P13303603322002007234.Spec : Prop :=
  ∀ n, (P13303603322002007234.a n : ℤ) = A129588 n

end A129588

/-! ## A129588.P243670999188411194

`∑{d}[Δ[n²], #]/(1/4)²`
-/

namespace A129588.P243670999188411194
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℚ) / ((1 : ℚ) / 4) ^ 2

end

end A129588.P243670999188411194

namespace A129588

/-- `∑{d}[Δ[n²], #]/(1/4)²` -/
def P243670999188411194.Spec : Prop :=
  ∀ n, P243670999188411194.a n = (A129588 n : ℚ)

end A129588

/-! ## A129588.P12816698272898494522

`2*A005879(n)`
-/

namespace A129588.P12816698272898494522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A005879 n

end

end A129588.P12816698272898494522

namespace A129588

/-- `2*A005879(n)` -/
def P12816698272898494522.Spec : Prop :=
  ∀ n, P12816698272898494522.a n = A129588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12816698272898494522.correct : P12816698272898494522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129588] [A129588.P12816698272898494522.a, A129588.P12646106946499544468.a] [A005879, A005879.P17126699458363166872.a, A008438, A008438.P15910146822394179905.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A005880, A005880.P18334174250944782880.a]

end A129588

/-! ## A129588.P8054239058314195344

`8*A005880(n)`
-/

namespace A129588.P8054239058314195344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A005880 n

end

end A129588.P8054239058314195344

namespace A129588

/-- `8*A005880(n)` -/
def P8054239058314195344.Spec : Prop :=
  ∀ n, P8054239058314195344.a n = A129588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8054239058314195344.correct : P8054239058314195344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129588] [A129588.P8054239058314195344.a, A129588.P12646106946499544468.a] [A005880, A005880.P18334174250944782880.a, A008438, A008438.P15910146822394179905.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A129588

/-! ## A129588.P16577400822789993333

`2*A000118(Δ[n²])`
-/

namespace A129588.P16577400822789993333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000118 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A129588.P16577400822789993333

namespace A129588

/-- `2*A000118(Δ[n²])` -/
def P16577400822789993333.Spec : Prop :=
  ∀ n, P16577400822789993333.a n = A129588 n

end A129588

/-! ## A129588.P15020065673624657748

`A000118(2*n+1)*2`
-/

namespace A129588.P15020065673624657748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (2 * n + 1) * 2

end

end A129588.P15020065673624657748

namespace A129588

/-- `A000118(2*n+1)*2` -/
def P15020065673624657748.Spec : Prop :=
  ∀ n, P15020065673624657748.a n = A129588 n

end A129588

/-! ## A129588.P12967815765187429346

`8*A074400(2*n+1)`
-/

namespace A129588.P12967815765187429346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A074400 (2 * n + 1)

end

end A129588.P12967815765187429346

namespace A129588

/-- `8*A074400(2*n+1)` -/
def P12967815765187429346.Spec : Prop :=
  ∀ n, P12967815765187429346.a n = A129588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12967815765187429346.correct : P12967815765187429346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129588] [A129588.P12967815765187429346.a, A129588.P12646106946499544468.a] [A008438, A008438.P15910146822394179905.a, A074400, A074400.P16312391460013478761.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A129588

/-! ## A129588.P13120130695924254641

`2*A122858(Δ[n²])`
-/

namespace A129588.P13120130695924254641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A122858 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A129588.P13120130695924254641

namespace A129588

/-- `2*A122858(Δ[n²])` -/
def P13120130695924254641.Spec : Prop :=
  ∀ n, P13120130695924254641.a n = A129588 n

end A129588

/-! ## A129588.P7497103615193663163

`2*A319528(Δ[n²])`
-/

namespace A129588.P7497103615193663163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A319528 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A129588.P7497103615193663163

namespace A129588

/-- `2*A319528(Δ[n²])` -/
def P7497103615193663163.Spec : Prop :=
  ∀ n, P7497103615193663163.a n = A129588 n

end A129588

/-! ## A129588.P13018704672272903390

`4*A097057(2*n+1)`
-/

namespace A129588.P13018704672272903390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A097057 (2 * n + 1)

end

end A129588.P13018704672272903390

namespace A129588

/-- `4*A097057(2*n+1)` -/
def P13018704672272903390.Spec : Prop :=
  ∀ n, P13018704672272903390.a n = A129588 n

end A129588

/-! ## A129588.P14411606363866007793

`4*A239050(2*n+1)`
-/

namespace A129588.P14411606363866007793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A239050 (2 * n + 1)

end

end A129588.P14411606363866007793

namespace A129588

/-- `4*A239050(2*n+1)` -/
def P14411606363866007793.Spec : Prop :=
  ∀ n, P14411606363866007793.a n = A129588 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14411606363866007793.correct : P14411606363866007793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129588] [A129588.P14411606363866007793.a, A129588.P12646106946499544468.a] [A008438, A008438.P15910146822394179905.a, A239050, A239050.P11778751463060976919.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A129588

/-! ## A129588.P10383016806013522429

`8*A054785(2*n+1)`
-/

namespace A129588.P10383016806013522429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A054785 (2 * n + 1)

end

end A129588.P10383016806013522429

namespace A129588

/-- `8*A054785(2*n+1)` -/
def P10383016806013522429.Spec : Prop :=
  ∀ n, P10383016806013522429.a n = A129588 n

end A129588

/-! ## A129588.P6910956703094426603

`8*A224225(2*n+1)`
-/

namespace A129588.P6910956703094426603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A224225 (2 * n + 1)

end

end A129588.P6910956703094426603

namespace A129588

/-- `8*A224225(2*n+1)` -/
def P6910956703094426603.Spec : Prop :=
  ∀ n, P6910956703094426603.a n = A129588 n

end A129588

/-! ## A129588.P47384999754103082

`8*A236924(2*n+1)`
-/

namespace A129588.P47384999754103082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A236924 (2 * n + 1)

end

end A129588.P47384999754103082

namespace A129588

/-- `8*A236924(2*n+1)` -/
def P47384999754103082.Spec : Prop :=
  ∀ n, P47384999754103082.a n = A129588 n

end A129588

/-! ## A129588.P3189198374235633540

`16*A132882(2*n+1)`
-/

namespace A129588.P3189198374235633540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A132882 (2 * n + 1)

end

end A129588.P3189198374235633540

namespace A129588

/-- `16*A132882(2*n+1)` -/
def P3189198374235633540.Spec : Prop :=
  ∀ n, P3189198374235633540.a n = A129588 n

end A129588

/-! ## A129588.P15459647559784072123

`abs(2*A096727(2*n+1))`
-/

namespace A129588.P15459647559784072123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * A096727 (2 * n + 1)|

end

end A129588.P15459647559784072123

namespace A129588

/-- `abs(2*A096727(2*n+1))` -/
def P15459647559784072123.Spec : Prop :=
  ∀ n, P15459647559784072123.a n = A129588 n

end A129588

/-! ## A129588.P5744180623232403812

`A002131(2*n+1)*(8/2)²`
-/

namespace A129588.P5744180623232403812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002131 (2 * n + 1) : ℚ) * ((8 : ℚ) / 2) ^ 2

end

end A129588.P5744180623232403812

namespace A129588

/-- `A002131(2*n+1)*(8/2)²` -/
def P5744180623232403812.Spec : Prop :=
  ∀ n, P5744180623232403812.a n = (A129588 n : ℚ)

end A129588

/-!
# A129589: a(n) = 2*A000129(n) + A000129(n-1) - n.

The programs for A129589, the canonical program `A129589.P17786864021087815234` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129589 has offset 1).

The definition of A129589 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A000129(n+1)+A000129(n)-(n+1)` (program `A129589.P17786864021087815234`, by `A129589.P17786864021087815234.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129589.P4007043803503100347

`ogf((1-x+x^2+x^3)/(1-4x+4x^2-x^4))`
-/

namespace A129589.P4007043803503100347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 1, 1] [1, -4, 4, 0, -1] n

end

end A129589.P4007043803503100347

namespace A129589

/-- `ogf((1-x+x^2+x^3)/(1-4x+4x^2-x^4))` -/
def P4007043803503100347.Spec : Prop :=
  ∀ n, P4007043803503100347.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4007043803503100347.correct : P4007043803503100347.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P4007043803503100347.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a]

end A129589

/-! ## A129589.P7814326686105842661

`A000129(n+2)-(n+1)`
-/

namespace A129589.P7814326686105842661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 2) - (n + 1 : ℤ)

end

end A129589.P7814326686105842661

namespace A129589

/-- `A000129(n+2)-(n+1)` -/
def P7814326686105842661.Spec : Prop :=
  ∀ n, P7814326686105842661.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7814326686105842661.correct : P7814326686105842661.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P7814326686105842661.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a]

end A129589

/-! ## A129589.P17786864021087815234

`2*A000129(n+1)+A000129(n)-(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129589

/-- `2*A000129(n+1)+A000129(n)-(n+1)` -/
def P17786864021087815234.Spec : Prop :=
  ∀ n, P17786864021087815234.a n = A129589 (n + 1)

theorem P17786864021087815234.correct : P17786864021087815234.Spec := by
  intro n
  simp only [A129589, Nat.add_sub_cancel]

end A129589

/-! ## A129589.P6017576689680143162

`4*a(n-1)-4*a(n-2)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=25`
-/

namespace A129589.P6017576689680143162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9, 25] fun n a =>
  4 * a (n - 1) - 4 * a (n - 2) + a (n - 4)

end

end A129589.P6017576689680143162

namespace A129589

/-- `4*a(n-1)-4*a(n-2)+a(n-4)` -/
def P6017576689680143162.Spec : Prop :=
  ∀ n, P6017576689680143162.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6017576689680143162.correct : P6017576689680143162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P6017576689680143162.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a]

end A129589

/-! ## A129589.P17749350065254813997

`∑[a(n-2)+2*a(n-1)]-n` with `a(0)=1, a(1)=3`
-/

namespace A129589.P17749350065254813997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 2) + 2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A129589.P17749350065254813997

namespace A129589

/-- `∑[a(n-2)+2*a(n-1)]-n` -/
def P17749350065254813997.Spec : Prop :=
  ∀ n, P17749350065254813997.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17749350065254813997.correct : P17749350065254813997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P17749350065254813997.f1, A129589.P17749350065254813997.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a]

end A129589

/-! ## A129589.P14059960078549755198

`a(n-2)+2*(a(n-1)-1+n)` with `a(0)=1, a(1)=3`
-/

namespace A129589.P14059960078549755198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + 2 * (a (n - 1) - 1 + (n : ℤ))

end

end A129589.P14059960078549755198

namespace A129589

/-- `a(n-2)+2*(a(n-1)-1+n)` -/
def P14059960078549755198.Spec : Prop :=
  ∀ n, P14059960078549755198.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14059960078549755198.correct : P14059960078549755198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P14059960078549755198.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a]

end A129589

/-! ## A129589.P16091290237071456501

`a(n-2)-2*(1-a(n-1)-n)` with `a(0)=1, a(1)=3`
-/

namespace A129589.P16091290237071456501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) - 2 * (1 - a (n - 1) - (n : ℤ))

end

end A129589.P16091290237071456501

namespace A129589

/-- `a(n-2)-2*(1-a(n-1)-n)` -/
def P16091290237071456501.Spec : Prop :=
  ∀ n, P16091290237071456501.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16091290237071456501.correct : P16091290237071456501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P16091290237071456501.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a]

end A129589

/-! ## A129589.P2835914356832656747

`∑[a(n-1)+a(n-1)+a(n-2)]-n` with `a(0)=1, a(1)=3`
-/

namespace A129589.P2835914356832656747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A129589.P2835914356832656747

namespace A129589

/-- `∑[a(n-1)+a(n-1)+a(n-2)]-n` -/
def P2835914356832656747.Spec : Prop :=
  ∀ n, P2835914356832656747.a n = A129589 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P2835914356832656747.correct : P2835914356832656747.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A129589] [A129589.P2835914356832656747.f1, A129589.P2835914356832656747.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a]

end A129589

/-! ## A129589.P14453300984255342133

`∑{#}[floor((n+1)/2), C(n+2, 2*#+1)*2^#]-(n+1)`
-/

namespace A129589.P14453300984255342133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + 2) (2 * k + 1) * 2 ^ k : ℕ) : ℤ) - (n + 1 : ℤ)

end

end A129589.P14453300984255342133

namespace A129589

/-- `∑{#}[floor((n+1)/2), C(n+2, 2*#+1)*2^#]-(n+1)` -/
def P14453300984255342133.Spec : Prop :=
  ∀ n, P14453300984255342133.a n = A129589 (n + 1)

end A129589

/-! ## A129589.P15795220111163903295

`∑[A265278(n+1)]`
-/

namespace A129589.P15795220111163903295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265278 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129589.P15795220111163903295

namespace A129589

/-- `∑[A265278(n+1)]` -/
def P15795220111163903295.Spec : Prop :=
  ∀ n, P15795220111163903295.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15795220111163903295.correct : P15795220111163903295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P15795220111163903295.f1, A129589.P15795220111163903295.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a, A265278, A265278.P18058736191649799729.a]

end A129589

/-! ## A129589.P9745666562941107767

`∑[A078057(n)]-n`
-/

namespace A129589.P9745666562941107767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A129589.P9745666562941107767

namespace A129589

/-- `∑[A078057(n)]-n` -/
def P9745666562941107767.Spec : Prop :=
  ∀ n, P9745666562941107767.a n = A129589 (n + 1)

end A129589

/-! ## A129589.P9984781712026460466

`A005409(n+2)-n`
-/

namespace A129589.P9984781712026460466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005409 (n + 2) - (n : ℤ)

end

end A129589.P9984781712026460466

namespace A129589

/-- `A005409(n+2)-n` -/
def P9984781712026460466.Spec : Prop :=
  ∀ n, P9984781712026460466.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9984781712026460466.correct : P9984781712026460466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P9984781712026460466.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a, A005409, A005409.P11769483472208649939.a]

end A129589

/-! ## A129589.P7555904612364921874

`A238375(2*n)-n`
-/

namespace A129589.P7555904612364921874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238375 (2 * n) - (n : ℤ)

end

end A129589.P7555904612364921874

namespace A129589

/-- `A238375(2*n)-n` -/
def P7555904612364921874.Spec : Prop :=
  ∀ n, P7555904612364921874.a n = A129589 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P7555904612364921874.correct : P7555904612364921874.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A129589] [A129589.P7555904612364921874.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a, A238375, A238375.P7557937259516909548.a]

end A129589

/-! ## A129589.P16717487473311920527

`∑[∑[A052542(n)]]-n`
-/

namespace A129589.P16717487473311920527
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A129589.P16717487473311920527

namespace A129589

/-- `∑[∑[A052542(n)]]-n` -/
def P16717487473311920527.Spec : Prop :=
  ∀ n, P16717487473311920527.a n = A129589 (n + 1)

end A129589

/-! ## A129589.P17862543482467096758

`∑[A293004(n+1)]+1`
-/

namespace A129589.P17862543482467096758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293004 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A129589.P17862543482467096758

namespace A129589

/-- `∑[A293004(n+1)]+1` -/
def P17862543482467096758.Spec : Prop :=
  ∀ n, P17862543482467096758.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17862543482467096758.correct : P17862543482467096758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P17862543482467096758.f1, A129589.P17862543482467096758.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a, A293004, A293004.P2859193245018456132.a]

end A129589

/-! ## A129589.P8632273654610153252

`∑[A182780(n)-2]+1`
-/

namespace A129589.P8632273654610153252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182780 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A129589.P8632273654610153252

namespace A129589

/-- `∑[A182780(n)-2]+1` -/
def P8632273654610153252.Spec : Prop :=
  ∀ n, P8632273654610153252.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8632273654610153252.correct : P8632273654610153252.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P8632273654610153252.f1, A129589.P8632273654610153252.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a, A182780, A182780.P10178326781014421717.a]

end A129589

/-! ## A129589.P3462901900843431495

`∑[A001333(n+1)]-n`
-/

namespace A129589.P3462901900843431495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A129589.P3462901900843431495

namespace A129589

/-- `∑[A001333(n+1)]-n` -/
def P3462901900843431495.Spec : Prop :=
  ∀ n, P3462901900843431495.a n = A129589 (n + 1)

end A129589

/-! ## A129589.P2899343082628869160

`2*A307465(n+1)-1`
-/

namespace A129589.P2899343082628869160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A307465 (n + 1) - 1

end

end A129589.P2899343082628869160

namespace A129589

/-- `2*A307465(n+1)-1` -/
def P2899343082628869160.Spec : Prop :=
  ∀ n, P2899343082628869160.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2899343082628869160.correct : P2899343082628869160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P2899343082628869160.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a, A307465, A307465.P5722048788360815158.a]

end A129589

/-! ## A129589.P10452651731778227365

`A052937(n+1)-(n+2)`
-/

namespace A129589.P10452651731778227365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052937 (n + 1) - (n + 2 : ℤ)

end

end A129589.P10452651731778227365

namespace A129589

/-- `A052937(n+1)-(n+2)` -/
def P10452651731778227365.Spec : Prop :=
  ∀ n, P10452651731778227365.a n = A129589 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P10452651731778227365.correct : P10452651731778227365.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A129589] [A129589.P10452651731778227365.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a, A052937, A052937.P9796831318337354493.a]

end A129589

/-! ## A129589.P6043328849337590749

`A215928(n+2)-(n+1)`
-/

namespace A129589.P6043328849337590749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 (n + 2) - (n + 1 : ℤ)

end

end A129589.P6043328849337590749

namespace A129589

/-- `A215928(n+2)-(n+1)` -/
def P6043328849337590749.Spec : Prop :=
  ∀ n, P6043328849337590749.a n = A129589 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6043328849337590749.correct : P6043328849337590749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129589] [A129589.P6043328849337590749.a, A129589.P17786864021087815234.a] [A000129, A000129.P3563729298025900801.a, A215928, A215928.P9292469542158918024.a]

end A129589

/-!
# A129591: For each permutation p of {1,2,...,n} define min(p) = min{ p(i) + i : i = 1..n }; a(n) is the sum of min(p) of all p.

The programs for A129591, the canonical program `A129591.P7762416570701391416` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129591 has offset 1).

The definition of A129591 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129591.P7762416570701391416

`∑{#}[n, (n+1-#+1)*#!*((#+1)^(n+1-#)-#^(n+1-#))]`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129591

/-- `∑{#}[n, (n+1-#+1)*#!*((#+1)^(n+1-#)-#^(n+1-#))]` -/
def P7762416570701391416.Spec : Prop :=
  ∀ n, P7762416570701391416.a n = (A129591 (n + 1) : ℚ)

end A129591

/-! ## A129591.P338793192081253489

`A367011(n+1)+A000142(n+1)`
-/

namespace A129591.P338793192081253489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367011 (n + 1) + A000142 (n + 1)

end

end A129591.P338793192081253489

namespace A129591

/-- `A367011(n+1)+A000142(n+1)` -/
def P338793192081253489.Spec : Prop :=
  ∀ n, P338793192081253489.a n = A129591 (n + 1)

end A129591

/-! ## A129591.P15780071346794462492

`∏[n+2]-A018927(n+1)`
-/

namespace A129591.P15780071346794462492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A018927 (n + 1)

end

end A129591.P15780071346794462492

namespace A129591

/-- `∏[n+2]-A018927(n+1)` -/
def P15780071346794462492.Spec : Prop :=
  ∀ n, P15780071346794462492.a n = A129591 (n + 1)

end A129591

/-! ## A129591.P15137496262349114044

`abs(A018927(n+1)-A000142(n+2))`
-/

namespace A129591.P15137496262349114044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A018927 (n + 1) - A000142 (n + 2)|

end

end A129591.P15137496262349114044

namespace A129591

/-- `abs(A018927(n+1)-A000142(n+2))` -/
def P15137496262349114044.Spec : Prop :=
  ∀ n, P15137496262349114044.a n = A129591 (n + 1)

end A129591

/-! ## A129591.P191468968531855884

`A000255(n+1)+A180191(n+2)-A018927(n+1)`
-/

namespace A129591.P191468968531855884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000255 (n + 1) + (A180191 (n + 2) - A018927 (n + 1))

end

end A129591.P191468968531855884

namespace A129591

/-- `A000255(n+1)+A180191(n+2)-A018927(n+1)` -/
def P191468968531855884.Spec : Prop :=
  ∀ n, P191468968531855884.a n = A129591 (n + 1)

end A129591

/-!
# A129592: The smallest in a triple of three consecutive primes such that the ceiling of the square root of their sums-of-squares is prime.

The programs for A129592, there is no canonical definition to state claims against.
-/

/-! ## A129592.P412118230160055148

`∩[A249749(n+1), A359727(n+1)]`
-/

namespace A129592.P412118230160055148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359727 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129592.P412118230160055148

/-!
# A129594: Involution of nonnegative integers induced by the conjugation of the partition encoded in the run lengths of binary expansion of n.

The programs for A129594, the canonical program `A129594.P11313350707503755659` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129594 has offset 0).

The definition of A129594 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129594.P11313350707503755659

`A165199(A056539(n))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A129594

/-- `A165199(A056539(n))` -/
def P11313350707503755659.Spec : Prop :=
  ∀ n, P11313350707503755659.a n = A129594 n

theorem P11313350707503755659.correct : P11313350707503755659.Spec := by
  intro n
  simp only [A129594]

end A129594

/-! ## A129594.P16336626809598271046

`A335858(A003188(n))`
-/

namespace A129594.P16336626809598271046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335858 (A003188 n).toNat

end

end A129594.P16336626809598271046

namespace A129594

/-- `A335858(A003188(n))` -/
def P16336626809598271046.Spec : Prop :=
  ∀ n, P16336626809598271046.a n = A129594 n

end A129594

/-! ## A129594.P9506782810173937083

`A245445(A245444(n))`
-/

namespace A129594.P9506782810173937083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245445 (A245444 n).toNat

end

end A129594.P9506782810173937083

namespace A129594

/-- `A245445(A245444(n))` -/
def P9506782810173937083.Spec : Prop :=
  ∀ n, P9506782810173937083.a n = A129594 n

end A129594

/-! ## A129594.P4687940614543925311

`A245443(A245446(n))`
-/

namespace A129594.P4687940614543925311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245443 (A245446 n).toNat

end

end A129594.P4687940614543925311

namespace A129594

/-- `A245443(A245446(n))` -/
def P4687940614543925311.Spec : Prop :=
  ∀ n, P4687940614543925311.a n = A129594 n

end A129594

/-! ## A129594.P12163339083583155129

`A180200(A341915(n))`
-/

namespace A129594.P12163339083583155129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180200 (A341915 n).toNat

end

end A129594.P12163339083583155129

namespace A129594

/-- `A180200(A341915(n))` -/
def P12163339083583155129.Spec : Prop :=
  ∀ n, P12163339083583155129.a n = A129594 n

end A129594

/-! ## A129594.P8938175041942835491

`A341916(A180201(n))`
-/

namespace A129594.P8938175041942835491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341916 (A180201 n).toNat

end

end A129594.P8938175041942835491

namespace A129594

/-- `A341916(A180201(n))` -/
def P8938175041942835491.Spec : Prop :=
  ∀ n, P8938175041942835491.a n = A129594 n

end A129594

/-! ## A129594.P2486485252568853268

`A056539(A245443(A193231(n)))`
-/

namespace A129594.P2486485252568853268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056539 (A245443 (A193231 n).toNat).toNat

end

end A129594.P2486485252568853268

namespace A129594

/-- `A056539(A245443(A193231(n)))` -/
def P2486485252568853268.Spec : Prop :=
  ∀ n, P2486485252568853268.a n = A129594 n

end A129594

/-! ## A129594.P6221178685843848222

`A193231(A245446(A165199(n)))`
-/

namespace A129594.P6221178685843848222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193231 (A245446 (A165199 n).toNat).toNat

end

end A129594.P6221178685843848222

namespace A129594

/-- `A193231(A245446(A165199(n)))` -/
def P6221178685843848222.Spec : Prop :=
  ∀ n, P6221178685843848222.a n = A129594 n

end A129594

/-!
# A129595: Array A(i,j): A(1,1), A(2,1), A(1,2), A(3,1), A(2,2), A(1,3), ... of elementwise sums of partitions encoded in the prime factorizations of i and j.

The programs for A129595, there is no canonical definition to state claims against.
-/

/-! ## A129595.P4516766733163307692

`A156353(n+1)-A000005(A156765(n))`
-/

namespace A129595.P4516766733163307692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156353 (n + 1) - A000005 (A156765 n).toNat

end

end A129595.P4516766733163307692

/-! ## A129595.P8322643858602548873

`A020639(A187829(A159623(n)))*A051125(n+1)`
-/

namespace A129595.P8322643858602548873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A187829 (A159623 n).toNat).toNat * A051125 (n + 1)

end

end A129595.P8322643858602548873

/-! ## A129595.P922284615105920617

`A003056(n)+A000188(A228836(n))`
-/

namespace A129595.P922284615105920617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n + A000188 (A228836 n).toNat

end

end A129595.P922284615105920617

/-! ## A129595.P9204997527683311097

`A264994(A003991(n+1)%A389379(3*n+2))`
-/

namespace A129595.P9204997527683311097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264994 (Int.tmod (A003991 (n + 1)) (A389379 (3 * n + 2))).toNat

end

end A129595.P9204997527683311097

/-! ## A129595.P11078244654693916872

`A106289(A165251(n+1))`
-/

namespace A129595.P11078244654693916872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106289 (A165251 (n + 1)).toNat

end

end A129595.P11078244654693916872

/-!
# A129596: Table T(i,j): T(1,1), T(2,1), T(2,2), T(3,1), T(3,2), T(3,3), ... of elementwise sums of partitions encoded in the prime factorizations of i and j.

The programs for A129596, there is no canonical definition to state claims against.
-/

/-! ## A129596.P609946899738555859

`A129595(A245300(n)+1)`
-/

namespace A129596.P609946899738555859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129595 (A245300 n + 1).toNat

end

end A129596.P609946899738555859

/-! ## A129596.P13721119604547770450

`A241916(A075362(n+1)%A102952(n+1))`
-/

namespace A129596.P13721119604547770450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241916 (Int.tmod (A075362 (n + 1)) (A102952 (n + 1))).toNat

end

end A129596.P13721119604547770450

/-!
# A129597: Central diagonal of array A129595.

The programs for A129597, the canonical program `A129597.P10688368682371008500` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129597 has offset 1).

The definition of A129597 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A129597.P6408016567684598522

`2*(n+1)²/A111089(n+1)`
-/

namespace A129597.P6408016567684598522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) ^ 2 : ℚ) / (A111089 (n + 1) : ℚ)

end

end A129597.P6408016567684598522

namespace A129597

/-- `2*(n+1)²/A111089(n+1)` -/
def P6408016567684598522.Spec : Prop :=
  ∀ n, P6408016567684598522.a n = (A129597 (n + 1) : ℚ)

end A129597

/-! ## A129597.P8319510276132882981

`record[2-xor(1, -n)]*A052126(n+1)`
-/

namespace A129597.P8319510276132882981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.xor 1 (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A052126 (n + 1)

end

end A129597.P8319510276132882981

namespace A129597

/-- `record[2-xor(1, -n)]*A052126(n+1)` -/
def P8319510276132882981.Spec : Prop :=
  ∀ n, P8319510276132882981.a n = A129597 (n + 1)

end A129597

/-! ## A129597.P10688368682371008500

`2/A006530(2*(n+1))*(n+1)²`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A129597

/-- `2/A006530(2*(n+1))*(n+1)²` -/
def P10688368682371008500.Spec : Prop :=
  ∀ n, P10688368682371008500.a n = (A129597 (n + 1) : ℚ)

end A129597

/-! ## A129597.P245346193098809937

`∏{d}[A006530(n+1), 2*(n+1)/#]/2`
-/

namespace A129597.P245346193098809937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ d ∈ Nat.divisors (f1 n).natAbs, 2 * ((n + 1 : ℚ) / (d : ℚ))) / 2

end

end A129597.P245346193098809937

namespace A129597

/-- `∏{d}[A006530(n+1), 2*(n+1)/#]/2` -/
def P245346193098809937.Spec : Prop :=
  ∀ n, P245346193098809937.a n = (A129597 (n + 1) : ℚ)

end A129597

/-! ## A129597.P8312084469747585357

`∑[2*(2*n+1)]/A006530(2*n+2)`
-/

namespace A129597.P8312084469747585357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A006530 (2 * n + 2) : ℚ)

end

end A129597.P8312084469747585357

namespace A129597

/-- `∑[2*(2*n+1)]/A006530(2*n+2)` -/
def P8312084469747585357.Spec : Prop :=
  ∀ n, P8312084469747585357.a n = (A129597 (n + 1) : ℚ)

end A129597

/-! ## A129597.P13701762151409139306

`2*(n+1)*(n+1)/A006530(8*(n+1))`
-/

namespace A129597.P13701762151409139306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℚ) * ((n + 1 : ℚ) / (A006530 (8 * (n + 1)) : ℚ)))

end

end A129597.P13701762151409139306

namespace A129597

/-- `2*(n+1)*(n+1)/A006530(8*(n+1))` -/
def P13701762151409139306.Spec : Prop :=
  ∀ n, P13701762151409139306.a n = (A129597 (n + 1) : ℚ)

end A129597

/-! ## A129597.P7226748870552212750

`A052126(n+1)*A103517(n)`
-/

namespace A129597.P7226748870552212750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (n + 1) * A103517 n

end

end A129597.P7226748870552212750

namespace A129597

/-- `A052126(n+1)*A103517(n)` -/
def P7226748870552212750.Spec : Prop :=
  ∀ n, P7226748870552212750.a n = A129597 (n + 1)

end A129597

/-! ## A129597.P9359152746001709737

`A040000(n)*A342768(n+1)`
-/

namespace A129597.P9359152746001709737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A342768 (n + 1)

end

end A129597.P9359152746001709737

namespace A129597

/-- `A040000(n)*A342768(n+1)` -/
def P9359152746001709737.Spec : Prop :=
  ∀ n, P9359152746001709737.a n = A129597 (n + 1)

end A129597

/-! ## A129597.P13922986950696374753

`(A065475(n+1)+n)*A052126(n+1)`
-/

namespace A129597.P13922986950696374753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A065475 (n + 1) + (n : ℤ)) * A052126 (n + 1)

end

end A129597.P13922986950696374753

namespace A129597

/-- `(A065475(n+1)+n)*A052126(n+1)` -/
def P13922986950696374753.Spec : Prop :=
  ∀ n, P13922986950696374753.a n = A129597 (n + 1)

end A129597

/-! ## A129597.P11392213563243897947

`A000005(A027746(n+1))*A342768(n+1)`
-/

namespace A129597.P11392213563243897947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A027746 (n + 1)).toNat * A342768 (n + 1)

end

end A129597.P11392213563243897947

namespace A129597

/-- `A000005(A027746(n+1))*A342768(n+1)` -/
def P11392213563243897947.Spec : Prop :=
  ∀ n, P11392213563243897947.a n = A129597 (n + 1)

end A129597

/-! ## A129597.P6407891534238275696

`A061142(A006530(n+1))*A342768(n+1)`
-/

namespace A129597.P6407891534238275696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (A006530 (n + 1)).toNat * A342768 (n + 1)

end

end A129597.P6407891534238275696

namespace A129597

/-- `A061142(A006530(n+1))*A342768(n+1)` -/
def P6407891534238275696.Spec : Prop :=
  ∀ n, P6407891534238275696.a n = A129597 (n + 1)

end A129597

/-! ## A129597.P853142937509818594

`A020639(A003958(2*n+1))*A342768(n+1)`
-/

namespace A129597.P853142937509818594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A003958 (2 * n + 1)).toNat * A342768 (n + 1)

end

end A129597.P853142937509818594

namespace A129597

/-- `A020639(A003958(2*n+1))*A342768(n+1)` -/
def P853142937509818594.Spec : Prop :=
  ∀ n, P853142937509818594.a n = A129597 (n + 1)

end A129597

/-! ## A129597.P17746481835816221712

`A000005(A008578(n+1))*A342768(n+1)`
-/

namespace A129597.P17746481835816221712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A008578 (n + 1)).toNat * A342768 (n + 1)

end

end A129597.P17746481835816221712

namespace A129597

/-- `A000005(A008578(n+1))*A342768(n+1)` -/
def P17746481835816221712.Spec : Prop :=
  ∀ n, P17746481835816221712.a n = A129597 (n + 1)

end A129597

/-! ## A129597.P17748071061985391189

`A342768(2*(n+1))/2`
-/

namespace A129597.P17748071061985391189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A342768 (2 * (n + 1)) : ℚ) / 2

end

end A129597.P17748071061985391189

namespace A129597

/-- `A342768(2*(n+1))/2` -/
def P17748071061985391189.Spec : Prop :=
  ∀ n, P17748071061985391189.a n = (A129597 (n + 1) : ℚ)

end A129597

/-! ## A129597.P14011961561812979768

`(1+n)*A052126(2*(n+1))`
-/

namespace A129597.P14011961561812979768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A052126 (2 * (n + 1))

end

end A129597.P14011961561812979768

namespace A129597

/-- `(1+n)*A052126(2*(n+1))` -/
def P14011961561812979768.Spec : Prop :=
  ∀ n, P14011961561812979768.a n = A129597 (n + 1)

end A129597

/-! ## A129597.P5462477428548363356

`(n+1)*A130065(2*(n+1))/2`
-/

namespace A129597.P5462477428548363356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A130065 (2 * (n + 1)) : ℚ) / 2

end

end A129597.P5462477428548363356

namespace A129597

/-- `(n+1)*A130065(2*(n+1))/2` -/
def P5462477428548363356.Spec : Prop :=
  ∀ n, P5462477428548363356.a n = (A129597 (n + 1) : ℚ)

end A129597

/-! ## A129597.P14235770969509806840

`(2*(n+1))²/A066048(2*(n+1))`
-/

namespace A129597.P14235770969509806840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1)) ^ 2 : ℚ) / (A066048 (2 * (n + 1)) : ℚ)

end

end A129597.P14235770969509806840

namespace A129597

/-- `(2*(n+1))²/A066048(2*(n+1))` -/
def P14235770969509806840.Spec : Prop :=
  ∀ n, P14235770969509806840.a n = (A129597 (n + 1) : ℚ)

end A129597

/-! ## A129597.P14724728118735528104

`A133092(2*(n+1))/(2*A006530(2*(n+1)))`
-/

namespace A129597.P14724728118735528104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133092 (2 * (n + 1)) : ℚ) / (2 * A006530 (2 * (n + 1)) : ℚ)

end

end A129597.P14724728118735528104

namespace A129597

/-- `A133092(2*(n+1))/(2*A006530(2*(n+1)))` -/
def P14724728118735528104.Spec : Prop :=
  ∀ n, P14724728118735528104.a n = (A129597 (n + 1) : ℚ)

end A129597

/-! ## A129597.P1659343274188596299

`fo[A346704(n+1)-1]+1`
-/

namespace A129597.P1659343274188596299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346704 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A129597.P1659343274188596299

namespace A129597

/-- `fo[A346704(n+1)-1]+1` -/
def P1659343274188596299.Spec : Prop :=
  ∀ n, (P1659343274188596299.a n : ℤ) = A129597 (n + 1)

end A129597

/-!
# A129598: a(n) = n * A111089(n).

The programs for A129598, the canonical program `A129598.P298873109801223629` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129598 has offset 1).

The definition of A129598 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A111089, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A129598.P298873109801223629

`(n+1)*A111089(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A129598

/-- `(n+1)*A111089(n+1)` -/
def P298873109801223629.Spec : Prop :=
  ∀ n, P298873109801223629.a n = A129598 (n + 1)

theorem P298873109801223629.correct : P298873109801223629.Spec := by
  intro n
  simp only [A129598, Nat.add_sub_cancel]

end A129598

/-! ## A129598.P5546550562664892485

`(1+n)*(A070777(1+n)+1)`
-/

namespace A129598.P5546550562664892485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (A070777 (1 + n) + 1)

end

end A129598.P5546550562664892485

namespace A129598

/-- `(1+n)*(A070777(1+n)+1)` -/
def P5546550562664892485.Spec : Prop :=
  ∀ n, P5546550562664892485.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P1271823091254257762

`(1+n)*A006530(2*(1+n))`
-/

namespace A129598.P1271823091254257762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A006530 (2 * (1 + n))

end

end A129598.P1271823091254257762

namespace A129598

/-- `(1+n)*A006530(2*(1+n))` -/
def P1271823091254257762.Spec : Prop :=
  ∀ n, P1271823091254257762.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P9583918060611925808

`(n+1)*A139171(∏{p}[n+1, #])`
-/

namespace A129598.P9583918060611925808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A139171 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A129598.P9583918060611925808

namespace A129598

/-- `(n+1)*A139171(∏{p}[n+1, #])` -/
def P9583918060611925808.Spec : Prop :=
  ∀ n, P9583918060611925808.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P5840592701542254590

`A253560(n+1)+A000007(n)`
-/

namespace A129598.P5840592701542254590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253560 (n + 1) + A000007 n

end

end A129598.P5840592701542254590

namespace A129598

/-- `A253560(n+1)+A000007(n)` -/
def P5840592701542254590.Spec : Prop :=
  ∀ n, P5840592701542254590.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P5240174642350690866

`A054977(n)*A253560(n+1)`
-/

namespace A129598.P5240174642350690866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A253560 (n + 1)

end

end A129598.P5240174642350690866

namespace A129598

/-- `A054977(n)*A253560(n+1)` -/
def P5240174642350690866.Spec : Prop :=
  ∀ n, P5240174642350690866.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P16645327504229358871

`(n+1)*A007918(A006530(n+1))`
-/

namespace A129598.P16645327504229358871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A007918 (A006530 (n + 1)).toNat

end

end A129598.P16645327504229358871

namespace A129598

/-- `(n+1)*A007918(A006530(n+1))` -/
def P16645327504229358871.Spec : Prop :=
  ∀ n, P16645327504229358871.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P332696895171358883

`(n+1)*A117366(A064989(n+1))`
-/

namespace A129598.P332696895171358883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A117366 (A064989 (n + 1)).toNat

end

end A129598.P332696895171358883

namespace A129598

/-- `(n+1)*A117366(A064989(n+1))` -/
def P332696895171358883.Spec : Prop :=
  ∀ n, P332696895171358883.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P16209056162199803731

`(n+1)*A117366(A117364(n+1))`
-/

namespace A129598.P16209056162199803731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A117366 (A117364 (n + 1)).toNat

end

end A129598.P16209056162199803731

namespace A129598

/-- `(n+1)*A117366(A117364(n+1))` -/
def P16209056162199803731.Spec : Prop :=
  ∀ n, P16209056162199803731.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P9656197884466082095

`lcm(A111089(n+1), A253560(n+1))`
-/

namespace A129598.P9656197884466082095
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A111089 (n + 1)) (A253560 (n + 1))

end

end A129598.P9656197884466082095

namespace A129598

/-- `lcm(A111089(n+1), A253560(n+1))` -/
def P9656197884466082095.Spec : Prop :=
  ∀ n, (P9656197884466082095.a n : ℤ) = A129598 (n + 1)

end A129598

/-! ## A129598.P1359451263807647380

`max(A102750(n+1), A253560(n+1))`
-/

namespace A129598.P1359451263807647380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A102750 (n + 1)) (A253560 (n + 1))

end

end A129598.P1359451263807647380

namespace A129598

/-- `max(A102750(n+1), A253560(n+1))` -/
def P1359451263807647380.Spec : Prop :=
  ∀ n, P1359451263807647380.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P11490715712058608497

`A000040(A061395(2*(n+1)))*(n+1)`
-/

namespace A129598.P11490715712058608497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A061395 (2 * (n + 1))).toNat * (n + 1 : ℤ)

end

end A129598.P11490715712058608497

namespace A129598

/-- `A000040(A061395(2*(n+1)))*(n+1)` -/
def P11490715712058608497.Spec : Prop :=
  ∀ n, P11490715712058608497.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P3776327983744128126

`A006530(n+2+n)+lcm(n, A006530(n+1))`
-/

namespace A129598.P3776327983744128126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2 + n) + (Int.lcm (n : ℤ) (A006530 (n + 1)) : ℤ)

end

end A129598.P3776327983744128126

namespace A129598

/-- `A006530(n+2+n)+lcm(n, A006530(n+1))` -/
def P3776327983744128126.Spec : Prop :=
  ∀ n, P3776327983744128126.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P2955107634942299699

`A253560(n+1)+A070536(A053585(n+1))`
-/

namespace A129598.P2955107634942299699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253560 (n + 1) + A070536 (A053585 (n + 1)).toNat

end

end A129598.P2955107634942299699

namespace A129598

/-- `A253560(n+1)+A070536(A053585(n+1))` -/
def P2955107634942299699.Spec : Prop :=
  ∀ n, P2955107634942299699.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P5396735107296041819

`A253560(n+1)+A070536(A346088(n+1))`
-/

namespace A129598.P5396735107296041819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253560 (n + 1) + A070536 (A346088 (n + 1)).toNat

end

end A129598.P5396735107296041819

namespace A129598

/-- `A253560(n+1)+A070536(A346088(n+1))` -/
def P5396735107296041819.Spec : Prop :=
  ∀ n, P5396735107296041819.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P12357099995903353369

`A070536(A053585(n+1))+(n+1)²/A052126(n+1)`
-/

namespace A129598.P12357099995903353369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070536 (A053585 (n + 1)).toNat : ℚ) + ((n + 1) ^ 2 : ℚ) / (A052126 (n + 1) : ℚ)

end

end A129598.P12357099995903353369

namespace A129598

/-- `A070536(A053585(n+1))+(n+1)²/A052126(n+1)` -/
def P12357099995903353369.Spec : Prop :=
  ∀ n, P12357099995903353369.a n = (A129598 (n + 1) : ℚ)

end A129598

/-! ## A129598.P10042081161230089363

`A318886(A346088((∏{p}[n+1, #]-1)%(n+1)+1))+A253560(n+1)`
-/

namespace A129598.P10042081161230089363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318886 (A346088 (Int.tmod (((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) - 1) (n + 1 : ℤ) + 1).toNat).toNat + A253560 (n + 1)

end

end A129598.P10042081161230089363

namespace A129598

/-- `A318886(A346088((∏{p}[n+1, #]-1)%(n+1)+1))+A253560(n+1)` -/
def P10042081161230089363.Spec : Prop :=
  ∀ n, P10042081161230089363.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P8053541547357985699

`A070536(A053585(n+1))+(n+1)*A008578(A061395(n+1)+1)`
-/

namespace A129598.P8053541547357985699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070536 (A053585 (n + 1)).toNat + (n + 1 : ℤ) * A008578 (A061395 (n + 1) + 1).toNat

end

end A129598.P8053541547357985699

namespace A129598

/-- `A070536(A053585(n+1))+(n+1)*A008578(A061395(n+1)+1)` -/
def P8053541547357985699.Spec : Prop :=
  ∀ n, P8053541547357985699.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P7520767745081804243

`A070536(A053585(n+1))+(n+1)*(A318884(n+1)-A318886(n+1))`
-/

namespace A129598.P7520767745081804243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070536 (A053585 (n + 1)).toNat + (n + 1 : ℤ) * (A318884 (n + 1) - A318886 (n + 1))

end

end A129598.P7520767745081804243

namespace A129598

/-- `A070536(A053585(n+1))+(n+1)*(A318884(n+1)-A318886(n+1))` -/
def P7520767745081804243.Spec : Prop :=
  ∀ n, P7520767745081804243.a n = A129598 (n + 1)

end A129598

/-! ## A129598.P8381670031667649791

`A130064(2*(n+1))`
-/

namespace A129598.P8381670031667649791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130064 (2 * (n + 1))

end

end A129598.P8381670031667649791

namespace A129598

/-- `A130064(2*(n+1))` -/
def P8381670031667649791.Spec : Prop :=
  ∀ n, P8381670031667649791.a n = A129598 (n + 1)

end A129598

/-!
# A129599: Prime-factorization encoded partition code for the Łukasiewicz-word, variant of A129593.

The programs for A129599, there is no canonical definition to state claims against.
-/

/-! ## A129599.P1832036937277878614

`∏{d}[n, A006530(#*(n+3)!)]`
-/

namespace A129599.P1832036937277878614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A006530 (d * Nat.factorial (n + 3))

end

end A129599.P1832036937277878614

