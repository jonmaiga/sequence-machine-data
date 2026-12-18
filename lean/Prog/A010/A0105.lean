import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C011
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C024
import Seq.B000.C031
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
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
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C002
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C003
import Seq.Opaque.C005
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A010503: Decimal expansion of 1/sqrt(2).

The programs for A010503, there is no canonical definition to state claims against.
-/

/-! ## A010503.P16474239392804937357

`9-A268682(n)`
-/

namespace A010503.P16474239392804937357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A268682 n

end

end A010503.P16474239392804937357

/-! ## A010503.P1580209646096120421

`A174968(abs(1-n)+2)`
-/

namespace A010503.P1580209646096120421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174968 ((|1 - (n : ℤ)| + 2).toNat + 1)

end

end A010503.P1580209646096120421

/-! ## A010503.P6594831662658605471

`A174968(n+1)+A020761(n)`
-/

namespace A010503.P6594831662658605471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174968 (n + 1 + 1) + A020761 n

end

end A010503.P6594831662658605471

/-! ## A010503.P2786701400808740704

`9-(A157215(n+1)+A000038(n))`
-/

namespace A010503.P2786701400808740704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - (A157215 (n + 1 + 2) + A000038 n)

end

end A010503.P2786701400808740704

/-!
# A010527: Decimal expansion of sqrt(3)/2.

The programs for A010527, there is no canonical definition to state claims against.
-/

/-! ## A010527.P1402590532327267335

`9-A375069(n)`
-/

namespace A010527.P1402590532327267335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A375069 n

end

end A010527.P1402590532327267335

/-! ## A010527.P470099911585353643

`A375193(n+1)`
-/

namespace A010527.P470099911585353643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375193 (n + 1 + 1)

end

end A010527.P470099911585353643

/-!
# A010532: Decimal expansion of square root of 80.

The programs for A010532, there is no canonical definition to state claims against.
-/

/-! ## A010532.P7292637275373109291

`9-A393801(n)`
-/

namespace A010532.P7292637275373109291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A393801 n

end

end A010532.P7292637275373109291

/-!
# A010547: Decimal expansion of square root of 96.

The programs for A010547, there is no canonical definition to state claims against.
-/

/-! ## A010547.P5796063888055910534

`A177705(A000038(n)+1+n)`
-/

namespace A010547.P5796063888055910534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177705 ((A000038 n + 1 + (n : ℤ)).toNat + 1)

end

end A010547.P5796063888055910534

/-!
# A010551: Multiply successively by 1,1,2,2,3,3,4,4,..., n >= 1, a(0) = 1.

The programs for A010551, the canonical program `A010551.P12648470647083764591` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010551 has offset 0).

The definition of A010551 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010551.P12648470647083764591

`floor(n/2)!*floor((n+1)/2)!`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010551

/-- `floor(n/2)!*floor((n+1)/2)!` -/
def P12648470647083764591.Spec : Prop :=
  ∀ n, (P12648470647083764591.a n : ℤ) = A010551 n

theorem P12648470647083764591.correct : P12648470647083764591.Spec := by
  intro n
  simp only [A010551]

end A010551

/-! ## A010551.P11158714088432429915

`n!/C(n, floor(n/2))`
-/

namespace A010551.P11158714088432429915
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (Nat.choose n ⌊(n : ℚ) / 2⌋.toNat : ℚ)

end

end A010551.P11158714088432429915

namespace A010551

/-- `n!/C(n, floor(n/2))` -/
def P11158714088432429915.Spec : Prop :=
  ∀ n, P11158714088432429915.a n = (A010551 n : ℚ)

end A010551

/-! ## A010551.P15775561294221947849

`a(n-1)*(a(n-2)+a(n-3))/a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A010551.P15775561294221947849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 1) * (a (n - 2) + a (n - 3)) / a (n - 3)

end

end A010551.P15775561294221947849

namespace A010551

/-- `a(n-1)*(a(n-2)+a(n-3))/a(n-3)` -/
def P15775561294221947849.Spec : Prop :=
  ∀ n, P15775561294221947849.a n = (A010551 n : ℚ)

end A010551

/-! ## A010551.P16283027714222254550

`∏[round(cosh(log(acot(n))))]`
-/

namespace A010551.P16283027714222254550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log (SequenceMachineLib.acot (n : ℝ))))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010551.P16283027714222254550

namespace A010551

/-- `∏[round(cosh(log(acot(n))))]` -/
def P16283027714222254550.Spec : Prop :=
  ∀ n, P16283027714222254550.a n = A010551 n

end A010551

/-! ## A010551.P10475488827242516169

`∏[floor(cosh(log(n+1)))]`
-/

namespace A010551.P10475488827242516169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (Real.log (n + 1 : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010551.P10475488827242516169

namespace A010551

/-- `∏[floor(cosh(log(n+1)))]` -/
def P10475488827242516169.Spec : Prop :=
  ∀ n, P10475488827242516169.a n = A010551 n

end A010551

/-! ## A010551.P9374211029750505129

`∏[fp[log(ceil(exp(n)²))]]`
-/

namespace A010551.P9374211029750505129
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (⌈Real.exp (n : ℝ) ^ 2⌉ : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010551.P9374211029750505129

namespace A010551

/-- `∏[fp[log(ceil(exp(n)²))]]` -/
def P9374211029750505129.Spec : Prop :=
  ∀ n, (P9374211029750505129.a n : ℤ) = A010551 n

end A010551

/-! ## A010551.P15361804087639551425

`∏[round(1/acot(n/2))]`
-/

namespace A010551.P15361804087639551425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot ((n : ℚ) / 2 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010551.P15361804087639551425

namespace A010551

/-- `∏[round(1/acot(n/2))]` -/
def P15361804087639551425.Spec : Prop :=
  ∀ n, P15361804087639551425.a n = A010551 n

end A010551

/-! ## A010551.P18056124859072822833

`∏[n-a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A010551.P18056124859072822833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  (n : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010551.P18056124859072822833

namespace A010551

/-- `∏[n-a(n-1)]` -/
def P18056124859072822833.Spec : Prop :=
  ∀ n, P18056124859072822833.a n = A010551 n

end A010551

/-! ## A010551.P7312531670580117699

`∏[n-round((n-1)/2)]`
-/

namespace A010551.P7312531670580117699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) / 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010551.P7312531670580117699

namespace A010551

/-- `∏[n-round((n-1)/2)]` -/
def P7312531670580117699.Spec : Prop :=
  ∀ n, P7312531670580117699.a n = A010551 n

end A010551

/-! ## A010551.P11447755023124791334

`a(n-1)*ceil(n/2)` with `a(0)=1`
-/

namespace A010551.P11447755023124791334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * ⌈(n : ℚ) / 2⌉

end

end A010551.P11447755023124791334

namespace A010551

/-- `a(n-1)*ceil(n/2)` -/
def P11447755023124791334.Spec : Prop :=
  ∀ n, P11447755023124791334.a n = A010551 n

end A010551

/-!
# A010552: Multiply successively by 1 (once), 2 (twice), 3 (thrice), etc.

The programs for A010552, the canonical program `A010552.P6574515605083764491` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010552 has offset 0).

The definition of A010552 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010552.P6574515605083764491

`a(n-1)*floor(sqrt(2*n)+1/2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010552

/-- `a(n-1)*floor(sqrt(2*n)+1/2)` -/
def P6574515605083764491.Spec : Prop :=
  ∀ n, P6574515605083764491.a n = A010552 n

theorem P6574515605083764491.correct : P6574515605083764491.Spec := by
  intro n
  simp only [A010552]

end A010552

/-! ## A010552.P168653328287451110

`∏[∑[abs(T(n-1,k))]]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A010552.P168653328287451110
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010552.P168653328287451110

namespace A010552

/-- `∏[∑[abs(T(n-1,k))]]` -/
def P168653328287451110.Spec : Prop :=
  ∀ n, (P168653328287451110.a n : ℤ) = A010552 n

end A010552

/-! ## A010552.P5820745069173322987

`∏[∑[sqrt(T(n-1,k))]]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A010552.P5820745069173322987
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  Real.sqrt (SequenceMachineLib.triUp f2 n)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010552.P5820745069173322987

namespace A010552

/-- `∏[∑[sqrt(T(n-1,k))]]` -/
def P5820745069173322987.Spec : Prop :=
  ∀ n, P5820745069173322987.a n = (A010552 n : ℝ)

end A010552

/-! ## A010552.P1257389662145440174

`∏[∑[char[∑[char[1]+n]]]]`
-/

namespace A010552.P1257389662145440174
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f5 j = n then 1 else 0) + n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010552.P1257389662145440174

namespace A010552

/-- `∏[∑[char[∑[char[1]+n]]]]` -/
def P1257389662145440174.Spec : Prop :=
  ∀ n, (P1257389662145440174.a n : ℤ) = A010552 n

end A010552

/-! ## A010552.P12436061213428986607

`round(sqrt(2*n))*a(n-1)` with `a(0)=1`
-/

namespace A010552.P12436061213428986607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) * a (n - 1)

end

end A010552.P12436061213428986607

namespace A010552

/-- `round(sqrt(2*n))*a(n-1)` -/
def P12436061213428986607.Spec : Prop :=
  ∀ n, P12436061213428986607.a n = A010552 n

end A010552

/-! ## A010552.P14405405724394822982

`a(n-1)*fp[∑[n]+1]` with `a(0)=1`
-/

namespace A010552.P14405405724394822982
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A010552.P14405405724394822982

namespace A010552

/-- `a(n-1)*fp[∑[n]+1]` -/
def P14405405724394822982.Spec : Prop :=
  ∀ n, (P14405405724394822982.a n : ℤ) = A010552 n

end A010552

/-! ## A010552.P8271867842898469775

`T(n,k-1)+row(n)*a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A010552.P8271867842898469775
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triLeft a n + SequenceMachineLib.triRow n * a (n - 1)

end

end A010552.P8271867842898469775

namespace A010552

/-- `T(n,k-1)+row(n)*a(n-1)` -/
def P8271867842898469775.Spec : Prop :=
  ∀ n, (P8271867842898469775.a n : ℤ) = A010552 n

end A010552

/-! ## A010552.P6827171886391398960

`a(n-1)*row(n+row(n))` with `a(0)=1`
-/

namespace A010552.P6827171886391398960
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * SequenceMachineLib.triRow (n + SequenceMachineLib.triRow n)

end

end A010552.P6827171886391398960

namespace A010552

/-- `a(n-1)*row(n+row(n))` -/
def P6827171886391398960.Spec : Prop :=
  ∀ n, (P6827171886391398960.a n : ℤ) = A010552 n

end A010552

/-! ## A010552.P2957551368247518545

`abs(∏[a(n-a(n-1))+1])` with `a(0)=1, a(1)=1`
-/

namespace A010552.P2957551368247518545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - f1 (n - 1)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010552.P2957551368247518545

namespace A010552

/-- `abs(∏[a(n-a(n-1))+1])` -/
def P2957551368247518545.Spec : Prop :=
  ∀ n, (P2957551368247518545.a n : ℤ) = A010552 n

end A010552

/-! ## A010552.P17550118065868153693

`floor(∏[a(n-a(n-1))+1])` with `a(0)=1, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A010552.P17550118065868153693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - f1 (n - 1)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010552.P17550118065868153693

namespace A010552

/-- `floor(∏[a(n-a(n-1))+1])` -/
def P17550118065868153693.Spec : Prop :=
  ∀ n, (P17550118065868153693.a n : ℤ) = A010552 n

end A010552

/-! ## A010552.P8911554030857022165

`ceil(∏[a(n-a(n-1))+1])` with `a(0)=1, a(1)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A010552.P8911554030857022165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - f1 (n - 1)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A010552.P8911554030857022165

namespace A010552

/-- `ceil(∏[a(n-a(n-1))+1])` -/
def P8911554030857022165.Spec : Prop :=
  ∀ n, (P8911554030857022165.a n : ℤ) = A010552 n

end A010552

/-! ## A010552.P7093302223672131703

`floor((comp[∑[n+1]]-n)*a(n-1))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A010552.P7093302223672131703
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) * a (n - 1)

end

end A010552.P7093302223672131703

namespace A010552

/-- `floor((comp[∑[n+1]]-n)*a(n-1))` -/
def P7093302223672131703.Spec : Prop :=
  ∀ n, P7093302223672131703.a n = A010552 n

end A010552

/-! ## A010552.P555135625634485580

`round((comp[∑[n+1]]-n)*a(n-1))` with `a(0)=1`

`round` is left out, it is the identity on integers.
-/

namespace A010552.P555135625634485580
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) * a (n - 1)

end

end A010552.P555135625634485580

namespace A010552

/-- `round((comp[∑[n+1]]-n)*a(n-1))` -/
def P555135625634485580.Spec : Prop :=
  ∀ n, P555135625634485580.a n = A010552 n

end A010552

/-! ## A010552.P4542625118238399229

`a(n-1)*∑[char[a(n-1)+n]]` with `a(0)=1`
-/

namespace A010552.P4542625118238399229
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A010552.P4542625118238399229

namespace A010552

/-- `a(n-1)*∑[char[a(n-1)+n]]` -/
def P4542625118238399229.Spec : Prop :=
  ∀ n, (P4542625118238399229.a n : ℤ) = A010552 n

end A010552

/-! ## A010552.P1151507304921229499

`abs(∏[-A107436(n+1)])`
-/

namespace A010552.P1151507304921229499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A107436 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A010552.P1151507304921229499

namespace A010552

/-- `abs(∏[-A107436(n+1)])` -/
def P1151507304921229499.Spec : Prop :=
  ∀ n, P1151507304921229499.a n = A010552 n

end A010552

/-! ## A010552.P10316384976806863806

`∏[fp[∑[n]]]/fp[∑[n]]`
-/

namespace A010552.P10316384976806863806
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (SequenceMachineLib.nth (fun j => n < f4 j) 0 : ℚ)

end

end A010552.P10316384976806863806

namespace A010552

/-- `∏[fp[∑[n]]]/fp[∑[n]]` -/
def P10316384976806863806.Spec : Prop :=
  ∀ n, P10316384976806863806.a n = (A010552 n : ℚ)

end A010552

/-! ## A010552.P16132176483473599325

`∏[A002024(n+1)]/A002024(n+1)`
-/

namespace A010552.P16132176483473599325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A002024 (n + 1) : ℚ)

end

end A010552.P16132176483473599325

namespace A010552

/-- `∏[A002024(n+1)]/A002024(n+1)` -/
def P16132176483473599325.Spec : Prop :=
  ∀ n, P16132176483473599325.a n = (A010552 n : ℚ)

end A010552

/-! ## A010552.P14565374363457495086

`∏[A123578(n+1)]/A123578(n+1)`
-/

namespace A010552.P14565374363457495086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A123578 (n + 1) : ℚ)

end

end A010552.P14565374363457495086

namespace A010552

/-- `∏[A123578(n+1)]/A123578(n+1)` -/
def P14565374363457495086.Spec : Prop :=
  ∀ n, P14565374363457495086.a n = (A010552 n : ℚ)

end A010552

/-! ## A010552.P11476015827577644639

`∏[A107436(n+2)]/A107436(n+2)`
-/

namespace A010552.P11476015827577644639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107436 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A107436 (n + 2) : ℚ)

end

end A010552.P11476015827577644639

namespace A010552

/-- `∏[A107436(n+2)]/A107436(n+2)` -/
def P11476015827577644639.Spec : Prop :=
  ∀ n, P11476015827577644639.a n = (A010552 n : ℚ)

end A010552

/-!
# A010553: a(n) = tau(tau(n)).

The programs for A010553, the canonical program `A010553.P11932377395426747626` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010553 has offset 1).

The definition of A010553 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000005(A000005(n+1))` (program `A010553.P11932377395426747626`, by `A010553.P11932377395426747626.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A010553.P11932377395426747626

`A000005(A000005(n+1))`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A010553

/-- `A000005(A000005(n+1))` -/
def P11932377395426747626.Spec : Prop :=
  ∀ n, P11932377395426747626.a n = A010553 (n + 1)

theorem P11932377395426747626.correct : P11932377395426747626.Spec := by
  intro n
  simp only [A010553, Nat.add_sub_cancel]

end A010553

/-! ## A010553.P14677816599501933545

`∏{e}[∏{e}[1+n, #+1], #+1]`
-/

namespace A010553.P14677816599501933545
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)

end

end A010553.P14677816599501933545

namespace A010553

/-- `∏{e}[∏{e}[1+n, #+1], #+1]` -/
def P14677816599501933545.Spec : Prop :=
  ∀ n, (P14677816599501933545.a n : ℤ) = A010553 (n + 1)

end A010553

/-! ## A010553.P14707820583722126089

`∑{d}[∑{d}[n+1, C(#, #)], C(#, #)]`
-/

namespace A010553.P14707820583722126089
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Nat.choose d d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.choose d d

end

end A010553.P14707820583722126089

namespace A010553

/-- `∑{d}[∑{d}[n+1, C(#, #)], C(#, #)]` -/
def P14707820583722126089.Spec : Prop :=
  ∀ n, (P14707820583722126089.a n : ℤ) = A010553 (n + 1)

end A010553

/-! ## A010553.P16775353100790093071

`∑{d}[∑{d}[n+1, ceil(1/#)], ceil(1/#)]`
-/

namespace A010553.P16775353100790093071
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), ⌈1 / (d : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, ⌈1 / (d : ℚ)⌉

end

end A010553.P16775353100790093071

namespace A010553

/-- `∑{d}[∑{d}[n+1, ceil(1/#)], ceil(1/#)]` -/
def P16775353100790093071.Spec : Prop :=
  ∀ n, P16775353100790093071.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P18049326486422685177

`∑[A111407(n)]`
-/

namespace A010553.P18049326486422685177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111407 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010553.P18049326486422685177

namespace A010553

/-- `∑[A111407(n)]` -/
def P18049326486422685177.Spec : Prop :=
  ∀ n, P18049326486422685177.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P13503720087264679488

`∏{e}[Δ[A054519(n)], #+1]`
-/

namespace A010553.P13503720087264679488
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A010553.P13503720087264679488

namespace A010553

/-- `∏{e}[Δ[A054519(n)], #+1]` -/
def P13503720087264679488.Spec : Prop :=
  ∀ n, (P13503720087264679488.a n : ℤ) = A010553 (n + 1)

end A010553

/-! ## A010553.P5733714597189879170

`A000005(∏{e}[1+n, #+1])`
-/

namespace A010553.P5733714597189879170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))

end

end A010553.P5733714597189879170

namespace A010553

/-- `A000005(∏{e}[1+n, #+1])` -/
def P5733714597189879170.Spec : Prop :=
  ∀ n, P5733714597189879170.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P14544769253483863238

`A179941(∏{e}[n+1, #+1])`
-/

namespace A010553.P14544769253483863238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179941 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))

end

end A010553.P14544769253483863238

namespace A010553

/-- `A179941(∏{e}[n+1, #+1])` -/
def P14544769253483863238.Spec : Prop :=
  ∀ n, P14544769253483863238.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P9260070858661096592

`∏{e}[A329484(n+1), #+1]`
-/

namespace A010553.P9260070858661096592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329484 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A010553.P9260070858661096592

namespace A010553

/-- `∏{e}[A329484(n+1), #+1]` -/
def P9260070858661096592.Spec : Prop :=
  ∀ n, (P9260070858661096592.a n : ℤ) = A010553 (n + 1)

end A010553

/-! ## A010553.P1739571321433071971

`A322483(∏{e}[n+1, #+1]²)`
-/

namespace A010553.P1739571321433071971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322483 ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) ^ 2)

end

end A010553.P1739571321433071971

namespace A010553

/-- `A322483(∏{e}[n+1, #+1]²)` -/
def P1739571321433071971.Spec : Prop :=
  ∀ n, P1739571321433071971.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P15065558125557854776

`A032741(∏{e}[n+1, #+1])+1`
-/

namespace A010553.P15065558125557854776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) + 1

end

end A010553.P15065558125557854776

namespace A010553

/-- `A032741(∏{e}[n+1, #+1])+1` -/
def P15065558125557854776.Spec : Prop :=
  ∀ n, P15065558125557854776.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P16871905654403798778

`∑{d}[∏{e}[n+1, #+1], A057427(#)]`
-/

namespace A010553.P16871905654403798778
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A057427 d

end

end A010553.P16871905654403798778

namespace A010553

/-- `∑{d}[∏{e}[n+1, #+1], A057427(#)]` -/
def P16871905654403798778.Spec : Prop :=
  ∀ n, P16871905654403798778.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P14541762134602505379

`A046951(A035116(n+1))`
-/

namespace A010553.P14541762134602505379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A035116 (n + 1)).toNat

end

end A010553.P14541762134602505379

namespace A010553

/-- `A046951(A035116(n+1))` -/
def P14541762134602505379.Spec : Prop :=
  ∀ n, P14541762134602505379.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P13178364013131810377

`A069157(A062011(n+1))`
-/

namespace A010553.P13178364013131810377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069157 (A062011 (n + 1)).toNat

end

end A010553.P13178364013131810377

namespace A010553

/-- `A069157(A062011(n+1))` -/
def P13178364013131810377.Spec : Prop :=
  ∀ n, P13178364013131810377.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P7620033542220800069

`A109974(A066446(n+1))`
-/

namespace A010553.P7620033542220800069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109974 (A066446 (n + 1)).toNat

end

end A010553.P7620033542220800069

namespace A010553

/-- `A109974(A066446(n+1))` -/
def P7620033542220800069.Spec : Prop :=
  ∀ n, P7620033542220800069.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P12430433383040352923

`A051194(A184389(n+1))`
-/

namespace A010553.P12430433383040352923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051194 (A184389 (n + 1)).toNat

end

end A010553.P12430433383040352923

namespace A010553

/-- `A051194(A184389(n+1))` -/
def P12430433383040352923.Spec : Prop :=
  ∀ n, P12430433383040352923.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P11667088646192657245

`A112329(A145154(n+1))`
-/

namespace A010553.P11667088646192657245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112329 (A145154 (n + 1)).toNat

end

end A010553.P11667088646192657245

namespace A010553

/-- `A112329(A145154(n+1))` -/
def P11667088646192657245.Spec : Prop :=
  ∀ n, P11667088646192657245.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P8159311811884128582

`A130210(2*A035116(n+1))`
-/

namespace A010553.P8159311811884128582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130210 (2 * A035116 (n + 1)).toNat

end

end A010553.P8159311811884128582

namespace A010553

/-- `A130210(2*A035116(n+1))` -/
def P8159311811884128582.Spec : Prop :=
  ∀ n, P8159311811884128582.a n = A010553 (n + 1)

end A010553

/-! ## A010553.P12025519109641820376

`A193348(n+1)+A193347(n+1)`
-/

namespace A010553.P12025519109641820376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193348 (n + 1) + A193347 (n + 1)

end

end A010553.P12025519109641820376

namespace A010553

/-- `A193348(n+1)+A193347(n+1)` -/
def P12025519109641820376.Spec : Prop :=
  ∀ n, P12025519109641820376.a n = A010553 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12025519109641820376.correct : P12025519109641820376.Spec := by
  intro n
  simp only [A010553, Nat.add_sub_cancel, A010553.P12025519109641820376.a, A010553.P11932377395426747626.a, A000005, A000005.P16091521709108585461.a, A193347, A193347.P15363500856293231746.a, A193348, A193348.P8532159811995287053.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A010553

/-! ## A010553.P18290651315074299862

`runs[fp[A139130(n+1)]]`
-/

namespace A010553.P18290651315074299862
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139130 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A010553.P18290651315074299862

namespace A010553

/-- `runs[fp[A139130(n+1)]]` -/
def P18290651315074299862.Spec : Prop :=
  ∀ n, (P18290651315074299862.a n : ℤ) = A010553 (n + 1)

end A010553

/-!
# A010554: a(n) = phi(phi(n)), where phi is the Euler totient function.

The programs for A010554, the canonical program `A010554.P11993721654035451912` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010554 has offset 1).

The definition of A010554 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(A000010(n+1))` (program `A010554.P11993721654035451912`, by `A010554.P11993721654035451912.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A010554.P11993721654035451912

`A000010(A000010(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A010554

/-- `A000010(A000010(n+1))` -/
def P11993721654035451912.Spec : Prop :=
  ∀ n, P11993721654035451912.a n = A010554 (n + 1)

theorem P11993721654035451912.correct : P11993721654035451912.Spec := by
  intro n
  simp only [A010554, Nat.add_sub_cancel]

end A010554

/-! ## A010554.P14526308088592919646

`∑[A111409(n)]`
-/

namespace A010554.P14526308088592919646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111409 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010554.P14526308088592919646

namespace A010554

/-- `∑[A111409(n)]` -/
def P14526308088592919646.Spec : Prop :=
  ∀ n, P14526308088592919646.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P3602276085800015346

`n-A219029(1+n)`
-/

namespace A010554.P3602276085800015346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A219029 (1 + n)

end

end A010554.P3602276085800015346

namespace A010554

/-- `n-A219029(1+n)` -/
def P3602276085800015346.Spec : Prop :=
  ∀ n, P3602276085800015346.a n = A010554 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3602276085800015346.correct : P3602276085800015346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010554] [A010554.P3602276085800015346.a, A010554.P11993721654035451912.a] [A000010, A000010.P4673923239450215316.a, A219029, A219029.P12345475859855343114.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A010554

/-! ## A010554.P15633023251372180193

`A000010((n+1)/∏{p}[n+1, #]*∏{p}[1+n, #-1])`
-/

namespace A010554.P15633023251372180193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat

end

end A010554.P15633023251372180193

namespace A010554

/-- `A000010((n+1)/∏{p}[n+1, #]*∏{p}[1+n, #-1])` -/
def P15633023251372180193.Spec : Prop :=
  ∀ n, P15633023251372180193.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P18368266377986701616

`sqrt(A127473((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]))`
-/

namespace A010554.P18368266377986701616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A127473 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat : ℝ)

end

end A010554.P18368266377986701616

namespace A010554

/-- `sqrt(A127473((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]))` -/
def P18368266377986701616.Spec : Prop :=
  ∀ n, P18368266377986701616.a n = (A010554 (n + 1) : ℝ)

end A010554

/-! ## A010554.P6917080955875825360

`A109606((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])+1`
-/

namespace A010554.P6917080955875825360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat + 1

end

end A010554.P6917080955875825360

namespace A010554

/-- `A109606((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])+1` -/
def P6917080955875825360.Spec : Prop :=
  ∀ n, P6917080955875825360.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P17570616670655226398

`A039649((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])-1`
-/

namespace A010554.P17570616670655226398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat - 1

end

end A010554.P17570616670655226398

namespace A010554

/-- `A039649((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])-1` -/
def P17570616670655226398.Spec : Prop :=
  ∀ n, P17570616670655226398.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P4528531660355367348

`A200905((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])/3`
-/

namespace A010554.P4528531660355367348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A200905 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat : ℚ) / 3

end

end A010554.P4528531660355367348

namespace A010554

/-- `A200905((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])/3` -/
def P4528531660355367348.Spec : Prop :=
  ∀ n, P4528531660355367348.a n = (A010554 (n + 1) : ℚ)

end A010554

/-! ## A010554.P5577731721025901886

`∑{d}[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], A007431(#)]`
-/

namespace A010554.P5577731721025901886
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, A007431 d

end

end A010554.P5577731721025901886

namespace A010554

/-- `∑{d}[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], A007431(#)]` -/
def P5577731721025901886.Spec : Prop :=
  ∀ n, P5577731721025901886.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P14447879716039945254

`A055034(Δ[A002088(n)])`
-/

namespace A010554.P14447879716039945254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (f1 (n + 1) - f1 n).toNat

end

end A010554.P14447879716039945254

namespace A010554

/-- `A055034(Δ[A002088(n)])` -/
def P14447879716039945254.Spec : Prop :=
  ∀ n, P14447879716039945254.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P18204214469947855581

`A109606(Δ[A002088(n)])+1`
-/

namespace A010554.P18204214469947855581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (f1 (n + 1) - f1 n).toNat + 1

end

end A010554.P18204214469947855581

namespace A010554

/-- `A109606(Δ[A002088(n)])+1` -/
def P18204214469947855581.Spec : Prop :=
  ∀ n, P18204214469947855581.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P7174889087165898423

`A349137(A083254(n+1)+n)`
-/

namespace A010554.P7174889087165898423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349137 (A083254 (n + 1) + (n : ℤ)).toNat

end

end A010554.P7174889087165898423

namespace A010554

/-- `A349137(A083254(n+1)+n)` -/
def P7174889087165898423.Spec : Prop :=
  ∀ n, P7174889087165898423.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P10194018227357718535

`sqrt(A127473(sqrt(A127473(n+1))))`
-/

namespace A010554.P10194018227357718535
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A127473 (SequenceMachineLib.roundAway (Real.sqrt (A127473 (n + 1) : ℝ))).toNat : ℝ)

end

end A010554.P10194018227357718535

namespace A010554

/-- `sqrt(A127473(sqrt(A127473(n+1))))` -/
def P10194018227357718535.Spec : Prop :=
  ∀ n, P10194018227357718535.a n = (A010554 (n + 1) : ℝ)

end A010554

/-! ## A010554.P14399414210123777364

`A109606(A109606(n+1)+1)+1`
-/

namespace A010554.P14399414210123777364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (A109606 (n + 1) + 1).toNat + 1

end

end A010554.P14399414210123777364

namespace A010554

/-- `A109606(A109606(n+1)+1)+1` -/
def P14399414210123777364.Spec : Prop :=
  ∀ n, P14399414210123777364.a n = A010554 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14399414210123777364.correct : P14399414210123777364.Spec := by
  intro n
  simp only [A010554, Nat.add_sub_cancel, A010554.P14399414210123777364.a, A010554.P11993721654035451912.a, A000010, A000010.P4673923239450215316.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A010554

/-! ## A010554.P12986050303976811703

`A039649(A039649(n+1)-1)-1`
-/

namespace A010554.P12986050303976811703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (A039649 (n + 1) - 1).toNat - 1

end

end A010554.P12986050303976811703

namespace A010554

/-- `A039649(A039649(n+1)-1)-1` -/
def P12986050303976811703.Spec : Prop :=
  ∀ n, P12986050303976811703.a n = A010554 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12986050303976811703.correct : P12986050303976811703.Spec := by
  intro n
  simp only [A010554, Nat.add_sub_cancel, A010554.P12986050303976811703.a, A010554.P11993721654035451912.a, A000010, A000010.P4673923239450215316.a, A039649, A039649.P16717312505280968063.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A010554

/-! ## A010554.P10047310163064620296

`A319998(A319998(2*(n+1)))/2`
-/

namespace A010554.P10047310163064620296
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319998 (A319998 (2 * (n + 1))).toNat : ℚ) / 2

end

end A010554.P10047310163064620296

namespace A010554

/-- `A319998(A319998(2*(n+1)))/2` -/
def P10047310163064620296.Spec : Prop :=
  ∀ n, P10047310163064620296.a n = (A010554 (n + 1) : ℚ)

end A010554

/-! ## A010554.P1223924157982970474

`A070556(n+1)-A293516(n+1)`
-/

namespace A010554.P1223924157982970474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070556 (n + 1) - A293516 (n + 1)

end

end A010554.P1223924157982970474

namespace A010554

/-- `A070556(n+1)-A293516(n+1)` -/
def P1223924157982970474.Spec : Prop :=
  ∀ n, P1223924157982970474.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P13947498394773478567

`A346692(n+1)-A065152(n+1)`
-/

namespace A010554.P13947498394773478567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346692 (n + 1) - A065152 (n + 1)

end

end A010554.P13947498394773478567

namespace A010554

/-- `A346692(n+1)-A065152(n+1)` -/
def P13947498394773478567.Spec : Prop :=
  ∀ n, P13947498394773478567.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P969244131128468193

`A062570(A026741(A062570(A026741(n+1))))`
-/

namespace A010554.P969244131128468193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062570 (A026741 (A062570 (A026741 (n + 1)).toNat).toNat).toNat

end

end A010554.P969244131128468193

namespace A010554

/-- `A062570(A026741(A062570(A026741(n+1))))` -/
def P969244131128468193.Spec : Prop :=
  ∀ n, P969244131128468193.a n = A010554 (n + 1)

end A010554

/-! ## A010554.P12977518008673894407

`A090127(A286610(A090127(A286610(n+1))))`
-/

namespace A010554.P12977518008673894407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090127 (A286610 (A090127 (A286610 (n + 1)).toNat).toNat).toNat

end

end A010554.P12977518008673894407

namespace A010554

/-- `A090127(A286610(A090127(A286610(n+1))))` -/
def P12977518008673894407.Spec : Prop :=
  ∀ n, P12977518008673894407.a n = A010554 (n + 1)

end A010554

/-!
# A010555: a(n) = 1 if n is the product of an even number of distinct primes, otherwise a(n) = -1.

The programs for A010555, the canonical program `A010555.P8824829674371752059` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010555 has offset 1).

The definition of A010555 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010555.P8824829674371752059

`(-1)^(1-A353629(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A010555

/-- `(-1)^(1-A353629(n+1))` -/
def P8824829674371752059.Spec : Prop :=
  ∀ n, P8824829674371752059.a n = (A010555 (n + 1) : ℚ)

end A010555

/-! ## A010555.P4215366832078304883

`(∏{p}[1+n, -#]-n)%2`
-/

namespace A010555.P4215366832078304883
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ)) - (n : ℤ)) 2

end

end A010555.P4215366832078304883

namespace A010555

/-- `(∏{p}[1+n, -#]-n)%2` -/
def P4215366832078304883.Spec : Prop :=
  ∀ n, P4215366832078304883.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P15743236991522425543

`floor(1/(∏{p}[1+n, -#]-n))`
-/

namespace A010555.P15743236991522425543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / ((∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ)) - (n : ℤ) : ℤ) : ℚ)⌋

end

end A010555.P15743236991522425543

namespace A010555

/-- `floor(1/(∏{p}[1+n, -#]-n))` -/
def P15743236991522425543.Spec : Prop :=
  ∀ n, P15743236991522425543.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P9006195903776697528

`(-1)^(∏{e}[1+n, -floor(1/#)]+1)!`
-/

namespace A010555.P9006195903776697528
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ Nat.factorial (∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋) + 1).toNat

end

end A010555.P9006195903776697528

namespace A010555

/-- `(-1)^(∏{e}[1+n, -floor(1/#)]+1)!` -/
def P9006195903776697528.Spec : Prop :=
  ∀ n, P9006195903776697528.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P8703840904335770938

`-a(∑{#}[∏{e}[n+1, -floor(1/#)], #])` with `a(0)=1`
-/

namespace A010555.P8703840904335770938
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (-⌊1 / (Nat.factorization (f2 n) p : ℚ)⌋)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -a (∑ k ∈ Finset.range (f1 n + 1).toNat, k)

end

end A010555.P8703840904335770938

namespace A010555

/-- `-a(∑{#}[∏{e}[n+1, -floor(1/#)], #])` -/
def P8703840904335770938.Spec : Prop :=
  ∀ n, P8703840904335770938.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P3120627549944020685

`(2*∏{e}[n+1, -floor(1/#)]-1)%2`
-/

namespace A010555.P3120627549944020685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * (∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋)) - 1) 2

end

end A010555.P3120627549944020685

namespace A010555

/-- `(2*∏{e}[n+1, -floor(1/#)]-1)%2` -/
def P3120627549944020685.Spec : Prop :=
  ∀ n, P3120627549944020685.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P14426954669006200732

`and(2, ∏{e}[1+n, -floor(1/#)]+1)-1`
-/

namespace A010555.P14426954669006200732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋) + 1) - 1

end

end A010555.P14426954669006200732

namespace A010555

/-- `and(2, ∏{e}[1+n, -floor(1/#)]+1)-1` -/
def P14426954669006200732.Spec : Prop :=
  ∀ n, P14426954669006200732.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P6116706370602627889

`-a(C(2, n+1-∏{p}[n+1, -#]))` with `a(0)=1`
-/

namespace A010555.P6116706370602627889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -a (Nat.choose 2 ((n + 1 : ℤ) - ∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ))).toNat)

end

end A010555.P6116706370602627889

namespace A010555

/-- `-a(C(2, n+1-∏{p}[n+1, -#]))` -/
def P6116706370602627889.Spec : Prop :=
  ∀ n, P6116706370602627889.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P570761255301680019

`∑{p}[∏{e}[n+1, -floor(1/#)]+1, #]-1`
-/

namespace A010555.P570761255301680019
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (-⌊1 / (Nat.factorization (f2 n) p : ℚ)⌋) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℤ) - 1

end

end A010555.P570761255301680019

namespace A010555

/-- `∑{p}[∏{e}[n+1, -floor(1/#)]+1, #]-1` -/
def P570761255301680019.Spec : Prop :=
  ∀ n, P570761255301680019.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P16468595100037335928

`-(-1)^C(2, n+1-∏{p}[n+1, -#])`
-/

namespace A010555.P16468595100037335928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((-1) ^ Nat.choose 2 ((n + 1 : ℤ) - ∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ))).toNat)

end

end A010555.P16468595100037335928

namespace A010555

/-- `-(-1)^C(2, n+1-∏{p}[n+1, -#])` -/
def P16468595100037335928.Spec : Prop :=
  ∀ n, P16468595100037335928.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P6421040164208286982

`(-1)^(round(1/∏{e}[n+1, -#²])+1)!`
-/

namespace A010555.P6421040164208286982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ Nat.factorial (SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p ^ 2 : ℤ)) : ℤ) : ℚ)) + 1).toNat

end

end A010555.P6421040164208286982

namespace A010555

/-- `(-1)^(round(1/∏{e}[n+1, -#²])+1)!` -/
def P6421040164208286982.Spec : Prop :=
  ∀ n, P6421040164208286982.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P5183981800864227197

`A133695(n+1)%2`
-/

namespace A010555.P5183981800864227197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133695 (n + 1)) 2

end

end A010555.P5183981800864227197

namespace A010555

/-- `A133695(n+1)%2` -/
def P5183981800864227197.Spec : Prop :=
  ∀ n, P5183981800864227197.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P15668911155065268607

`2*A353629(n+1)-1`
-/

namespace A010555.P15668911155065268607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A353629 (n + 1) - 1

end

end A010555.P15668911155065268607

namespace A010555

/-- `2*A353629(n+1)-1` -/
def P15668911155065268607.Spec : Prop :=
  ∀ n, P15668911155065268607.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P12548160925638062911

`2%A080847(n+1)-1`
-/

namespace A010555.P12548160925638062911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 2 (A080847 (n + 1)) - 1

end

end A010555.P12548160925638062911

namespace A010555

/-- `2%A080847(n+1)-1` -/
def P12548160925638062911.Spec : Prop :=
  ∀ n, P12548160925638062911.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P16356485002342747368

`and(2, A007423(n+1))-1`
-/

namespace A010555.P16356485002342747368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A007423 (n + 1)) - 1

end

end A010555.P16356485002342747368

namespace A010555

/-- `and(2, A007423(n+1))-1` -/
def P16356485002342747368.Spec : Prop :=
  ∀ n, P16356485002342747368.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P5715232085663635099

`or(1, A008683(n+1)-1)`
-/

namespace A010555.P5715232085663635099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A008683 (n + 1) - 1)

end

end A010555.P5715232085663635099

namespace A010555

/-- `or(1, A008683(n+1)-1)` -/
def P5715232085663635099.Spec : Prop :=
  ∀ n, P5715232085663635099.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P11166538968300532410

`-or(1, -A008683(C(n+1, n)))`
-/

namespace A010555.P11166538968300532410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-A008683 (Nat.choose (n + 1) n))

end

end A010555.P11166538968300532410

namespace A010555

/-- `-or(1, -A008683(C(n+1, n)))` -/
def P11166538968300532410.Spec : Prop :=
  ∀ n, P11166538968300532410.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P10123753151825471989

`-or(1, -A008683(2*n-(n-1)))`
-/

namespace A010555.P10123753151825471989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-A008683 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat)

end

end A010555.P10123753151825471989

namespace A010555

/-- `-or(1, -A008683(2*n-(n-1)))` -/
def P10123753151825471989.Spec : Prop :=
  ∀ n, P10123753151825471989.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P15101644001781561370

`A106400(A293227(n+1))`
-/

namespace A010555.P15101644001781561370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (A293227 (n + 1)).toNat

end

end A010555.P15101644001781561370

namespace A010555

/-- `A106400(A293227(n+1))` -/
def P15101644001781561370.Spec : Prop :=
  ∀ n, P15101644001781561370.a n = A010555 (n + 1)

end A010555

/-! ## A010555.P3081250895607190668

`A007423(n+1)-A007424(n+1)`
-/

namespace A010555.P3081250895607190668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007423 (n + 1) - A007424 (n + 1)

end

end A010555.P3081250895607190668

namespace A010555

/-- `A007423(n+1)-A007424(n+1)` -/
def P3081250895607190668.Spec : Prop :=
  ∀ n, P3081250895607190668.a n = A010555 (n + 1)

end A010555

/-!
# A010556: High temperature series for spin-1/2 Ising magnetic susceptibility on 4D simple cubic lattice.

The programs for A010556, there is no canonical definition to state claims against.
-/

/-! ## A010556.P4046266161101526971

`8*A037915(a(n-1)+a(n-2))` with `a(0)=1, a(1)=8`
-/

namespace A010556.P4046266161101526971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  8 * A037915 (a (n - 1) + a (n - 2)).toNat

end

end A010556.P4046266161101526971

/-! ## A010556.P1136316173467791882

`A022144(∑[6*(a(n-1)+a(n-2))])` with `a(0)=0, a(1)=1`
-/

namespace A010556.P1136316173467791882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  6 * (f1 (n - 1) + f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022144 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A010556.P1136316173467791882

/-!
# A010563: High-temperature expansion for Ising model spin-spin correlation function on 4-d cubic lattice.

The programs for A010563, there is no canonical definition to state claims against.
-/

/-! ## A010563.P13771736505913434527

`A010572(n)/4`
-/

namespace A010563.P13771736505913434527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010572 n : ℚ) / 4

end

end A010563.P13771736505913434527

/-!
# A010566: Number of 2n-step 2-dimensional closed self-avoiding paths on square lattice.

The programs for A010566, there is no canonical definition to state claims against.
-/

/-! ## A010566.P8023296127085411969

`2*A019266(n+1)`
-/

namespace A010566.P8023296127085411969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019266 (n + 1)

end

end A010566.P8023296127085411969

/-! ## A010566.P7329713033491163075

`4*(n+1)*A002931(n+1)`
-/

namespace A010566.P7329713033491163075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n + 1 : ℤ) * A002931 (n + 1))

end

end A010566.P7329713033491163075

/-! ## A010566.P11646002523795985665

`Δ[A046092(n)]*A002931(n+1)`
-/

namespace A010566.P11646002523795985665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A002931 (n + 1)

end

end A010566.P11646002523795985665

/-! ## A010566.P7711937452714679389

`(A004767(n)+1)*A002931(n+1)`
-/

namespace A010566.P7711937452714679389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004767 n + 1) * A002931 (n + 1)

end

end A010566.P7711937452714679389

/-! ## A010566.P6219536047309135953

`A002931(n+1)*A008574(n+1)`
-/

namespace A010566.P6219536047309135953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002931 (n + 1) * A008574 (n + 1)

end

end A010566.P6219536047309135953

/-! ## A010566.P9198864591299855573

`A002931(n+1)*A008586(n+1)`
-/

namespace A010566.P9198864591299855573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002931 (n + 1) * A008586 (n + 1)

end

end A010566.P9198864591299855573

/-! ## A010566.P3655233965309085145

`2*A002931(n+1)*A103517(n)`
-/

namespace A010566.P3655233965309085145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A002931 (n + 1) * A103517 n)

end

end A010566.P3655233965309085145

/-! ## A010566.P4330925152963779475

`4*A178334(n)*A225877(n+1)`
-/

namespace A010566.P4330925152963779475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A178334 n * A225877 (n + 1)

end

end A010566.P4330925152963779475

/-! ## A010566.P7291485187635201292

`A002931(n+1)*A005843(A103517(n))`
-/

namespace A010566.P7291485187635201292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002931 (n + 1) * A005843 (A103517 n).toNat

end

end A010566.P7291485187635201292

/-! ## A010566.P13105867804542259452

`A008586(A178334(n))*A225877(n+1)`
-/

namespace A010566.P13105867804542259452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (A178334 n).toNat * A225877 (n + 1)

end

end A010566.P13105867804542259452

/-!
# A010567: Number of 2n-step self-avoiding closed paths (or cycles) on the 3-dimensional cubic lattice.

The programs for A010567, there is no canonical definition to state claims against.
-/

/-! ## A010567.P10578484857607976306

`A001413(floor((n+1)²/(a(n-1)+2))+n+1)` with `a(0)=6`
-/

namespace A010567.P10578484857607976306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  A001413 (⌊((n + 1) ^ 2 : ℚ) / (a (n - 1) + 2 : ℚ)⌋ + (n + 1 : ℤ)).toNat

end

end A010567.P10578484857607976306

/-! ## A010567.P8975350580761831737

`A186685(n+3)+A001413(n+1)`
-/

namespace A010567.P8975350580761831737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186685 (n + 3) + A001413 (n + 1)

end

end A010567.P8975350580761831737

/-! ## A010567.P4839536742256375412

`A001413(n+1)+C(6, A005901(n))`
-/

namespace A010567.P4839536742256375412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001413 (n + 1) + (Nat.choose 6 (A005901 n).toNat : ℤ)

end

end A010567.P4839536742256375412

/-! ## A010567.P15546996073109362996

`A001413(n+1)+C(6, A140476(n))`
-/

namespace A010567.P15546996073109362996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001413 (n + 1) + (Nat.choose 6 (A140476 n).toNat : ℤ)

end

end A010567.P15546996073109362996

/-! ## A010567.P1143512769354377414

`A055667(2*(n+2))+A001413(n+1)`
-/

namespace A010567.P1143512769354377414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055667 (2 * (n + 2)) + A001413 (n + 1)

end

end A010567.P1143512769354377414

/-!
# A010571: High temperature expansion of -u/J in odd powers of v = tanh(J/kT), where u is energy per site of the spin-1/2 Ising model on cubic lattice with nearest-neighbor interaction J at temperature T.

The programs for A010571, there is no canonical definition to state claims against.
-/

/-! ## A010571.P14667569831334108226

`∑[A002916(n)]/Δ[n²]`
-/

namespace A010571.P14667569831334108226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002916 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / ((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ)

end

end A010571.P14667569831334108226

/-! ## A010571.P7397382418767540204

`∑[3*A001408(n)]/Δ[n²]`
-/

namespace A010571.P7397382418767540204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001408 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / ((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ)

end

end A010571.P7397382418767540204

/-!
# A010572: High-temperature coefficients for the internal energy for spin-1/2 Ising model on 4-d cubic lattice.

The programs for A010572, there is no canonical definition to state claims against.
-/

/-! ## A010572.P6092410914952621565

`4*A010563(n)`
-/

namespace A010572.P6092410914952621565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A010563 n

end

end A010572.P6092410914952621565

/-!
# A010575: Number of n-step self-avoiding walks on 4-d cubic lattice.

The programs for A010575, there is no canonical definition to state claims against.
-/

/-! ## A010575.P18065016647362262328

`A004275(4*A240830(a(n-1)+n)+1)` with `a(0)=1`
-/

namespace A010575.P18065016647362262328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004275 (4 * A240830 (a (n - 1) + (n : ℤ)).toNat + 1).toNat

end

end A010575.P18065016647362262328

/-! ## A010575.P11121525657353537383

`A349061(A323423(2*n))+A010556(n)`
-/

namespace A010575.P11121525657353537383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349061 (A323423 (2 * n)).toNat + A010556 n

end

end A010575.P11121525657353537383

/-!
# A010576: Number of n-step self-avoiding walks on 5-d cubic lattice.

The programs for A010576, there is no canonical definition to state claims against.
-/

/-! ## A010576.P16187888226961381921

`A010579(n*gcd(5, n))`
-/

namespace A010576.P16187888226961381921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010579 (n * Nat.gcd 5 n)

end

end A010576.P16187888226961381921

/-!
# A010577: Number of n-step self-avoiding walks on 6-d cubic lattice.

The programs for A010577, there is no canonical definition to state claims against.
-/

/-! ## A010577.P13655698386303670943

`A010580(lcm(n, ∑{d}[n+1, #]-(1+n)))`
-/

namespace A010577.P13655698386303670943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010580 (Int.lcm (n : ℤ) (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - (1 + n : ℤ)))

end

end A010577.P13655698386303670943

/-!
# A010582: Decimal expansion of cube root of 10.

The programs for A010582, the canonical program `A010582.P12130869140144784025` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010582 has offset 1).

The definition of A010582 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010582.P12130869140144784025

`A018003(3*n+1)%10`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A010582

/-- `A018003(3*n+1)%10` -/
def P12130869140144784025.Spec : Prop :=
  ∀ n, P12130869140144784025.a n = A010582 (n + 1)

theorem P12130869140144784025.correct : P12130869140144784025.Spec := by
  intro n
  simp only [A010582, Nat.add_sub_cancel]

end A010582

/-! ## A010582.P8349158104997611733

`(A018005(3*n+2)-1)%10`
-/

namespace A010582.P8349158104997611733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A018005 (3 * n + 2) - 1) 10

end

end A010582.P8349158104997611733

namespace A010582

/-- `(A018005(3*n+2)-1)%10` -/
def P8349158104997611733.Spec : Prop :=
  ∀ n, P8349158104997611733.a n = A010582 (n + 1)

end A010582

