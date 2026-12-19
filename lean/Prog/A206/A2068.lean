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
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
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
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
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
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A206800: Riordan array (1/(1-3*x+x^2), x*(1-x)/(1-3*x+x^2)).

The programs for A206800, the canonical program `A206800.P2950844173486440820` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206800 has offset 0).

The definition of A206800 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206800.P2950844173486440820

`3*T(n-1,k)+T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206800

/-- `3*T(n-1,k)+T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)` -/
def P2950844173486440820.Spec : Prop :=
  ∀ n, P2950844173486440820.a n = A206800 n

theorem P2950844173486440820.correct : P2950844173486440820.Spec := by
  intro n
  simp only [A206800]

end A206800

/-! ## A206800.P8915400872582545562

`2*T(n-1,k)+A147703(n)` with `a(0)=1`
-/

namespace A206800.P8915400872582545562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUp a n + A147703 n

end

end A206800.P8915400872582545562

namespace A206800

/-- `2*T(n-1,k)+A147703(n)` -/
def P8915400872582545562.Spec : Prop :=
  ∀ n, P8915400872582545562.a n = A206800 n

end A206800

/-! ## A206800.P7011910997884156095

`A210741(A038722(n+1))`
-/

namespace A206800.P7011910997884156095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210741 (A038722 (n + 1)).toNat

end

end A206800.P7011910997884156095

namespace A206800

/-- `A210741(A038722(n+1))` -/
def P7011910997884156095.Spec : Prop :=
  ∀ n, P7011910997884156095.a n = A206800 n

end A206800

/-!
# A206801: a(n) equals the sum of the coefficients of x^(n-1) in A(x)^k as k=1..n, where A(x) = Sum_{n>=0} a(n)*x^n.

The programs for A206801, there is no canonical definition to state claims against.
-/

/-! ## A206801.P18256028168954721544

`A135862(n)-A094176(A094176(n))`
-/

namespace A206801.P18256028168954721544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135862 n - A094176 (A094176 n).toNat

end

end A206801.P18256028168954721544

/-! ## A206801.P16791346785200917334

`A135862(n)-A341025(A148701(n))`
-/

namespace A206801.P16791346785200917334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135862 n - A341025 ((A148701 n).toNat + 120)

end

end A206801.P16791346785200917334

/-!
# A206802: a(n) = (1/2)*A185382(n).

The programs for A206802, the canonical program `A206802.P8582180156384379680` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206802 has offset 2).

The definition of A206802 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A185382, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A206802.P8582180156384379680

`1/2*A185382(n+2)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A206802

/-- `1/2*A185382(n+2)` -/
def P8582180156384379680.Spec : Prop :=
  ∀ n, P8582180156384379680.a n = (A206802 (n + 2) : ℚ)

end A206802

/-! ## A206802.P6853858732573229766

`∑[(n+1)*Δ[p?[2*n+1]/2]]`
-/

namespace A206802.P6853858732573229766
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206802.P6853858732573229766

namespace A206802

/-- `∑[(n+1)*Δ[p?[2*n+1]/2]]` -/
def P6853858732573229766.Spec : Prop :=
  ∀ n, P6853858732573229766.a n = (A206802 (n + 2) : ℚ)

end A206802

/-! ## A206802.P1420604185900326454

`∑[(1+n)*A028334(n+2)]`
-/

namespace A206802.P1420604185900326454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A028334 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206802.P1420604185900326454

namespace A206802

/-- `∑[(1+n)*A028334(n+2)]` -/
def P1420604185900326454.Spec : Prop :=
  ∀ n, P1420604185900326454.a n = A206802 (n + 2)

end A206802

/-! ## A206802.P2251437731549849897

`A185382(n+2)/2`
-/

namespace A206802.P2251437731549849897
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185382 (n + 2) : ℚ) / 2

end

end A206802.P2251437731549849897

namespace A206802

/-- `A185382(n+2)/2` -/
def P2251437731549849897.Spec : Prop :=
  ∀ n, P2251437731549849897.a n = (A206802 (n + 2) : ℚ)

end A206802

/-! ## A206802.P2075958951516962649

`∑[(n+1)*Δ[A005097(n+1)]]`
-/

namespace A206802.P2075958951516962649
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206802.P2075958951516962649

namespace A206802

/-- `∑[(n+1)*Δ[A005097(n+1)]]` -/
def P2075958951516962649.Spec : Prop :=
  ∀ n, P2075958951516962649.a n = A206802 (n + 2)

end A206802

/-! ## A206802.P2248877586902223024

`∑[(n+1)*runs[A308754(n)]]`
-/

namespace A206802.P2248877586902223024
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308754 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206802.P2248877586902223024

namespace A206802

/-- `∑[(n+1)*runs[A308754(n)]]` -/
def P2248877586902223024.Spec : Prop :=
  ∀ n, (P2248877586902223024.a n : ℤ) = A206802 (n + 2)

end A206802

/-! ## A206802.P16978883267488118476

`A001281(A185382(n+2))`
-/

namespace A206802.P16978883267488118476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A185382 (n + 2)).toNat

end

end A206802.P16978883267488118476

namespace A206802

/-- `A001281(A185382(n+2))` -/
def P16978883267488118476.Spec : Prop :=
  ∀ n, P16978883267488118476.a n = A206802 (n + 2)

end A206802

/-!
# A206803: Sum_{0<j<k<=n} P(k)-P(j), where P(j)=A065091(j) is the j-th odd prime.

The programs for A206803, the canonical program `A206803.P6674199447742451311` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206803 has offset 2).

The definition of A206803 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206803.P8487277975966611031

`2*A206804(2+n)`
-/

namespace A206803.P8487277975966611031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A206804 (2 + n)

end

end A206803.P8487277975966611031

namespace A206803

/-- `2*A206804(2+n)` -/
def P8487277975966611031.Spec : Prop :=
  ∀ n, P8487277975966611031.a n = A206803 (n + 2)

end A206803

/-! ## A206803.P6674199447742451311

`∑[2*A206802(2+n)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A206803

/-- `∑[2*A206802(2+n)]` -/
def P6674199447742451311.Spec : Prop :=
  ∀ n, P6674199447742451311.a n = A206803 (n + 2)

theorem P6674199447742451311.correct : P6674199447742451311.Spec := by
  intro n
  simp only [A206803, Nat.add_sub_cancel]

end A206803

/-! ## A206803.P6432001095312976113

`∑[∑[(1+n)*A001223(n+2)]]`
-/

namespace A206803.P6432001095312976113
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A001223 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206803.P6432001095312976113

namespace A206803

/-- `∑[∑[(1+n)*A001223(n+2)]]` -/
def P6432001095312976113.Spec : Prop :=
  ∀ n, P6432001095312976113.a n = A206803 (n + 2)

end A206803

/-! ## A206803.P17181797650399597580

`∑[∑[(n+1)*(A176246(n+1)+1)]]`
-/

namespace A206803.P17181797650399597580
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A176246 (n + 1) + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206803.P17181797650399597580

namespace A206803

/-- `∑[∑[(n+1)*(A176246(n+1)+1)]]` -/
def P17181797650399597580.Spec : Prop :=
  ∀ n, P17181797650399597580.a n = A206803 (n + 2)

end A206803

/-! ## A206803.P11778801081597262776

`2*∑[∑[(n+1)*A028334(n+2)]]`
-/

namespace A206803.P11778801081597262776
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A028334 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A206803.P11778801081597262776

namespace A206803

/-- `2*∑[∑[(n+1)*A028334(n+2)]]` -/
def P11778801081597262776.Spec : Prop :=
  ∀ n, P11778801081597262776.a n = A206803 (n + 2)

end A206803

/-! ## A206803.P13029244835400832063

`A206804(n+2)+A206804(n+2)`
-/

namespace A206803.P13029244835400832063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206804 (n + 2) + A206804 (n + 2)

end

end A206803.P13029244835400832063

namespace A206803

/-- `A206804(n+2)+A206804(n+2)` -/
def P13029244835400832063.Spec : Prop :=
  ∀ n, P13029244835400832063.a n = A206803 (n + 2)

end A206803

/-! ## A206803.P8081531212806468907

`∑[A185382(2+n)]`
-/

namespace A206803.P8081531212806468907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185382 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206803.P8081531212806468907

namespace A206803

/-- `∑[A185382(2+n)]` -/
def P8081531212806468907.Spec : Prop :=
  ∀ n, P8081531212806468907.a n = A206803 (n + 2)

end A206803

/-! ## A206803.P6675162085421538037

`∑[∑[(n+1)*Δ[A065091(n+1)]]]`
-/

namespace A206803.P6675162085421538037
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f3 (n + 1) - f3 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206803.P6675162085421538037

namespace A206803

/-- `∑[∑[(n+1)*Δ[A065091(n+1)]]]` -/
def P6675162085421538037.Spec : Prop :=
  ∀ n, P6675162085421538037.a n = A206803 (n + 2)

end A206803

/-! ## A206803.P7564141438768521692

`∑[∑[A075526(2+n)*(n+1)]]`
-/

namespace A206803.P7564141438768521692
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 (2 + n) * (n + 1 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206803.P7564141438768521692

namespace A206803

/-- `∑[∑[A075526(2+n)*(n+1)]]` -/
def P7564141438768521692.Spec : Prop :=
  ∀ n, P7564141438768521692.a n = A206803 (n + 2)

end A206803

/-! ## A206803.P4069286862709172585

`∑[∑[A054541(n+3)*(n+1)]]`
-/

namespace A206803.P4069286862709172585
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 3) * (n + 1 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206803.P4069286862709172585

namespace A206803

/-- `∑[∑[A054541(n+3)*(n+1)]]` -/
def P4069286862709172585.Spec : Prop :=
  ∀ n, P4069286862709172585.a n = A206803 (n + 2)

end A206803

/-! ## A206803.P4076037712855045419

`∑[∑[(n+1)*Δ[A000040(n+2)]]]`
-/

namespace A206803.P4076037712855045419
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f3 (n + 1) - f3 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206803.P4076037712855045419

namespace A206803

/-- `∑[∑[(n+1)*Δ[A000040(n+2)]]]` -/
def P4076037712855045419.Spec : Prop :=
  ∀ n, P4076037712855045419.a n = A206803 (n + 2)

end A206803

/-! ## A206803.P2394050908999092613

`∑[∑[(n+1)*A134735(2*(n+2))]]`
-/

namespace A206803.P2394050908999092613
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A134735 (2 * (n + 2))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206803.P2394050908999092613

namespace A206803

/-- `∑[∑[(n+1)*A134735(2*(n+2))]]` -/
def P2394050908999092613.Spec : Prop :=
  ∀ n, P2394050908999092613.a n = A206803 (n + 2)

end A206803

/-!
# A206804: (1/2)*A206803.

The programs for A206804, the canonical program `A206804.P1242575260079652548` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206804 has offset 2).

The definition of A206804 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206804.P3665095692352599380

`∑[∑[(n+1)*Δ[p?[2*n+1]/2]]]`
-/

namespace A206804.P3665095692352599380
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f4 (SequenceMachineLib.nth (fun j => (f4 j).Prime) n) : ℚ) / 2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (f3 (n + 1) - f3 n)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206804.P3665095692352599380

namespace A206804

/-- `∑[∑[(n+1)*Δ[p?[2*n+1]/2]]]` -/
def P3665095692352599380.Spec : Prop :=
  ∀ n, P3665095692352599380.a n = (A206804 (n + 2) : ℚ)

end A206804

/-! ## A206804.P1242575260079652548

`∑[A206802(n+2)]`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A206804

/-- `∑[A206802(n+2)]` -/
def P1242575260079652548.Spec : Prop :=
  ∀ n, P1242575260079652548.a n = A206804 (n + 2)

theorem P1242575260079652548.correct : P1242575260079652548.Spec := by
  intro n
  simp only [A206804, Nat.add_sub_cancel]

end A206804

/-! ## A206804.P17918053919726691071

`A206803(2+n)/2`
-/

namespace A206804.P17918053919726691071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206803 (2 + n) : ℚ) / 2

end

end A206804.P17918053919726691071

namespace A206804

/-- `A206803(2+n)/2` -/
def P17918053919726691071.Spec : Prop :=
  ∀ n, P17918053919726691071.a n = (A206804 (n + 2) : ℚ)

end A206804

/-! ## A206804.P12013069331641282894

`∑[∑[(n+1)*A028334(n+2)]]`
-/

namespace A206804.P12013069331641282894
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A028334 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206804.P12013069331641282894

namespace A206804

/-- `∑[∑[(n+1)*A028334(n+2)]]` -/
def P12013069331641282894.Spec : Prop :=
  ∀ n, P12013069331641282894.a n = A206804 (n + 2)

end A206804

/-! ## A206804.P3314224094536754921

`∑[A185382(n+2)/2]`
-/

namespace A206804.P3314224094536754921
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185382 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206804.P3314224094536754921

namespace A206804

/-- `∑[A185382(n+2)/2]` -/
def P3314224094536754921.Spec : Prop :=
  ∀ n, P3314224094536754921.a n = (A206804 (n + 2) : ℚ)

end A206804

/-!
# A206805: Position of 2^n when {2^j} and {3^k} are jointly ranked; complement of A206807.

The programs for A206805, the canonical program `A206805.P5367493690027122050` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206805 has offset 1).

The definition of A206805 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206805.P5367493690027122050

`n+1+floor((n+1)*log(2)/log(3))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206805

/-- `n+1+floor((n+1)*log(2)/log(3))` -/
def P5367493690027122050.Spec : Prop :=
  ∀ n, P5367493690027122050.a n = A206805 (n + 1)

theorem P5367493690027122050.correct : P5367493690027122050.Spec := by
  intro n
  simp only [A206805, Nat.add_sub_cancel]

end A206805

/-! ## A206805.P11143535897196533102

`∑[(Δ[floor(n/log2(3))]+1)!]`
-/

namespace A206805.P11143535897196533102
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.logb 2 (3 : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f2 (n + 1) - f2 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206805.P11143535897196533102

namespace A206805

/-- `∑[(Δ[floor(n/log2(3))]+1)!]` -/
def P11143535897196533102.Spec : Prop :=
  ∀ n, (P11143535897196533102.a n : ℤ) = A206805 (n + 1)

end A206805

/-! ## A206805.P13956774644011241477

`fp[fp[(n+1)/log2(3)+n]]`
-/

namespace A206805.P13956774644011241477
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / Real.logb 2 (3 : ℝ) + (n : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A206805.P13956774644011241477

namespace A206805

/-- `fp[fp[(n+1)/log2(3)+n]]` -/
def P13956774644011241477.Spec : Prop :=
  ∀ n, (P13956774644011241477.a n : ℤ) = A206805 (n + 1)

end A206805

/-! ## A206805.P10400109279563960426

`comp[floor(n*log2(6))]%(∑[2*n]+2)`
-/

namespace A206805.P10400109279563960426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.logb 2 (6 : ℝ)⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n % (∑ j ∈ Finset.range (n + 1), f2 j + 2)

end

end A206805.P10400109279563960426

namespace A206805

/-- `comp[floor(n*log2(6))]%(∑[2*n]+2)` -/
def P10400109279563960426.Spec : Prop :=
  ∀ n, (P10400109279563960426.a n : ℤ) = A206805 (n + 1)

end A206805

/-! ## A206805.P15600314068238585052

`∑[1+A022924(n)]`
-/

namespace A206805.P15600314068238585052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A022924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206805.P15600314068238585052

namespace A206805

/-- `∑[1+A022924(n)]` -/
def P15600314068238585052.Spec : Prop :=
  ∀ n, P15600314068238585052.a n = A206805 (n + 1)

end A206805

/-! ## A206805.P3760578674938729010

`fp[A085238(n+1)]`
-/

namespace A206805.P3760578674938729010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085238 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A206805.P3760578674938729010

namespace A206805

/-- `fp[A085238(n+1)]` -/
def P3760578674938729010.Spec : Prop :=
  ∀ n, (P3760578674938729010.a n : ℤ) = A206805 (n + 1)

end A206805

/-! ## A206805.P7824260929783783057

`comp[A056576(n)+n]`
-/

namespace A206805.P7824260929783783057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056576 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A206805.P7824260929783783057

namespace A206805

/-- `comp[A056576(n)+n]` -/
def P7824260929783783057.Spec : Prop :=
  ∀ n, (P7824260929783783057.a n : ℤ) = A206805 (n + 1)

end A206805

/-! ## A206805.P2387534037164206605

`∑[Δ[A020915(n)]+1]`
-/

namespace A206805.P2387534037164206605
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020915 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206805.P2387534037164206605

namespace A206805

/-- `∑[Δ[A020915(n)]+1]` -/
def P2387534037164206605.Spec : Prop :=
  ∀ n, P2387534037164206605.a n = A206805 (n + 1)

end A206805

/-! ## A206805.P13027001636491933037

`∑[Δ[A136409(n)]+1]`
-/

namespace A206805.P13027001636491933037
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136409 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206805.P13027001636491933037

namespace A206805

/-- `∑[Δ[A136409(n)]+1]` -/
def P13027001636491933037.Spec : Prop :=
  ∀ n, P13027001636491933037.a n = A206805 (n + 1)

end A206805

/-! ## A206805.P14297215435838181548

`A023443(A226720(n+1))`
-/

namespace A206805.P14297215435838181548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A226720 (n + 1)).toNat

end

end A206805.P14297215435838181548

namespace A206805

/-- `A023443(A226720(n+1))` -/
def P14297215435838181548.Spec : Prop :=
  ∀ n, P14297215435838181548.a n = A206805 (n + 1)

end A206805

/-! ## A206805.P3034286179513254264

`A085240(A206807(n+1))`
-/

namespace A206805.P3034286179513254264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085240 (A206807 (n + 1)).toNat

end

end A206805.P3034286179513254264

namespace A206805

/-- `A085240(A206807(n+1))` -/
def P3034286179513254264.Spec : Prop :=
  ∀ n, P3034286179513254264.a n = A206805 (n + 1)

end A206805

/-! ## A206805.P10427967129901169803

`∑[A020915(Δ[2*A020915(n)])]`
-/

namespace A206805.P10427967129901169803
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020915 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020915 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206805.P10427967129901169803

namespace A206805

/-- `∑[A020915(Δ[2*A020915(n)])]` -/
def P10427967129901169803.Spec : Prop :=
  ∀ n, P10427967129901169803.a n = A206805 (n + 1)

end A206805

/-! ## A206805.P15605243913443190810

`Δ[A000124(n)-(n-A022331(n))]`
-/

namespace A206805.P15605243913443190810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - ((n : ℤ) - A022331 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206805.P15605243913443190810

namespace A206805

/-- `Δ[A000124(n)-(n-A022331(n))]` -/
def P15605243913443190810.Spec : Prop :=
  ∀ n, P15605243913443190810.a n = A206805 (n + 1)

end A206805

/-! ## A206805.P4447181478143287139

`eq[A085239(n+1), A236213(n+1)]`
-/

namespace A206805.P4447181478143287139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085239 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236213 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A206805.P4447181478143287139

namespace A206805

/-- `eq[A085239(n+1), A236213(n+1)]` -/
def P4447181478143287139.Spec : Prop :=
  ∀ n, (P4447181478143287139.a n : ℤ) = A206805 (n + 1)

end A206805

/-! ## A206805.P8502912705910745709

`fp[log2(A006895(n))]`
-/

namespace A206805.P8502912705910745709
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A006895 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A206805.P8502912705910745709

namespace A206805

/-- `fp[log2(A006895(n))]` -/
def P8502912705910745709.Spec : Prop :=
  ∀ n, (P8502912705910745709.a n : ℤ) = A206805 (n + 1)

end A206805

/-!
# A206806: Sum_{0<j<k<=n} s(k)-s(j), where s(j)=A002620(j) is the j-th quarter-square.

The programs for A206806, the canonical program `A206806.P3429056851838489197` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206806 has offset 2).

The definition of A206806 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206806.P3429056851838489197

`ogf((1+x+2x^2)/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206806

/-- `ogf((1+x+2x^2)/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))` -/
def P3429056851838489197.Spec : Prop :=
  ∀ n, P3429056851838489197.a n = A206806 (n + 2)

theorem P3429056851838489197.correct : P3429056851838489197.Spec := by
  intro n
  simp only [A206806, Nat.add_sub_cancel]

end A206806

/-! ## A206806.P12091066182297734802

`(n+2)*(1+3*(-1)^(n+2)-2*(n+2)+2*(n+2)²+2*(n+2)^3)/48`
-/

namespace A206806.P12091066182297734802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * (1 + 3 * (-1) ^ (n + 2) - (2 * (n + 2) : ℤ) + (2 * (n + 2) ^ 2 : ℤ) + (2 * (n + 2) ^ 3 : ℤ)) : ℚ) / 48

end

end A206806.P12091066182297734802

namespace A206806

/-- `(n+2)*(1+3*(-1)^(n+2)-2*(n+2)+2*(n+2)²+2*(n+2)^3)/48` -/
def P12091066182297734802.Spec : Prop :=
  ∀ n, P12091066182297734802.a n = (A206806 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12091066182297734802.correct : P12091066182297734802.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206806, Nat.add_sub_cancel, A206806.P12091066182297734802.a, A206806.P3429056851838489197.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A206806

/-! ## A206806.P6874352558116675842

`∑[∑[(n+1)*∑[log2(gcd(2, n))]]]`
-/

namespace A206806.P6874352558116675842
noncomputable section

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P6874352558116675842

namespace A206806

/-- `∑[∑[(n+1)*∑[log2(gcd(2, n))]]]` -/
def P6874352558116675842.Spec : Prop :=
  ∀ n, P6874352558116675842.a n = (A206806 (n + 2) : ℝ)

end A206806

/-! ## A206806.P2383484008554273148

`∑[∑[∑[(n+1)%2]*(n+1)]]`
-/

namespace A206806.P2383484008554273148
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) * (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P2383484008554273148

namespace A206806

/-- `∑[∑[∑[(n+1)%2]*(n+1)]]` -/
def P2383484008554273148.Spec : Prop :=
  ∀ n, (P2383484008554273148.a n : ℤ) = A206806 (n + 2)

end A206806

/-! ## A206806.P13301975110199245963

`∑[∑[record[(n-1)*round((n-1)/2)]]]`
-/

namespace A206806.P13301975110199245963
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) / 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P13301975110199245963

namespace A206806

/-- `∑[∑[record[(n-1)*round((n-1)/2)]]]` -/
def P13301975110199245963.Spec : Prop :=
  ∀ n, P13301975110199245963.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P10699069724244128374

`∑[∑[∑[(n²-1)%Δ[n²]+1]]]`
-/

namespace A206806.P10699069724244128374
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n ^ 2 : ℤ) - 1) ((f4 (n + 1) : ℤ) - (f4 n : ℤ)) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P10699069724244128374

namespace A206806

/-- `∑[∑[∑[(n²-1)%Δ[n²]+1]]]` -/
def P10699069724244128374.Spec : Prop :=
  ∀ n, P10699069724244128374.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P8345961920790715180

`∑[∑[∑[n²%Δ[n²]]]+n+1]`
-/

namespace A206806.P8345961920790715180
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n ^ 2 : ℤ) ((f4 (n + 1) : ℤ) - (f4 n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P8345961920790715180

namespace A206806

/-- `∑[∑[∑[n²%Δ[n²]]]+n+1]` -/
def P8345961920790715180.Spec : Prop :=
  ∀ n, P8345961920790715180.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P12679956037302155858

`∑[∑[(n+1)*and(n+2, -2)/2]]`
-/

namespace A206806.P12679956037302155858
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * Int.land (n + 2 : ℤ) (-2) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P12679956037302155858

namespace A206806

/-- `∑[∑[(n+1)*and(n+2, -2)/2]]` -/
def P12679956037302155858.Spec : Prop :=
  ∀ n, P12679956037302155858.a n = (A206806 (n + 2) : ℚ)

end A206806

/-! ## A206806.P2602614650258292705

`∑[∑[(n+1)*∑[1-a(n-1)]]]` with `a(0)=1`
-/

namespace A206806.P2602614650258292705
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f3 =>
  1 - f3 (n - 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P2602614650258292705

namespace A206806

/-- `∑[∑[(n+1)*∑[1-a(n-1)]]]` -/
def P2602614650258292705.Spec : Prop :=
  ∀ n, P2602614650258292705.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P16720473716764661092

`∑[∑[∑[a(n-2)+4]-a(n-1)]]` with `a(0)=1, a(1)=2`
-/

namespace A206806.P16720473716764661092
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f3 =>
  f3 (n - 2) + 4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f2 =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P16720473716764661092

namespace A206806

/-- `∑[∑[∑[a(n-2)+4]-a(n-1)]]` -/
def P16720473716764661092.Spec : Prop :=
  ∀ n, P16720473716764661092.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P13052511993986408467

`∑[∑[(and(1, n+1)+1+n)*(n+1)/2]]`
-/

namespace A206806.P13052511993986408467
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.land 1 (n + 1) + 1 + n) * (n + 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P13052511993986408467

namespace A206806

/-- `∑[∑[(and(1, n+1)+1+n)*(n+1)/2]]` -/
def P13052511993986408467.Spec : Prop :=
  ∀ n, P13052511993986408467.a n = (A206806 (n + 2) : ℚ)

end A206806

/-! ## A206806.P9722790089101199960

`∑[A049778(n+1)]`
-/

namespace A206806.P9722790089101199960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049778 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P9722790089101199960

namespace A206806

/-- `∑[A049778(n+1)]` -/
def P9722790089101199960.Spec : Prop :=
  ∀ n, P9722790089101199960.a n = A206806 (n + 2)

/-- Found by the tactic `common_recurrence`. -/
theorem P9722790089101199960.correct : P9722790089101199960.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206806, Nat.add_sub_cancel, A206806.P9722790089101199960.f1, A206806.P9722790089101199960.a, A206806.P3429056851838489197.a, A049778, A049778.P13873586764065516903.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -3, 1, 5, -5, -1, 3, -1] [1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A206806

/-! ## A206806.P16203857257036657264

`∑[∑[A093005(n+1)]]`
-/

namespace A206806.P16203857257036657264
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093005 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P16203857257036657264

namespace A206806

/-- `∑[∑[A093005(n+1)]]` -/
def P16203857257036657264.Spec : Prop :=
  ∀ n, P16203857257036657264.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P2163762074752826769

`∑[∑[∑[n+1]]]-A006918(n)`
-/

namespace A206806.P2163762074752826769
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A006918 n

end

end A206806.P2163762074752826769

namespace A206806

/-- `∑[∑[∑[n+1]]]-A006918(n)` -/
def P2163762074752826769.Spec : Prop :=
  ∀ n, P2163762074752826769.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P7477554315731311446

`A394293(n+1)+A053307(n)`
-/

namespace A206806.P7477554315731311446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394293 (n + 1) + A053307 n

end

end A206806.P7477554315731311446

namespace A206806

/-- `A394293(n+1)+A053307(n)` -/
def P7477554315731311446.Spec : Prop :=
  ∀ n, P7477554315731311446.a n = A206806 (n + 2)

/-- Found by the tactic `common_recurrence`. -/
theorem P7477554315731311446.correct : P7477554315731311446.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206806, Nat.add_sub_cancel, A206806.P7477554315731311446.a, A206806.P3429056851838489197.a, A053307, A053307.P14944530814893750879.a, A394293, A394293.P13869461825174401717.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -3, 1, 5, -5, -1, 3, -1] [1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 3, 0, 1] [1, -3, 1, 5, -5, -1, 3, -1] [1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -1, 1] [1, -2, -1, 4, -1, -2, 1] [1, -1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A206806

/-! ## A206806.P9785128828507934376

`2*A007009(n+1)-A001752(n)`
-/

namespace A206806.P9785128828507934376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007009 (n + 1) - A001752 n

end

end A206806.P9785128828507934376

namespace A206806

/-- `2*A007009(n+1)-A001752(n)` -/
def P9785128828507934376.Spec : Prop :=
  ∀ n, P9785128828507934376.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P5015035021685976734

`∑[2*A023855(n+1)]-A023855(n+1)`
-/

namespace A206806.P5015035021685976734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A023855 (n + 1)

end

end A206806.P5015035021685976734

namespace A206806

/-- `∑[2*A023855(n+1)]-A023855(n+1)` -/
def P5015035021685976734.Spec : Prop :=
  ∀ n, P5015035021685976734.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P6738564252907149679

`A006918(n+1)+∑[∑[A007590(n+1)]]`
-/

namespace A206806.P6738564252907149679
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007590 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006918 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206806.P6738564252907149679

namespace A206806

/-- `A006918(n+1)+∑[∑[A007590(n+1)]]` -/
def P6738564252907149679.Spec : Prop :=
  ∀ n, P6738564252907149679.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P213920694469782014

`A087811(n+1)*A087811(n+2)-A001752(n)`
-/

namespace A206806.P213920694469782014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087811 (n + 1) * A087811 (n + 2) - A001752 n

end

end A206806.P213920694469782014

namespace A206806

/-- `A087811(n+1)*A087811(n+2)-A001752(n)` -/
def P213920694469782014.Spec : Prop :=
  ∀ n, P213920694469782014.a n = A206806 (n + 2)

end A206806

/-! ## A206806.P15838042140157386688

`A213850(n+1)+A213850(n+2)-A049778(n+2)`
-/

namespace A206806.P15838042140157386688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213850 (n + 1) + (A213850 (n + 2) - A049778 (n + 2))

end

end A206806.P15838042140157386688

namespace A206806

/-- `A213850(n+1)+A213850(n+2)-A049778(n+2)` -/
def P15838042140157386688.Spec : Prop :=
  ∀ n, P15838042140157386688.a n = A206806 (n + 2)

end A206806

/-!
# A206807: Position of 3^n when {2^j} and {3^k} are jointly ranked; complement of A206805.

The programs for A206807, the canonical program `A206807.P2657362194524357236` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206807 has offset 1).

The definition of A206807 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206807.P2657362194524357236

`n+1+floor((n+1)*log2(3))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206807

/-- `n+1+floor((n+1)*log2(3))` -/
def P2657362194524357236.Spec : Prop :=
  ∀ n, P2657362194524357236.a n = A206807 (n + 1)

theorem P2657362194524357236.correct : P2657362194524357236.Spec := by
  intro n
  simp only [A206807, Nat.add_sub_cancel]

end A206807

/-! ## A206807.P4234078920101535279

`fp[floor((n+1)/log2(6))]`
-/

namespace A206807.P4234078920101535279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.logb 2 (6 : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A206807.P4234078920101535279

namespace A206807

/-- `fp[floor((n+1)/log2(6))]` -/
def P4234078920101535279.Spec : Prop :=
  ∀ n, (P4234078920101535279.a n : ℤ) = A206807 (n + 1)

end A206807

/-! ## A206807.P12863240896431381268

`floor(C(n+1, n)*log2(6))`
-/

namespace A206807.P12863240896431381268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 1) n : ℝ) * Real.logb 2 (6 : ℝ)⌋

end

end A206807.P12863240896431381268

namespace A206807

/-- `floor(C(n+1, n)*log2(6))` -/
def P12863240896431381268.Spec : Prop :=
  ∀ n, P12863240896431381268.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P1490073617614817794

`abs(ceil(log2(6)*xor(n, -1)))`
-/

namespace A206807.P1490073617614817794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌈Real.logb 2 (6 : ℝ) * (Int.xor (n : ℤ) (-1) : ℝ)⌉|

end

end A206807.P1490073617614817794

namespace A206807

/-- `abs(ceil(log2(6)*xor(n, -1)))` -/
def P1490073617614817794.Spec : Prop :=
  ∀ n, P1490073617614817794.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P12498906686154390204

`record[floor(abs(1-n)*log2(6))]`
-/

namespace A206807.P12498906686154390204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(|1 - (n : ℤ)| : ℝ) * Real.logb 2 (6 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206807.P12498906686154390204

namespace A206807

/-- `record[floor(abs(1-n)*log2(6))]` -/
def P12498906686154390204.Spec : Prop :=
  ∀ n, P12498906686154390204.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P5667482823285305836

`∑[Δ[floor(n*log2(6))]%11]`
-/

namespace A206807.P5667482823285305836
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) * Real.logb 2 (6 : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) 11

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206807.P5667482823285305836

namespace A206807

/-- `∑[Δ[floor(n*log2(6))]%11]` -/
def P5667482823285305836.Spec : Prop :=
  ∀ n, P5667482823285305836.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P428097878781848343

`∑[runs[floor((n+1)/log2(6))]]`
-/

namespace A206807.P428097878781848343
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.logb 2 (6 : ℝ)⌋

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206807.P428097878781848343

namespace A206807

/-- `∑[runs[floor((n+1)/log2(6))]]` -/
def P428097878781848343.Spec : Prop :=
  ∀ n, (P428097878781848343.a n : ℤ) = A206807 (n + 1)

end A206807

/-! ## A206807.P14813591817197085434

`∑[runs[ceil((n+1)/log2(3))]+1]`
-/

namespace A206807.P14813591817197085434
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.logb 2 (3 : ℝ)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206807.P14813591817197085434

namespace A206807

/-- `∑[runs[ceil((n+1)/log2(3))]+1]` -/
def P14813591817197085434.Spec : Prop :=
  ∀ n, (P14813591817197085434.a n : ℤ) = A206807 (n + 1)

end A206807

/-! ## A206807.P5148675627728402586

`∑[A022921(n)+1]`
-/

namespace A206807.P5148675627728402586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022921 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206807.P5148675627728402586

namespace A206807

/-- `∑[A022921(n)+1]` -/
def P5148675627728402586.Spec : Prop :=
  ∀ n, P5148675627728402586.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P10248342874198563614

`∑[Δ[A056576(n)]+1]`
-/

namespace A206807.P10248342874198563614
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056576 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206807.P10248342874198563614

namespace A206807

/-- `∑[Δ[A056576(n)]+1]` -/
def P10248342874198563614.Spec : Prop :=
  ∀ n, P10248342874198563614.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P16861232127962394853

`∑[char[A325913(n+1)]+2]`
-/

namespace A206807.P16861232127962394853
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325913 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206807.P16861232127962394853

namespace A206807

/-- `∑[char[A325913(n+1)]+2]` -/
def P16861232127962394853.Spec : Prop :=
  ∀ n, (P16861232127962394853.a n : ℤ) = A206807 (n + 1)

end A206807

/-! ## A206807.P11091128182170527887

`A226720(A056576(n+1))`
-/

namespace A206807.P11091128182170527887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226720 (A056576 (n + 1)).toNat

end

end A206807.P11091128182170527887

namespace A206807

/-- `A226720(A056576(n+1))` -/
def P11091128182170527887.Spec : Prop :=
  ∀ n, P11091128182170527887.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P4358471787859395302

`A023443(A122437(n+2))`
-/

namespace A206807.P4358471787859395302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A122437 (n + 2)).toNat

end

end A206807.P4358471787859395302

namespace A206807

/-- `A023443(A122437(n+2))` -/
def P4358471787859395302.Spec : Prop :=
  ∀ n, P4358471787859395302.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P16261325279707268613

`filter[A116966(n), A085242(#)]`
-/

namespace A206807.P16261325279707268613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085242 (f1 j).toNat = 1) n)

end

end A206807.P16261325279707268613

namespace A206807

/-- `filter[A116966(n), A085242(#)]` -/
def P16261325279707268613.Spec : Prop :=
  ∀ n, P16261325279707268613.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P6414715930779843983

`filter[A344180(n), A085242(#)]`
-/

namespace A206807.P6414715930779843983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085242 (f1 j).toNat = 1) n)

end

end A206807.P6414715930779843983

namespace A206807

/-- `filter[A344180(n), A085242(#)]` -/
def P6414715930779843983.Spec : Prop :=
  ∀ n, P6414715930779843983.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P10502754248751194493

`filter[A014681(n+1), A085242(#)]`
-/

namespace A206807.P10502754248751194493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085242 (f1 j).toNat = 1) n)

end

end A206807.P10502754248751194493

namespace A206807

/-- `filter[A014681(n+1), A085242(#)]` -/
def P10502754248751194493.Spec : Prop :=
  ∀ n, P10502754248751194493.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P4775968596772209582

`filter[A064429(n+1), A085242(#)]`
-/

namespace A206807.P4775968596772209582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085242 (f1 j).toNat = 1) n)

end

end A206807.P4775968596772209582

namespace A206807

/-- `filter[A064429(n+1), A085242(#)]` -/
def P4775968596772209582.Spec : Prop :=
  ∀ n, P4775968596772209582.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P14835329305064128540

`filter[A065190(n+1), A085242(#)]`
-/

namespace A206807.P14835329305064128540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085242 (f1 j).toNat = 1) n)

end

end A206807.P14835329305064128540

namespace A206807

/-- `filter[A065190(n+1), A085242(#)]` -/
def P14835329305064128540.Spec : Prop :=
  ∀ n, P14835329305064128540.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P12610383305422129777

`filter[A080412(n+1), A085242(#)]`
-/

namespace A206807.P12610383305422129777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080412 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085242 (f1 j).toNat = 1) n)

end

end A206807.P12610383305422129777

namespace A206807

/-- `filter[A080412(n+1), A085242(#)]` -/
def P12610383305422129777.Spec : Prop :=
  ∀ n, P12610383305422129777.a n = A206807 (n + 1)

end A206807

/-! ## A206807.P9793571943663517589

`filter[A080782(n+1), A085242(#)]`
-/

namespace A206807.P9793571943663517589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085242 (f1 j).toNat = 1) n)

end

end A206807.P9793571943663517589

namespace A206807

/-- `filter[A080782(n+1), A085242(#)]` -/
def P9793571943663517589.Spec : Prop :=
  ∀ n, P9793571943663517589.a n = A206807 (n + 1)

end A206807

/-!
# A206808: a(n) = Sum_{0<j<n} n^3-j^3.

The programs for A206808, the canonical program `A206808.P17307983283159454685` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206808 has offset 2).

The definition of A206808 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206808.P17307983283159454685

`ogf((7+10x+x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206808

/-- `ogf((7+10x+x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P17307983283159454685.Spec : Prop :=
  ∀ n, P17307983283159454685.a n = A206808 (n + 2)

theorem P17307983283159454685.correct : P17307983283159454685.Spec := by
  intro n
  simp only [A206808, Nat.add_sub_cancel]

end A206808

/-! ## A206808.P8864800927167030145

`(3*(n+2)^4-2*(n+2)^3-(n+2)²)/4`
-/

namespace A206808.P8864800927167030145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * (n + 2) ^ 4 : ℤ) - (2 * (n + 2) ^ 3 : ℤ) - ((n + 2) ^ 2 : ℤ) : ℚ) / 4

end

end A206808.P8864800927167030145

namespace A206808

/-- `(3*(n+2)^4-2*(n+2)^3-(n+2)²)/4` -/
def P8864800927167030145.Spec : Prop :=
  ∀ n, P8864800927167030145.a n = (A206808 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8864800927167030145.correct : P8864800927167030145.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206808, Nat.add_sub_cancel, A206808.P8864800927167030145.a, A206808.P17307983283159454685.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206808

/-! ## A206808.P12662428320963626282

`∑[lcm(n+1, Δ[(n+1)^3])]`
-/

namespace A206808.P12662428320963626282
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206808.P12662428320963626282

namespace A206808

/-- `∑[lcm(n+1, Δ[(n+1)^3])]` -/
def P12662428320963626282.Spec : Prop :=
  ∀ n, (P12662428320963626282.a n : ℤ) = A206808 (n + 2)

end A206808

/-! ## A206808.P13535341585485110670

`(n+2)^4-C(n+3, 2)²`
-/

namespace A206808.P13535341585485110670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 4 : ℤ) - (Nat.choose (n + 3) 2 ^ 2 : ℤ)

end

end A206808.P13535341585485110670

namespace A206808

/-- `(n+2)^4-C(n+3, 2)²` -/
def P13535341585485110670.Spec : Prop :=
  ∀ n, P13535341585485110670.a n = A206808 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P13535341585485110670.correct : P13535341585485110670.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206808, Nat.add_sub_cancel, A206808.P13535341585485110670.a, A206808.P17307983283159454685.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A206808

/-! ## A206808.P9461766315672941008

`C((n+2)², 2)+∑[n+1]²`
-/

namespace A206808.P9461766315672941008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 2) ^ 2) 2 + (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A206808.P9461766315672941008

namespace A206808

/-- `C((n+2)², 2)+∑[n+1]²` -/
def P9461766315672941008.Spec : Prop :=
  ∀ n, (P9461766315672941008.a n : ℤ) = A206808 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P9461766315672941008.correct : P9461766315672941008.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206808, Nat.add_sub_cancel, A206808.P9461766315672941008.f1, A206808.P9461766315672941008.a, A206808.P17307983283159454685.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A206808

/-! ## A206808.P14354250846564901957

`∑[or(1, ∑[6*(n+1)])*(n+1)]`
-/

namespace A206808.P14354250846564901957
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f2 j) * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206808.P14354250846564901957

namespace A206808

/-- `∑[or(1, ∑[6*(n+1)])*(n+1)]` -/
def P14354250846564901957.Spec : Prop :=
  ∀ n, (P14354250846564901957.a n : ℤ) = A206808 (n + 2)

end A206808

/-! ## A206808.P8807826383681911334

`(n+2)²²-Δ[C(n+3, 3)]²`
-/

namespace A206808.P8807826383681911334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2) ^ 2 : ℤ) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A206808.P8807826383681911334

namespace A206808

/-- `(n+2)²²-Δ[C(n+3, 3)]²` -/
def P8807826383681911334.Spec : Prop :=
  ∀ n, P8807826383681911334.a n = A206808 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P8807826383681911334.correct : P8807826383681911334.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206808, Nat.add_sub_cancel, A206808.P8807826383681911334.f1, A206808.P8807826383681911334.a, A206808.P17307983283159454685.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A206808

/-! ## A206808.P13459846670740163281

`∑[n+1]*∑[a(n-1)+3]` with `a(0)=7, a(1)=8`
-/

namespace A206808.P13459846670740163281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [7, 8] fun n f2 =>
  f2 (n - 1) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A206808.P13459846670740163281

namespace A206808

/-- `∑[n+1]*∑[a(n-1)+3]` -/
def P13459846670740163281.Spec : Prop :=
  ∀ n, (P13459846670740163281.a n : ℤ) = A206808 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P13459846670740163281.correct : P13459846670740163281.Spec := by
  sequence_tactic Tactics.keepers_merged [A206808] [A206808.P13459846670740163281.f1, A206808.P13459846670740163281.f2, A206808.P13459846670740163281.a, A206808.P17307983283159454685.a] []

end A206808

/-! ## A206808.P3950117065133414313

`∑[n+1]*Δ[(n+2)*C(n+2, 2)]`
-/

namespace A206808.P3950117065133414313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * Nat.choose (n + 2) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A206808.P3950117065133414313

namespace A206808

/-- `∑[n+1]*Δ[(n+2)*C(n+2, 2)]` -/
def P3950117065133414313.Spec : Prop :=
  ∀ n, P3950117065133414313.a n = A206808 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P3950117065133414313.correct : P3950117065133414313.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206808, Nat.add_sub_cancel, A206808.P3950117065133414313.f1, A206808.P3950117065133414313.f2, A206808.P3950117065133414313.a, A206808.P17307983283159454685.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A206808

/-! ## A206808.P1833199493825192634

`(∑[n+1]+lcm(n+2, n+3))*∑[n+1]`
-/

namespace A206808.P1833199493825192634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm (n + 2) (n + 3)) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A206808.P1833199493825192634

namespace A206808

/-- `(∑[n+1]+lcm(n+2, n+3))*∑[n+1]` -/
def P1833199493825192634.Spec : Prop :=
  ∀ n, (P1833199493825192634.a n : ℤ) = A206808 (n + 2)

end A206808

/-! ## A206808.P5457158093021116536

`∑[∑[A304163(n+1)]]`
-/

namespace A206808.P5457158093021116536
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304163 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206808.P5457158093021116536

namespace A206808

/-- `∑[∑[A304163(n+1)]]` -/
def P5457158093021116536.Spec : Prop :=
  ∀ n, P5457158093021116536.a n = A206808 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5457158093021116536.correct : P5457158093021116536.Spec := by
  sequence_tactic Tactics.window7_closers_references [A206808] [A206808.P5457158093021116536.f2, A206808.P5457158093021116536.f1, A206808.P5457158093021116536.a, A206808.P17307983283159454685.a] [A304163, A304163.P8672911586747893723.a]

end A206808

/-! ## A206808.P13041710413716065270

`∑[A143943(n+1)-(n+1)]`
-/

namespace A206808.P13041710413716065270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143943 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206808.P13041710413716065270

namespace A206808

/-- `∑[A143943(n+1)-(n+1)]` -/
def P13041710413716065270.Spec : Prop :=
  ∀ n, P13041710413716065270.a n = A206808 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13041710413716065270.correct : P13041710413716065270.Spec := by
  sequence_tactic Tactics.window7_closers_references [A206808] [A206808.P13041710413716065270.f1, A206808.P13041710413716065270.a, A206808.P17307983283159454685.a] [A143943, A143943.P9901473116511251571.a]

end A206808

/-! ## A206808.P7510457167853947426

`A085537(n+2)-∑[n+1]²`
-/

namespace A206808.P7510457167853947426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085537 (n + 2) - (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ)

end

end A206808.P7510457167853947426

namespace A206808

/-- `A085537(n+2)-∑[n+1]²` -/
def P7510457167853947426.Spec : Prop :=
  ∀ n, P7510457167853947426.a n = A206808 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7510457167853947426.correct : P7510457167853947426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206808] [A206808.P7510457167853947426.f1, A206808.P7510457167853947426.a, A206808.P17307983283159454685.a] [A085537, A085537.P16655703013365461026.a]

end A206808

/-! ## A206808.P12301477998438155232

`A033487(n)+A027482(n+2)`
-/

namespace A206808.P12301477998438155232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033487 n + A027482 (n + 2)

end

end A206808.P12301477998438155232

namespace A206808

/-- `A033487(n)+A027482(n+2)` -/
def P12301477998438155232.Spec : Prop :=
  ∀ n, P12301477998438155232.a n = A206808 (n + 2)

end A206808

/-! ## A206808.P10647184534452118415

`Δ[(n+2)*A000217(n+1)]*A000217(n+1)`
-/

namespace A206808.P10647184534452118415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A000217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000217 (n + 1)

end

end A206808.P10647184534452118415

namespace A206808

/-- `Δ[(n+2)*A000217(n+1)]*A000217(n+1)` -/
def P10647184534452118415.Spec : Prop :=
  ∀ n, P10647184534452118415.a n = A206808 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10647184534452118415.correct : P10647184534452118415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206808] [A206808.P10647184534452118415.f1, A206808.P10647184534452118415.a, A206808.P17307983283159454685.a] [A000217, A000217.P10269402890581615239.a]

end A206808

/-! ## A206808.P15654442385500462088

`A027482(n+2)+A000096(n)*A000217(n+1)`
-/

namespace A206808.P15654442385500462088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027482 (n + 2) + A000096 n * A000217 (n + 1)

end

end A206808.P15654442385500462088

namespace A206808

/-- `A027482(n+2)+A000096(n)*A000217(n+1)` -/
def P15654442385500462088.Spec : Prop :=
  ∀ n, P15654442385500462088.a n = A206808 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15654442385500462088.correct : P15654442385500462088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206808] [A206808.P15654442385500462088.a, A206808.P17307983283159454685.a] [A000096, A000096.P6925830517264718723.a, A000217, A000217.P10269402890581615239.a, A027482, A027482.P1334308615150628747.a]

end A206808

/-! ## A206808.P10216829503750776651

`∑[A249354(n+1)]`
-/

namespace A206808.P10216829503750776651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249354 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206808.P10216829503750776651

namespace A206808

/-- `∑[A249354(n+1)]` -/
def P10216829503750776651.Spec : Prop :=
  ∀ n, P10216829503750776651.a n = A206808 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10216829503750776651.correct : P10216829503750776651.Spec := by
  sequence_tactic Tactics.window7_closers_references [A206808] [A206808.P10216829503750776651.f1, A206808.P10216829503750776651.a, A206808.P17307983283159454685.a] [A249354, A249354.P14794765986060037338.a]

end A206808

/-! ## A206808.P3539880132207851482

`∑[(n+1)*A003215(n+1)]`
-/

namespace A206808.P3539880132207851482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A003215 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206808.P3539880132207851482

namespace A206808

/-- `∑[(n+1)*A003215(n+1)]` -/
def P3539880132207851482.Spec : Prop :=
  ∀ n, P3539880132207851482.a n = A206808 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3539880132207851482.correct : P3539880132207851482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206808] [A206808.P3539880132207851482.f1, A206808.P3539880132207851482.a, A206808.P17307983283159454685.a] [A003215, A003215.P5851317289441473820.a]

end A206808

/-! ## A206808.P6200538161324711884

`(n+1)/2*A036659(n+2)`
-/

namespace A206808.P6200538161324711884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A036659 (n + 2) : ℚ)

end

end A206808.P6200538161324711884

namespace A206808

/-- `(n+1)/2*A036659(n+2)` -/
def P6200538161324711884.Spec : Prop :=
  ∀ n, P6200538161324711884.a n = (A206808 (n + 2) : ℚ)

end A206808

/-! ## A206808.P10739382041598671993

`A126274(n+1)-(n+2)^3`
-/

namespace A206808.P10739382041598671993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126274 (n + 1) - ((n + 2) ^ 3 : ℤ)

end

end A206808.P10739382041598671993

namespace A206808

/-- `A126274(n+1)-(n+2)^3` -/
def P10739382041598671993.Spec : Prop :=
  ∀ n, P10739382041598671993.a n = A206808 (n + 2)

/-- Found by the tactic `common_recurrence`. -/
theorem P10739382041598671993.correct : P10739382041598671993.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206808, Nat.add_sub_cancel, A206808.P10739382041598671993.a, A206808.P17307983283159454685.a, A126274, A126274.P10511103189977053010.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [7, 10, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 10, 7] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A206808

/-!
# A206809: a(n) = Sum_{0<j<k<=n} k^3-j^3.

The programs for A206809, the canonical program `A206809.P8571574385367316350` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206809 has offset 2).

The definition of A206809 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206809.P8571574385367316350

`ogf((7+10x+x^2)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206809

/-- `ogf((7+10x+x^2)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P8571574385367316350.Spec : Prop :=
  ∀ n, P8571574385367316350.a n = A206809 (n + 2)

theorem P8571574385367316350.correct : P8571574385367316350.Spec := by
  intro n
  simp only [A206809, Nat.add_sub_cancel]

end A206809

/-! ## A206809.P2546395184008719565

`∑[∑[Δ[(n+1)^3]*(n+1)]]`
-/

namespace A206809.P2546395184008719565
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f3 (n + 1) : ℤ) - (f3 n : ℤ)) * (n + 1 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206809.P2546395184008719565

namespace A206809

/-- `∑[∑[Δ[(n+1)^3]*(n+1)]]` -/
def P2546395184008719565.Spec : Prop :=
  ∀ n, P2546395184008719565.a n = A206809 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P2546395184008719565.correct : P2546395184008719565.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206809, Nat.add_sub_cancel, A206809.P2546395184008719565.f3, A206809.P2546395184008719565.f2, A206809.P2546395184008719565.f1, A206809.P2546395184008719565.a, A206809.P8571574385367316350.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206809

/-! ## A206809.P12152783163978441922

`Δ[A101089(n+1)-A101094(n+1)]`
-/

namespace A206809.P12152783163978441922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101089 (n + 1) - A101094 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206809.P12152783163978441922

namespace A206809

/-- `Δ[A101089(n+1)-A101094(n+1)]` -/
def P12152783163978441922.Spec : Prop :=
  ∀ n, P12152783163978441922.a n = A206809 (n + 2)

end A206809

/-! ## A206809.P10270494745592666678

`A000538(n+2)-A024166(n+2)`
-/

namespace A206809.P10270494745592666678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000538 (n + 2) - A024166 (n + 2)

end

end A206809.P10270494745592666678

namespace A206809

/-- `A000538(n+2)-A024166(n+2)` -/
def P10270494745592666678.Spec : Prop :=
  ∀ n, P10270494745592666678.a n = A206809 (n + 2)

end A206809

/-!
# A206810: Sum_{0<j<n} (n^4-j^4).

The programs for A206810, the canonical program `A206810.P5363790547874022668` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206810 has offset 2).

The definition of A206810 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206810.P5363790547874022668

`ogf((15+55x+25x^2+x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206810

/-- `ogf((15+55x+25x^2+x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P5363790547874022668.Spec : Prop :=
  ∀ n, P5363790547874022668.a n = A206810 (n + 2)

theorem P5363790547874022668.correct : P5363790547874022668.Spec := by
  intro n
  simp only [A206810, Nat.add_sub_cancel]

end A206810

/-! ## A206810.P10427238831301241698

`(n+2-10*(n+2)^3-15*(n+2)^4+24*(n+2)^5)/30`
-/

namespace A206810.P10427238831301241698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) - (10 * (n + 2) ^ 3 : ℤ) - (15 * (n + 2) ^ 4 : ℤ) + (24 * (n + 2) ^ 5 : ℤ) : ℚ) / 30

end

end A206810.P10427238831301241698

namespace A206810

/-- `(n+2-10*(n+2)^3-15*(n+2)^4+24*(n+2)^5)/30` -/
def P10427238831301241698.Spec : Prop :=
  ∀ n, P10427238831301241698.a n = (A206810 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10427238831301241698.correct : P10427238831301241698.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206810, Nat.add_sub_cancel, A206810.P10427238831301241698.a, A206810.P5363790547874022668.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206810

/-! ## A206810.P16722757478791629851

`∑[lcm(n+1, Δ[(n+1)²²])]`
-/

namespace A206810.P16722757478791629851
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206810.P16722757478791629851

namespace A206810

/-- `∑[lcm(n+1, Δ[(n+1)²²])]` -/
def P16722757478791629851.Spec : Prop :=
  ∀ n, (P16722757478791629851.a n : ℤ) = A206810 (n + 2)

end A206810

/-! ## A206810.P8270537967067885542

`∑[(n+1)*A005917(n+2)]`
-/

namespace A206810.P8270537967067885542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A005917 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206810.P8270537967067885542

namespace A206810

/-- `∑[(n+1)*A005917(n+2)]` -/
def P8270537967067885542.Spec : Prop :=
  ∀ n, P8270537967067885542.a n = A206810 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8270537967067885542.correct : P8270537967067885542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206810] [A206810.P8270537967067885542.f1, A206810.P8270537967067885542.a, A206810.P5363790547874022668.a] [A005917, A005917.P593194106963301078.a]

end A206810

/-! ## A206810.P13386506936612870091

`∑[Δ[A000290(n+1)²]*(n+1)]`
-/

namespace A206810.P13386506936612870091
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206810.P13386506936612870091

namespace A206810

/-- `∑[Δ[A000290(n+1)²]*(n+1)]` -/
def P13386506936612870091.Spec : Prop :=
  ∀ n, P13386506936612870091.a n = A206810 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13386506936612870091.correct : P13386506936612870091.Spec := by
  sequence_tactic Tactics.window7_closers_references [A206810] [A206810.P13386506936612870091.f2, A206810.P13386506936612870091.f1, A206810.P13386506936612870091.a, A206810.P5363790547874022668.a] [A000290, A000290.P12206242496348924484.a]

end A206810

/-! ## A206810.P9995700271608528437

`A085538(n+2)-A000538(n+1)`
-/

namespace A206810.P9995700271608528437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085538 (n + 2) - A000538 (n + 1)

end

end A206810.P9995700271608528437

namespace A206810

/-- `A085538(n+2)-A000538(n+1)` -/
def P9995700271608528437.Spec : Prop :=
  ∀ n, P9995700271608528437.a n = A206810 (n + 2)

/-- Found by the tactic `common_recurrence`. -/
theorem P9995700271608528437.correct : P9995700271608528437.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206810, Nat.add_sub_cancel, A206810.P9995700271608528437.a, A206810.P5363790547874022668.a, A000538, A000538.P7484302140076082717.a, A085538, A085538.P4728706090558992157.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [15, 55, 25, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 11, 11, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A206810

/-! ## A206810.P2025822691081183819

`∑[Δ[A000583(n+1)]*(n+1)]`
-/

namespace A206810.P2025822691081183819
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000583 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206810.P2025822691081183819

namespace A206810

/-- `∑[Δ[A000583(n+1)]*(n+1)]` -/
def P2025822691081183819.Spec : Prop :=
  ∀ n, P2025822691081183819.a n = A206810 (n + 2)

end A206810

/-! ## A206810.P576358650271947749

`∑[(n+1)*Δ[A002523(n+1)]]`
-/

namespace A206810.P576358650271947749
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002523 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206810.P576358650271947749

namespace A206810

/-- `∑[(n+1)*Δ[A002523(n+1)]]` -/
def P576358650271947749.Spec : Prop :=
  ∀ n, P576358650271947749.a n = A206810 (n + 2)

end A206810

/-! ## A206810.P14853703020738059210

`A000584(n+2)-A000538(n+2)`
-/

namespace A206810.P14853703020738059210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 (n + 2) - A000538 (n + 2)

end

end A206810.P14853703020738059210

namespace A206810

/-- `A000584(n+2)-A000538(n+2)` -/
def P14853703020738059210.Spec : Prop :=
  ∀ n, P14853703020738059210.a n = A206810 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14853703020738059210.correct : P14853703020738059210.Spec := by
  sequence_tactic Tactics.window7_closers_references [A206810] [A206810.P14853703020738059210.a, A206810.P5363790547874022668.a] [A000538, A000538.P7484302140076082717.a, A000584, A000584.P5477385692209315495.a]

end A206810

/-! ## A206810.P2354263038373470805

`Δ[A000539(n+1)]-A000538(n+2)`
-/

namespace A206810.P2354263038373470805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000538 (n + 2)

end

end A206810.P2354263038373470805

namespace A206810

/-- `Δ[A000539(n+1)]-A000538(n+2)` -/
def P2354263038373470805.Spec : Prop :=
  ∀ n, P2354263038373470805.a n = A206810 (n + 2)

end A206810

/-! ## A206810.P2321529640302722282

`A000584(n+2)-Δ[A101089(n+1)]`
-/

namespace A206810.P2321529640302722282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 (n + 2) - (f1 (n + 1) - f1 n)

end

end A206810.P2321529640302722282

namespace A206810

/-- `A000584(n+2)-Δ[A101089(n+1)]` -/
def P2321529640302722282.Spec : Prop :=
  ∀ n, P2321529640302722282.a n = A206810 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2321529640302722282.correct : P2321529640302722282.Spec := by
  sequence_tactic Tactics.window7_closers_references [A206810] [A206810.P2321529640302722282.f1, A206810.P2321529640302722282.a, A206810.P5363790547874022668.a] [A000584, A000584.P5477385692209315495.a, A101089, A101089.P3030192742958660166.a]

end A206810

/-! ## A206810.P11018893838384262519

`∑[floor(A060884(2*n+3)/4)]`
-/

namespace A206810.P11018893838384262519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A060884 (2 * n + 3) : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206810.P11018893838384262519

namespace A206810

/-- `∑[floor(A060884(2*n+3)/4)]` -/
def P11018893838384262519.Spec : Prop :=
  ∀ n, P11018893838384262519.a n = A206810 (n + 2)

end A206810

/-! ## A206810.P17061098181552457460

`∑[(n+1)*A006003(2*n+3)]`
-/

namespace A206810.P17061098181552457460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A006003 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206810.P17061098181552457460

namespace A206810

/-- `∑[(n+1)*A006003(2*n+3)]` -/
def P17061098181552457460.Spec : Prop :=
  ∀ n, P17061098181552457460.a n = A206810 (n + 2)

end A206810

/-! ## A206810.P12251877886596959482

`Δ[(n+2)*∑[A000332(2*n+3)]]`
-/

namespace A206810.P12251877886596959482
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (2 * n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206810.P12251877886596959482

namespace A206810

/-- `Δ[(n+2)*∑[A000332(2*n+3)]]` -/
def P12251877886596959482.Spec : Prop :=
  ∀ n, P12251877886596959482.a n = A206810 (n + 2)

end A206810

/-!
# A206811: Sum_{0<j<k<=n} (k^4-j^4).

The programs for A206811, the canonical program `A206811.P9580475001416291143` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206811 has offset 2).

The definition of A206811 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206811.P9580475001416291143

`ogf((15+55x+25x^2+x^3)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206811

/-- `ogf((15+55x+25x^2+x^3)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P9580475001416291143.Spec : Prop :=
  ∀ n, P9580475001416291143.a n = A206811 (n + 2)

theorem P9580475001416291143.correct : P9580475001416291143.Spec := by
  intro n
  simp only [A206811, Nat.add_sub_cancel]

end A206811

/-! ## A206811.P11509137746891594197

`(n+2)*(1+n+2)²*(1-6*(n+2)+(n+2)²+4*(n+2)^3)/30`
-/

namespace A206811.P11509137746891594197
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 2) * (1 + (n + 2)) ^ 2 : ℤ) * (1 - (6 * (n + 2) : ℤ) + ((n + 2) ^ 2 : ℤ) + (4 * (n + 2) ^ 3 : ℤ)) : ℚ) / 30

end

end A206811.P11509137746891594197

namespace A206811

/-- `(n+2)*(1+n+2)²*(1-6*(n+2)+(n+2)²+4*(n+2)^3)/30` -/
def P11509137746891594197.Spec : Prop :=
  ∀ n, P11509137746891594197.a n = (A206811 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11509137746891594197.correct : P11509137746891594197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206811, Nat.add_sub_cancel, A206811.P11509137746891594197.a, A206811.P9580475001416291143.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206811

/-! ## A206811.P8065978446811901618

`(n+3)*∑[C(2*n+5, 4)]`
-/

namespace A206811.P8065978446811901618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 5) 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A206811.P8065978446811901618

namespace A206811

/-- `(n+3)*∑[C(2*n+5, 4)]` -/
def P8065978446811901618.Spec : Prop :=
  ∀ n, (P8065978446811901618.a n : ℤ) = A206811 (n + 2)

end A206811

/-! ## A206811.P10502957033792101590

`∑[∑[lcm(n+1, Δ[(n+1)²²])]]`
-/

namespace A206811.P10502957033792101590
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206811.P10502957033792101590

namespace A206811

/-- `∑[∑[lcm(n+1, Δ[(n+1)²²])]]` -/
def P10502957033792101590.Spec : Prop :=
  ∀ n, (P10502957033792101590.a n : ℤ) = A206811 (n + 2)

end A206811

/-! ## A206811.P13873826475702026369

`∑[A206810(n+2)]`
-/

namespace A206811.P13873826475702026369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206810 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206811.P13873826475702026369

namespace A206811

/-- `∑[A206810(n+2)]` -/
def P13873826475702026369.Spec : Prop :=
  ∀ n, P13873826475702026369.a n = A206811 (n + 2)

/-- Found by the tactic `common_recurrence`. -/
theorem P13873826475702026369.correct : P13873826475702026369.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206811, Nat.add_sub_cancel, A206811.P13873826475702026369.f1, A206811.P13873826475702026369.a, A206811.P9580475001416291143.a, A206810, A206810.P5363790547874022668.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [15, 55, 25, 1] [1, -7, 21, -35, 35, -21, 7, -1] [1] [1, -7, 21, -35, 35, -21, 7, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [15, 55, 25, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A206811

/-! ## A206811.P10426304963133234803

`(n+3)*∑[A053126(n+4)]`
-/

namespace A206811.P10426304963133234803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053126 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A206811.P10426304963133234803

namespace A206811

/-- `(n+3)*∑[A053126(n+4)]` -/
def P10426304963133234803.Spec : Prop :=
  ∀ n, P10426304963133234803.a n = A206811 (n + 2)

end A206811

/-! ## A206811.P5493837118084354356

`Δ[A101092(n+1)-A101090(n+1)]`
-/

namespace A206811.P5493837118084354356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101092 (n + 1) - A101090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A206811.P5493837118084354356

namespace A206811

/-- `Δ[A101092(n+1)-A101090(n+1)]` -/
def P5493837118084354356.Spec : Prop :=
  ∀ n, P5493837118084354356.a n = A206811 (n + 2)

end A206811

/-! ## A206811.P9077095769542117648

`A101092(n+2)-(A101092(n+1)+A101089(n+2))`
-/

namespace A206811.P9077095769542117648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101092 (n + 2) - (A101092 (n + 1) + A101089 (n + 2))

end

end A206811.P9077095769542117648

namespace A206811

/-- `A101092(n+2)-(A101092(n+1)+A101089(n+2))` -/
def P9077095769542117648.Spec : Prop :=
  ∀ n, P9077095769542117648.a n = A206811 (n + 2)

end A206811

/-! ## A206811.P4662657338675122807

`(n+3)*A001753(Δ[n²])`
-/

namespace A206811.P4662657338675122807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * A001753 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A206811.P4662657338675122807

namespace A206811

/-- `(n+3)*A001753(Δ[n²])` -/
def P4662657338675122807.Spec : Prop :=
  ∀ n, P4662657338675122807.a n = A206811 (n + 2)

end A206811

/-! ## A206811.P828642021956565788

`(n+3)*∑[A000332(2*n+5)]`
-/

namespace A206811.P828642021956565788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A206811.P828642021956565788

namespace A206811

/-- `(n+3)*∑[A000332(2*n+5)]` -/
def P828642021956565788.Spec : Prop :=
  ∀ n, P828642021956565788.a n = A206811 (n + 2)

end A206811

/-!
# A206812: Position of 2^n in joint ranking of {2^i}, {3^j}, {5^k}.

The programs for A206812, there is no canonical definition to state claims against.
-/

/-! ## A206812.P6788993088882927189

`A226722(2+n)-1`
-/

namespace A206812.P6788993088882927189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226722 (2 + n) - 1

end

end A206812.P6788993088882927189

/-! ## A206812.P2841057079752851823

`∑[abs(Δ[A226722(1+n)])]`
-/

namespace A206812.P2841057079752851823
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226722 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206812.P2841057079752851823

/-! ## A206812.P2322863422291417582

`A023443(A226722(n+2))`
-/

namespace A206812.P2322863422291417582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A226722 (n + 2)).toNat

end

end A206812.P2322863422291417582

/-! ## A206812.P1027470912543710238

`A011772(C(A226722(n+2), 2))`
-/

namespace A206812.P1027470912543710238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011772 (Nat.choose (A226722 (n + 2)).toNat 2)

end

end A206812.P1027470912543710238

/-! ## A206812.P4000561985660824518

`∑[A000027(Δ[A226722(n+1)])]`
-/

namespace A206812.P4000561985660824518
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226722 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206812.P4000561985660824518

/-! ## A206812.P5194520821968979080

`∑[A000041(Δ[A226722(n+1)])]`
-/

namespace A206812.P5194520821968979080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226722 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206812.P5194520821968979080

/-! ## A206812.P16869648478218239967

`∑[A001935(Δ[A226722(n+1)])]`
-/

namespace A206812.P16869648478218239967
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226722 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001935 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206812.P16869648478218239967

/-! ## A206812.P6615350991511798287

`∑[A003586(Δ[A226722(n+1)])]`
-/

namespace A206812.P6615350991511798287
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226722 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003586 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206812.P6615350991511798287

/-! ## A206812.P17128296777691362981

`∑[A005117(Δ[A226722(n+1)])]`
-/

namespace A206812.P17128296777691362981
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226722 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206812.P17128296777691362981

/-! ## A206812.P3147916383897834209

`∑[A006530(Δ[A226722(n+1)])]`
-/

namespace A206812.P3147916383897834209
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226722 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206812.P3147916383897834209

/-!
# A206813: Position of 3^n in joint ranking of {2^i}, {3^j}, {5^k}.

The programs for A206813, there is no canonical definition to state claims against.
-/

/-! ## A206813.P36740851600468233

`A226723(1+n)-1`
-/

namespace A206813.P36740851600468233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226723 (1 + n) - 1

end

end A206813.P36740851600468233

/-! ## A206813.P11764205639847379811

`row(C(A226723(n+1), 2))`
-/

namespace A206813.P11764205639847379811
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A226723 (n + 1)).toNat 2)

end

end A206813.P11764205639847379811

/-! ## A206813.P3934408717656653038

`A023443(A226723(1+n))`
-/

namespace A206813.P3934408717656653038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A226723 (1 + n)).toNat

end

end A206813.P3934408717656653038

/-! ## A206813.P9416225002849431032

`A023444(A226723(1+n)+1)`
-/

namespace A206813.P9416225002849431032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A226723 (1 + n) + 1).toNat

end

end A206813.P9416225002849431032

/-! ## A206813.P15890137793562935238

`A289207(A226723(n+1)+1)`
-/

namespace A206813.P15890137793562935238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A226723 (n + 1) + 1).toNat

end

end A206813.P15890137793562935238

/-! ## A206813.P16317124777843167005

`A023445(A226723(n+1)+2)`
-/

namespace A206813.P16317124777843167005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A226723 (n + 1) + 2).toNat

end

end A206813.P16317124777843167005

/-! ## A206813.P15136387284555401771

`A059169(4*A226723(n+1))`
-/

namespace A206813.P15136387284555401771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059169 (4 * A226723 (n + 1)).toNat

end

end A206813.P15136387284555401771

/-! ## A206813.P2708876702456551725

`A001478(n+1)+A226723(n+1)+n`
-/

namespace A206813.P2708876702456551725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + (A226723 (n + 1) + (n : ℤ))

end

end A206813.P2708876702456551725

/-! ## A206813.P3396377306588634628

`A233583(A226723(n+1)%A066322(n))`
-/

namespace A206813.P3396377306588634628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (Int.tmod (A226723 (n + 1)) (A066322 n)).toNat

end

end A206813.P3396377306588634628

/-!
# A206814: Position of 5^n in joint ranking of {2^i}, {3^j}, {5^k}.

The programs for A206814, there is no canonical definition to state claims against.
-/

/-! ## A206814.P999561215095947713

`A226724(1+n)-1`
-/

namespace A206814.P999561215095947713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226724 (1 + n) - 1

end

end A206814.P999561215095947713

/-! ## A206814.P1306876630304937555

`floor(∑[A022927(n)]+(n+1)*log2(10))`
-/

namespace A206814.P1306876630304937555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022927 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ) + (n + 1 : ℝ) * Real.logb 2 (10 : ℝ)⌋

end

end A206814.P1306876630304937555

/-! ## A206814.P848775257396968048

`A023443(A226724(1+n))`
-/

namespace A206814.P848775257396968048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A226724 (1 + n)).toNat

end

end A206814.P848775257396968048

/-! ## A206814.P13214241201406619613

`record[A226724(A134478(n))-1]`
-/

namespace A206814.P13214241201406619613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226724 (A134478 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206814.P13214241201406619613

/-! ## A206814.P7861027281258353746

`A066343(n+1)+∑[A022927(n)]`
-/

namespace A206814.P7861027281258353746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022927 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066343 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206814.P7861027281258353746

/-! ## A206814.P4636500322501228740

`∑[A129344(n+1)+A022927(n)]-1`
-/

namespace A206814.P4636500322501228740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129344 (n + 1) + A022927 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A206814.P4636500322501228740

/-!
# A206815: Position of n+pi(n) in the joint ranking of {j+pi(j)} and {k+(k+1)/log(k+1)}.

The programs for A206815, there is no canonical definition to state claims against.
-/

/-! ## A206815.P447596935219521806

`A207384(n)+a(n-1)` with `a(0)=1`
-/

namespace A206815.P447596935219521806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A207384 n + a (n - 1)

end

end A206815.P447596935219521806

/-! ## A206815.P2712856056266019562

`∑[A207384(round(sqrt(n²+1)))]`
-/

namespace A206815.P2712856056266019562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207384 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206815.P2712856056266019562

/-! ## A206815.P1861241814921553796

`comp[A207385(n)+a(n-1)]+1` with `a(0)=2`
-/

namespace A206815.P1861241814921553796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A207385 n + f1 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A206815.P1861241814921553796

/-! ## A206815.P8411064874909827826

`∑[dr(A207384(A028310(n)))]`
-/

namespace A206815.P8411064874909827826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A207384 (A028310 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206815.P8411064874909827826

/-! ## A206815.P17807894599417878809

`∑[A207384(n)-A173532(a(n-1))]` with `a(0)=1`
-/

namespace A206815.P17807894599417878809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A207384 n - A173532 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206815.P17807894599417878809

/-! ## A206815.P4834822486917482149

`∑[A207384(n)-A326152(a(n-1))]` with `a(0)=1`
-/

namespace A206815.P4834822486917482149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A207384 n - A326152 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206815.P4834822486917482149

/-! ## A206815.P1103539512346098241

`∑[A207384(n)/A064822(a(n-1))]` with `a(0)=1`
-/

namespace A206815.P1103539512346098241
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (A207384 n : ℚ) / (A064822 (SequenceMachineLib.roundAway (f1 (n - 1))).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206815.P1103539512346098241

/-! ## A206815.P11346731165594342964

`∑[A207384(n)/A128570(a(n-1))]` with `a(0)=1`
-/

namespace A206815.P11346731165594342964
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (A207384 n : ℚ) / (A128570 (SequenceMachineLib.roundAway (f1 (n - 1))).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206815.P11346731165594342964

/-! ## A206815.P1759488317415455353

`∑[A207384(n)^A007318(a(n-1))]` with `a(0)=1`
-/

namespace A206815.P1759488317415455353
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f1 =>
  (A207384 n : ℚ) ^ (A007318 (SequenceMachineLib.roundAway (f1 (n - 1))).toNat : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206815.P1759488317415455353

/-! ## A206815.P3655308542698794114

`∑[A207384(n+1)]+1-A207384(n+1)`
-/

namespace A206815.P3655308542698794114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207384 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A207384 (n + 1))

end

end A206815.P3655308542698794114

/-!
# A206816: a(n) = Sum_{0<j<n} (n!-j!).

The programs for A206816, the canonical program `A206816.P9772308617466538774` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206816 has offset 2).

The definition of A206816 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206816.P9772308617466538774

`A001563(n+2)-A007489(n+2)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A206816

/-- `A001563(n+2)-A007489(n+2)` -/
def P9772308617466538774.Spec : Prop :=
  ∀ n, P9772308617466538774.a n = A206816 (n + 2)

theorem P9772308617466538774.correct : P9772308617466538774.Spec := by
  intro n
  simp only [A206816, Nat.add_sub_cancel]

end A206816

/-! ## A206816.P5408394869230715899

`∑[n!*Δ[∑[n]²]]`
-/

namespace A206816.P5408394869230715899
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206816.P5408394869230715899

namespace A206816

/-- `∑[n!*Δ[∑[n]²]]` -/
def P5408394869230715899.Spec : Prop :=
  ∀ n, P5408394869230715899.a n = A206816 (n + 2)

end A206816

/-! ## A206816.P3936569129420470017

`∑[(1+n)^3*n!]`
-/

namespace A206816.P3936569129420470017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 3 * Nat.factorial n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206816.P3936569129420470017

namespace A206816

/-- `∑[(1+n)^3*n!]` -/
def P3936569129420470017.Spec : Prop :=
  ∀ n, (P3936569129420470017.a n : ℤ) = A206816 (n + 2)

end A206816

/-! ## A206816.P16535646777695003388

`∑[n!/(n+1)^-3]`
-/

namespace A206816.P16535646777695003388
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (n + 1 : ℚ) ^ (-3 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206816.P16535646777695003388

namespace A206816

/-- `∑[n!/(n+1)^-3]` -/
def P16535646777695003388.Spec : Prop :=
  ∀ n, P16535646777695003388.a n = (A206816 (n + 2) : ℚ)

end A206816

/-! ## A206816.P5891751621905067302

`∑[(n+1)*Δ[(n+1)!]]`
-/

namespace A206816.P5891751621905067302
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206816.P5891751621905067302

namespace A206816

/-- `∑[(n+1)*Δ[(n+1)!]]` -/
def P5891751621905067302.Spec : Prop :=
  ∀ n, P5891751621905067302.a n = A206816 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5891751621905067302.correct : P5891751621905067302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206816] [A206816.P5891751621905067302.f2, A206816.P5891751621905067302.f1, A206816.P5891751621905067302.a, A206816.P9772308617466538774.a] [A001563, A001563.P7265670906522758193.a, A007489, A007489.P15792115020538832421.a]

end A206816

/-! ## A206816.P7519570048115063259

`∑[((n+1)*root((n+1)!, 2))²]`
-/

namespace A206816.P7519570048115063259
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℝ) * (Nat.factorial (n + 1) : ℝ) ^ (1 / (2 : ℝ))) ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206816.P7519570048115063259

namespace A206816

/-- `∑[((n+1)*root((n+1)!, 2))²]` -/
def P7519570048115063259.Spec : Prop :=
  ∀ n, P7519570048115063259.a n = (A206816 (n + 2) : ℝ)

end A206816

/-! ## A206816.P2994705180211535899

`or(1, ∑[(n+1)²*(n+1)!])`
-/

namespace A206816.P2994705180211535899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 * Nat.factorial (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A206816.P2994705180211535899

namespace A206816

/-- `or(1, ∑[(n+1)²*(n+1)!])` -/
def P2994705180211535899.Spec : Prop :=
  ∀ n, (P2994705180211535899.a n : ℤ) = A206816 (n + 2)

end A206816

/-! ## A206816.P6024876275260458775

`∑[(n+1)!+n*(n+2)!]`
-/

namespace A206816.P6024876275260458775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1) + n * Nat.factorial (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206816.P6024876275260458775

namespace A206816

/-- `∑[(n+1)!+n*(n+2)!]` -/
def P6024876275260458775.Spec : Prop :=
  ∀ n, (P6024876275260458775.a n : ℤ) = A206816 (n + 2)

end A206816

/-! ## A206816.P4229948628941944126

`∑[(n+1)*(∏[n+2]-∏[n+1])]`
-/

namespace A206816.P4229948628941944126
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ((∏ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206816.P4229948628941944126

namespace A206816

/-- `∑[(n+1)*(∏[n+2]-∏[n+1])]` -/
def P4229948628941944126.Spec : Prop :=
  ∀ n, P4229948628941944126.a n = A206816 (n + 2)

end A206816

/-! ## A206816.P9193074936643265043

`a(n-1)+(n+1)²*(n+1)!` with `a(0)=1`
-/

namespace A206816.P9193074936643265043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 1) ^ 2 * Nat.factorial (n + 1)

end

end A206816.P9193074936643265043

namespace A206816

/-- `a(n-1)+(n+1)²*(n+1)!` -/
def P9193074936643265043.Spec : Prop :=
  ∀ n, (P9193074936643265043.a n : ℤ) = A206816 (n + 2)

end A206816

/-!
# A206817: Sum_{0<j<k<=n} (k!-j!).

The programs for A206817, there is no canonical definition to state claims against.
-/

/-! ## A206817.P3885266725821909871

`∑[∑[(1+n)^3*n!]]`
-/

namespace A206817.P3885266725821909871
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 3 * Nat.factorial n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206817.P3885266725821909871

/-! ## A206817.P12960259648317510061

`∑[∑[(1+n)!*(n+1)²]]`
-/

namespace A206817.P12960259648317510061
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (1 + n) * (n + 1) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206817.P12960259648317510061

/-! ## A206817.P14787932264266506054

`∑[∑[(1+n)*Δ[(n+1)!]]]`
-/

namespace A206817.P14787932264266506054
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206817.P14787932264266506054

/-! ## A206817.P12585866139405040526

`∑[∑[(n+1)!*(n+1)*(n+1)]]`
-/

namespace A206817.P12585866139405040526
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1) * (n + 1) * (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206817.P12585866139405040526

/-! ## A206817.P11359120144104713324

`∑[A206816(2+n)]`
-/

namespace A206817.P11359120144104713324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206816 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206817.P11359120144104713324

/-! ## A206817.P4606891086061439700

`∑[∑[A002775(1+n)]]`
-/

namespace A206817.P4606891086061439700
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002775 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206817.P4606891086061439700

/-! ## A206817.P13240270323132881703

`A000142(n+3)-A129867(n+3)`
-/

namespace A206817.P13240270323132881703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 3) - A129867 (n + 3)

end

end A206817.P13240270323132881703

/-!
# A206818: Position of n+(n+1)/log(n+1) in the joint ranking of {j+pi(j)} and {k+(k+1)/log(k+1)}.

The programs for A206818, there is no canonical definition to state claims against.
-/

/-! ## A206818.P7897217804224199821

`A207385(n)+a(n-1)` with `a(0)=3`
-/

namespace A206818.P7897217804224199821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A207385 n + a (n - 1)

end

end A206818.P7897217804224199821

/-! ## A206818.P412266652420978683

`comp[A206815(1+n)-1]+1`
-/

namespace A206818.P412266652420978683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206815 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A206818.P412266652420978683

/-! ## A206818.P13239346204979207628

`∑[A207385(1+abs(n-1))]+1`
-/

namespace A206818.P13239346204979207628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207385 (1 + |(n : ℤ) - 1|).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A206818.P13239346204979207628

/-! ## A206818.P7754748800533147890

`∑[A207385(n)*A345063(a(n-1))]` with `a(0)=3`
-/

namespace A206818.P7754748800533147890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  A207385 n * A345063 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206818.P7754748800533147890

/-! ## A206818.P14345470568161532631

`∑[A207385(n*A182027(a(n-1))/2)]` with `a(0)=3`
-/

namespace A206818.P14345470568161532631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  A207385 (SequenceMachineLib.roundAway ((n : ℚ) * ((A182027 (f1 (n - 1)).toNat : ℚ) / 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206818.P14345470568161532631

/-!
# A206819: Riordan array (1/(1-10*x-10*x^2), x/(1-10*x-10*x^2)).

The programs for A206819, the canonical program `A206819.P1175988897314936865` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206819 has offset 0).

The definition of A206819 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206819.P1175988897314936865

`10*T(n-1,k)-10*T(n-2,k)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206819

/-- `10*T(n-1,k)-10*T(n-2,k)+T(n-1,k-1)` -/
def P1175988897314936865.Spec : Prop :=
  ∀ n, P1175988897314936865.a n = A206819 n

theorem P1175988897314936865.correct : P1175988897314936865.Spec := by
  intro n
  simp only [A206819]

end A206819

/-! ## A206819.P14266862871473139264

`A131055(A178865(n+1))`
-/

namespace A206819.P14266862871473139264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131055 (A178865 (n + 1)).toNat

end

end A206819.P14266862871473139264

namespace A206819

/-- `A131055(A178865(n+1))` -/
def P14266862871473139264.Spec : Prop :=
  ∀ n, P14266862871473139264.a n = A206819 n

end A206819

/-! ## A206819.P4730980171081959388

`A065190(or(1, A178865(n+1)))`
-/

namespace A206819.P4730980171081959388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (Int.lor 1 (A178865 (n + 1))).toNat

end

end A206819.P4730980171081959388

namespace A206819

/-- `A065190(or(1, A178865(n+1)))` -/
def P4730980171081959388.Spec : Prop :=
  ∀ n, P4730980171081959388.a n = A206819 n

end A206819

/-! ## A206819.P15552405428640564820

`A178865(n+1)-A289016(A288996(n+1))`
-/

namespace A206819.P15552405428640564820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178865 (n + 1) - A289016 (A288996 (n + 1)).toNat

end

end A206819.P15552405428640564820

namespace A206819

/-- `A178865(n+1)-A289016(A288996(n+1))` -/
def P15552405428640564820.Spec : Prop :=
  ∀ n, P15552405428640564820.a n = A206819 n

end A206819

/-! ## A206819.P15839495909990034567

`A178865(n+1)-A055641(A295771(n))`
-/

namespace A206819.P15839495909990034567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178865 (n + 1) - A055641 (A295771 n).toNat

end

end A206819.P15839495909990034567

namespace A206819

/-- `A178865(n+1)-A055641(A295771(n))` -/
def P15839495909990034567.Spec : Prop :=
  ∀ n, P15839495909990034567.a n = A206819 n

end A206819

/-!
# A206820: a(n) is the sum of the squares of the sizes of the conjugacy classes in the symmetric group A_n.

The programs for A206820, there is no canonical definition to state claims against.
-/

/-! ## A206820.P905103327479629637

`A220524(A000828(n))`
-/

namespace A206820.P905103327479629637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220524 (A000828 n).toNat

end

end A206820.P905103327479629637

/-!
# A206821: Numbers that match irreducible polynomials over {-1,0,1} with leading coefficient 1.

The programs for A206821, there is no canonical definition to state claims against.
-/

/-! ## A206821.P8162890697576266441

`comp[∪[A074431(2*(n+1)), A206822(n+1)]]`
-/

namespace A206821.P8162890697576266441
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074431 (2 * (n + 1))

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206822 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A206821.P8162890697576266441

/-! ## A206821.P13957801281053640413

`eq[char[A206822(n+1)], A151933(n)]`
-/

namespace A206821.P13957801281053640413
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206822 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A206821.P13957801281053640413

/-!
# A206822: Numbers that match non-irreducible monic polynomials having coefficients in {-1,0,1}; complement of A206821.

The programs for A206822, there is no canonical definition to state claims against.
-/

/-! ## A206822.P774809498155368557

`comp[A206821(1+n)-1]+1`
-/

namespace A206822.P774809498155368557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206821 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A206822.P774809498155368557

/-! ## A206822.P15420223176022435263

`eq[char[A206821(n+1)], A151933(n)]`
-/

namespace A206822.P15420223176022435263
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206821 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151933 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A206822.P15420223176022435263

/-!
# A206823: Triangular array read by rows: T(n,k) is the number of functions f:{1,2,...,n}->{1,2,...,n} with exactly k elements x such that |f^(-1)(x)| = 1; n>=0, 0<=k<=n.

The programs for A206823, there is no canonical definition to state claims against.
-/

/-! ## A206823.P3911879214931882992

`A102489(A220222(n)%A220224(n+1))`
-/

namespace A206823.P3911879214931882992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102489 (Int.tmod (A220222 n) (A220224 (n + 1))).toNat

end

end A206823.P3911879214931882992

/-!
# A206824: Number of solutions (n,k) of s(k) = s(n) (mod n), where 1 <= k < n and s(k) = k(k+1)/2.

The programs for A206824, the canonical program `A206824.P4368503102231025358` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206824 has offset 2).

The definition of A206824 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206824.P12670639549889170691

`A324983(A007947(n+2))-A000035(n)`
-/

namespace A206824.P12670639549889170691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324983 (A007947 (n + 2)).toNat - A000035 n

end

end A206824.P12670639549889170691

namespace A206824

/-- `A324983(A007947(n+2))-A000035(n)` -/
def P12670639549889170691.Spec : Prop :=
  ∀ n, P12670639549889170691.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P4368503102231025358

`A091954(∏{p}[2+n, #])`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A206824

/-- `A091954(∏{p}[2+n, #])` -/
def P4368503102231025358.Spec : Prop :=
  ∀ n, P4368503102231025358.a n = A206824 (n + 2)

theorem P4368503102231025358.correct : P4368503102231025358.Spec := by
  intro n
  simp only [A206824, Nat.add_sub_cancel]

end A206824

/-! ## A206824.P15523162684972556008

`A068068(2+n)-n%2`
-/

namespace A206824.P15523162684972556008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068068 (2 + n) - ((n % 2 : ℕ) : ℤ)

end

end A206824.P15523162684972556008

namespace A206824

/-- `A068068(2+n)-n%2` -/
def P15523162684972556008.Spec : Prop :=
  ∀ n, P15523162684972556008.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P7500091500111470118

`A277692(∏{p}[n+2, #]+1)`
-/

namespace A206824.P7500091500111470118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277692 (∏ p ∈ Nat.primeFactors (f1 n), p + 1)

end

end A206824.P7500091500111470118

namespace A206824

/-- `A277692(∏{p}[n+2, #]+1)` -/
def P7500091500111470118.Spec : Prop :=
  ∀ n, P7500091500111470118.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P2163333839179564948

`A386930(∏{p}[2+n, #])-1`
-/

namespace A206824.P2163333839179564948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386930 (∏ p ∈ Nat.primeFactors (f1 n), p) - 1

end

end A206824.P2163333839179564948

namespace A206824

/-- `A386930(∏{p}[2+n, #])-1` -/
def P2163333839179564948.Spec : Prop :=
  ∀ n, P2163333839179564948.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P13453931436769122553

`A320015(A328915(n+2))`
-/

namespace A206824.P13453931436769122553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320015 (A328915 (n + 2)).toNat

end

end A206824.P13453931436769122553

namespace A206824

/-- `A320015(A328915(n+2))` -/
def P13453931436769122553.Spec : Prop :=
  ∀ n, P13453931436769122553.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P11282778133482362894

`A068068(n+2)-A000035(n)`
-/

namespace A206824.P11282778133482362894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068068 (n + 2) - A000035 n

end

end A206824.P11282778133482362894

namespace A206824

/-- `A068068(n+2)-A000035(n)` -/
def P11282778133482362894.Spec : Prop :=
  ∀ n, P11282778133482362894.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P6015436509283885896

`A068068(n+2)-A059841(n+1)`
-/

namespace A206824.P6015436509283885896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068068 (n + 2) - A059841 (n + 1)

end

end A206824.P6015436509283885896

namespace A206824

/-- `A068068(n+2)-A059841(n+1)` -/
def P6015436509283885896.Spec : Prop :=
  ∀ n, P6015436509283885896.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P6766772126471680367

`A068068(n+2)-A056594(n+1)²`
-/

namespace A206824.P6766772126471680367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068068 (n + 2) - A056594 (n + 1) ^ 2

end

end A206824.P6766772126471680367

namespace A206824

/-- `A068068(n+2)-A056594(n+1)²` -/
def P6766772126471680367.Spec : Prop :=
  ∀ n, P6766772126471680367.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P11045442214354249586

`A068067(n+1)+Δ[A068068(n+1)]`
-/

namespace A206824.P11045442214354249586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068068 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068067 (n + 1) + (f1 (n + 1) - f1 n)

end

end A206824.P11045442214354249586

namespace A206824

/-- `A068067(n+1)+Δ[A068068(n+1)]` -/
def P11045442214354249586.Spec : Prop :=
  ∀ n, P11045442214354249586.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P2333329567915585106

`A068068(n+2)+1-A134451(n+1)`
-/

namespace A206824.P2333329567915585106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068068 (n + 2) + (1 - A134451 (n + 1))

end

end A206824.P2333329567915585106

namespace A206824

/-- `A068068(n+2)+1-A134451(n+1)` -/
def P2333329567915585106.Spec : Prop :=
  ∀ n, P2333329567915585106.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P8332214179317536860

`A000034(n+1)+A068068(n+2)-2`
-/

namespace A206824.P8332214179317536860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (n + 1) + (A068068 (n + 2) - 2)

end

end A206824.P8332214179317536860

namespace A206824

/-- `A000034(n+1)+A068068(n+2)-2` -/
def P8332214179317536860.Spec : Prop :=
  ∀ n, P8332214179317536860.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P3078481495660069323

`A034444(A000265(n+2))-A000035(n)`
-/

namespace A206824.P3078481495660069323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A000265 (n + 2)).toNat - A000035 n

end

end A206824.P3078481495660069323

namespace A206824

/-- `A034444(A000265(n+2))-A000035(n)` -/
def P3078481495660069323.Spec : Prop :=
  ∀ n, P3078481495660069323.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P11899761812544489596

`A068067(n+1)+A068068(n+2)-A068068(n+1)`
-/

namespace A206824.P11899761812544489596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068067 (n + 1) + (A068068 (n + 2) - A068068 (n + 1))

end

end A206824.P11899761812544489596

namespace A206824

/-- `A068067(n+1)+A068068(n+2)-A068068(n+1)` -/
def P11899761812544489596.Spec : Prop :=
  ∀ n, P11899761812544489596.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P4262276622369467780

`A001221(n+2)+A068068(n+2)-A099812(n+2)`
-/

namespace A206824.P4262276622369467780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 2) + (A068068 (n + 2) - A099812 (n + 2))

end

end A206824.P4262276622369467780

namespace A206824

/-- `A001221(n+2)+A068068(n+2)-A099812(n+2)` -/
def P4262276622369467780.Spec : Prop :=
  ∀ n, P4262276622369467780.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P5918246882510768280

`A007875(2*(n+2))-Δ[floor(n/2)]`
-/

namespace A206824.P5918246882510768280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007875 (2 * (n + 2)) - (f1 (n + 1) - f1 n)

end

end A206824.P5918246882510768280

namespace A206824

/-- `A007875(2*(n+2))-Δ[floor(n/2)]` -/
def P5918246882510768280.Spec : Prop :=
  ∀ n, P5918246882510768280.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P16513846570772067369

`A068067(A161151(n+1))`
-/

namespace A206824.P16513846570772067369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068067 (A161151 (n + 1)).toNat

end

end A206824.P16513846570772067369

namespace A206824

/-- `A068067(A161151(n+1))` -/
def P16513846570772067369.Spec : Prop :=
  ∀ n, P16513846570772067369.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P5613381332861949755

`A211010(A166142(n+2))`
-/

namespace A206824.P5613381332861949755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211010 (A166142 (n + 2)).toNat

end

end A206824.P5613381332861949755

namespace A206824

/-- `A211010(A166142(n+2))` -/
def P5613381332861949755.Spec : Prop :=
  ∀ n, P5613381332861949755.a n = A206824 (n + 2)

end A206824

/-! ## A206824.P14078041779745974991

`floor(∑{p}[n+2, tan(tanh(#))])`
-/

namespace A206824.P14078041779745974991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ p ∈ Nat.primeFactors (f1 n), Real.tan (Real.tanh (p : ℝ))⌋

end

end A206824.P14078041779745974991

namespace A206824

/-- `floor(∑{p}[n+2, tan(tanh(#))])` -/
def P14078041779745974991.Spec : Prop :=
  ∀ n, P14078041779745974991.a n = A206824 (n + 2)

end A206824

/-!
# A206825: Number of solutions (n,k) of k^4=n^4 (mod n), where 1<=k<n.

The programs for A206825, the canonical program `A206825.P6734815729562977131` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206825 has offset 2).

The definition of A206825 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206825.P6734815729562977131

`A000190(A057521(n+2))-1`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A206825

/-- `A000190(A057521(n+2))-1` -/
def P6734815729562977131.Spec : Prop :=
  ∀ n, P6734815729562977131.a n = A206825 (n + 2)

theorem P6734815729562977131.correct : P6734815729562977131.Spec := by
  intro n
  simp only [A206825, Nat.add_sub_cancel]

end A206825

/-! ## A206825.P9262131464501278522

`A000190(2+n)-1`
-/

namespace A206825.P9262131464501278522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000190 (2 + n) - 1

end

end A206825.P9262131464501278522

namespace A206825

/-- `A000190(2+n)-1` -/
def P9262131464501278522.Spec : Prop :=
  ∀ n, P9262131464501278522.a n = A206825 (n + 2)

end A206825

/-! ## A206825.P6846354805928728650

`floor(n/A053166(n+2))`
-/

namespace A206825.P6846354805928728650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A053166 (n + 2) : ℚ)⌋

end

end A206825.P6846354805928728650

namespace A206825

/-- `floor(n/A053166(n+2))` -/
def P6846354805928728650.Spec : Prop :=
  ∀ n, P6846354805928728650.a n = A206825 (n + 2)

end A206825

/-! ## A206825.P5679431857303730132

`(1+n)%A000190(n+2)`
-/

namespace A206825.P5679431857303730132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (1 + n : ℤ) (A000190 (n + 2))

end

end A206825.P5679431857303730132

namespace A206825

/-- `(1+n)%A000190(n+2)` -/
def P5679431857303730132.Spec : Prop :=
  ∀ n, P5679431857303730132.a n = A206825 (n + 2)

end A206825

/-! ## A206825.P8017127784944816785

`floor(n/A019554(A019554(n+2)))`
-/

namespace A206825.P8017127784944816785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A019554 (A019554 (n + 2)).toNat : ℚ)⌋

end

end A206825.P8017127784944816785

namespace A206825

/-- `floor(n/A019554(A019554(n+2)))` -/
def P8017127784944816785.Spec : Prop :=
  ∀ n, P8017127784944816785.a n = A206825 (n + 2)

end A206825

/-! ## A206825.P3631255102610447338

`A300076(∑[2*Δ[A000190(n+1)]])`
-/

namespace A206825.P3631255102610447338
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000190 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300076 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A206825.P3631255102610447338

namespace A206825

/-- `A300076(∑[2*Δ[A000190(n+1)]])` -/
def P3631255102610447338.Spec : Prop :=
  ∀ n, P3631255102610447338.a n = A206825 (n + 2)

end A206825

/-! ## A206825.P4060430595826240564

`A000027(n+2)/A053166(n+2)-1`
-/

namespace A206825.P4060430595826240564
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 2) : ℚ) / (A053166 (n + 2) : ℚ) - 1

end

end A206825.P4060430595826240564

namespace A206825

/-- `A000027(n+2)/A053166(n+2)-1` -/
def P4060430595826240564.Spec : Prop :=
  ∀ n, P4060430595826240564.a n = (A206825 (n + 2) : ℚ)

end A206825

/-! ## A206825.P4590486244907895119

`A057918(A000190(n+2)²)`
-/

namespace A206825.P4590486244907895119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (A000190 (n + 2) ^ 2).toNat

end

end A206825.P4590486244907895119

namespace A206825

/-- `A057918(A000190(n+2)²)` -/
def P4590486244907895119.Spec : Prop :=
  ∀ n, P4590486244907895119.a n = A206825 (n + 2)

end A206825

/-! ## A206825.P12865652561214301815

`A057918(A355264(n+2))`
-/

namespace A206825.P12865652561214301815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (A355264 (n + 2)).toNat

end

end A206825.P12865652561214301815

namespace A206825

/-- `A057918(A355264(n+2))` -/
def P12865652561214301815.Spec : Prop :=
  ∀ n, P12865652561214301815.a n = A206825 (n + 2)

end A206825

/-! ## A206825.P13255997514572136066

`A004197(2*A000190(n+2)²)`
-/

namespace A206825.P13255997514572136066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004197 (2 * A000190 (n + 2) ^ 2).toNat

end

end A206825.P13255997514572136066

namespace A206825

/-- `A004197(2*A000190(n+2)²)` -/
def P13255997514572136066.Spec : Prop :=
  ∀ n, P13255997514572136066.a n = A206825 (n + 2)

end A206825

/-! ## A206825.P16994534260891802846

`A355263(A003557(n+2)²)-1`
-/

namespace A206825.P16994534260891802846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355263 (A003557 (n + 2) ^ 2).toNat - 1

end

end A206825.P16994534260891802846

namespace A206825

/-- `A355263(A003557(n+2)²)-1` -/
def P16994534260891802846.Spec : Prop :=
  ∀ n, P16994534260891802846.a n = A206825 (n + 2)

end A206825

/-!
# A206826: Number of solutions (n,k) of s(k)=s(n) (mod n), where 1<=k<n and s(k)=k(k+1)(k+2)/6.

The programs for A206826, there is no canonical definition to state claims against.
-/

/-! ## A206826.P8092973044672871141

`A069283(A123645(n))+n%2`
-/

namespace A206826.P8092973044672871141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069283 (A123645 (n + 35)).toNat + ((n % 2 : ℕ) : ℤ)

end

end A206826.P8092973044672871141

/-! ## A206826.P13332651820689179868

`A069283(A123645(n))+A000035(n)`
-/

namespace A206826.P13332651820689179868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069283 (A123645 (n + 35)).toNat + A000035 n

end

end A206826.P13332651820689179868

/-! ## A206826.P12390889667511666125

`A069283(A123645(n))+A134452(n)²`
-/

namespace A206826.P12390889667511666125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069283 (A123645 (n + 35)).toNat + A134452 n ^ 2

end

end A206826.P12390889667511666125

/-! ## A206826.P10354299251675580665

`A069283(A123645(n))+Δ[A004526(n)]`
-/

namespace A206826.P10354299251675580665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069283 (A123645 (n + 35)).toNat + (f1 (n + 1) - f1 n)

end

end A206826.P10354299251675580665

/-! ## A206826.P12237317472371666559

`A069283(A123645(n))+Δ[A008619(n)]`
-/

namespace A206826.P12237317472371666559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069283 (A123645 (n + 35)).toNat + (f1 (n + 1) - f1 n)

end

end A206826.P12237317472371666559

/-!
# A206827: Number of solutions (n,k) of s(k) == s(n) (mod n), where 1 <= k < n and s(k) = k*(k+1)*(2*k+1)/6.

The programs for A206827, there is no canonical definition to state claims against.
-/

/-! ## A206827.P4824343489507636734

`A316112(xor(A113880(n), A260299(n+1)))`
-/

namespace A206827.P4824343489507636734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316112 (Int.xor (A113880 n) (A260299 (n + 1))).toNat

end

end A206827.P4824343489507636734

/-!
# A206828: Number of solutions k of C(2k,k)=C(2n,n) (mod n), where 1<=k<n.

The programs for A206828, there is no canonical definition to state claims against.
-/

/-! ## A206828.P5115412025542834730

`A071625(10*A303665(n))`
-/

namespace A206828.P5115412025542834730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071625 (10 * A303665 n).toNat

end

end A206828.P5115412025542834730

/-! ## A206828.P16638311372977882844

`∏{e}[A174065(A303403(n+1)), #]`
-/

namespace A206828.P16638311372977882844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174065 (A303403 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A206828.P16638311372977882844

/-! ## A206828.P17209782745232830743

`A000120(Δ[A152469(A242474(n+1))])`
-/

namespace A206828.P17209782745232830743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152469 (A242474 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (f1 (n + 1) - f1 n).toNat

end

end A206828.P17209782745232830743

/-! ## A206828.P11280935504895722074

`A001222(A323059(n+1)+A117546(n))`
-/

namespace A206828.P11280935504895722074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A323059 (n + 1) + A117546 n).toNat

end

end A206828.P11280935504895722074

/-! ## A206828.P6716104054425831994

`A112049(gcd(A151665(n), A346105(n+1)))`
-/

namespace A206828.P6716104054425831994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112049 (Int.gcd (A151665 n) (A346105 (n + 1)))

end

end A206828.P6716104054425831994

/-!
# A206829: Number of distinct irreducible factors of the polynomial y(n,x) defined at A206821.

The programs for A206829, there is no canonical definition to state claims against.
-/

/-! ## A206829.P1660174428175316187

`A091991(A332287(n+1)+A166274(3*n+2))`
-/

namespace A206829.P1660174428175316187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091991 (A332287 (n + 1) + A166274 (3 * n + 2)).toNat

end

end A206829.P1660174428175316187

/-! ## A206829.P8232656686972694840

`A060128(lcm(A164281(n), A255044(n)))`
-/

namespace A206829.P8232656686972694840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060128 (Int.lcm (A164281 n) (A255044 n))

end

end A206829.P8232656686972694840

/-! ## A206829.P17588683144759139245

`A196049(A335540(n+1)+A001844(n))`
-/

namespace A206829.P17588683144759139245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196049 (A335540 (n + 1) + A001844 n).toNat

end

end A206829.P17588683144759139245

/-! ## A206829.P17673299715627985979

`A334297(and(A166374(n+4), A335448(n+1)))`
-/

namespace A206829.P17673299715627985979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334297 (Int.land (A166374 (n + 4)) (A335448 (n + 1))).toNat

end

end A206829.P17673299715627985979

/-! ## A206829.P7942986614995067898

`A072047(A135899(2*n)+A129647(n+1))`
-/

namespace A206829.P7942986614995067898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072047 (A135899 (2 * n) + A129647 (n + 1)).toNat

end

end A206829.P7942986614995067898

/-!
# A206830: G.f.: exp( Sum_{n>=1} x^n/n * Sum_{k=0..n} binomial(n^2, n*k) * x^k ).

The programs for A206830, there is no canonical definition to state claims against.
-/

/-! ## A206830.P1841842712636005422

`A185278(n^n+3-n)`
-/

namespace A206830.P1841842712636005422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185278 ((n ^ n : ℤ) + (3 - (n : ℤ))).toNat

end

end A206830.P1841842712636005422

/-! ## A206830.P13009999650552514226

`∑[∑[A003178(3*n)]]-n`
-/

namespace A206830.P13009999650552514226
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003178 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A206830.P13009999650552514226

/-!
# A206831: Triangle T(n,k), read by rows, given by (1, -2, 1, 0, 0, 0, 0, 0, 0, 0, ...) DELTA (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, ...) where DELTA is the operator defined in A084938.

The programs for A206831, the canonical program `A206831.P18187168613096034759` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206831 has offset 0).

The definition of A206831 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206831.P18187168613096034759

`T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206831

/-- `T(n-1,k-1)-T(n-2,k)-T(n-2,k-1)` -/
def P18187168613096034759.Spec : Prop :=
  ∀ n, P18187168613096034759.a n = A206831 n

theorem P18187168613096034759.correct : P18187168613096034759.Spec := by
  intro n
  simp only [A206831]

end A206831

/-! ## A206831.P17267880319497356360

`T(n-1,k-1)-(T(n-2,k-1)+T(n-2,k))` with `a(0)=1, a(1)=1`
-/

namespace A206831.P17267880319497356360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n)

end

end A206831.P17267880319497356360

namespace A206831

/-- `T(n-1,k-1)-(T(n-2,k-1)+T(n-2,k))` -/
def P17267880319497356360.Spec : Prop :=
  ∀ n, P17267880319497356360.a n = A206831 n

end A206831

/-! ## A206831.P11062000979838913950

`T(n-1,k-1)-T(row(n)-2, col(n))-T(n-2,k-1)` with `a(0)=1, a(1)=1`
-/

namespace A206831.P11062000979838913950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) (SequenceMachineLib.triCol n : ℤ) - SequenceMachineLib.triUp2Left a n

end

end A206831.P11062000979838913950

namespace A206831

/-- `T(n-1,k-1)-T(row(n)-2, col(n))-T(n-2,k-1)` -/
def P11062000979838913950.Spec : Prop :=
  ∀ n, P11062000979838913950.a n = A206831 n

end A206831

/-!
# A206832: Number of n X n 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206832, there is no canonical definition to state claims against.
-/

/-! ## A206832.P14416407752179621141

`A206838(∑[4*n]+1)`
-/

namespace A206832.P14416407752179621141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206838 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206832.P14416407752179621141

/-!
# A206833: Number of nX3 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206833, there is no canonical definition to state claims against.
-/

/-! ## A206833.P9424426355252109929

`A206838(∑[n+3]+1)`
-/

namespace A206833.P9424426355252109929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206838 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206833.P9424426355252109929

/-!
# A206834: Number of nX4 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206834, there is no canonical definition to state claims against.
-/

/-! ## A206834.P15684158304887110450

`A206838(A141214(n+1))`
-/

namespace A206834.P15684158304887110450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206838 (A141214 (n + 1)).toNat

end

end A206834.P15684158304887110450

/-!
# A206835: Number of nX5 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206835, there is no canonical definition to state claims against.
-/

/-! ## A206835.P17758989530780031450

`A206838(Δ[A264443(n)])`
-/

namespace A206835.P17758989530780031450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206838 (f1 (n + 1) - f1 n).toNat

end

end A206835.P17758989530780031450

/-!
# A206836: Number of nX6 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206836, there is no canonical definition to state claims against.
-/

/-! ## A206836.P15759826839423239769

`A206838(eq[3, A219347(n)])`
-/

namespace A206836.P15759826839423239769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206838 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206836.P15759826839423239769

/-!
# A206837: Number of nX7 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206837, there is no canonical definition to state claims against.
-/

/-! ## A206837.P9867645990705646401

`A206838(A055999(n+4))`
-/

namespace A206837.P9867645990705646401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206838 (A055999 (n + 4)).toNat

end

end A206837.P9867645990705646401

/-!
# A206838: T(n,k) = Number of n X k 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206838, there is no canonical definition to state claims against.
-/

/-! ## A206838.P13259894538093505903

`A206900(A177878(∑[n]))`
-/

namespace A206838.P13259894538093505903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (A177878 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A206838.P13259894538093505903

/-! ## A206838.P5149653176071601959

`A207290(A062003(n)+1)`
-/

namespace A206838.P5149653176071601959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207290 (A062003 n + 1).toNat

end

end A206838.P5149653176071601959

/-! ## A206838.P18191800859725182632

`A207290(A001104(n+1))`
-/

namespace A206838.P18191800859725182632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207290 (A001104 (n + 1)).toNat

end

end A206838.P18191800859725182632

/-!
# A206839: Number of 1 X n 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206839, the canonical program `A206839.P14824470730182527344` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206839 has offset 0).

The definition of A206839 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206839.P16727981392343960040

`ogf(1/(1-4x+2x^3-x^4))`
-/

namespace A206839.P16727981392343960040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 0, 2, -1] n

end

end A206839.P16727981392343960040

namespace A206839

/-- `ogf(1/(1-4x+2x^3-x^4))` -/
def P16727981392343960040.Spec : Prop :=
  ∀ n, P16727981392343960040.a n = A206839 n

/-- Found by the tactic `generating_function`. -/
theorem P16727981392343960040.correct : P16727981392343960040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A206839, Nat.add_sub_cancel, A206839.P16727981392343960040.a, A206839.P14824470730182527344.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A206839

/-! ## A206839.P14824470730182527344

`4*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=4, a(2)=16, a(3)=62`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206839

/-- `4*a(n-1)-2*a(n-3)+a(n-4)` -/
def P14824470730182527344.Spec : Prop :=
  ∀ n, P14824470730182527344.a n = A206839 n

theorem P14824470730182527344.correct : P14824470730182527344.Spec := by
  intro n
  simp only [A206839]

end A206839

/-! ## A206839.P14402747766593702212

`sqrt(A206840(n))`
-/

namespace A206839.P14402747766593702212
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A206840 n : ℝ)

end

end A206839.P14402747766593702212

namespace A206839

/-- `sqrt(A206840(n))` -/
def P14402747766593702212.Spec : Prop :=
  ∀ n, P14402747766593702212.a n = (A206839 n : ℝ)

end A206839

/-! ## A206839.P18058071188909082356

`root(A206840(n), p?[A304182(n+1)])`
-/

namespace A206839.P18058071188909082356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304182 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A206840 n : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A206839.P18058071188909082356

namespace A206839

/-- `root(A206840(n), p?[A304182(n+1)])` -/
def P18058071188909082356.Spec : Prop :=
  ∀ n, P18058071188909082356.a n = (A206839 n : ℝ)

end A206839

/-!
# A206840: Number of 2 X n 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206840, the canonical program `A206840.P4228612901965651321` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206840 has offset 0).

The definition of A206840 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A206840.P5887739757334286843

`ogf((1+7x^2-20x^3+7x^4+x^6)/(1-16x+7x^2+120x^3-282x^4+84x^5+42x^6-7x^8+4x^9-x^10))`
-/

namespace A206840.P5887739757334286843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 7, -20, 7, 0, 1] [1, -16, 7, 120, -282, 84, 42, 0, -7, 4, -1] n

end

end A206840.P5887739757334286843

namespace A206840

/-- `ogf((1+7x^2-20x^3+7x^4+x^6)/(1-16x+7x^2+120x^3-282x^4+84x^5+42x^6-7x^8+4x^9-x^10))` -/
def P5887739757334286843.Spec : Prop :=
  ∀ n, P5887739757334286843.a n = A206840 n

end A206840

/-! ## A206840.P4228612901965651321

`A206839(n)²`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A206840

/-- `A206839(n)²` -/
def P4228612901965651321.Spec : Prop :=
  ∀ n, P4228612901965651321.a n = A206840 n

theorem P4228612901965651321.correct : P4228612901965651321.Spec := by
  intro n
  simp only [A206840]

end A206840

/-! ## A206840.P16256642517847813729

`A206839(n)^(2%A047859(n))`
-/

namespace A206840.P16256642517847813729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206839 n : ℚ) ^ (Int.tmod 2 (A047859 n) : ℤ)

end

end A206840.P16256642517847813729

namespace A206840

/-- `A206839(n)^(2%A047859(n))` -/
def P16256642517847813729.Spec : Prop :=
  ∀ n, P16256642517847813729.a n = (A206840 n : ℚ)

end A206840

/-! ## A206840.P6298615473415707778

`A206839(n)^A001113(C(2, n+2))`
-/

namespace A206840.P6298615473415707778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206839 n : ℚ) ^ (A001113 (Nat.choose 2 (n + 2) + 1) : ℤ)

end

end A206840.P6298615473415707778

namespace A206840

/-- `A206839(n)^A001113(C(2, n+2))` -/
def P6298615473415707778.Spec : Prop :=
  ∀ n, P6298615473415707778.a n = (A206840 n : ℚ)

end A206840

/-! ## A206840.P6711996916797213795

`A206839(n)^A020639(A008574(n))`
-/

namespace A206840.P6711996916797213795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206839 n : ℚ) ^ (A020639 (A008574 n).toNat : ℤ)

end

end A206840.P6711996916797213795

namespace A206840

/-- `A206839(n)^A020639(A008574(n))` -/
def P6711996916797213795.Spec : Prop :=
  ∀ n, P6711996916797213795.a n = (A206840 n : ℚ)

end A206840

/-! ## A206840.P3895997179806392190

`A206839(n)^A020639(A170871(n))`
-/

namespace A206840.P3895997179806392190
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A206839 n : ℚ) ^ (A020639 (A170871 n).toNat : ℤ)

end

end A206840.P3895997179806392190

namespace A206840

/-- `A206839(n)^A020639(A170871(n))` -/
def P3895997179806392190.Spec : Prop :=
  ∀ n, P3895997179806392190.a n = (A206840 n : ℚ)

end A206840

/-! ## A206840.P14145863979311347361

`A206839(A004525(2*n))*A206839(n)`
-/

namespace A206840.P14145863979311347361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206839 (A004525 (2 * n)).toNat * A206839 n

end

end A206840.P14145863979311347361

namespace A206840

/-- `A206839(A004525(2*n))*A206839(n)` -/
def P14145863979311347361.Spec : Prop :=
  ∀ n, P14145863979311347361.a n = A206840 n

end A206840

/-! ## A206840.P7543924969891611517

`A206839(n)%A324568(n)*A206839(n)`
-/

namespace A206840.P7543924969891611517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A206839 n) (A324568 n) * A206839 n

end

end A206840.P7543924969891611517

namespace A206840

/-- `A206839(n)%A324568(n)*A206839(n)` -/
def P7543924969891611517.Spec : Prop :=
  ∀ n, P7543924969891611517.a n = A206840 n

end A206840

/-!
# A206841: Number of 3 X n 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206841, there is no canonical definition to state claims against.
-/

/-! ## A206841.P17827802349063803487

`A206838(∑[n+2]+4)`
-/

namespace A206841.P17827802349063803487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206838 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206841.P17827802349063803487

/-!
# A206842: Number of 4Xn 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206842, there is no canonical definition to state claims against.
-/

/-! ## A206842.P16676293024568241875

`A206838(C(n+5, 2)-n)`
-/

namespace A206842.P16676293024568241875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206838 (Nat.choose (n + 5) 2 - n)

end

end A206842.P16676293024568241875

/-!
# A206843: Number of 5Xn 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column, nw-to-se diagonal or ne-to-sw antidiagonal.

The programs for A206843, there is no canonical definition to state claims against.
-/

/-! ## A206843.P17952232931107172809

`A206838(eq[6, A131818(n+1)])`
-/

namespace A206843.P17952232931107172809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206838 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206843.P17952232931107172809

/-!
# A206847: a(n) = Sum_{k=0..n} binomial(n^2, k^2) * binomial(n^2, (n-k)^2).

The programs for A206847, the canonical program `A206847.P11380569219415939664` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206847 has offset 0).

The definition of A206847 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n², #²)*C(n², (n-#)²)]` (program `A206847.P11380569219415939664`, by `A206847.P11380569219415939664.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206847.P11380569219415939664

`∑{#}[n, C(n², #²)*C(n², (n-#)²)]`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206847

/-- `∑{#}[n, C(n², #²)*C(n², (n-#)²)]` -/
def P11380569219415939664.Spec : Prop :=
  ∀ n, (P11380569219415939664.a n : ℤ) = A206847 n

theorem P11380569219415939664.correct : P11380569219415939664.Spec := by
  intro n
  simp only [A206847]

end A206847

/-!
# A206848: G.f.: exp( Sum_{n>=1} x^n/n * Sum_{k=0..n} binomial(n^2, k^2) ).

The programs for A206848, there is no canonical definition to state claims against.
-/

/-! ## A206848.P4563284094817226447

`A091974(A091687(n+1))`
-/

namespace A206848.P4563284094817226447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091974 (A091687 (n + 1)).toNat

end

end A206848.P4563284094817226447

/-!
# A206849: a(n) = Sum_{k=0..n} binomial(n^2, k^2).

The programs for A206849, the canonical program `A206849.P2389910989667323982` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206849 has offset 0).

The definition of A206849 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n², #²)]` (program `A206849.P2389910989667323982`, by `A206849.P2389910989667323982.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A206849.P2389910989667323982

`∑{#}[n, C(n², #²)]`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206849

/-- `∑{#}[n, C(n², #²)]` -/
def P2389910989667323982.Spec : Prop :=
  ∀ n, (P2389910989667323982.a n : ℤ) = A206849 n

theorem P2389910989667323982.correct : P2389910989667323982.Spec := by
  intro n
  simp only [A206849]

end A206849

/-! ## A206849.P5117619397999695476

`A003099(n²)`
-/

namespace A206849.P5117619397999695476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003099 (n ^ 2)

end

end A206849.P5117619397999695476

namespace A206849

/-- `A003099(n²)` -/
def P5117619397999695476.Spec : Prop :=
  ∀ n, P5117619397999695476.a n = A206849 n

end A206849

/-! ## A206849.P3111660358712989594

`record[A003099(A091453(n)+n)]`
-/

namespace A206849.P3111660358712989594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003099 (A091453 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206849.P3111660358712989594

namespace A206849

/-- `record[A003099(A091453(n)+n)]` -/
def P3111660358712989594.Spec : Prop :=
  ∀ n, P3111660358712989594.a n = A206849 n

end A206849

/-! ## A206849.P827920753596668655

`record[A003099(A276689(n)+n)]`
-/

namespace A206849.P827920753596668655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003099 (A276689 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206849.P827920753596668655

namespace A206849

/-- `record[A003099(A276689(n)+n)]` -/
def P827920753596668655.Spec : Prop :=
  ∀ n, P827920753596668655.a n = A206849 n

end A206849

/-! ## A206849.P18061633519304729126

`record[A003099(n*A010052(n))]`
-/

namespace A206849.P18061633519304729126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003099 ((n : ℤ) * A010052 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206849.P18061633519304729126

namespace A206849

/-- `record[A003099(n*A010052(n))]` -/
def P18061633519304729126.Spec : Prop :=
  ∀ n, P18061633519304729126.a n = A206849 n

end A206849

/-!
# A206850: G.f.: exp( Sum_{n>=1} x^n/n * Sum_{k=0..n} binomial(n^2, k^2) * x^k ).

The programs for A206850, there is no canonical definition to state claims against.
-/

/-! ## A206850.P2359599492825256592

`A247936(n)+A002264(A094651(n))`
-/

namespace A206850.P2359599492825256592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247936 n + A002264 (A094651 n).toNat

end

end A206850.P2359599492825256592

/-! ## A206850.P16136943437706907313

`A248566(A028310(A187252(n)+n))`
-/

namespace A206850.P16136943437706907313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248566 (A028310 (A187252 n + (n : ℤ)).toNat).toNat

end

end A206850.P16136943437706907313

/-!
# A206851: L.g.f.: Sum_{n>=1} x^n/n * Sum_{k=0..n} binomial(n^2, k^2)*x^k = Sum_{n>=1} a(n)*x^n/n.

The programs for A206851, there is no canonical definition to state claims against.
-/

/-! ## A206851.P5589640462785572914

`∑[6*6^(C(a(n-1)-n, 2)-n)]` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8`
-/

namespace A206851.P5589640462785572914
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 4, 8] fun n f1 =>
  6 * (6 : ℚ) ^ ((Nat.choose (SequenceMachineLib.roundAway (f1 (n - 1) - (n : ℚ))).toNat 2 : ℤ) - (n : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A206851.P5589640462785572914

/-!
# A206853: a(1)=1, for n>1, a(n) is the least number > a(n-1) such that the Hamming distance D(a(n-1), a(n)) = 2.

The programs for A206853, the canonical program `A206853.P10300863134340145866` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206853 has offset 1).

The definition of A206853 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206853.P5205163954655509992

`xor(1, A207063(1+n))`
-/

namespace A206853.P5205163954655509992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A207063 (1 + n))

end

end A206853.P5205163954655509992

namespace A206853

/-- `xor(1, A207063(1+n))` -/
def P5205163954655509992.Spec : Prop :=
  ∀ n, P5205163954655509992.a n = A206853 (n + 1)

end A206853

/-! ## A206853.P5193977302129423227

`A043569(1+n)-A000034(row(n))`
-/

namespace A206853.P5193977302129423227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043569 (1 + n) - A000034 (SequenceMachineLib.triRow n)

end

end A206853.P5193977302129423227

namespace A206853

/-- `A043569(1+n)-A000034(row(n))` -/
def P5193977302129423227.Spec : Prop :=
  ∀ n, P5193977302129423227.a n = A206853 (n + 1)

end A206853

/-! ## A206853.P10300863134340145866

`A081118(n+1)-A057212(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A206853

/-- `A081118(n+1)-A057212(n+1)` -/
def P10300863134340145866.Spec : Prop :=
  ∀ n, P10300863134340145866.a n = A206853 (n + 1)

theorem P10300863134340145866.correct : P10300863134340145866.Spec := by
  intro n
  simp only [A206853, Nat.add_sub_cancel]

end A206853

/-! ## A206853.P3651708949423243834

`A043569(n+1)-A201208(n+1)`
-/

namespace A206853.P3651708949423243834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043569 (n + 1) - A201208 (n + 1)

end

end A206853.P3651708949423243834

namespace A206853

/-- `A043569(n+1)-A201208(n+1)` -/
def P3651708949423243834.Spec : Prop :=
  ∀ n, P3651708949423243834.a n = A206853 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3651708949423243834.correct : P3651708949423243834.Spec := by
  intro n
  simp only [A206853, Nat.add_sub_cancel, A206853.P3651708949423243834.a, A206853.P10300863134340145866.a, A043569, A043569.P15388862397033280106.a, A057212, A057212.P15780615681694366480.a, A081118, A081118.P6487108056144640916.a, A201208, A201208.P11775252334027749297.a, A002260, A002260.P9170571874073898642.a, A004736, A004736.P10337537277358081527.a, A057211, A057211.P13662060525465798747.a, A000035, A000035.P2023072528413494694.a, A000217, A000217.P10269402890581615239.a, A002024, A002024.P11700297927830783882.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A206853

/-! ## A206853.P5677654325501801206

`A081118(n+1)-A003987(n)%2`
-/

namespace A206853.P5677654325501801206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081118 (n + 1) - Int.tmod (A003987 n) 2

end

end A206853.P5677654325501801206

namespace A206853

/-- `A081118(n+1)-A003987(n)%2` -/
def P5677654325501801206.Spec : Prop :=
  ∀ n, P5677654325501801206.a n = A206853 (n + 1)

end A206853

/-! ## A206853.P14454482067602302254

`A057211(n+1)+A081118(n+1)-1`
-/

namespace A206853.P14454482067602302254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057211 (n + 1) + (A081118 (n + 1) - 1)

end

end A206853.P14454482067602302254

namespace A206853

/-- `A057211(n+1)+A081118(n+1)-1` -/
def P14454482067602302254.Spec : Prop :=
  ∀ n, P14454482067602302254.a n = A206853 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14454482067602302254.correct : P14454482067602302254.Spec := by
  intro n
  simp only [A206853, Nat.add_sub_cancel, A206853.P14454482067602302254.a, A206853.P10300863134340145866.a, A057211, A057211.P13662060525465798747.a, A057212, A057212.P15780615681694366480.a, A081118, A081118.P6487108056144640916.a, A000035, A000035.P2023072528413494694.a, A002024, A002024.P11700297927830783882.a, A002260, A002260.P9170571874073898642.a, A004736, A004736.P10337537277358081527.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A206853

/-! ## A206853.P12261620105135119505

`A081118(n+1)-A003057(n+2)%2`
-/

namespace A206853.P12261620105135119505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081118 (n + 1) - Int.tmod (A003057 (n + 2)) 2

end

end A206853.P12261620105135119505

namespace A206853

/-- `A081118(n+1)-A003057(n+2)%2` -/
def P12261620105135119505.Spec : Prop :=
  ∀ n, P12261620105135119505.a n = A206853 (n + 1)

end A206853

/-! ## A206853.P8971366673109394541

`xor(1, A081118(n+1)-A143182(n)%2)`
-/

namespace A206853.P8971366673109394541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A081118 (n + 1) - Int.tmod (A143182 n) 2)

end

end A206853.P8971366673109394541

namespace A206853

/-- `xor(1, A081118(n+1)-A143182(n)%2)` -/
def P8971366673109394541.Spec : Prop :=
  ∀ n, P8971366673109394541.a n = A206853 (n + 1)

end A206853

/-! ## A206853.P17814975261592194015

`A081118(n+1)-A000035(A003056(n))`
-/

namespace A206853.P17814975261592194015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081118 (n + 1) - A000035 (A003056 n).toNat

end

end A206853.P17814975261592194015

namespace A206853

/-- `A081118(n+1)-A000035(A003056(n))` -/
def P17814975261592194015.Spec : Prop :=
  ∀ n, P17814975261592194015.a n = A206853 (n + 1)

end A206853

/-! ## A206853.P13696874072697931753

`A000069(A089633(n)+1)`
-/

namespace A206853.P13696874072697931753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000069 (A089633 n + 1).toNat

end

end A206853.P13696874072697931753

namespace A206853

/-- `A000069(A089633(n)+1)` -/
def P13696874072697931753.Spec : Prop :=
  ∀ n, P13696874072697931753.a n = A206853 (n + 1)

end A206853

/-!
# A206855: The sum of the degree of each root node over all rooted labeled trees on n nodes.

The programs for A206855, there is no canonical definition to state claims against.
-/

/-! ## A206855.P4454874488021724240

`A243203(A133263(n))`
-/

namespace A206855.P4454874488021724240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243203 (A133263 n).toNat

end

end A206855.P4454874488021724240

/-! ## A206855.P11365277089565955757

`2*A053506(A028310(n))`
-/

namespace A206855.P11365277089565955757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053506 (A028310 n).toNat

end

end A206855.P11365277089565955757

/-! ## A206855.P6299820667448863197

`2*A053506(A065033(2*n))`
-/

namespace A206855.P6299820667448863197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053506 (A065033 (2 * n)).toNat

end

end A206855.P6299820667448863197

/-! ## A206855.P17875453471850655642

`A000272(n)*A289207(2*n)`
-/

namespace A206855.P17875453471850655642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000272 n * A289207 (2 * n)

end

end A206855.P17875453471850655642

/-! ## A206855.P16975435661526193655

`n^A289207(n)*A289207(2*n)`
-/

namespace A206855.P16975435661526193655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (A289207 n : ℤ) * (A289207 (2 * n) : ℚ)

end

end A206855.P16975435661526193655

/-! ## A206855.P5369652296789312529

`2*A244135(∑[abs(1-n)])`
-/

namespace A206855.P5369652296789312529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A244135 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A206855.P5369652296789312529

/-!
# A206856: Number of n X n 0..2 arrays avoiding the pattern z z+1 z in any row, column, diagonal or antidiagonal.

The programs for A206856, there is no canonical definition to state claims against.
-/

/-! ## A206856.P7451441980072925942

`A206863(∑[4*n]+1)`
-/

namespace A206856.P7451441980072925942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206863 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206856.P7451441980072925942

/-! ## A206856.P13961194622889897322

`record[A206863(Δ[A235355(n)])]`
-/

namespace A206856.P13961194622889897322
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206863 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206856.P13961194622889897322

/-!
# A206857: Number of n X 2 0..2 arrays avoiding the pattern z z+1 z in any row, column, diagonal or antidiagonal.

The programs for A206857, the canonical program `A206857.P6860457194355213092` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206857 has offset 1).

The definition of A206857 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 112 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206857.P6860457194355213092

`ogf((9+9x+22x^2+4x^3-3x^4-x^5)/(1-8x+5x^2-18x^3-7x^4+2x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206857

/-- `ogf((9+9x+22x^2+4x^3-3x^4-x^5)/(1-8x+5x^2-18x^3-7x^4+2x^5+x^6))` -/
def P6860457194355213092.Spec : Prop :=
  ∀ n, P6860457194355213092.a n = A206857 (n + 1)

theorem P6860457194355213092.correct : P6860457194355213092.Spec := by
  intro n
  simp only [A206857, Nat.add_sub_cancel]

end A206857

/-! ## A206857.P13935820841973346682

`A098182(2+n)²`
-/

namespace A206857.P13935820841973346682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098182 (2 + n) ^ 2

end

end A206857.P13935820841973346682

namespace A206857

/-- `A098182(2+n)²` -/
def P13935820841973346682.Spec : Prop :=
  ∀ n, P13935820841973346682.a n = A206857 (n + 1)

end A206857

/-! ## A206857.P9373309623012806791

`Δ[A202207(n+1)]²`
-/

namespace A206857.P9373309623012806791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202207 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A206857.P9373309623012806791

namespace A206857

/-- `Δ[A202207(n+1)]²` -/
def P9373309623012806791.Spec : Prop :=
  ∀ n, P9373309623012806791.a n = A206857 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9373309623012806791.correct : P9373309623012806791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206857] [A206857.P9373309623012806791.f1, A206857.P9373309623012806791.a, A206857.P6860457194355213092.a] [A202207, A202207.P6815703977762129554.a]

end A206857

/-! ## A206857.P11605354972065901456

`Δ[Δ[record[A200752(n)]]]²`
-/

namespace A206857.P11605354972065901456
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200752 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A206857.P11605354972065901456

namespace A206857

/-- `Δ[Δ[record[A200752(n)]]]²` -/
def P11605354972065901456.Spec : Prop :=
  ∀ n, P11605354972065901456.a n = A206857 (n + 1)

end A206857

/-! ## A206857.P3770895150382837225

`Δ[Δ[A200752(n+3)]]²`
-/

namespace A206857.P3770895150382837225
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200752 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A206857.P3770895150382837225

namespace A206857

/-- `Δ[Δ[A200752(n+3)]]²` -/
def P3770895150382837225.Spec : Prop :=
  ∀ n, P3770895150382837225.a n = A206857 (n + 1)

end A206857

/-! ## A206857.P8361538607792493070

`A098182(n+2)*A098182(n+2)`
-/

namespace A206857.P8361538607792493070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098182 (n + 2) * A098182 (n + 2)

end

end A206857.P8361538607792493070

namespace A206857

/-- `A098182(n+2)*A098182(n+2)` -/
def P8361538607792493070.Spec : Prop :=
  ∀ n, P8361538607792493070.a n = A206857 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8361538607792493070.correct : P8361538607792493070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206857] [A206857.P8361538607792493070.a, A206857.P6860457194355213092.a] [A098182, A098182.P10039713713618037216.a]

end A206857

/-! ## A206857.P8575684937972081807

`(A202207(n+1)-A202207(n+2))²`
-/

namespace A206857.P8575684937972081807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A202207 (n + 1) - A202207 (n + 2)) ^ 2

end

end A206857.P8575684937972081807

namespace A206857

/-- `(A202207(n+1)-A202207(n+2))²` -/
def P8575684937972081807.Spec : Prop :=
  ∀ n, P8575684937972081807.a n = A206857 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8575684937972081807.correct : P8575684937972081807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A206857] [A206857.P8575684937972081807.a, A206857.P6860457194355213092.a] [A202207, A202207.P6815703977762129554.a]

end A206857

/-!
# A206858: Number of nX3 0..2 arrays avoiding the pattern z z+1 z in any row, column, diagonal or antidiagonal.

The programs for A206858, there is no canonical definition to state claims against.
-/

/-! ## A206858.P15618302143664379972

`A206863(∑[n+2]+4)`
-/

namespace A206858.P15618302143664379972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206863 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206858.P15618302143664379972

/-! ## A206858.P6799501458668361722

`record[A206863(A167614(∏{p}[n+1, #^val(n+1, #²)]))]`
-/

namespace A206858.P6799501458668361722
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206863 (A167614 (∏ p ∈ Nat.primeFactors (f2 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206858.P6799501458668361722

/-!
# A206859: Number of nX4 0..2 arrays avoiding the pattern z z+1 z in any row, column, diagonal or antidiagonal.

The programs for A206859, there is no canonical definition to state claims against.
-/

/-! ## A206859.P1410487394494351018

`A206863(A374004(n+1))`
-/

namespace A206859.P1410487394494351018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206863 (A374004 (n + 1)).toNat

end

end A206859.P1410487394494351018

/-! ## A206859.P15163236523505721723

`A206863(A141214(n+1))`
-/

namespace A206859.P15163236523505721723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206863 (A141214 (n + 1)).toNat

end

end A206859.P15163236523505721723

/-!
# A206860: Number of nX5 0..2 arrays avoiding the pattern z z+1 z in any row, column, diagonal or antidiagonal.

The programs for A206860, there is no canonical definition to state claims against.
-/

/-! ## A206860.P4638755621356697131

`A206863(A374005(n+1))`
-/

namespace A206860.P4638755621356697131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206863 (A374005 (n + 1)).toNat

end

end A206860.P4638755621356697131

/-!
# A206861: Number of nX6 0..2 arrays avoiding the pattern z z+1 z in any row, column, diagonal or antidiagonal.

The programs for A206861, there is no canonical definition to state claims against.
-/

/-! ## A206861.P12668919325557309464

`A206863(A374007(n+1))`
-/

namespace A206861.P12668919325557309464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206863 (A374007 (n + 1)).toNat

end

end A206861.P12668919325557309464

/-!
# A206862: Number of nX7 0..2 arrays avoiding the pattern z z+1 z in any row, column, diagonal or antidiagonal.

The programs for A206862, there is no canonical definition to state claims against.
-/

/-! ## A206862.P4646859716188413844

`A206863(A374008(n+1))`
-/

namespace A206862.P4646859716188413844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206863 (A374008 (n + 1)).toNat

end

end A206862.P4646859716188413844

/-!
# A206863: T(n,k)=Number of nXk 0..2 arrays avoiding the pattern z z+1 z in any row, column, diagonal or antidiagonal.

The programs for A206863, there is no canonical definition to state claims against.
-/

/-! ## A206863.P13321713326017415139

`or(1, A207201(∏{e}[Δ[3^n], #+1]/2))`
-/

namespace A206863.P13321713326017415139
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A207201 (SequenceMachineLib.roundAway (((∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1) : ℕ) : ℚ) / 2)).toNat)

end

end A206863.P13321713326017415139

/-! ## A206863.P8828699685535071426

`A078936(A206734(n+1))`
-/

namespace A206863.P8828699685535071426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078936 (A206734 (n + 1)).toNat

end

end A206863.P8828699685535071426

/-!
# A206864: Prime numbers of the form Phi_k(m), where k > 2, |m| > 1, and Phi_k(m) is the k-th cyclotomic polynomial evaluated at m.

The programs for A206864, there is no canonical definition to state claims against.
-/

/-! ## A206864.P17496926209065092860

`∪[A121326(1+n), A206945(n+1)]`
-/

namespace A206864.P17496926209065092860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121326 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A206864.P17496926209065092860

/-! ## A206864.P2401518370546154057

`∪[A206945(n+1), A296422(n+1)]`
-/

namespace A206864.P2401518370546154057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296422 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A206864.P2401518370546154057

/-! ## A206864.P13305777131659667405

`∪[A206945(n+1), A383925(n+1)]`
-/

namespace A206864.P13305777131659667405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383925 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A206864.P13305777131659667405

/-! ## A206864.P13957770724342371885

`p?[A206942(n+1)]`
-/

namespace A206864.P13957770724342371885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A206864.P13957770724342371885

/-! ## A206864.P13649701590466658763

`p?[record[A206942(A133310(n))]]`
-/

namespace A206864.P13649701590466658763
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206942 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A206864.P13649701590466658763

/-!
# A206865: Number of n X n 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206865, there is no canonical definition to state claims against.
-/

/-! ## A206865.P17755740285500870083

`A206871(∑[4*n]+1)`
-/

namespace A206865.P17755740285500870083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206865.P17755740285500870083

/-! ## A206865.P10586157125875403151

`record[A003982(n)*A206871(n+1)]`
-/

namespace A206865.P10586157125875403151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A206871 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206865.P10586157125875403151

/-! ## A206865.P5770602755776074344

`record[gcd(A003987(n), A206871(n+1))]`
-/

namespace A206865.P5770602755776074344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A206871 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206865.P5770602755776074344

/-!
# A206866: Number of n X 3 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206866, the canonical program `A206866.P14218781130907999369` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206866 has offset 1).

The definition of A206866 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 153 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206866.P14218781130907999369

`ogf((7+21x+15x^2-11x^3-9x^4-x^5)/(1-4x-8x^3-4x^4+2x^5+x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206866

/-- `ogf((7+21x+15x^2-11x^3-9x^4-x^5)/(1-4x-8x^3-4x^4+2x^5+x^6))` -/
def P14218781130907999369.Spec : Prop :=
  ∀ n, P14218781130907999369.a n = A206866 (n + 1)

theorem P14218781130907999369.correct : P14218781130907999369.Spec := by
  intro n
  simp only [A206866, Nat.add_sub_cancel]

end A206866

/-! ## A206866.P17702961748273787774

`A206871(∑[n+3]+1)`
-/

namespace A206866.P17702961748273787774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206866.P17702961748273787774

namespace A206866

/-- `A206871(∑[n+3]+1)` -/
def P17702961748273787774.Spec : Prop :=
  ∀ n, P17702961748273787774.a n = A206866 (n + 1)

end A206866

/-!
# A206867: Number of nX4 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206867, there is no canonical definition to state claims against.
-/

/-! ## A206867.P11269981586784531585

`A206871(A141214(n+1))`
-/

namespace A206867.P11269981586784531585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (A141214 (n + 1)).toNat

end

end A206867.P11269981586784531585

/-!
# A206868: Number of n X 5 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206868, there is no canonical definition to state claims against.
-/

/-! ## A206868.P14425832511866496440

`A206871(Δ[A264443(n)])`
-/

namespace A206868.P14425832511866496440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (f1 (n + 1) - f1 n).toNat

end

end A206868.P14425832511866496440

/-!
# A206869: Number of nX6 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206869, there is no canonical definition to state claims against.
-/

/-! ## A206869.P12902852875578112255

`A206871(A052905(n+3))`
-/

namespace A206869.P12902852875578112255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (A052905 (n + 3)).toNat

end

end A206869.P12902852875578112255

/-!
# A206870: Number of nX7 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206870, there is no canonical definition to state claims against.
-/

/-! ## A206870.P3792106989657393128

`A206871(A055999(n+4))`
-/

namespace A206870.P3792106989657393128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (A055999 (n + 4)).toNat

end

end A206870.P3792106989657393128

/-!
# A206871: T(n,k)=Number of nXk 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206871, there is no canonical definition to state claims against.
-/

/-! ## A206871.P14139670977607412000

`A206936(n+1)+val(A029913(n+2), 8)`
-/

namespace A206871.P14139670977607412000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206936 (n + 1) + (SequenceMachineLib.valuation (A029913 (n + 2)).toNat 8 : ℤ)

end

end A206871.P14139670977607412000

/-! ## A206871.P5642838851293980032

`A206936(n+1)+A025465(A276658(n))`
-/

namespace A206871.P5642838851293980032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206936 (n + 1) + A025465 (A276658 n).toNat

end

end A206871.P5642838851293980032

/-! ## A206871.P5000776695551083899

`or(A107846(A062112(n)), A206936(n+1))`
-/

namespace A206871.P5000776695551083899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A107846 (A062112 n).toNat) (A206936 (n + 1))

end

end A206871.P5000776695551083899

/-! ## A206871.P7917707021358745481

`A295659(A164363(n+1))+A206936(n+1)`
-/

namespace A206871.P7917707021358745481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295659 (A164363 (n + 1)).toNat + A206936 (n + 1)

end

end A206871.P7917707021358745481

/-! ## A206871.P15690912695311054753

`A295659(A029913(n+2))+A206936(n+1)`
-/

namespace A206871.P15690912695311054753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295659 (A029913 (n + 2)).toNat + A206936 (n + 1)

end

end A206871.P15690912695311054753

/-!
# A206872: Number of 3 X n 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206872, the canonical program `A206872.P1847073022817488700` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A206872 has offset 1).

The definition of A206872 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 138 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A206872.P1847073022817488700

`ogf((7+28x+15x^2-12x^3-29x^4-26x^5+3x^6+2x^7+4x^8)/(1-3x-7x^2-27x^3+13x^4-x^5+31x^6-5x^7+2x^8-4x^9))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A206872

/-- `ogf((7+28x+15x^2-12x^3-29x^4-26x^5+3x^6+2x^7+4x^8)/(1-3x-7x^2-27x^3+13x^4-x^5+31x^6-5x^7+2x^8-4x^9))` -/
def P1847073022817488700.Spec : Prop :=
  ∀ n, P1847073022817488700.a n = A206872 (n + 1)

theorem P1847073022817488700.correct : P1847073022817488700.Spec := by
  intro n
  simp only [A206872, Nat.add_sub_cancel]

end A206872

/-! ## A206872.P16304571899236531713

`A206871(∑[n+2]+4)`
-/

namespace A206872.P16304571899236531713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206872.P16304571899236531713

namespace A206872

/-- `A206871(∑[n+2]+4)` -/
def P16304571899236531713.Spec : Prop :=
  ∀ n, P16304571899236531713.a n = A206872 (n + 1)

end A206872

/-! ## A206872.P3199627946135911387

`A206936(∑[n+2]+4)`
-/

namespace A206872.P3199627946135911387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206936 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206872.P3199627946135911387

namespace A206872

/-- `A206936(∑[n+2]+4)` -/
def P3199627946135911387.Spec : Prop :=
  ∀ n, P3199627946135911387.a n = A206872 (n + 1)

end A206872

/-!
# A206873: Number of 4Xn 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206873, there is no canonical definition to state claims against.
-/

/-! ## A206873.P9141837509944218165

`A206871(A052905(n)+9)`
-/

namespace A206873.P9141837509944218165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (A052905 n + 9).toNat

end

end A206873.P9141837509944218165

/-!
# A206874: Number of 5Xn 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206874, there is no canonical definition to state claims against.
-/

/-! ## A206874.P573268875138738171

`A206871(A167499(n+3))`
-/

namespace A206874.P573268875138738171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (A167499 (n + 3)).toNat

end

end A206874.P573268875138738171

/-!
# A206875: Number of 6 X n 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206875, there is no canonical definition to state claims against.
-/

/-! ## A206875.P526476064431376502

`A206871(A166136(n+4))`
-/

namespace A206875.P526476064431376502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (A166136 (n + 4)).toNat

end

end A206875.P526476064431376502

/-!
# A206876: Number of 7Xn 0..1 arrays avoiding 0 0 0 horizontally and 1 0 1 vertically.

The programs for A206876, there is no canonical definition to state claims against.
-/

/-! ## A206876.P9072236605759034618

`A206871(eq[11, A066657(n)])`
-/

namespace A206876.P9072236605759034618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206871 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206876.P9072236605759034618

/-!
# A206877: Number of n X n 0..1 arrays avoiding 0 1 0 horizontally and 1 0 1 vertically.

The programs for A206877, there is no canonical definition to state claims against.
-/

/-! ## A206877.P14941659884468025969

`A206883(∑[4*n]+1)`
-/

namespace A206877.P14941659884468025969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206883 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206877.P14941659884468025969

/-! ## A206877.P3737317562408149798

`record[A003982(n)*A206883(n+1)]`
-/

namespace A206877.P3737317562408149798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A206883 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206877.P3737317562408149798

/-! ## A206877.P1236436558481857735

`record[gcd(A114327(n), A206883(n+1))]`
-/

namespace A206877.P1236436558481857735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A206883 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206877.P1236436558481857735

/-!
# A206878: Number of nX3 0..1 arrays avoiding 0 1 0 horizontally and 1 0 1 vertically.

The programs for A206878, there is no canonical definition to state claims against.
-/

/-! ## A206878.P17955870636811142614

`A206883(∑[n+2]+4)`
-/

namespace A206878.P17955870636811142614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206883 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206878.P17955870636811142614

/-! ## A206878.P8598355617134288722

`A207000(A167614(n+1))`
-/

namespace A206878.P8598355617134288722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207000 (A167614 (n + 1)).toNat

end

end A206878.P8598355617134288722

/-!
# A206879: Number of n X 4 0..1 arrays avoiding 0 1 0 horizontally and 1 0 1 vertically.

The programs for A206879, there is no canonical definition to state claims against.
-/

/-! ## A206879.P2580815641846190477

`A206883(A374004(n+1))`
-/

namespace A206879.P2580815641846190477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206883 (A374004 (n + 1)).toNat

end

end A206879.P2580815641846190477

/-! ## A206879.P5075205477349329033

`A206883(A141214(n+1))`
-/

namespace A206879.P5075205477349329033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206883 (A141214 (n + 1)).toNat

end

end A206879.P5075205477349329033

/-!
# A206880: Number of nX5 0..1 arrays avoiding 0 1 0 horizontally and 1 0 1 vertically.

The programs for A206880, there is no canonical definition to state claims against.
-/

/-! ## A206880.P12494893523804679874

`A206883(A374005(n+1))`
-/

namespace A206880.P12494893523804679874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206883 (A374005 (n + 1)).toNat

end

end A206880.P12494893523804679874

/-!
# A206881: Number of nX6 0..1 arrays avoiding 0 1 0 horizontally and 1 0 1 vertically.

The programs for A206881, there is no canonical definition to state claims against.
-/

/-! ## A206881.P65377869367467330

`A206883(C(n+7, 2)-n)`
-/

namespace A206881.P65377869367467330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206883 (Nat.choose (n + 7) 2 - n)

end

end A206881.P65377869367467330

/-!
# A206882: Number of nX7 0..1 arrays avoiding 0 1 0 horizontally and 1 0 1 vertically.

The programs for A206882, there is no canonical definition to state claims against.
-/

/-! ## A206882.P6374739016823871895

`A206883(A374008(n+1))`
-/

namespace A206882.P6374739016823871895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206883 (A374008 (n + 1)).toNat

end

end A206882.P6374739016823871895

/-! ## A206882.P16260225974510772380

`A206883(C(n+7, 2)+n+1)`
-/

namespace A206882.P16260225974510772380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206883 (Nat.choose (n + 7) 2 + (n + 1))

end

end A206882.P16260225974510772380

/-!
# A206883: T(n,k)=Number of nXk 0..1 arrays avoiding 0 1 0 horizontally and 1 0 1 vertically.

The programs for A206883, there is no canonical definition to state claims against.
-/

/-! ## A206883.P13130157101914794134

`A207000(n+1)+A025465(A132832(n))`
-/

namespace A206883.P13130157101914794134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207000 (n + 1) + A025465 (A132832 n).toNat

end

end A206883.P13130157101914794134

/-! ## A206883.P525620129838736911

`A207000(n+1)+A186747(A156565(n))`
-/

namespace A206883.P525620129838736911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207000 (n + 1) + A186747 (A156565 n).toNat

end

end A206883.P525620129838736911

/-! ## A206883.P17328330260622269664

`A336355(A007481(n))+A207000(n+1)`
-/

namespace A206883.P17328330260622269664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336355 (A007481 n).toNat + A207000 (n + 1)

end

end A206883.P17328330260622269664

/-! ## A206883.P6773920279383970159

`A336355(A028909(n))+A207000(n+1)`
-/

namespace A206883.P6773920279383970159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336355 (A028909 n).toNat + A207000 (n + 1)

end

end A206883.P6773920279383970159

/-! ## A206883.P13709469654983754728

`A188508(n+1)+A014707(A022171(n))`
-/

namespace A206883.P13709469654983754728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188508 (n + 1) + A014707 (A022171 n).toNat

end

end A206883.P13709469654983754728

/-!
# A206884: Number of n X n 0..1 arrays avoiding 0 1 0 horizontally and 1 0 0 vertically.

The programs for A206884, there is no canonical definition to state claims against.
-/

/-! ## A206884.P13052463244820859680

`A206889(∑[4*n]+1)`
-/

namespace A206884.P13052463244820859680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206884.P13052463244820859680

/-! ## A206884.P11517672426758072837

`record[A003982(n)*A206889(n+1)]`
-/

namespace A206884.P11517672426758072837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A206889 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206884.P11517672426758072837

/-! ## A206884.P8002070842078720844

`record[root(A206889(n+1), A331886(n))]`
-/

namespace A206884.P8002070842078720844
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A206889 (n + 1) : ℝ) ^ (1 / (A331886 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206884.P8002070842078720844

/-! ## A206884.P1398988079796745688

`record[gcd(A114327(n), A206889(n+1))]`
-/

namespace A206884.P1398988079796745688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A206889 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A206884.P1398988079796745688

/-!
# A206885: Number of nX4 0..1 arrays avoiding 0 1 0 horizontally and 1 0 0 vertically.

The programs for A206885, there is no canonical definition to state claims against.
-/

/-! ## A206885.P7233376294383716951

`A206889(A141214(n+1))`
-/

namespace A206885.P7233376294383716951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (A141214 (n + 1)).toNat

end

end A206885.P7233376294383716951

/-!
# A206886: Number of nX5 0..1 arrays avoiding 0 1 0 horizontally and 1 0 0 vertically.

The programs for A206886, there is no canonical definition to state claims against.
-/

/-! ## A206886.P158102232435953767

`A206889(A046691(n+3))`
-/

namespace A206886.P158102232435953767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (A046691 (n + 3)).toNat

end

end A206886.P158102232435953767

/-!
# A206887: Number of nX6 0..1 arrays avoiding 0 1 0 horizontally and 1 0 0 vertically.

The programs for A206887, there is no canonical definition to state claims against.
-/

/-! ## A206887.P10663486597589348488

`A206889(A052905(n+3))`
-/

namespace A206887.P10663486597589348488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (A052905 (n + 3)).toNat

end

end A206887.P10663486597589348488

/-!
# A206888: Number of nX7 0..1 arrays avoiding 0 1 0 horizontally and 1 0 0 vertically.

The programs for A206888, there is no canonical definition to state claims against.
-/

/-! ## A206888.P5917927839204205740

`A206889(eq[6, A193592(n)])`
-/

namespace A206888.P5917927839204205740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206888.P5917927839204205740

/-!
# A206889: T(n,k)=Number of nXk 0..1 arrays avoiding 0 1 0 horizontally and 1 0 0 vertically.

The programs for A206889, there is no canonical definition to state claims against.
-/

/-! ## A206889.P11469758053837970299

`A188774(n+1)+A178798(A100861(n))`
-/

namespace A206889.P11469758053837970299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (n + 1) + A178798 (A100861 n).toNat

end

end A206889.P11469758053837970299

/-! ## A206889.P14796380522850713041

`A188774(n+1)-A025465(A132832(n))`
-/

namespace A206889.P14796380522850713041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (n + 1) - A025465 (A132832 n).toNat

end

end A206889.P14796380522850713041

/-! ## A206889.P13586356008627811873

`A188774(n+1)-A025465(A276658(n))`
-/

namespace A206889.P13586356008627811873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (n + 1) - A025465 (A276658 n).toNat

end

end A206889.P13586356008627811873

/-! ## A206889.P11184539084041513750

`A188774(n+1)-A336355(A007481(n))`
-/

namespace A206889.P11184539084041513750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (n + 1) - A336355 (A007481 n).toNat

end

end A206889.P11184539084041513750

/-! ## A206889.P3916575239041070456

`A188774(n+1)-A336355(A028909(n))`
-/

namespace A206889.P3916575239041070456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188774 (n + 1) - A336355 (A028909 n).toNat

end

end A206889.P3916575239041070456

/-!
# A206890: Number of 4Xn 0..1 arrays avoiding 0 1 0 horizontally and 1 0 0 vertically.

The programs for A206890, there is no canonical definition to state claims against.
-/

/-! ## A206890.P8630049100813340737

`A206889(A141214(n)+7)`
-/

namespace A206890.P8630049100813340737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (A141214 n + 7).toNat

end

end A206890.P8630049100813340737

/-!
# A206891: Number of 5Xn 0..1 arrays avoiding 0 1 0 horizontally and 1 0 0 vertically.

The programs for A206891, there is no canonical definition to state claims against.
-/

/-! ## A206891.P11793458011410045821

`A206889(A056000(n)+15)`
-/

namespace A206891.P11793458011410045821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (A056000 n + 15).toNat

end

end A206891.P11793458011410045821

/-!
# A206892: Number of 6Xn 0..1 arrays avoiding 0 1 0 horizontally and 1 0 0 vertically.

The programs for A206892, there is no canonical definition to state claims against.
-/

/-! ## A206892.P14322053058960768562

`A206889(A166136(n+4))`
-/

namespace A206892.P14322053058960768562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (A166136 (n + 4)).toNat

end

end A206892.P14322053058960768562

/-!
# A206893: Number of 7Xn 0..1 arrays avoiding 0 1 0 horizontally and 1 0 0 vertically.

The programs for A206893, there is no canonical definition to state claims against.
-/

/-! ## A206893.P17185969127089105346

`A206889(A167487(n+5))`
-/

namespace A206893.P17185969127089105346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206889 (A167487 (n + 5)).toNat

end

end A206893.P17185969127089105346

/-!
# A206894: Number of n X n 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206894, there is no canonical definition to state claims against.
-/

/-! ## A206894.P9252618081880442704

`A206900(∑[4*n]+1)`
-/

namespace A206894.P9252618081880442704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A206894.P9252618081880442704

/-!
# A206895: Number of nX3 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206895, there is no canonical definition to state claims against.
-/

/-! ## A206895.P6294905293690288164

`A206900(∑[n+2]+4)`
-/

namespace A206895.P6294905293690288164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A206895.P6294905293690288164

/-!
# A206896: Number of nX4 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206896, there is no canonical definition to state claims against.
-/

/-! ## A206896.P7641134806842103073

`A206900(A141214(n)+7)`
-/

namespace A206896.P7641134806842103073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (A141214 n + 7).toNat

end

end A206896.P7641134806842103073

/-! ## A206896.P1504491027806114309

`A206900(A141214(n+1))`
-/

namespace A206896.P1504491027806114309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (A141214 (n + 1)).toNat

end

end A206896.P1504491027806114309

/-!
# A206897: Number of nX5 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206897, there is no canonical definition to state claims against.
-/

/-! ## A206897.P15433218778845223915

`A206900(A374005(n+1))`
-/

namespace A206897.P15433218778845223915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (A374005 (n + 1)).toNat

end

end A206897.P15433218778845223915

/-! ## A206897.P14412048737365612815

`A206900(Δ[A264443(n)])`
-/

namespace A206897.P14412048737365612815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (f1 (n + 1) - f1 n).toNat

end

end A206897.P14412048737365612815

/-!
# A206898: Number of nX6 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206898, there is no canonical definition to state claims against.
-/

/-! ## A206898.P15470688568794157124

`A206900(eq[7, A131818(n+1)])`
-/

namespace A206898.P15470688568794157124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206898.P15470688568794157124

/-! ## A206898.P6402574664925436006

`A206900(eq[5, A193592(n)])`
-/

namespace A206898.P6402574664925436006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206898.P6402574664925436006

/-!
# A206899: Number of nX7 0..3 arrays avoiding the pattern z-2 z-1 z in any row, column or nw-to-se diagonal.

The programs for A206899, there is no canonical definition to state claims against.
-/

/-! ## A206899.P10884466725736386709

`A206900(eq[8, A131818(n+1)])`
-/

namespace A206899.P10884466725736386709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A206899.P10884466725736386709

/-! ## A206899.P18400608909717031153

`A206900(A055999(n+4))`
-/

namespace A206899.P18400608909717031153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206900 (A055999 (n + 4)).toNat

end

end A206899.P18400608909717031153

