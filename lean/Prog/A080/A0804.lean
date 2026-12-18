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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C048
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A080400: Largest squarefree number dividing phi(n).

The programs for A080400, the canonical program `A080400.P13567147294335765646` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080400 has offset 1).

The definition of A080400 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080400.P13567147294335765646

`A007947(A000010(n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A080400

/-- `A007947(A000010(n+1))` -/
def P13567147294335765646.Spec : Prop :=
  ∀ n, P13567147294335765646.a n = A080400 (n + 1)

theorem P13567147294335765646.correct : P13567147294335765646.Spec := by
  intro n
  simp only [A080400, Nat.add_sub_cancel]

end A080400

/-! ## A080400.P2432711455777361687

`A007947(A002322(n+1))`
-/

namespace A080400.P2432711455777361687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A002322 (n + 1)).toNat

end

end A080400.P2432711455777361687

namespace A080400

/-- `A007947(A002322(n+1))` -/
def P2432711455777361687.Spec : Prop :=
  ∀ n, P2432711455777361687.a n = A080400 (n + 1)

end A080400

/-! ## A080400.P2657183377671583593

`∏{p}[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], #]`
-/

namespace A080400.P2657183377671583593
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p

end

end A080400.P2657183377671583593

namespace A080400

/-- `∏{p}[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1], #]` -/
def P2657183377671583593.Spec : Prop :=
  ∀ n, (P2657183377671583593.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P1178770365717803127

`∏{p}[Δ[A002088(n)], #]`
-/

namespace A080400.P1178770365717803127
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P1178770365717803127

namespace A080400

/-- `∏{p}[Δ[A002088(n)], #]` -/
def P1178770365717803127.Spec : Prop :=
  ∀ n, (P1178770365717803127.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P13400050464389420041

`∏{p}[Δ[A005728(n)], #]`
-/

namespace A080400.P13400050464389420041
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P13400050464389420041

namespace A080400

/-- `∏{p}[Δ[A005728(n)], #]` -/
def P13400050464389420041.Spec : Prop :=
  ∀ n, (P13400050464389420041.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P9443624281671868758

`∏{p}[A000010(n+1), #]`
-/

namespace A080400.P9443624281671868758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P9443624281671868758

namespace A080400

/-- `∏{p}[A000010(n+1), #]` -/
def P9443624281671868758.Spec : Prop :=
  ∀ n, (P9443624281671868758.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P8196374995680141923

`∏{p}[A002322(n+1), #]`
-/

namespace A080400.P8196374995680141923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002322 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P8196374995680141923

namespace A080400

/-- `∏{p}[A002322(n+1), #]` -/
def P8196374995680141923.Spec : Prop :=
  ∀ n, (P8196374995680141923.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P18015329657655994538

`∏{p}[A011773(n+1), #]`
-/

namespace A080400.P18015329657655994538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011773 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P18015329657655994538

namespace A080400

/-- `∏{p}[A011773(n+1), #]` -/
def P18015329657655994538.Spec : Prop :=
  ∀ n, (P18015329657655994538.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P8483296318457994002

`∏{p}[A277030(n+1), #]`
-/

namespace A080400.P8483296318457994002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277030 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P8483296318457994002

namespace A080400

/-- `∏{p}[A277030(n+1), #]` -/
def P8483296318457994002.Spec : Prop :=
  ∀ n, (P8483296318457994002.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P10489695039922834587

`∏{p}[A322321(n+1), #]`
-/

namespace A080400.P10489695039922834587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322321 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P10489695039922834587

namespace A080400

/-- `∏{p}[A322321(n+1), #]` -/
def P10489695039922834587.Spec : Prop :=
  ∀ n, (P10489695039922834587.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P11380403106227783502

`∏{p}[A109606(n+1)+1, #]`
-/

namespace A080400.P11380403106227783502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P11380403106227783502

namespace A080400

/-- `∏{p}[A109606(n+1)+1, #]` -/
def P11380403106227783502.Spec : Prop :=
  ∀ n, (P11380403106227783502.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P16921276431753305748

`∏{p}[1-A039649(n+1), #]`
-/

namespace A080400.P16921276431753305748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A039649 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P16921276431753305748

namespace A080400

/-- `∏{p}[1-A039649(n+1), #]` -/
def P16921276431753305748.Spec : Prop :=
  ∀ n, (P16921276431753305748.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P15071363496190930786

`∏{p}[1-A263027(n+1), #]`
-/

namespace A080400.P15071363496190930786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A263027 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P15071363496190930786

namespace A080400

/-- `∏{p}[1-A263027(n+1), #]` -/
def P15071363496190930786.Spec : Prop :=
  ∀ n, (P15071363496190930786.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P4846232426997341599

`∏{p}[A349137(2*n+1), #]`
-/

namespace A080400.P4846232426997341599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349137 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P4846232426997341599

namespace A080400

/-- `∏{p}[A349137(2*n+1), #]` -/
def P4846232426997341599.Spec : Prop :=
  ∀ n, (P4846232426997341599.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P15371044532296334113

`∏{p}[A219428(n+1)-n, #]`
-/

namespace A080400.P15371044532296334113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219428 (n + 1) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P15371044532296334113

namespace A080400

/-- `∏{p}[A219428(n+1)-n, #]` -/
def P15371044532296334113.Spec : Prop :=
  ∀ n, (P15371044532296334113.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P14159356160756973368

`A007947(Δ[A002088(n)])`
-/

namespace A080400.P14159356160756973368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (f1 (n + 1) - f1 n).toNat

end

end A080400.P14159356160756973368

namespace A080400

/-- `A007947(Δ[A002088(n)])` -/
def P14159356160756973368.Spec : Prop :=
  ∀ n, P14159356160756973368.a n = A080400 (n + 1)

end A080400

/-! ## A080400.P9710936765811493570

`A355038(A000010(n+1))/A127473(n+1)`
-/

namespace A080400.P9710936765811493570
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A355038 (A000010 (n + 1)).toNat : ℚ) / (A127473 (n + 1) : ℚ)

end

end A080400.P9710936765811493570

namespace A080400

/-- `A355038(A000010(n+1))/A127473(n+1)` -/
def P9710936765811493570.Spec : Prop :=
  ∀ n, P9710936765811493570.a n = (A080400 (n + 1) : ℚ)

end A080400

/-! ## A080400.P2300925226361430891

`A334085(A140434(n+1))`
-/

namespace A080400.P2300925226361430891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334085 (A140434 (n + 1)).toNat

end

end A080400.P2300925226361430891

namespace A080400

/-- `A334085(A140434(n+1))` -/
def P2300925226361430891.Spec : Prop :=
  ∀ n, P2300925226361430891.a n = A080400 (n + 1)

end A080400

/-! ## A080400.P10303443308766347918

`∏{p}[A067541(2*n+1), #]`
-/

namespace A080400.P10303443308766347918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067541 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P10303443308766347918

namespace A080400

/-- `∏{p}[A067541(2*n+1), #]` -/
def P10303443308766347918.Spec : Prop :=
  ∀ n, (P10303443308766347918.a n : ℤ) = A080400 (n + 1)

end A080400

/-! ## A080400.P6819142262429406107

`∏{p}[A309563(2*n+1), #]`
-/

namespace A080400.P6819142262429406107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309563 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080400.P6819142262429406107

namespace A080400

/-- `∏{p}[A309563(2*n+1), #]` -/
def P6819142262429406107.Spec : Prop :=
  ∀ n, (P6819142262429406107.a n : ℤ) = A080400 (n + 1)

end A080400

/-!
# A080401: Numbers k such that the sum of the squares of the divisors of k (A001157(k)) is squarefree.

The programs for A080401, the canonical program `A080401.P8518956413726012276` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080401 has offset 1).

The definition of A080401 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2433 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080401.P8518956413726012276

`lt[n², A080399(n+1)]+1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A080401

/-- `lt[n², A080399(n+1)]+1` -/
def P8518956413726012276.Spec : Prop :=
  ∀ n, (P8518956413726012276.a n : ℤ) = A080401 (n + 1)

theorem P8518956413726012276.correct : P8518956413726012276.Spec := by
  intro n
  simp only [A080401, Nat.add_sub_cancel]

end A080401

/-! ## A080401.P2773602177185038334

`eq[A001157(n+1), A080399(n+1)]+1`
-/

namespace A080401.P2773602177185038334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080399 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A080401.P2773602177185038334

namespace A080401

/-- `eq[A001157(n+1), A080399(n+1)]+1` -/
def P2773602177185038334.Spec : Prop :=
  ∀ n, (P2773602177185038334.a n : ℤ) = A080401 (n + 1)

end A080401

/-! ## A080401.P7276192226558783804

`eq[A328259(n+1)/(n+1), A080399(n+1)]+1`
-/

namespace A080401.P7276192226558783804
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328259 (n + 1) : ℚ) / (n + 1 : ℚ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080399 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℚ)) n + 1

end

end A080401.P7276192226558783804

namespace A080401

/-- `eq[A328259(n+1)/(n+1), A080399(n+1)]+1` -/
def P7276192226558783804.Spec : Prop :=
  ∀ n, (P7276192226558783804.a n : ℤ) = A080401 (n + 1)

end A080401

/-! ## A080401.P704899615595733129

`eq[A158274(n+1)*A179931(n+1), A080399(n+1)]+1`
-/

namespace A080401.P704899615595733129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158274 (n + 1) * A179931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080399 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A080401.P704899615595733129

namespace A080401

/-- `eq[A158274(n+1)*A179931(n+1), A080399(n+1)]+1` -/
def P704899615595733129.Spec : Prop :=
  ∀ n, (P704899615595733129.a n : ℤ) = A080401 (n + 1)

end A080401

/-! ## A080401.P13706054262493716999

`lt[∏{e}[A001157(n+1), #], 2]+1`
-/

namespace A080401.P13706054262493716999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n + 1

end

end A080401.P13706054262493716999

namespace A080401

/-- `lt[∏{e}[A001157(n+1), #], 2]+1` -/
def P13706054262493716999.Spec : Prop :=
  ∀ n, (P13706054262493716999.a n : ℤ) = A080401 (n + 1)

end A080401

/-! ## A080401.P12499461261295398031

`record[(n+1)*A008966(∑{d}[n+1, #²])]`
-/

namespace A080401.P12499461261295398031
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A008966 (∑ d ∈ Nat.divisors (f2 n), d ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080401.P12499461261295398031

namespace A080401

/-- `record[(n+1)*A008966(∑{d}[n+1, #²])]` -/
def P12499461261295398031.Spec : Prop :=
  ∀ n, P12499461261295398031.a n = A080401 (n + 1)

end A080401

/-! ## A080401.P10888560267469358980

`lt[n², A007913(∑{d}[n+1, #²])]+1`
-/

namespace A080401.P10888560267469358980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (∑ d ∈ Nat.divisors (f3 n), d ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A080401.P10888560267469358980

namespace A080401

/-- `lt[n², A007913(∑{d}[n+1, #²])]+1` -/
def P10888560267469358980.Spec : Prop :=
  ∀ n, (P10888560267469358980.a n : ℤ) = A080401 (n + 1)

end A080401

/-! ## A080401.P13211525950109636414

`record[lcm(n+1, A008683(∑{d}[n+1, #²]))]`
-/

namespace A080401.P13211525950109636414
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (A008683 (∑ d ∈ Nat.divisors (f2 n), d ^ 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080401.P13211525950109636414

namespace A080401

/-- `record[lcm(n+1, A008683(∑{d}[n+1, #²]))]` -/
def P13211525950109636414.Spec : Prop :=
  ∀ n, (P13211525950109636414.a n : ℤ) = A080401 (n + 1)

end A080401

/-! ## A080401.P14415116100673789485

`eq[1, A008833(A001157(n+1))]+1`
-/

namespace A080401.P14415116100673789485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A001157 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A080401.P14415116100673789485

namespace A080401

/-- `eq[1, A008833(A001157(n+1))]+1` -/
def P14415116100673789485.Spec : Prop :=
  ∀ n, (P14415116100673789485.a n : ℤ) = A080401 (n + 1)

end A080401

/-! ## A080401.P837742407607812967

`record[A000027(n+1)*A008966(A001157(n+1))]`
-/

namespace A080401.P837742407607812967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A008966 (A001157 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080401.P837742407607812967

namespace A080401

/-- `record[A000027(n+1)*A008966(A001157(n+1))]` -/
def P837742407607812967.Spec : Prop :=
  ∀ n, P837742407607812967.a n = A080401 (n + 1)

end A080401

/-! ## A080401.P9421674595695751834

`record[A008683(A001157(n+1))²*A008619(2*n)]`
-/

namespace A080401.P9421674595695751834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A001157 (n + 1)).toNat ^ 2 * A008619 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080401.P9421674595695751834

namespace A080401

/-- `record[A008683(A001157(n+1))²*A008619(2*n)]` -/
def P9421674595695751834.Spec : Prop :=
  ∀ n, P9421674595695751834.a n = A080401 (n + 1)

end A080401

/-! ## A080401.P18060888879681739449

`record[A008683(A001157(n+1))²*A028242(2*n)]`
-/

namespace A080401.P18060888879681739449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A001157 (n + 1)).toNat ^ 2 * A028242 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080401.P18060888879681739449

namespace A080401

/-- `record[A008683(A001157(n+1))²*A028242(2*n)]` -/
def P18060888879681739449.Spec : Prop :=
  ∀ n, P18060888879681739449.a n = A080401 (n + 1)

end A080401

/-! ## A080401.P1669469142039712178

`record[A008683(A001157(n+1))²*A029579(2*n)]`
-/

namespace A080401.P1669469142039712178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A001157 (n + 1)).toNat ^ 2 * A029579 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080401.P1669469142039712178

namespace A080401

/-- `record[A008683(A001157(n+1))²*A029579(2*n)]` -/
def P1669469142039712178.Spec : Prop :=
  ∀ n, P1669469142039712178.a n = A080401 (n + 1)

end A080401

/-! ## A080401.P2391483900969768209

`record[A008683(A001157(n+1))²*A080513(2*n)]`
-/

namespace A080401.P2391483900969768209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A001157 (n + 1)).toNat ^ 2 * A080513 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080401.P2391483900969768209

namespace A080401

/-- `record[A008683(A001157(n+1))²*A080513(2*n)]` -/
def P2391483900969768209.Spec : Prop :=
  ∀ n, P2391483900969768209.a n = A080401 (n + 1)

end A080401

/-!
# A080402: Numbers k such that the sum of the squares of the divisors of k (A001157(k)) is not squarefree.

The programs for A080402, the canonical program `A080402.P11898114241380085003` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080402 has offset 1).

The definition of A080402 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7567 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080402.P11898114241380085003

`lt[A080399(1+n), n²]+1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A080402

/-- `lt[A080399(1+n), n²]+1` -/
def P11898114241380085003.Spec : Prop :=
  ∀ n, (P11898114241380085003.a n : ℤ) = A080402 (n + 1)

theorem P11898114241380085003.correct : P11898114241380085003.Spec := by
  intro n
  simp only [A080402, Nat.add_sub_cancel]

end A080402

/-! ## A080402.P2954341326265376053

`lt[sqrt(A080399(n+1)), n]+1`
-/

namespace A080402.P2954341326265376053
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A080399 (n + 1) : ℝ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n + 1

end

end A080402.P2954341326265376053

namespace A080402

/-- `lt[sqrt(A080399(n+1)), n]+1` -/
def P2954341326265376053.Spec : Prop :=
  ∀ n, (P2954341326265376053.a n : ℤ) = A080402 (n + 1)

end A080402

/-! ## A080402.P13842372890267732823

`lt[A080399(A028310(n)), n²]`
-/

namespace A080402.P13842372890267732823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080399 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A080402.P13842372890267732823

namespace A080402

/-- `lt[A080399(A028310(n)), n²]` -/
def P13842372890267732823.Spec : Prop :=
  ∀ n, (P13842372890267732823.a n : ℤ) = A080402 (n + 1)

end A080402

/-! ## A080402.P12870122268549749711

`eq[char[A080401(n+1)], A000007(n)]`
-/

namespace A080402.P12870122268549749711
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080401 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A080402.P12870122268549749711

namespace A080402

/-- `eq[char[A080401(n+1)], A000007(n)]` -/
def P12870122268549749711.Spec : Prop :=
  ∀ n, (P12870122268549749711.a n : ℤ) = A080402 (n + 1)

end A080402

/-! ## A080402.P5413414373393067043

`eq[char[A080401(n+1)], A000038(n)]`
-/

namespace A080402.P5413414373393067043
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080401 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A080402.P5413414373393067043

namespace A080402

/-- `eq[char[A080401(n+1)], A000038(n)]` -/
def P5413414373393067043.Spec : Prop :=
  ∀ n, (P5413414373393067043.a n : ℤ) = A080402 (n + 1)

end A080402

/-! ## A080402.P14078782636511347373

`eq[char[A080401(n+1)], A130706(n)]`
-/

namespace A080402.P14078782636511347373
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080401 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A080402.P14078782636511347373

namespace A080402

/-- `eq[char[A080401(n+1)], A130706(n)]` -/
def P14078782636511347373.Spec : Prop :=
  ∀ n, (P14078782636511347373.a n : ℤ) = A080402 (n + 1)

end A080402

/-! ## A080402.P6393959222348576945

`lt[1, ∏{e}[∑{d}[n, #²], #]]`
-/

namespace A080402.P6393959222348576945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f4 n), d ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A080402.P6393959222348576945

namespace A080402

/-- `lt[1, ∏{e}[∑{d}[n, #²], #]]` -/
def P6393959222348576945.Spec : Prop :=
  ∀ n, (P6393959222348576945.a n : ℤ) = A080402 (n + 1)

end A080402

/-! ## A080402.P4557194006934612437

`lt[0, A001221(∏{e}[A001157(n+1), #])]+1`
-/

namespace A080402.P4557194006934612437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001157 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (∏ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A080402.P4557194006934612437

namespace A080402

/-- `lt[0, A001221(∏{e}[A001157(n+1), #])]+1` -/
def P4557194006934612437.Spec : Prop :=
  ∀ n, (P4557194006934612437.a n : ℤ) = A080402 (n + 1)

end A080402

/-! ## A080402.P2390981090592211396

`eq[0, A008683(A001157(n+1))]+1`
-/

namespace A080402.P2390981090592211396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A001157 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A080402.P2390981090592211396

namespace A080402

/-- `eq[0, A008683(A001157(n+1))]+1` -/
def P2390981090592211396.Spec : Prop :=
  ∀ n, (P2390981090592211396.a n : ℤ) = A080402 (n + 1)

end A080402

/-!
# A080403: Numbers n such that both A000203(n) and A001157(n) are squarefree: sum of divisors and squares of divisors of n are squarefree.

The programs for A080403, there is no canonical definition to state claims against.
-/

/-! ## A080403.P864217394433955071

`∩[A065300(1+n), A080401(n+1)]`
-/

namespace A080403.P864217394433955071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065300 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080401 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080403.P864217394433955071

/-! ## A080403.P15976194212048620113

`∩[A080401(n+1), eq[n, A326044(n+1)]+1]`
-/

namespace A080403.P15976194212048620113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080401 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326044 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A080403.P15976194212048620113

/-! ## A080403.P3792300326692192353

`∩[A065300(n+1), lt[n², A080399(n+1)]+1]`
-/

namespace A080403.P3792300326692192353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065300 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080399 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) < f4 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A080403.P3792300326692192353

/-! ## A080403.P9420193149672586968

`eq[A005369(A143324(n+1)), A121238(n)]`
-/

namespace A080403.P9420193149672586968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005369 (A143324 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121238 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080403.P9420193149672586968

/-! ## A080403.P12160692155667286992

`A065300(lt[A058276(n), A343559(n+1)])`
-/

namespace A080403.P12160692155667286992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058276 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343559 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065300 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A080403.P12160692155667286992

/-!
# A080404: a(n)=A007947[A055932(n)]; the sequence consists of primorial numbers;.

The programs for A080404, there is no canonical definition to state claims against.
-/

/-! ## A080404.P7021568454849613544

`A055932(n+2)/A397499(n+2)`
-/

namespace A080404.P7021568454849613544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055932 (n + 2) : ℚ) / (A397499 (n + 2) : ℚ)

end

end A080404.P7021568454849613544

/-! ## A080404.P16258022331607610068

`gcd(A055932(n+2), A319865(n+2))`
-/

namespace A080404.P16258022331607610068
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055932 (n + 2)) (A319865 (n + 2))

end

end A080404.P16258022331607610068

/-! ## A080404.P12303872518085025443

`∏{p}[A055932(2+n), #]`
-/

namespace A080404.P12303872518085025443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055932 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080404.P12303872518085025443

/-! ## A080404.P3986046414020575929

`∏{p}[sqrt(A373559(2+n)), #]`
-/

namespace A080404.P3986046414020575929
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A373559 (2 + n) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, p

end

end A080404.P3986046414020575929

/-! ## A080404.P4238296028808319423

`∏{p}[∑[A376690(n+1)]+1, #]`
-/

namespace A080404.P4238296028808319423
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376690 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080404.P4238296028808319423

/-! ## A080404.P5396392715473352522

`A034386(A006530(A124833(n+2)))`
-/

namespace A080404.P5396392715473352522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 (A006530 (A124833 (n + 2)).toNat).toNat

end

end A080404.P5396392715473352522

/-! ## A080404.P14909315701274446165

`A104588(A006530(A124833(n+2))²)`
-/

namespace A080404.P14909315701274446165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104588 (A006530 (A124833 (n + 2)).toNat ^ 2).toNat

end

end A080404.P14909315701274446165

/-! ## A080404.P8440590255274004849

`A329602(A006530(A124833(n+2))²)`
-/

namespace A080404.P8440590255274004849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329602 (A006530 (A124833 (n + 2)).toNat ^ 2).toNat

end

end A080404.P8440590255274004849

/-! ## A080404.P17478721638798959213

`∏{p}[record[A071364(n+2)], #]`
-/

namespace A080404.P17478721638798959213
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071364 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080404.P17478721638798959213

/-! ## A080404.P17799127522937879200

`A007947(A055932(2+n))`
-/

namespace A080404.P17799127522937879200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A055932 (2 + n)).toNat

end

end A080404.P17799127522937879200

/-! ## A080404.P8539096157233505661

`filter[A007947(n+2), A323509(#)]`
-/

namespace A080404.P8539096157233505661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323509 (f1 j).toNat = 1) n)

end

end A080404.P8539096157233505661

/-! ## A080404.P6429151543453259143

`A104588(A006530(A055932(n+2))²)`
-/

namespace A080404.P6429151543453259143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104588 (A006530 (A055932 (n + 2)).toNat ^ 2).toNat

end

end A080404.P6429151543453259143

/-! ## A080404.P4191353736495200843

`A329602(A006530(A055932(n+2))²)`
-/

namespace A080404.P4191353736495200843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329602 (A006530 (A055932 (n + 2)).toNat ^ 2).toNat

end

end A080404.P4191353736495200843

/-! ## A080404.P5706771336080641324

`filter[A007947(n+2), A322585(#)]`
-/

namespace A080404.P5706771336080641324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A080404.P5706771336080641324

/-! ## A080404.P15062152942046490423

`filter[A378202(n+2), A322585(#)]`
-/

namespace A080404.P15062152942046490423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378202 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A080404.P15062152942046490423

/-! ## A080404.P8356758265371383724

`filter[A378202(n+2), A323509(#)]`
-/

namespace A080404.P8356758265371383724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378202 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323509 (f1 j).toNat = 1) n)

end

end A080404.P8356758265371383724

/-! ## A080404.P5305240016664787573

`filter[A379325(n+2), A322585(#)]`
-/

namespace A080404.P5305240016664787573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379325 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A080404.P5305240016664787573

/-! ## A080404.P5884697138704176454

`filter[A379325(n+2), A323509(#)]`
-/

namespace A080404.P5884697138704176454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379325 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323509 (f1 j).toNat = 1) n)

end

end A080404.P5884697138704176454

/-! ## A080404.P6797741866538069745

`filter[A007947(n+2), A331168(#)]`
-/

namespace A080404.P6797741866538069745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331168 (f1 j).toNat = 1) n)

end

end A080404.P6797741866538069745

/-! ## A080404.P12598436044246371010

`filter[A007947(n+2), A331281(#)]`
-/

namespace A080404.P12598436044246371010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A331281 (f1 j).toNat = 1) n)

end

end A080404.P12598436044246371010

/-!
# A080405: Number of distinct primes dividing n-th Catalan number.

The programs for A080405, there is no canonical definition to state claims against.
-/

/-! ## A080405.P6481132343015723100

`A081389(1+abs(n-1))+A081388(A028310(n))`
-/

namespace A080405.P6481132343015723100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081389 (1 + |(n : ℤ) - 1|).toNat + A081388 (A028310 n).toNat

end

end A080405.P6481132343015723100

/-! ## A080405.P7142500136920470886

`A081389(A028310(n))+A081388(A000007(n)+n)`
-/

namespace A080405.P7142500136920470886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081389 (A028310 n).toNat + A081388 (A000007 n + (n : ℤ)).toNat

end

end A080405.P7142500136920470886

/-! ## A080405.P13705143596815480750

`A081389(A065033(2*n))+A081388(A065033(2*n))`
-/

namespace A080405.P13705143596815480750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081389 (A065033 (2 * n)).toNat + A081388 (A065033 (2 * n)).toNat

end

end A080405.P13705143596815480750

/-! ## A080405.P8169341946562131480

`A081389(A000007(n)+n)+A081388(A000007(n)+n)`
-/

namespace A080405.P8169341946562131480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081389 (A000007 n + (n : ℤ)).toNat + A081388 (A000007 n + (n : ℤ)).toNat

end

end A080405.P8169341946562131480

/-! ## A080405.P7756537169264743909

`∑[and(A010059(n+1), A236829(2*(n+3)))]`
-/

namespace A080405.P7756537169264743909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010059 (n + 1)) (A236829 (2 * (n + 3)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080405.P7756537169264743909

/-!
# A080410: Boustrophedon transform of the continued fraction of the Euler-Mascheroni constant, gamma (A001620).

The programs for A080410, there is no canonical definition to state claims against.
-/

/-! ## A080410.P17190880488972722597

`A081399(A051296(n))+n`
-/

namespace A080410.P17190880488972722597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081399 (A051296 n).toNat + (n : ℤ)

end

end A080410.P17190880488972722597

/-! ## A080410.P15054650091921240901

`A056654(A209865(n))+A014138(n)`
-/

namespace A080410.P15054650091921240901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056654 (A209865 n).toNat + A014138 n

end

end A080410.P15054650091921240901

/-!
# A080412: Exchange rightmost two binary digits of n > 1; a(0)=0, a(1)=2.

The programs for A080412, the canonical program `A080412.P2468231339628318467` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080412 has offset 0).

The definition of A080412 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080412.P2468231339628318467

`a(n-4)+4` with `a(0)=0, a(1)=2, a(2)=1, a(3)=3`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080412

/-- `a(n-4)+4` -/
def P2468231339628318467.Spec : Prop :=
  ∀ n, (P2468231339628318467.a n : ℤ) = A080412 n

theorem P2468231339628318467.correct : P2468231339628318467.Spec := by
  intro n
  simp only [A080412]

end A080412

/-! ## A080412.P15833987388222703250

`ogf((2x-x^2+2x^3+x^4)/(1-x-x^4+x^5))`
-/

namespace A080412.P15833987388222703250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1, 2, 1] [1, -1, 0, 0, -1, 1] n

end

end A080412.P15833987388222703250

namespace A080412

/-- `ogf((2x-x^2+2x^3+x^4)/(1-x-x^4+x^5))` -/
def P15833987388222703250.Spec : Prop :=
  ∀ n, P15833987388222703250.a n = A080412 n

/-- Found by the tactic `generating_function`. -/
theorem P15833987388222703250.correct : P15833987388222703250.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080412, Nat.add_sub_cancel, A080412.P15833987388222703250.a, A080412.P2468231339628318467.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080412

/-! ## A080412.P9587735921330351731

`4*floor(n/4)+a(n%4)` with `a(0)=0, a(1)=2, a(2)=1, a(3)=3`
-/

namespace A080412.P9587735921330351731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1, 3] fun n a =>
  4 * ⌊(n : ℚ) / 4⌋ + a (n % 4)

end

end A080412.P9587735921330351731

namespace A080412

/-- `4*floor(n/4)+a(n%4)` -/
def P9587735921330351731.Spec : Prop :=
  ∀ n, P9587735921330351731.a n = A080412 n

end A080412

/-! ## A080412.P10016786308570926455

`(2*n-(-1)^n+(-1)^(n*(n-1)/2))/2`
-/

namespace A080412.P10016786308570926455
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((2 * n : ℤ) - (-1) ^ n : ℝ) + (-1 : ℝ) ^ (((n : ℤ) * ((n : ℤ) - 1) : ℚ) / 2 : ℝ)) / 2

end

end A080412.P10016786308570926455

namespace A080412

/-- `(2*n-(-1)^n+(-1)^(n*(n-1)/2))/2` -/
def P10016786308570926455.Spec : Prop :=
  ∀ n, P10016786308570926455.a n = (A080412 n : ℝ)

end A080412

/-! ## A080412.P6512368117000437447

`xor(3*∑[n]%2, n)`
-/

namespace A080412.P6512368117000437447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (3 * ((∑ j ∈ Finset.range (n + 1), f1 j) % 2)) n

end

end A080412.P6512368117000437447

namespace A080412

/-- `xor(3*∑[n]%2, n)` -/
def P6512368117000437447.Spec : Prop :=
  ∀ n, (P6512368117000437447.a n : ℤ) = A080412 n

end A080412

/-! ## A080412.P8831742198463916508

`xor(n, 3*and(1, ∑[n]))`
-/

namespace A080412.P8831742198463916508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (3 * Nat.land 1 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A080412.P8831742198463916508

namespace A080412

/-- `xor(n, 3*and(1, ∑[n]))` -/
def P8831742198463916508.Spec : Prop :=
  ∀ n, (P8831742198463916508.a n : ℤ) = A080412 n

end A080412

/-! ## A080412.P7744994024620354981

`xor(2, xor(n, gcd(2, ∑[n])))`
-/

namespace A080412.P7744994024620354981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (Nat.xor n (Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f1 j)))

end

end A080412.P7744994024620354981

namespace A080412

/-- `xor(2, xor(n, gcd(2, ∑[n])))` -/
def P7744994024620354981.Spec : Prop :=
  ∀ n, (P7744994024620354981.a n : ℤ) = A080412 n

end A080412

/-! ## A080412.P7428172442224238188

`xor(and(2, -n)!, xor(1, n))`
-/

namespace A080412.P7428172442224238188
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (Nat.factorial (Int.land 2 (-(n : ℤ))).toNat) (Nat.xor 1 n)

end

end A080412.P7428172442224238188

namespace A080412

/-- `xor(and(2, -n)!, xor(1, n))` -/
def P7428172442224238188.Spec : Prop :=
  ∀ n, (P7428172442224238188.a n : ℤ) = A080412 n

end A080412

/-! ## A080412.P14669010207006039806

`round(sin(2*n%4)+n)`
-/

namespace A080412.P14669010207006039806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin ((2 * (n % 4) : ℕ) : ℝ) + (n : ℝ))

end

end A080412.P14669010207006039806

namespace A080412

/-- `round(sin(2*n%4)+n)` -/
def P14669010207006039806.Spec : Prop :=
  ∀ n, P14669010207006039806.a n = A080412 n

end A080412

/-! ## A080412.P711953847973811033

`floor(xor(3, 3*n+1)/3)`
-/

namespace A080412.P711953847973811033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 3 (3 * n + 1) : ℚ) / 3⌋

end

end A080412.P711953847973811033

namespace A080412

/-- `floor(xor(3, 3*n+1)/3)` -/
def P711953847973811033.Spec : Prop :=
  ∀ n, P711953847973811033.a n = A080412 n

end A080412

/-! ## A080412.P17438081695264303868

`∑[3-gcd(4, n+2)]-1`
-/

namespace A080412.P17438081695264303868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (Nat.gcd 4 (n + 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A080412.P17438081695264303868

namespace A080412

/-- `∑[3-gcd(4, n+2)]-1` -/
def P17438081695264303868.Spec : Prop :=
  ∀ n, P17438081695264303868.a n = A080412 n

end A080412

/-! ## A080412.P15696846762181428230

`or(1, n+1)-and(2, n)!`
-/

namespace A080412.P15696846762181428230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (n + 1) : ℤ) - (Nat.factorial (Nat.land 2 n) : ℤ)

end

end A080412.P15696846762181428230

namespace A080412

/-- `or(1, n+1)-and(2, n)!` -/
def P15696846762181428230.Spec : Prop :=
  ∀ n, P15696846762181428230.a n = A080412 n

end A080412

/-! ## A080412.P13533389422538604252

`xor(n+1, and(1, ∑[n]))-1`
-/

namespace A080412.P13533389422538604252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor (n + 1) (Nat.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)) : ℤ) - 1

end

end A080412.P13533389422538604252

namespace A080412

/-- `xor(n+1, and(1, ∑[n]))-1` -/
def P13533389422538604252.Spec : Prop :=
  ∀ n, P13533389422538604252.a n = A080412 n

end A080412

/-! ## A080412.P6198936356466704440

`Δ[or(∑[n-1], char[2*n])]`
-/

namespace A080412.P6198936356466704440
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (∑ j ∈ Finset.range (n + 1), f2 j) ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080412.P6198936356466704440

namespace A080412

/-- `Δ[or(∑[n-1], char[2*n])]` -/
def P6198936356466704440.Spec : Prop :=
  ∀ n, P6198936356466704440.a n = A080412 n

end A080412

/-! ## A080412.P9896885324232499802

`2-xor(1, -a(n-2))` with `a(0)=0, a(1)=2`
-/

namespace A080412.P9896885324232499802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  2 - Int.xor 1 (-a (n - 2))

end

end A080412.P9896885324232499802

namespace A080412

/-- `2-xor(1, -a(n-2))` -/
def P9896885324232499802.Spec : Prop :=
  ∀ n, P9896885324232499802.a n = A080412 n

end A080412

/-! ## A080412.P1265459957340988496

`round(sqrt((n+2)%4)+n-1)`
-/

namespace A080412.P1265459957340988496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (((n + 2) % 4 : ℕ) : ℝ) + ((n : ℤ) - 1 : ℝ))

end

end A080412.P1265459957340988496

namespace A080412

/-- `round(sqrt((n+2)%4)+n-1)` -/
def P1265459957340988496.Spec : Prop :=
  ∀ n, P1265459957340988496.a n = A080412 n

end A080412

/-! ## A080412.P191310683401417449

`∑[floor(a(n-4))]` with `a(0)=0, a(1)=2, a(2)=-1, a(3)=2, a(4)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A080412.P191310683401417449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, -1, 2, 1] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080412.P191310683401417449

namespace A080412

/-- `∑[floor(a(n-4))]` -/
def P191310683401417449.Spec : Prop :=
  ∀ n, P191310683401417449.a n = A080412 n

/-- Found by the tactic `keepers_merged`. -/
theorem P191310683401417449.correct : P191310683401417449.Spec := by
  sequence_tactic Tactics.keepers_merged [A080412] [A080412.P191310683401417449.f1, A080412.P191310683401417449.a, A080412.P2468231339628318467.a] []

end A080412

/-! ## A080412.P2572833804803564471

`ceil(and(3, n+2)/2+n-1)`
-/

namespace A080412.P2572833804803564471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.land 3 (n + 2) : ℚ) / 2 + ((n : ℤ) - 1 : ℚ)⌉

end

end A080412.P2572833804803564471

namespace A080412

/-- `ceil(and(3, n+2)/2+n-1)` -/
def P2572833804803564471.Spec : Prop :=
  ∀ n, P2572833804803564471.a n = A080412 n

end A080412

/-! ## A080412.P7544349005087325767

`round(and(3, n+2)/2+n-1)`
-/

namespace A080412.P7544349005087325767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.land 3 (n + 2) : ℚ) / 2 + ((n : ℤ) - 1 : ℚ))

end

end A080412.P7544349005087325767

namespace A080412

/-- `round(and(3, n+2)/2+n-1)` -/
def P7544349005087325767.Spec : Prop :=
  ∀ n, P7544349005087325767.a n = A080412 n

end A080412

/-! ## A080412.P12306197928547075224

`n+1-∑{e}[or(n+2, -4), #]`
-/

namespace A080412.P12306197928547075224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n + 2 : ℤ) (-4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ)

end

end A080412.P12306197928547075224

namespace A080412

/-- `n+1-∑{e}[or(n+2, -4), #]` -/
def P12306197928547075224.Spec : Prop :=
  ∀ n, P12306197928547075224.a n = A080412 n

end A080412

/-!
# A080413: Take the rightmost three binary digits of n (for n<4 padded with leading zeros) and rotate left 1 digit.

The programs for A080413, the canonical program `A080413.P1242221825154927635` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080413 has offset 0).

The definition of A080413 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080413.P11552816245596404967

`8*floor(n/8)+a(n%8)` with `a(0)=0, a(1)=2, a(2)=4, a(3)=6, a(4)=1, a(5)=3, a(6)=5, a(7)=7`
-/

namespace A080413.P11552816245596404967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4, 6, 1, 3, 5, 7] fun n a =>
  8 * ⌊(n : ℚ) / 8⌋ + a (n % 8)

end

end A080413.P11552816245596404967

namespace A080413

/-- `8*floor(n/8)+a(n%8)` -/
def P11552816245596404967.Spec : Prop :=
  ∀ n, P11552816245596404967.a n = A080413 n

end A080413

/-! ## A080413.P11824890748146901241

`ogf((2x+2x^2+2x^3-5x^4+2x^5+2x^6+2x^7+x^8)/(1-x-x^8+x^9))`
-/

namespace A080413.P11824890748146901241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2, 2, -5, 2, 2, 2, 1] [1, -1, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A080413.P11824890748146901241

namespace A080413

/-- `ogf((2x+2x^2+2x^3-5x^4+2x^5+2x^6+2x^7+x^8)/(1-x-x^8+x^9))` -/
def P11824890748146901241.Spec : Prop :=
  ∀ n, P11824890748146901241.a n = A080413 n

/-- Found by the tactic `generating_function`. -/
theorem P11824890748146901241.correct : P11824890748146901241.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080413, Nat.add_sub_cancel, A080413.P11824890748146901241.a, A080413.P1242221825154927635.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 8 = m + 1 by omega, show m + 1 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 8 = m + 1 by omega, show m + 1 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080413

/-! ## A080413.P1242221825154927635

`a(n-1)+a(n-8)-a(n-9)` with `a(0)=0, a(1)=2, a(2)=4, a(3)=6, a(4)=1, a(5)=3, a(6)=5, a(7)=7, a(8)=8`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080413

/-- `a(n-1)+a(n-8)-a(n-9)` -/
def P1242221825154927635.Spec : Prop :=
  ∀ n, P1242221825154927635.a n = A080413 n

theorem P1242221825154927635.correct : P1242221825154927635.Spec := by
  intro n
  simp only [A080413]

end A080413

/-! ## A080413.P15433993419386721584

`A080414(A080414(n))`
-/

namespace A080413.P15433993419386721584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080414 (A080414 n).toNat

end

end A080413.P15433993419386721584

namespace A080413

/-- `A080414(A080414(n))` -/
def P15433993419386721584.Spec : Prop :=
  ∀ n, P15433993419386721584.a n = A080413 n

end A080413

/-! ## A080413.P11343357187431886718

`2*n+6*floor(n/8)-7*floor(n/4)`
-/

namespace A080413.P11343357187431886718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + 6 * ⌊(n : ℚ) / 8⌋ - 7 * ⌊(n : ℚ) / 4⌋

end

end A080413.P11343357187431886718

namespace A080413

/-- `2*n+6*floor(n/8)-7*floor(n/4)` -/
def P11343357187431886718.Spec : Prop :=
  ∀ n, P11343357187431886718.a n = A080413 n

end A080413

/-! ## A080413.P12338187513089195569

`fo[A080414(n)]`
-/

namespace A080413.P12338187513089195569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080414 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A080413.P12338187513089195569

namespace A080413

/-- `fo[A080414(n)]` -/
def P12338187513089195569.Spec : Prop :=
  ∀ n, (P12338187513089195569.a n : ℤ) = A080413 n

end A080413

/-! ## A080413.P14379590405548298775

`abs(1-A271833(n))`
-/

namespace A080413.P14379590405548298775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A271833 n|

end

end A080413.P14379590405548298775

namespace A080413

/-- `abs(1-A271833(n))` -/
def P14379590405548298775.Spec : Prop :=
  ∀ n, P14379590405548298775.a n = A080413 n

end A080413

/-! ## A080413.P122657392307435810

`∑{d}[1-A271833(n), A000010(#)]`
-/

namespace A080413.P122657392307435810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A271833 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A080413.P122657392307435810

namespace A080413

/-- `∑{d}[1-A271833(n), A000010(#)]` -/
def P122657392307435810.Spec : Prop :=
  ∀ n, P122657392307435810.a n = A080413 n

end A080413

/-! ## A080413.P6272760083215868045

`A023443(A271833(n))`
-/

namespace A080413.P6272760083215868045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A271833 n).toNat

end

end A080413.P6272760083215868045

namespace A080413

/-- `A023443(A271833(n))` -/
def P6272760083215868045.Spec : Prop :=
  ∀ n, P6272760083215868045.a n = A080413 n

end A080413

/-! ## A080413.P3406260252365816215

`A023444(A271833(n)+1)`
-/

namespace A080413.P3406260252365816215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A271833 n + 1).toNat

end

end A080413.P3406260252365816215

namespace A080413

/-- `A023444(A271833(n)+1)` -/
def P3406260252365816215.Spec : Prop :=
  ∀ n, P3406260252365816215.a n = A080413 n

end A080413

/-! ## A080413.P15189714580865354079

`A140106(2*A271833(n))`
-/

namespace A080413.P15189714580865354079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (2 * A271833 n).toNat

end

end A080413.P15189714580865354079

namespace A080413

/-- `A140106(2*A271833(n))` -/
def P15189714580865354079.Spec : Prop :=
  ∀ n, P15189714580865354079.a n = A080413 n

end A080413

/-!
# A080414: Take the rightmost three binary digits of n (for n<4 padded with leading zeros) and rotate right 1 digit.

The programs for A080414, the canonical program `A080414.P17256981882921977435` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080414 has offset 0).

The definition of A080414 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080414.P12968166839524435873

`8*floor(n/8)+a(n%8)` with `a(0)=0, a(1)=4, a(2)=1, a(3)=5, a(4)=2, a(5)=6, a(6)=3, a(7)=7`
-/

namespace A080414.P12968166839524435873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4, 1, 5, 2, 6, 3, 7] fun n a =>
  8 * ⌊(n : ℚ) / 8⌋ + a (n % 8)

end

end A080414.P12968166839524435873

namespace A080414

/-- `8*floor(n/8)+a(n%8)` -/
def P12968166839524435873.Spec : Prop :=
  ∀ n, P12968166839524435873.a n = A080414 n

end A080414

/-! ## A080414.P5451870358842680215

`ogf((4x-3x^2+4x^3-3x^4+4x^5-3x^6+4x^7+x^8)/(1-x-x^8+x^9))`
-/

namespace A080414.P5451870358842680215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -3, 4, -3, 4, -3, 4, 1] [1, -1, 0, 0, 0, 0, 0, 0, -1, 1] n

end

end A080414.P5451870358842680215

namespace A080414

/-- `ogf((4x-3x^2+4x^3-3x^4+4x^5-3x^6+4x^7+x^8)/(1-x-x^8+x^9))` -/
def P5451870358842680215.Spec : Prop :=
  ∀ n, P5451870358842680215.a n = A080414 n

/-- Found by the tactic `generating_function`. -/
theorem P5451870358842680215.correct : P5451870358842680215.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080414, Nat.add_sub_cancel, A080414.P5451870358842680215.a, A080414.P17256981882921977435.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 8 = m + 1 by omega, show m + 1 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 8 = m + 1 by omega, show m + 1 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080414

/-! ## A080414.P17256981882921977435

`a(n-1)+a(n-8)-a(n-9)` with `a(0)=0, a(1)=4, a(2)=1, a(3)=5, a(4)=2, a(5)=6, a(6)=3, a(7)=7, a(8)=8`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080414

/-- `a(n-1)+a(n-8)-a(n-9)` -/
def P17256981882921977435.Spec : Prop :=
  ∀ n, P17256981882921977435.a n = A080414 n

theorem P17256981882921977435.correct : P17256981882921977435.Spec := by
  intro n
  simp only [A080414]

end A080414

/-! ## A080414.P7205202979816618064

`A080413(A080413(n))`
-/

namespace A080414.P7205202979816618064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080413 (A080413 n).toNat

end

end A080414.P7205202979816618064

namespace A080414

/-- `A080413(A080413(n))` -/
def P7205202979816618064.Spec : Prop :=
  ∀ n, P7205202979816618064.a n = A080414 n

end A080414

/-! ## A080414.P4196681335874169120

`a(n-2)+gcd(5, (a(n-2)+1)%4)` with `a(0)=0, a(1)=4`
-/

namespace A080414.P4196681335874169120
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 4] fun n a =>
  a (n - 2) + Nat.gcd 5 ((a (n - 2) + 1) % 4)

end

end A080414.P4196681335874169120

namespace A080414

/-- `a(n-2)+gcd(5, (a(n-2)+1)%4)` -/
def P4196681335874169120.Spec : Prop :=
  ∀ n, (P4196681335874169120.a n : ℤ) = A080414 n

end A080414

/-! ## A080414.P13146039825177133500

`fo[A080413(n)]`
-/

namespace A080414.P13146039825177133500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080413 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A080414.P13146039825177133500

namespace A080414

/-- `fo[A080413(n)]` -/
def P13146039825177133500.Spec : Prop :=
  ∀ n, (P13146039825177133500.a n : ℤ) = A080414 n

end A080414

/-! ## A080414.P8141873590088678654

`fo[A271833(n)-1]`
-/

namespace A080414.P8141873590088678654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271833 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A080414.P8141873590088678654

namespace A080414

/-- `fo[A271833(n)-1]` -/
def P8141873590088678654.Spec : Prop :=
  ∀ n, (P8141873590088678654.a n : ℤ) = A080414 n

end A080414

/-! ## A080414.P16497922468101391995

`(A176593(n+1)-(n+1))%4+n`
-/

namespace A080414.P16497922468101391995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A176593 (n + 1) - (n + 1 : ℤ)) 4 + (n : ℤ)

end

end A080414.P16497922468101391995

namespace A080414

/-- `(A176593(n+1)-(n+1))%4+n` -/
def P16497922468101391995.Spec : Prop :=
  ∀ n, P16497922468101391995.a n = A080414 n

end A080414

/-! ## A080414.P3405939931959279961

`A271833(A271833(n)-1)-1`
-/

namespace A080414.P3405939931959279961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271833 (A271833 n - 1).toNat - 1

end

end A080414.P3405939931959279961

namespace A080414

/-- `A271833(A271833(n)-1)-1` -/
def P3405939931959279961.Spec : Prop :=
  ∀ n, P3405939931959279961.a n = A080414 n

end A080414

/-! ## A080414.P17460653258979388366

`A014681(xor(∑[n]%4, A014681(n)))`
-/

namespace A080414.P17460653258979388366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (Int.xor (((∑ j ∈ Finset.range (n + 1), f1 j) % 4 : ℕ) : ℤ) (A014681 n)).toNat

end

end A080414.P17460653258979388366

namespace A080414

/-- `A014681(xor(∑[n]%4, A014681(n)))` -/
def P17460653258979388366.Spec : Prop :=
  ∀ n, P17460653258979388366.a n = A080414 n

end A080414

/-! ## A080414.P5847041839686615393

`n-xor(n+1, A001057(n+1))%4`
-/

namespace A080414.P5847041839686615393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - Int.tmod (Int.xor (n + 1 : ℤ) (A001057 (n + 1))) 4

end

end A080414.P5847041839686615393

namespace A080414

/-- `n-xor(n+1, A001057(n+1))%4` -/
def P5847041839686615393.Spec : Prop :=
  ∀ n, P5847041839686615393.a n = A080414 n

end A080414

/-! ## A080414.P7298840653023503489

`A004526(A168203(n+1)-n%8)`
-/

namespace A080414.P7298840653023503489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A168203 (n + 1) - ((n % 8 : ℕ) : ℤ)).toNat

end

end A080414.P7298840653023503489

namespace A080414

/-- `A004526(A168203(n+1)-n%8)` -/
def P7298840653023503489.Spec : Prop :=
  ∀ n, P7298840653023503489.a n = A080414 n

end A080414

/-!
# A080415: a(n) is the number of distinct substrings in the initial string of length n of the repetition-resistant sequence A079101.

The programs for A080415, there is no canonical definition to state claims against.
-/

/-! ## A080415.P3765916570654316092

`∑[A334714(n+1)-A071028(A086362(n))]`
-/

namespace A080415.P3765916570654316092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334714 (n + 1) - A071028 (A086362 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080415.P3765916570654316092

/-! ## A080415.P10652950833409879257

`∑[A032358(A266248(n)+3)]`
-/

namespace A080415.P10652950833409879257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032358 (A266248 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080415.P10652950833409879257

/-! ## A080415.P6867496665307216894

`∑[A081604(record[A283403(n)])]`
-/

namespace A080415.P6867496665307216894
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283403 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080415.P6867496665307216894

/-! ## A080415.P10477843483996375790

`∑[A245760(∑[A347307(n+2)])]`
-/

namespace A080415.P10477843483996375790
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347307 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245760 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080415.P10477843483996375790

/-! ## A080415.P8675638567575241832

`row(A070735(n+1)-A213017(n+2))`
-/

namespace A080415.P8675638567575241832
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A070735 (n + 1) - A213017 (n + 2)).toNat

end

end A080415.P8675638567575241832

/-!
# A080416: Stirling-like number triangle defined by paired decomposition of C(n+3,3) = A000292.

The programs for A080416, there is no canonical definition to state claims against.
-/

/-! ## A080416.P13771535681409642486

`A401834(A080248(n))`
-/

namespace A080416.P13771535681409642486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401834 (A080248 n).toNat

end

end A080416.P13771535681409642486

/-! ## A080416.P6644539625176591150

`A170893(A111577(n+1))`
-/

namespace A080416.P6644539625176591150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170893 (A111577 (n + 1)).toNat

end

end A080416.P6644539625176591150

/-! ## A080416.P3459939741979531400

`A116669(A208660(n+1))`
-/

namespace A080416.P3459939741979531400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116669 (A208660 (n + 1)).toNat

end

end A080416.P3459939741979531400

/-! ## A080416.P796799653290008484

`A327333(A049290(n+1))`
-/

namespace A080416.P796799653290008484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327333 (A049290 (n + 1)).toNat

end

end A080416.P796799653290008484

/-! ## A080416.P2286146432823176077

`A078942(A369288(n+1))`
-/

namespace A080416.P2286146432823176077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078942 (A369288 (n + 1)).toNat

end

end A080416.P2286146432823176077

/-!
# A080417: Signed Stirling numbers of the second kind.

The programs for A080417, the canonical program `A080417.P14425943874785915891` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080417 has offset 1).

The definition of A080417 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4027 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080417.P14425943874785915891

`col(1+n)*T(n-1,k)-T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080417

/-- `col(1+n)*T(n-1,k)-T(n-1,k-1)` -/
def P14425943874785915891.Spec : Prop :=
  ∀ n, P14425943874785915891.a n = A080417 (n + 1)

theorem P14425943874785915891.correct : P14425943874785915891.Spec := by
  intro n
  simp only [A080417, Nat.add_sub_cancel]

end A080417

/-! ## A080417.P15519823156200547842

`col(n)*T(n-1,k)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1`
-/

namespace A080417.P15519823156200547842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) * SequenceMachineLib.triUp a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A080417.P15519823156200547842

namespace A080417

/-- `col(n)*T(n-1,k)-(T(n-1,k-1)-T(n-1,k))` -/
def P15519823156200547842.Spec : Prop :=
  ∀ n, P15519823156200547842.a n = A080417 (n + 1)

end A080417

/-! ## A080417.P1104407487921532906

`(n-C(∑[char[∑[n]]], 2)+1)*T(n-1,k)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A080417.P1104407487921532906
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + 1) * SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n

end

end A080417.P1104407487921532906

namespace A080417

/-- `(n-C(∑[char[∑[n]]], 2)+1)*T(n-1,k)-T(n-1,k-1)` -/
def P1104407487921532906.Spec : Prop :=
  ∀ n, P1104407487921532906.a n = A080417 (n + 1)

end A080417

/-! ## A080417.P15342718499692251525

`A002260(n+1)*T(n-1,k)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A080417.P15342718499692251525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002260 (n + 1) * SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n

end

end A080417.P15342718499692251525

namespace A080417

/-- `A002260(n+1)*T(n-1,k)-T(n-1,k-1)` -/
def P15342718499692251525.Spec : Prop :=
  ∀ n, P15342718499692251525.a n = A080417 (n + 1)

end A080417

/-! ## A080417.P18094195689729640264

`(1+A002262(n))*T(n-1,k)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A080417.P18094195689729640264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 + A002262 n) * SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n

end

end A080417.P18094195689729640264

namespace A080417

/-- `(1+A002262(n))*T(n-1,k)-T(n-1,k-1)` -/
def P18094195689729640264.Spec : Prop :=
  ∀ n, P18094195689729640264.a n = A080417 (n + 1)

end A080417

/-! ## A080417.P7111099084660334943

`A163626(n)/(n-C(∑[char[∑[n]]], 2))!`
-/

namespace A080417.P7111099084660334943
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163626 n : ℚ) / (Nat.factorial ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ)).toNat : ℚ)

end

end A080417.P7111099084660334943

namespace A080417

/-- `A163626(n)/(n-C(∑[char[∑[n]]], 2))!` -/
def P7111099084660334943.Spec : Prop :=
  ∀ n, P7111099084660334943.a n = (A080417 (n + 1) : ℚ)

end A080417

/-! ## A080417.P2068209211355723522

`A163626(n)/A233543(n)`
-/

namespace A080417.P2068209211355723522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163626 n : ℚ) / (A233543 n : ℚ)

end

end A080417.P2068209211355723522

namespace A080417

/-- `A163626(n)/A233543(n)` -/
def P2068209211355723522.Spec : Prop :=
  ∀ n, P2068209211355723522.a n = (A080417 (n + 1) : ℚ)

end A080417

/-! ## A080417.P18273182789940103711

`A163626(n)/A002262(n)!`
-/

namespace A080417.P18273182789940103711
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163626 n : ℚ) / (Nat.factorial (A002262 n).toNat : ℚ)

end

end A080417.P18273182789940103711

namespace A080417

/-- `A163626(n)/A002262(n)!` -/
def P18273182789940103711.Spec : Prop :=
  ∀ n, P18273182789940103711.a n = (A080417 (n + 1) : ℚ)

end A080417

/-! ## A080417.P1421039362056667441

`A163626(n)/A144328(n+1)!`
-/

namespace A080417.P1421039362056667441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163626 n : ℚ) / (Nat.factorial (A144328 (n + 1)).toNat : ℚ)

end

end A080417.P1421039362056667441

namespace A080417

/-- `A163626(n)/A144328(n+1)!` -/
def P1421039362056667441.Spec : Prop :=
  ∀ n, P1421039362056667441.a n = (A080417 (n + 1) : ℚ)

end A080417

/-! ## A080417.P12729840123353511495

`A007318(n)/A008279(n)*A163626(n)`
-/

namespace A080417.P12729840123353511495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℚ) / (A008279 n : ℚ) * (A163626 n : ℚ)

end

end A080417.P12729840123353511495

namespace A080417

/-- `A007318(n)/A008279(n)*A163626(n)` -/
def P12729840123353511495.Spec : Prop :=
  ∀ n, P12729840123353511495.a n = (A080417 (n + 1) : ℚ)

end A080417

/-! ## A080417.P11777551581428492684

`A008277(n+1)*A163626(n)/abs(A163626(n))`
-/

namespace A080417.P11777551581428492684
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008277 (n + 1) * A163626 n : ℚ) / (|A163626 n| : ℚ)

end

end A080417.P11777551581428492684

namespace A080417

/-- `A008277(n+1)*A163626(n)/abs(A163626(n))` -/
def P11777551581428492684.Spec : Prop :=
  ∀ n, P11777551581428492684.a n = (A080417 (n + 1) : ℚ)

end A080417

/-! ## A080417.P13612536284628342636

`A008277(n+1)*A008836(A059268(n))`
-/

namespace A080417.P13612536284628342636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) * A008836 (A059268 n).toNat

end

end A080417.P13612536284628342636

namespace A080417

/-- `A008277(n+1)*A008836(A059268(n))` -/
def P13612536284628342636.Spec : Prop :=
  ∀ n, P13612536284628342636.a n = A080417 (n + 1)

end A080417

/-!
# A080418: Generalized Pascal triangle.

The programs for A080418, the canonical program `A080418.P2070778107889241742` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080418 has offset 1).

The definition of A080418 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080418.P5073746611913725247

`abs(C(round(sqrt(2*n)), C(comp[∑[n]]-n, 2)-n)+and(2, comp[∑[n]]+n)-1)`
-/

namespace A080418.P5073746611913725247
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ)).toNat : ℤ) + ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n + n) : ℤ) - 1)|

end

end A080418.P5073746611913725247

namespace A080418

/-- `abs(C(round(sqrt(2*n)), C(comp[∑[n]]-n, 2)-n)+and(2, comp[∑[n]]+n)-1)` -/
def P5073746611913725247.Spec : Prop :=
  ∀ n, P5073746611913725247.a n = A080418 (n + 1)

end A080418

/-! ## A080418.P17277697712655664912

`A029656(1+n)-T(n-1,k)` with `a(0)=1`
-/

namespace A080418.P17277697712655664912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029656 (1 + n) - SequenceMachineLib.triUp a n

end

end A080418.P17277697712655664912

namespace A080418

/-- `A029656(1+n)-T(n-1,k)` -/
def P17277697712655664912.Spec : Prop :=
  ∀ n, P17277697712655664912.a n = A080418 (n + 1)

end A080418

/-! ## A080418.P2070778107889241742

`abs(A325191(n)+A097807(n))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A080418

/-- `abs(A325191(n)+A097807(n))` -/
def P2070778107889241742.Spec : Prop :=
  ∀ n, P2070778107889241742.a n = A080418 (n + 1)

theorem P2070778107889241742.correct : P2070778107889241742.Spec := by
  intro n
  simp only [A080418, Nat.add_sub_cancel]

end A080418

/-! ## A080418.P6790591020934257124

`A074909(n)+A056594(A185782(n+1))`
-/

namespace A080418.P6790591020934257124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n + A056594 (A185782 (n + 1)).toNat

end

end A080418.P6790591020934257124

namespace A080418

/-- `A074909(n)+A056594(A185782(n+1))` -/
def P6790591020934257124.Spec : Prop :=
  ∀ n, P6790591020934257124.a n = A080418 (n + 1)

end A080418

/-! ## A080418.P15381782226170476056

`A325191(n)+A033999(A275731(n))`
-/

namespace A080418.P15381782226170476056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325191 n + A033999 (A275731 n).toNat

end

end A080418.P15381782226170476056

namespace A080418

/-- `A325191(n)+A033999(A275731(n))` -/
def P15381782226170476056.Spec : Prop :=
  ∀ n, P15381782226170476056.a n = A080418 (n + 1)

end A080418

/-! ## A080418.P3169951981064555900

`A325191(n)+A125131(A057728(n+1))`
-/

namespace A080418.P3169951981064555900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325191 n + A125131 (A057728 (n + 1)).toNat

end

end A080418.P3169951981064555900

namespace A080418

/-- `A325191(n)+A125131(A057728(n+1))` -/
def P3169951981064555900.Spec : Prop :=
  ∀ n, P3169951981064555900.a n = A080418 (n + 1)

end A080418

/-! ## A080418.P4145212057206058422

`A074909(n)+A056594(A266213(n))`
-/

namespace A080418.P4145212057206058422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n + A056594 (A266213 n).toNat

end

end A080418.P4145212057206058422

namespace A080418

/-- `A074909(n)+A056594(A266213(n))` -/
def P4145212057206058422.Spec : Prop :=
  ∀ n, P4145212057206058422.a n = A080418 (n + 1)

end A080418

/-! ## A080418.P12219736383661261666

`A085144(A089633(n))+A074909(n)`
-/

namespace A080418.P12219736383661261666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085144 (A089633 n).toNat + A074909 n

end

end A080418.P12219736383661261666

namespace A080418

/-- `A085144(A089633(n))+A074909(n)` -/
def P12219736383661261666.Spec : Prop :=
  ∀ n, P12219736383661261666.a n = A080418 (n + 1)

end A080418

/-! ## A080418.P2027668877128693027

`A074909(n)-A056594(A035607(n))`
-/

namespace A080418.P2027668877128693027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074909 n - A056594 (A035607 n).toNat

end

end A080418.P2027668877128693027

namespace A080418

/-- `A074909(n)-A056594(A035607(n))` -/
def P2027668877128693027.Spec : Prop :=
  ∀ n, P2027668877128693027.a n = A080418 (n + 1)

end A080418

/-! ## A080418.P13764400693903249168

`abs(A057077(A035607(n))-A325191(n))`
-/

namespace A080418.P13764400693903249168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A057077 (A035607 n).toNat - A325191 n|

end

end A080418.P13764400693903249168

namespace A080418

/-- `abs(A057077(A035607(n))-A325191(n))` -/
def P13764400693903249168.Spec : Prop :=
  ∀ n, P13764400693903249168.a n = A080418 (n + 1)

end A080418

/-!
# A080419: Triangle of generalized Chebyshev coefficients.

The programs for A080419, the canonical program `A080419.P10035802788885381002` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080419 has offset 1).

The definition of A080419 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6339 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080419.P1308696270933770023

`A136158(comp[∑[n]])`
-/

namespace A080419.P1308696270933770023
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136158 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A080419.P1308696270933770023

namespace A080419

/-- `A136158(comp[∑[n]])` -/
def P1308696270933770023.Spec : Prop :=
  ∀ n, P1308696270933770023.a n = A080419 (n + 1)

end A080419

/-! ## A080419.P14337379379899926344

`abs(A164948(comp[∑[n]]))`
-/

namespace A080419.P14337379379899926344
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A164948 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)|

end

end A080419.P14337379379899926344

namespace A080419

/-- `abs(A164948(comp[∑[n]]))` -/
def P14337379379899926344.Spec : Prop :=
  ∀ n, P14337379379899926344.a n = A080419 (n + 1)

end A080419

/-! ## A080419.P10492181755754173038

`A038763(∑[2*n]%(comp[∑[n]]+1)+1+n)`
-/

namespace A080419.P10492181755754173038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038763 ((∑ j ∈ Finset.range (n + 1), f1 j) % (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + 1) + 1 + n)

end

end A080419.P10492181755754173038

namespace A080419

/-- `A038763(∑[2*n]%(comp[∑[n]]+1)+1+n)` -/
def P10492181755754173038.Spec : Prop :=
  ∀ n, P10492181755754173038.a n = A080419 (n + 1)

end A080419

/-! ## A080419.P10035802788885381002

`A027465(n)+A027465(n+1)%A027466(n)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080419

/-- `A027465(n)+A027465(n+1)%A027466(n)` -/
def P10035802788885381002.Spec : Prop :=
  ∀ n, P10035802788885381002.a n = A080419 (n + 1)

theorem P10035802788885381002.correct : P10035802788885381002.Spec := by
  intro n
  simp only [A080419, Nat.add_sub_cancel]

end A080419

/-!
# A080420: a(n) = (n+1)*(n+6)*3^n/6.

The programs for A080420, the canonical program `A080420.P7331864155194613154` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080420 has offset 0).

The definition of A080420 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(n+6)*3^n/6` (program `A080420.P12827678168078768987`, by `A080420.P12827678168078768987.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080420.P13090411583820161297

`ogf((1-2x)/(1-9x+27x^2-27x^3))`
-/

namespace A080420.P13090411583820161297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -9, 27, -27] n

end

end A080420.P13090411583820161297

namespace A080420

/-- `ogf((1-2x)/(1-9x+27x^2-27x^3))` -/
def P13090411583820161297.Spec : Prop :=
  ∀ n, P13090411583820161297.a n = A080420 n

/-- Found by the tactic `generating_function`. -/
theorem P13090411583820161297.correct : P13090411583820161297.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080420, Nat.add_sub_cancel, A080420.P13090411583820161297.a, A080420.P7331864155194613154.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080420

/-! ## A080420.P7331864155194613154

`9*a(n-1)-27*a(n-2)+27*a(n-3)` with `a(0)=1, a(1)=7, a(2)=36`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080420

/-- `9*a(n-1)-27*a(n-2)+27*a(n-3)` -/
def P7331864155194613154.Spec : Prop :=
  ∀ n, P7331864155194613154.a n = A080420 n

theorem P7331864155194613154.correct : P7331864155194613154.Spec := by
  intro n
  simp only [A080420]

end A080420

/-! ## A080420.P12827678168078768987

`(n+1)*(n+6)*3^n/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A080420.P12827678168078768987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 6) * 3 ^ n : ℚ) / 6

end

end A080420.P12827678168078768987

namespace A080420

/-- `(n+1)*(n+6)*3^n/6` -/
def P12827678168078768987.Spec : Prop :=
  ∀ n, P12827678168078768987.a n = (A080420 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12827678168078768987.correct : P12827678168078768987.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A080420, Nat.add_sub_cancel, A080420.P12827678168078768987.a, A080420.P7331864155194613154.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A080420, Nat.add_sub_cancel, A080420.P12827678168078768987.a, A080420.P7331864155194613154.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A080420

/-! ## A080420.P14143699836246437066

`3*a(n-1)+(n+3)*3^(n-1)` with `a(0)=1`
-/

namespace A080420.P14143699836246437066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (n + 3 : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A080420.P14143699836246437066

namespace A080420

/-- `3*a(n-1)+(n+3)*3^(n-1)` -/
def P14143699836246437066.Spec : Prop :=
  ∀ n, P14143699836246437066.a n = (A080420 n : ℚ)

end A080420

/-! ## A080420.P13113232783550578385

`∑[A081278(n)]`
-/

namespace A080420.P13113232783550578385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080420.P13113232783550578385

namespace A080420

/-- `∑[A081278(n)]` -/
def P13113232783550578385.Spec : Prop :=
  ∀ n, P13113232783550578385.a n = A080420 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13113232783550578385.correct : P13113232783550578385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080420] [A080420.P13113232783550578385.f1, A080420.P13113232783550578385.a, A080420.P7331864155194613154.a] [A081278, A081278.P5433367363675961488.a]

end A080420

/-! ## A080420.P1571698914412389876

`∑{#}[n, C(n, #)*A136530(#)]`
-/

namespace A080420.P1571698914412389876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A136530 k

end

end A080420.P1571698914412389876

namespace A080420

/-- `∑{#}[n, C(n, #)*A136530(#)]` -/
def P1571698914412389876.Spec : Prop :=
  ∀ n, P1571698914412389876.a n = A080420 n

end A080420

/-! ## A080420.P9551200744524650991

`(n+1)/2*A038765(n+1)`
-/

namespace A080420.P9551200744524650991
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A038765 (n + 1) : ℚ)

end

end A080420.P9551200744524650991

namespace A080420

/-- `(n+1)/2*A038765(n+1)` -/
def P9551200744524650991.Spec : Prop :=
  ∀ n, P9551200744524650991.a n = (A080420 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9551200744524650991.correct : P9551200744524650991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080420] [A080420.P9551200744524650991.a, A080420.P7331864155194613154.a] [A038765, A038765.P10375169158108185938.a]

end A080420

/-! ## A080420.P12150786343242004874

`A382618(n+1)-3^(n+1)`
-/

namespace A080420.P12150786343242004874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382618 (n + 1) - (3 ^ (n + 1) : ℤ)

end

end A080420.P12150786343242004874

namespace A080420

/-- `A382618(n+1)-3^(n+1)` -/
def P12150786343242004874.Spec : Prop :=
  ∀ n, P12150786343242004874.a n = A080420 n

end A080420

/-! ## A080420.P4515306713149268069

`A036068(n)+lcm(n, n/3*3^n)`
-/

namespace A080420.P4515306713149268069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036068 n + (Int.lcm (n : ℤ) (SequenceMachineLib.roundAway ((n : ℚ) / 3 * (3 ^ n : ℚ))) : ℤ)

end

end A080420.P4515306713149268069

namespace A080420

/-- `A036068(n)+lcm(n, n/3*3^n)` -/
def P4515306713149268069.Spec : Prop :=
  ∀ n, P4515306713149268069.a n = A080420 n

end A080420

/-! ## A080420.P9473418362913706130

`a(n-1)+A081892(n)+a(n-1)` with `a(0)=1`
-/

namespace A080420.P9473418362913706130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A081892 n + a (n - 1))

end

end A080420.P9473418362913706130

namespace A080420

/-- `a(n-1)+A081892(n)+a(n-1)` -/
def P9473418362913706130.Spec : Prop :=
  ∀ n, P9473418362913706130.a n = A080420 n

end A080420

/-! ## A080420.P2627057980652042877

`A027471(n+1)+3^(n-1)*C(n+3, 2)`
-/

namespace A080420.P2627057980652042877
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027471 (n + 1) : ℚ) + (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (Nat.choose (n + 3) 2 : ℚ)

end

end A080420.P2627057980652042877

namespace A080420

/-- `A027471(n+1)+3^(n-1)*C(n+3, 2)` -/
def P2627057980652042877.Spec : Prop :=
  ∀ n, P2627057980652042877.a n = (A080420 n : ℚ)

end A080420

/-! ## A080420.P8214359953023750417

`A036068(n)+A027471(n+1)`
-/

namespace A080420.P8214359953023750417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036068 n + A027471 (n + 1)

end

end A080420.P8214359953023750417

namespace A080420

/-- `A036068(n)+A027471(n+1)` -/
def P8214359953023750417.Spec : Prop :=
  ∀ n, P8214359953023750417.a n = A080420 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8214359953023750417.correct : P8214359953023750417.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080420] [A080420.P8214359953023750417.a, A080420.P7331864155194613154.a] [A027471, A027471.P8490952223029099495.a, A036068, A036068.P896442951730299409.a]

end A080420

/-! ## A080420.P13662965992991316932

`2*A081278(n)-A081892(n)`
-/

namespace A080420.P13662965992991316932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081278 n - A081892 n

end

end A080420.P13662965992991316932

namespace A080420

/-- `2*A081278(n)-A081892(n)` -/
def P13662965992991316932.Spec : Prop :=
  ∀ n, P13662965992991316932.a n = A080420 n

end A080420

/-! ## A080420.P15947277296335790266

`A081892(n)+n*A038765(n)`
-/

namespace A080420.P15947277296335790266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081892 n + (n : ℤ) * A038765 n

end

end A080420.P15947277296335790266

namespace A080420

/-- `A081892(n)+n*A038765(n)` -/
def P15947277296335790266.Spec : Prop :=
  ∀ n, P15947277296335790266.a n = A080420 n

end A080420

/-! ## A080420.P2311084591691913573

`A081892(n+1)-A006234(n+4)`
-/

namespace A080420.P2311084591691913573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081892 (n + 1) - A006234 (n + 4)

end

end A080420.P2311084591691913573

namespace A080420

/-- `A081892(n+1)-A006234(n+4)` -/
def P2311084591691913573.Spec : Prop :=
  ∀ n, P2311084591691913573.a n = A080420 n

end A080420

/-! ## A080420.P8731132234080323576

`A081278(n+1)-A081892(n+1)`
-/

namespace A080420.P8731132234080323576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081278 (n + 1) - A081892 (n + 1)

end

end A080420.P8731132234080323576

namespace A080420

/-- `A081278(n+1)-A081892(n+1)` -/
def P8731132234080323576.Spec : Prop :=
  ∀ n, P8731132234080323576.a n = A080420 n

end A080420

/-! ## A080420.P15364448961562287073

`A027472(n+3)+A027471(n+1)-A069515(n+1)`
-/

namespace A080420.P15364448961562287073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027472 (n + 3) + A027471 (n + 1) - A069515 (n + 1)

end

end A080420.P15364448961562287073

namespace A080420

/-- `A027472(n+3)+A027471(n+1)-A069515(n+1)` -/
def P15364448961562287073.Spec : Prop :=
  ∀ n, P15364448961562287073.a n = A080420 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15364448961562287073.correct : P15364448961562287073.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080420] [A080420.P15364448961562287073.a, A080420.P7331864155194613154.a] [A027471, A027471.P8490952223029099495.a, A027472, A027472.P10528694330442229026.a, A069515, A069515.P13378998557004900445.a]

end A080420

/-! ## A080420.P4886997212332834863

`A383136(n+1)+A383136(n+1)-A027472(n+3)`
-/

namespace A080420.P4886997212332834863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383136 (n + 1) + (A383136 (n + 1) - A027472 (n + 3))

end

end A080420.P4886997212332834863

namespace A080420

/-- `A383136(n+1)+A383136(n+1)-A027472(n+3)` -/
def P4886997212332834863.Spec : Prop :=
  ∀ n, P4886997212332834863.a n = A080420 n

end A080420

/-! ## A080420.P9879786147499869297

`A116138(n+1)/2-A062189(n+1)`
-/

namespace A080420.P9879786147499869297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116138 (n + 1) : ℚ) / 2 - (A062189 (n + 1) : ℚ)

end

end A080420.P9879786147499869297

namespace A080420

/-- `A116138(n+1)/2-A062189(n+1)` -/
def P9879786147499869297.Spec : Prop :=
  ∀ n, P9879786147499869297.a n = (A080420 n : ℚ)

end A080420

/-! ## A080420.P7170539640265045415

`∑[A383137(n+1)/(n+1)]`
-/

namespace A080420.P7170539640265045415
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A383137 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080420.P7170539640265045415

namespace A080420

/-- `∑[A383137(n+1)/(n+1)]` -/
def P7170539640265045415.Spec : Prop :=
  ∀ n, P7170539640265045415.a n = (A080420 n : ℚ)

end A080420

/-!
# A080421: a(n) = (n+1)*(n+2)*(n+9)*3^n/18.

The programs for A080421, the canonical program `A080421.P13758200417382494014` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080421 has offset 0).

The definition of A080421 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(n+2)*(n+9)*3^n/18` (program `A080421.P15558531128571400711`, by `A080421.P15558531128571400711.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080421.P11469869799494868962

`(n+1)*(n+2)*(n+9)*3^(n-2)/2`
-/

namespace A080421.P11469869799494868962
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) * (n + 9) : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ) / 2

end

end A080421.P11469869799494868962

namespace A080421

/-- `(n+1)*(n+2)*(n+9)*3^(n-2)/2` -/
def P11469869799494868962.Spec : Prop :=
  ∀ n, P11469869799494868962.a n = (A080421 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P11469869799494868962.correct : P11469869799494868962.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A080421, Nat.add_sub_cancel, A080421.P11469869799494868962.a, A080421.P13758200417382494014.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A080421, Nat.add_sub_cancel, A080421.P11469869799494868962.a, A080421.P13758200417382494014.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A080421

/-! ## A080421.P5496986339877295996

`A006503(n+1)*3^(n-1)`
-/

namespace A080421.P5496986339877295996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006503 (n + 1) : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A080421.P5496986339877295996

namespace A080421

/-- `A006503(n+1)*3^(n-1)` -/
def P5496986339877295996.Spec : Prop :=
  ∀ n, P5496986339877295996.a n = (A080421 n : ℚ)

end A080421

/-! ## A080421.P13758200417382494014

`12*a(n-1)-54*a(n-2)+108*a(n-3)-81*a(n-4)` with `a(0)=1, a(1)=10, a(2)=66, a(3)=360`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080421

/-- `12*a(n-1)-54*a(n-2)+108*a(n-3)-81*a(n-4)` -/
def P13758200417382494014.Spec : Prop :=
  ∀ n, P13758200417382494014.a n = A080421 n

theorem P13758200417382494014.correct : P13758200417382494014.Spec := by
  intro n
  simp only [A080421]

end A080421

/-! ## A080421.P3561804418596040584

`ogf((1-2x)/(1-12x+54x^2-108x^3+81x^4))`
-/

namespace A080421.P3561804418596040584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -12, 54, -108, 81] n

end

end A080421.P3561804418596040584

namespace A080421

/-- `ogf((1-2x)/(1-12x+54x^2-108x^3+81x^4))` -/
def P3561804418596040584.Spec : Prop :=
  ∀ n, P3561804418596040584.a n = A080421 n

/-- Found by the tactic `generating_function`. -/
theorem P3561804418596040584.correct : P3561804418596040584.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080421, Nat.add_sub_cancel, A080421.P3561804418596040584.a, A080421.P13758200417382494014.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080421

/-! ## A080421.P15558531128571400711

`(n+1)*(n+2)*(n+9)*3^n/18`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A080421.P15558531128571400711
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) * (n + 9) * 3 ^ n : ℚ) / 18

end

end A080421.P15558531128571400711

namespace A080421

/-- `(n+1)*(n+2)*(n+9)*3^n/18` -/
def P15558531128571400711.Spec : Prop :=
  ∀ n, P15558531128571400711.a n = (A080421 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15558531128571400711.correct : P15558531128571400711.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A080421, Nat.add_sub_cancel, A080421.P15558531128571400711.a, A080421.P13758200417382494014.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A080421, Nat.add_sub_cancel, A080421.P15558531128571400711.a, A080421.P13758200417382494014.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A080421

/-! ## A080421.P5568787901644421684

`∑[∑[A081279(n)]]`
-/

namespace A080421.P5568787901644421684
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081279 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080421.P5568787901644421684

namespace A080421

/-- `∑[∑[A081279(n)]]` -/
def P5568787901644421684.Spec : Prop :=
  ∀ n, P5568787901644421684.a n = A080421 n

end A080421

/-! ## A080421.P11835291266726108690

`(n+1)*A081892(n)`
-/

namespace A080421.P11835291266726108690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A081892 n

end

end A080421.P11835291266726108690

namespace A080421

/-- `(n+1)*A081892(n)` -/
def P11835291266726108690.Spec : Prop :=
  ∀ n, P11835291266726108690.a n = A080421 n

end A080421

/-! ## A080421.P8169096443658961186

`A384198(n+2)-A006234(n+5)`
-/

namespace A080421.P8169096443658961186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384198 (n + 2) - A006234 (n + 5)

end

end A080421.P8169096443658961186

namespace A080421

/-- `A384198(n+2)-A006234(n+5)` -/
def P8169096443658961186.Spec : Prop :=
  ∀ n, P8169096443658961186.a n = A080421 n

end A080421

/-! ## A080421.P2264739797550871347

`A080419(A167614(n+1))`
-/

namespace A080421.P2264739797550871347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080419 (A167614 (n + 1)).toNat

end

end A080421.P2264739797550871347

namespace A080421

/-- `A080419(A167614(n+1))` -/
def P2264739797550871347.Spec : Prop :=
  ∀ n, P2264739797550871347.a n = A080421 n

end A080421

/-! ## A080421.P5611030197107856795

`A136158(A167614(n+2))`
-/

namespace A080421.P5611030197107856795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136158 (A167614 (n + 2)).toNat

end

end A080421.P5611030197107856795

namespace A080421

/-- `A136158(A167614(n+2))` -/
def P5611030197107856795.Spec : Prop :=
  ∀ n, P5611030197107856795.a n = A080421 n

end A080421

/-! ## A080421.P11786634208322320119

`A038763(∑[n+3]+n+3)`
-/

namespace A080421.P11786634208322320119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038763 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A080421.P11786634208322320119

namespace A080421

/-- `A038763(∑[n+3]+n+3)` -/
def P11786634208322320119.Spec : Prop :=
  ∀ n, P11786634208322320119.a n = A080421 n

end A080421

/-!
# A080422: a(n) = (n+1)*(n+2)*(n+3)*(n+12)*3^n/72.

The programs for A080422, the canonical program `A080422.P4749161635924458651` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080422 has offset 0).

The definition of A080422 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A080422.anchor (n : ℕ) : (A080422 n : ℚ) = ((n + 1) * (n + 2) * (n + 3) * (n + 12) * 3 ^ n : ℚ) / 72` in `Proof.A080.A080422`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080422.P15015738899726222043

`ogf((1-2x)/(1-15x+90x^2-270x^3+405x^4-243x^5))`
-/

namespace A080422.P15015738899726222043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, -15, 90, -270, 405, -243] n

end

end A080422.P15015738899726222043

namespace A080422

/-- `ogf((1-2x)/(1-15x+90x^2-270x^3+405x^4-243x^5))` -/
def P15015738899726222043.Spec : Prop :=
  ∀ n, P15015738899726222043.a n = A080422 n

end A080422

/-! ## A080422.P4749161635924458651

`(n+1)*(n+2)*(n+3)*(n+12)*3^n/72`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080422

/-- `(n+1)*(n+2)*(n+3)*(n+12)*3^n/72` -/
def P4749161635924458651.Spec : Prop :=
  ∀ n, P4749161635924458651.a n = (A080422 n : ℚ)

end A080422

/-! ## A080422.P14829898540618768793

`∑[∑[∑[A081280(n)]]]`
-/

namespace A080422.P14829898540618768793
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081280 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080422.P14829898540618768793

namespace A080422

/-- `∑[∑[∑[A081280(n)]]]` -/
def P14829898540618768793.Spec : Prop :=
  ∀ n, P14829898540618768793.a n = A080422 n

end A080422

/-! ## A080422.P3672359671508019033

`A080419(A167614(n+2)+1)`
-/

namespace A080422.P3672359671508019033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080419 (A167614 (n + 2) + 1).toNat

end

end A080422.P3672359671508019033

namespace A080422

/-- `A080419(A167614(n+2)+1)` -/
def P3672359671508019033.Spec : Prop :=
  ∀ n, P3672359671508019033.a n = A080422 n

end A080422

/-! ## A080422.P5989279195742892393

`A164948(A167499(n+3)-1)`
-/

namespace A080422.P5989279195742892393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164948 (A167499 (n + 3) - 1).toNat

end

end A080422.P5989279195742892393

namespace A080422

/-- `A164948(A167499(n+3)-1)` -/
def P5989279195742892393.Spec : Prop :=
  ∀ n, P5989279195742892393.a n = A080422 n

end A080422

/-! ## A080422.P16242758143425907522

`A038763(A052905(n+2))`
-/

namespace A080422.P16242758143425907522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038763 (A052905 (n + 2)).toNat

end

end A080422.P16242758143425907522

namespace A080422

/-- `A038763(A052905(n+2))` -/
def P16242758143425907522.Spec : Prop :=
  ∀ n, P16242758143425907522.a n = A080422 n

end A080422

/-!
# A080423: a(n) = (n+1)*(n+2)*(n+3)*(n+4)*(n+15)*3^n/360.

The programs for A080423, the canonical program `A080423.P6205342014238601835` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080423 has offset 0).

The definition of A080423 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A080423.anchor (n : ℕ) : (A080423 n : ℚ) = ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 15) * 3 ^ n : ℚ) / 360` in `Proof.A080.A080423`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080423.P15776593950501490801

`3^n*(n+15)*C(n+4, 4)/15`
-/

namespace A080423.P15776593950501490801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ n * (n + 15) * Nat.choose (n + 4) 4 : ℚ) / 15

end

end A080423.P15776593950501490801

namespace A080423

/-- `3^n*(n+15)*C(n+4, 4)/15` -/
def P15776593950501490801.Spec : Prop :=
  ∀ n, P15776593950501490801.a n = (A080423 n : ℚ)

end A080423

/-! ## A080423.P6205342014238601835

`(n+1)*(n+2)*(n+3)*(n+4)*(n+15)*3^n/360`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080423

/-- `(n+1)*(n+2)*(n+3)*(n+4)*(n+15)*3^n/360` -/
def P6205342014238601835.Spec : Prop :=
  ∀ n, P6205342014238601835.a n = (A080423 n : ℚ)

end A080423

/-! ## A080423.P1848755340493897263

`A136158(A167499(n+4))`
-/

namespace A080423.P1848755340493897263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136158 (A167499 (n + 4)).toNat

end

end A080423.P1848755340493897263

namespace A080423

/-- `A136158(A167499(n+4))` -/
def P1848755340493897263.Spec : Prop :=
  ∀ n, P1848755340493897263.a n = A080423 n

end A080423

/-! ## A080423.P9689203080527007618

`A038763(eq[5, A025581(n)])`
-/

namespace A080423.P9689203080527007618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038763 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A080423.P9689203080527007618

namespace A080423

/-- `A038763(eq[5, A025581(n)])` -/
def P9689203080527007618.Spec : Prop :=
  ∀ n, P9689203080527007618.a n = A080423 n

end A080423

/-!
# A080424: a(n) = 3*a(n-1) + 18*a(n-2), a(0)=0, a(1)=1.

The programs for A080424, the canonical program `A080424.P13824810520626728445` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080424 has offset 0).

The definition of A080424 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+18*a(n-2)` (program `A080424.P13824810520626728445`, by `A080424.P13824810520626728445.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080424.P18350723163638260394

`ogf(x/(1-3x-18x^2))`
-/

namespace A080424.P18350723163638260394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -3, -18] n

end

end A080424.P18350723163638260394

namespace A080424

/-- `ogf(x/(1-3x-18x^2))` -/
def P18350723163638260394.Spec : Prop :=
  ∀ n, P18350723163638260394.a n = A080424 n

/-- Found by the tactic `generating_function`. -/
theorem P18350723163638260394.correct : P18350723163638260394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080424, Nat.add_sub_cancel, A080424.P18350723163638260394.a, A080424.P13824810520626728445.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A080424

/-! ## A080424.P13824810520626728445

`3*a(n-1)+18*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080424

/-- `3*a(n-1)+18*a(n-2)` -/
def P13824810520626728445.Spec : Prop :=
  ∀ n, (P13824810520626728445.a n : ℤ) = A080424 n

theorem P13824810520626728445.correct : P13824810520626728445.Spec := by
  intro n
  simp only [A080424]

end A080424

/-! ## A080424.P8167604303202632234

`3^(n-1)*A001045(n)`
-/

namespace A080424.P8167604303202632234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A001045 n : ℚ)

end

end A080424.P8167604303202632234

namespace A080424

/-- `3^(n-1)*A001045(n)` -/
def P8167604303202632234.Spec : Prop :=
  ∀ n, P8167604303202632234.a n = (A080424 n : ℚ)

end A080424

/-! ## A080424.P2197558049975190487

`(6^n-(-3)^n)/9`
-/

namespace A080424.P2197558049975190487
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ n : ℤ) - (-3) ^ n : ℚ) / 9

end

end A080424.P2197558049975190487

namespace A080424

/-- `(6^n-(-3)^n)/9` -/
def P2197558049975190487.Spec : Prop :=
  ∀ n, P2197558049975190487.a n = (A080424 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P2197558049975190487.correct : P2197558049975190487.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A080424, Nat.add_sub_cancel, A080424.P2197558049975190487.a, A080424.P13824810520626728445.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A080424, Nat.add_sub_cancel, A080424.P2197558049975190487.a, A080424.P13824810520626728445.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A080424

/-! ## A080424.P9567929821046369979

`6^(n-1)-3*a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A080424.P9567929821046369979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  (6 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - 3 * a (n - 1)

end

end A080424.P9567929821046369979

namespace A080424

/-- `6^(n-1)-3*a(n-1)` -/
def P9567929821046369979.Spec : Prop :=
  ∀ n, P9567929821046369979.a n = (A080424 n : ℚ)

end A080424

/-! ## A080424.P544431357402407446

`3*(a(n-1)+6*a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A080424.P544431357402407446
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  3 * (a (n - 1) + 6 * a (n - 2))

end

end A080424.P544431357402407446

namespace A080424

/-- `3*(a(n-1)+6*a(n-2))` -/
def P544431357402407446.Spec : Prop :=
  ∀ n, (P544431357402407446.a n : ℤ) = A080424 n

/-- Found by the tactic `unfold_ring`. -/
theorem P544431357402407446.correct : P544431357402407446.Spec := by
  intro n
  simp only [A080424, Nat.add_sub_cancel, A080424.P544431357402407446.a, A080424.P13824810520626728445.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A080424

/-! ## A080424.P13484434900989024021

`A001045(n)*A133494(n)`
-/

namespace A080424.P13484434900989024021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n * A133494 n

end

end A080424.P13484434900989024021

namespace A080424

/-- `A001045(n)*A133494(n)` -/
def P13484434900989024021.Spec : Prop :=
  ∀ n, P13484434900989024021.a n = A080424 n

end A080424

/-! ## A080424.P5755156352785864572

`A001045(n)*A140429(n)`
-/

namespace A080424.P5755156352785864572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n * A140429 n

end

end A080424.P5755156352785864572

namespace A080424

/-- `A001045(n)*A140429(n)` -/
def P5755156352785864572.Spec : Prop :=
  ∀ n, P5755156352785864572.a n = A080424 n

end A080424

/-! ## A080424.P10729372279975283553

`A001045(n)*A155734(n)`
-/

namespace A080424.P10729372279975283553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n * A155734 n

end

end A080424.P10729372279975283553

namespace A080424

/-- `A001045(n)*A155734(n)` -/
def P10729372279975283553.Spec : Prop :=
  ∀ n, P10729372279975283553.a n = A080424 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10729372279975283553.correct : P10729372279975283553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080424] [A080424.P10729372279975283553.a, A080424.P13824810520626728445.a] [A001045, A001045.P7867134490160464591.a, A155734, A155734.P8046281951794478413.a]

end A080424

/-! ## A080424.P4171331704395753682

`A140429(n)*A152046(n)`
-/

namespace A080424.P4171331704395753682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n * A152046 n

end

end A080424.P4171331704395753682

namespace A080424

/-- `A140429(n)*A152046(n)` -/
def P4171331704395753682.Spec : Prop :=
  ∀ n, P4171331704395753682.a n = A080424 n

end A080424

/-! ## A080424.P11881688114204936248

`A140429(n)*A167167(n)`
-/

namespace A080424.P11881688114204936248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 n * A167167 n

end

end A080424.P11881688114204936248

namespace A080424

/-- `A140429(n)*A167167(n)` -/
def P11881688114204936248.Spec : Prop :=
  ∀ n, P11881688114204936248.a n = A080424 n

end A080424

/-! ## A080424.P16545344575766499996

`A001045(n)*A094388(n)-A001045(n)`
-/

namespace A080424.P16545344575766499996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n * A094388 n - A001045 n

end

end A080424.P16545344575766499996

namespace A080424

/-- `A001045(n)*A094388(n)-A001045(n)` -/
def P16545344575766499996.Spec : Prop :=
  ∀ n, P16545344575766499996.a n = A080424 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16545344575766499996.correct : P16545344575766499996.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080424] [A080424.P16545344575766499996.a, A080424.P13824810520626728445.a] [A001045, A001045.P7867134490160464591.a, A094388, A094388.P16914362371361978954.a]

end A080424

/-! ## A080424.P14093509329823612937

`A128209(n)*A140429(n)-A140429(n)`
-/

namespace A080424.P14093509329823612937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128209 n * A140429 n - A140429 n

end

end A080424.P14093509329823612937

namespace A080424

/-- `A128209(n)*A140429(n)-A140429(n)` -/
def P14093509329823612937.Spec : Prop :=
  ∀ n, P14093509329823612937.a n = A080424 n

end A080424

/-! ## A080424.P6346682890388231538

`A001045(n)/A171449(n)*A167747(n)`
-/

namespace A080424.P6346682890388231538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001045 n : ℚ) / (A171449 n : ℚ) * (A167747 n : ℚ)

end

end A080424.P6346682890388231538

namespace A080424

/-- `A001045(n)/A171449(n)*A167747(n)` -/
def P6346682890388231538.Spec : Prop :=
  ∀ n, P6346682890388231538.a n = (A080424 n : ℚ)

end A080424

/-!
# A080425: Period 3: repeat [0, 2, 1].

The programs for A080425, the canonical program `A080425.P8074646199606280446` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080425 has offset 0).

The definition of A080425 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A080425.anchor (n : ℕ) : A080425 n = (([0, 2, 1].getD (n % 3) 0 : ℕ) : ℤ)` in `Proof.A080.A080425`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A080425.P8074646199606280446

`(2*n)%3`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080425

/-- `(2*n)%3` -/
def P8074646199606280446.Spec : Prop :=
  ∀ n, (P8074646199606280446.a n : ℤ) = A080425 n

theorem P8074646199606280446.correct : P8074646199606280446.Spec := by
  intro n
  simp only [A080425]

end A080425

/-!
# A080426: a(1)=1, a(2)=3; all terms are either 1 or 3; each run of 3's is followed by a run of two 1's; and a(n) is the length of the n-th run of 3's.

The programs for A080426, the canonical program `A080426.P3949291038634264302` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080426 has offset 1).

The definition of A080426 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080426.P6385847476759508333

`or(1, runs[or(1+n, n)%3])`
-/

namespace A080426.P6385847476759508333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (1 + n) n % 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A080426.P6385847476759508333

namespace A080426

/-- `or(1, runs[or(1+n, n)%3])` -/
def P6385847476759508333.Spec : Prop :=
  ∀ n, (P6385847476759508333.a n : ℤ) = A080426 (n + 1)

end A080426

/-! ## A080426.P709474284161781006

`or(1, runs[-a(and(n-1, n))])` with `a(0)=1`
-/

namespace A080426.P709474284161781006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -f1 (Int.land ((n : ℤ) - 1) (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A080426.P709474284161781006

namespace A080426

/-- `or(1, runs[-a(and(n-1, n))])` -/
def P709474284161781006.Spec : Prop :=
  ∀ n, (P709474284161781006.a n : ℤ) = A080426 (n + 1)

end A080426

/-! ## A080426.P18002959229606152028

`∑{d}[runs[-a(and(n-1, n))], #]` with `a(0)=1`
-/

namespace A080426.P18002959229606152028
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  -f2 (Int.land ((n : ℤ) - 1) (n : ℤ)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A080426.P18002959229606152028

namespace A080426

/-- `∑{d}[runs[-a(and(n-1, n))], #]` -/
def P18002959229606152028.Spec : Prop :=
  ∀ n, (P18002959229606152028.a n : ℤ) = A080426 (n + 1)

end A080426

/-! ## A080426.P17541091812611080005

`or(1, runs[4-a(and(n, n-1))])` with `a(0)=1`
-/

namespace A080426.P17541091812611080005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  4 - f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A080426.P17541091812611080005

namespace A080426

/-- `or(1, runs[4-a(and(n, n-1))])` -/
def P17541091812611080005.Spec : Prop :=
  ∀ n, (P17541091812611080005.a n : ℤ) = A080426 (n + 1)

end A080426

/-! ## A080426.P2148520069877401370

`C(runs[-a(and(n, n-1))]+1, 2)` with `a(0)=1`
-/

namespace A080426.P2148520069877401370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  -f1 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 1) 2

end

end A080426.P2148520069877401370

namespace A080426

/-- `C(runs[-a(and(n, n-1))]+1, 2)` -/
def P2148520069877401370.Spec : Prop :=
  ∀ n, (P2148520069877401370.a n : ℤ) = A080426 (n + 1)

end A080426

/-! ## A080426.P7319446894327573016

`row(runs[or(n-1, val(n+1, 2))]^3)`
-/

namespace A080426.P7319446894327573016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((n : ℤ) - 1) (SequenceMachineLib.valuation (n + 1) 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) ^ 3)

end

end A080426.P7319446894327573016

namespace A080426

/-- `row(runs[or(n-1, val(n+1, 2))]^3)` -/
def P7319446894327573016.Spec : Prop :=
  ∀ n, (P7319446894327573016.a n : ℤ) = A080426 (n + 1)

end A080426

/-! ## A080426.P16933314240823479181

`or(1, runs[A010060(n)])`
-/

namespace A080426.P16933314240823479181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A080426.P16933314240823479181

namespace A080426

/-- `or(1, runs[A010060(n)])` -/
def P16933314240823479181.Spec : Prop :=
  ∀ n, (P16933314240823479181.a n : ℤ) = A080426 (n + 1)

end A080426

/-! ## A080426.P13239924683003893568

`a(A339584(n))` with `a(0)=1, a(1)=3, a(2)=1`
-/

namespace A080426.P13239924683003893568
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 1] fun n a =>
  a (A339584 n).toNat

end

end A080426.P13239924683003893568

namespace A080426

/-- `a(A339584(n))` -/
def P13239924683003893568.Spec : Prop :=
  ∀ n, (P13239924683003893568.a n : ℤ) = A080426 (n + 1)

end A080426

/-! ## A080426.P3949291038634264302

`or(1, A026465(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A080426

/-- `or(1, A026465(n+1))` -/
def P3949291038634264302.Spec : Prop :=
  ∀ n, P3949291038634264302.a n = A080426 (n + 1)

theorem P3949291038634264302.correct : P3949291038634264302.Spec := by
  intro n
  simp only [A080426, Nat.add_sub_cancel]

end A080426

/-! ## A080426.P3308942356633484628

`A000032(runs[or(n, n+1)%3])`
-/

namespace A080426.P3308942356633484628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1) % 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A080426.P3308942356633484628

namespace A080426

/-- `A000032(runs[or(n, n+1)%3])` -/
def P3308942356633484628.Spec : Prop :=
  ∀ n, P3308942356633484628.a n = A080426 (n + 1)

end A080426

/-! ## A080426.P8042494109359591284

`A160121(runs[A010060(n)])`
-/

namespace A080426.P8042494109359591284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160121 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n)

end

end A080426.P8042494109359591284

namespace A080426

/-- `A160121(runs[A010060(n)])` -/
def P8042494109359591284.Spec : Prop :=
  ∀ n, P8042494109359591284.a n = A080426 (n + 1)

end A080426

/-! ## A080426.P3971714492480133473

`A036554(n+1)-A171947(n+1)`
-/

namespace A080426.P3971714492480133473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036554 (n + 1) - A171947 (n + 1)

end

end A080426.P3971714492480133473

namespace A080426

/-- `A036554(n+1)-A171947(n+1)` -/
def P3971714492480133473.Spec : Prop :=
  ∀ n, P3971714492480133473.a n = A080426 (n + 1)

end A080426

/-! ## A080426.P12065577511024573173

`A003159(n+1)+A003159(n+1)-A171947(n+1)`
-/

namespace A080426.P12065577511024573173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003159 (n + 1) + A003159 (n + 1) - A171947 (n + 1)

end

end A080426.P12065577511024573173

namespace A080426

/-- `A003159(n+1)+A003159(n+1)-A171947(n+1)` -/
def P12065577511024573173.Spec : Prop :=
  ∀ n, P12065577511024573173.a n = A080426 (n + 1)

end A080426

/-! ## A080426.P717423274148899204

`A249034(n+1)-(A171947(n+1)+A072939(n+1))`
-/

namespace A080426.P717423274148899204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249034 (n + 1) - (A171947 (n + 1) + A072939 (n + 1))

end

end A080426.P717423274148899204

namespace A080426

/-- `A249034(n+1)-(A171947(n+1)+A072939(n+1))` -/
def P717423274148899204.Spec : Prop :=
  ∀ n, P717423274148899204.a n = A080426 (n + 1)

end A080426

/-! ## A080426.P5189303979684759278

`A072939(n+1)-(A285385(n+1)+A285385(n+1))`
-/

namespace A080426.P5189303979684759278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072939 (n + 1) - (A285385 (n + 1) + A285385 (n + 1))

end

end A080426.P5189303979684759278

namespace A080426

/-- `A072939(n+1)-(A285385(n+1)+A285385(n+1))` -/
def P5189303979684759278.Spec : Prop :=
  ∀ n, P5189303979684759278.a n = A080426 (n + 1)

end A080426

/-! ## A080426.P18124866201148942645

`Δ[A284393(n+1)]`
-/

namespace A080426.P18124866201148942645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284393 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080426.P18124866201148942645

namespace A080426

/-- `Δ[A284393(n+1)]` -/
def P18124866201148942645.Spec : Prop :=
  ∀ n, P18124866201148942645.a n = A080426 (n + 1)

end A080426

/-! ## A080426.P15258585707537787639

`Δ[A171947(n+1)]-1`
-/

namespace A080426.P15258585707537787639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171947 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A080426.P15258585707537787639

namespace A080426

/-- `Δ[A171947(n+1)]-1` -/
def P15258585707537787639.Spec : Prop :=
  ∀ n, P15258585707537787639.a n = A080426 (n + 1)

end A080426

/-! ## A080426.P15781759045606771188

`A284388(n+2)+A026465(n+1)`
-/

namespace A080426.P15781759045606771188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284388 (n + 2) + A026465 (n + 1)

end

end A080426.P15781759045606771188

namespace A080426

/-- `A284388(n+2)+A026465(n+1)` -/
def P15781759045606771188.Spec : Prop :=
  ∀ n, P15781759045606771188.a n = A080426 (n + 1)

end A080426

/-! ## A080426.P15983632337438878053

`A284393(n+2)-A284393(n+1)`
-/

namespace A080426.P15983632337438878053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284393 (n + 2) - A284393 (n + 1)

end

end A080426.P15983632337438878053

namespace A080426

/-- `A284393(n+2)-A284393(n+1)` -/
def P15983632337438878053.Spec : Prop :=
  ∀ n, P15983632337438878053.a n = A080426 (n + 1)

end A080426

/-!
# A080428: First differences of A079255.

The programs for A080428, the canonical program `A080428.P8589617340563339939` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080428 has offset 1).

The definition of A080428 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080428.P8589617340563339939

`A285430(1+n)+2`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080428

/-- `A285430(1+n)+2` -/
def P8589617340563339939.Spec : Prop :=
  ∀ n, P8589617340563339939.a n = A080428 (n + 1)

theorem P8589617340563339939.correct : P8589617340563339939.Spec := by
  intro n
  simp only [A080428, Nat.add_sub_cancel]

end A080428

/-! ## A080428.P7729747376323363819

`Δ[A079255(1+n)]`
-/

namespace A080428.P7729747376323363819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079255 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080428.P7729747376323363819

namespace A080428

/-- `Δ[A079255(1+n)]` -/
def P7729747376323363819.Spec : Prop :=
  ∀ n, P7729747376323363819.a n = A080428 (n + 1)

end A080428

/-! ## A080428.P11588210280060451236

`A079255(n+2)-A079255(n+1)`
-/

namespace A080428.P11588210280060451236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079255 (n + 2) - A079255 (n + 1)

end

end A080428.P11588210280060451236

namespace A080428

/-- `A079255(n+2)-A079255(n+1)` -/
def P11588210280060451236.Spec : Prop :=
  ∀ n, P11588210280060451236.a n = A080428 (n + 1)

end A080428

/-! ## A080428.P6250506217490041190

`Δ[A080902(n+2)]`
-/

namespace A080428.P6250506217490041190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080902 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080428.P6250506217490041190

namespace A080428

/-- `Δ[A080902(n+2)]` -/
def P6250506217490041190.Spec : Prop :=
  ∀ n, P6250506217490041190.a n = A080428 (n + 1)

end A080428

/-! ## A080428.P5274562679238333479

`A080902(n+3)-A080902(n+2)`
-/

namespace A080428.P5274562679238333479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080902 (n + 3) - A080902 (n + 2)

end

end A080428.P5274562679238333479

namespace A080428

/-- `A080902(n+3)-A080902(n+2)` -/
def P5274562679238333479.Spec : Prop :=
  ∀ n, P5274562679238333479.a n = A080428 (n + 1)

end A080428

/-! ## A080428.P17618178177718368485

`A285301(Δ[n²])+2`
-/

namespace A080428.P17618178177718368485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285301 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 2

end

end A080428.P17618178177718368485

namespace A080428

/-- `A285301(Δ[n²])+2` -/
def P17618178177718368485.Spec : Prop :=
  ∀ n, P17618178177718368485.a n = A080428 (n + 1)

end A080428

/-! ## A080428.P11667178972219834455

`A284751(2*(n+1))+2`
-/

namespace A080428.P11667178972219834455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284751 (2 * (n + 1)) + 2

end

end A080428.P11667178972219834455

namespace A080428

/-- `A284751(2*(n+1))+2` -/
def P11667178972219834455.Spec : Prop :=
  ∀ n, P11667178972219834455.a n = A080428 (n + 1)

end A080428

/-! ## A080428.P6460850226141869296

`Δ[A026363(Δ[n²])]`
-/

namespace A080428.P6460850226141869296
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026363 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A080428.P6460850226141869296

namespace A080428

/-- `Δ[A026363(Δ[n²])]` -/
def P6460850226141869296.Spec : Prop :=
  ∀ n, P6460850226141869296.a n = A080428 (n + 1)

end A080428

/-!
# A080429: Odd numbers such that all a(i)*a(j) with i<j are distinct.

The programs for A080429, there is no canonical definition to state claims against.
-/

/-! ## A080429.P8921900648640884368

`eq[A040071(n), A388655(A104725(n))]`
-/

namespace A080429.P8921900648640884368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040071 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388655 (A104725 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080429.P8921900648640884368

/-! ## A080429.P11346436349025943096

`filter[A026417(n+1), A364347(A158416(#))]`
-/

namespace A080429.P11346436349025943096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026417 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A364347 (A158416 (f1 j).toNat).toNat = 1) n)

end

end A080429.P11346436349025943096

/-! ## A080429.P8630020089853888045

`filter[A382856(n+1), A354806(#)]`
-/

namespace A080429.P8630020089853888045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382856 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354806 (f1 j).toNat = 1) n)

end

end A080429.P8630020089853888045

/-!
# A080430: a(n) = least odd number such that all pairwise sums a(i) + a(j), i < j <= n, are distinct.

The programs for A080430, there is no canonical definition to state claims against.
-/

/-! ## A080430.P6451611451346685585

`A080432(1+n)-1`
-/

namespace A080430.P6451611451346685585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080432 (1 + n) - 1

end

end A080430.P6451611451346685585

/-! ## A080430.P12380668226165317426

`1+2*A010672(n)`
-/

namespace A080430.P12380668226165317426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A010672 n

end

end A080430.P12380668226165317426

/-! ## A080430.P8383505780540269147

`2*A011185(1+n)-1`
-/

namespace A080430.P8383505780540269147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011185 (1 + n) - 1

end

end A080430.P8383505780540269147

/-! ## A080430.P9854874880472936063

`or(1, 2*A010672(n*cot(atan(1))))`
-/

namespace A080430.P9854874880472936063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (2 * A010672 (SequenceMachineLib.roundAway ((n : ℝ) * Real.cot (Real.arctan (1 : ℝ)))).toNat)

end

end A080430.P9854874880472936063

/-! ## A080430.P3246689382262573620

`A011185(1+n)+A010672(n)`
-/

namespace A080430.P3246689382262573620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011185 (1 + n) + A010672 n

end

end A080430.P3246689382262573620

/-! ## A080430.P1300062440946536412

`or(1, A010672(n)*A040000(n))`
-/

namespace A080430.P1300062440946536412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A010672 n * A040000 n)

end

end A080430.P1300062440946536412

/-! ## A080430.P11562809781917362679

`A005282(n+1)+A010672(n)-A133097(n+1)`
-/

namespace A080430.P11562809781917362679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005282 (n + 1) + (A010672 n - A133097 (n + 1))

end

end A080430.P11562809781917362679

/-! ## A080430.P18111254854389980839

`A011185(n+1)+A025582(n+1)-A133097(n+1)`
-/

namespace A080430.P18111254854389980839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011185 (n + 1) + (A025582 (n + 1) - A133097 (n + 1))

end

end A080430.P18111254854389980839

/-! ## A080430.P11527997128368694426

`A004273(A011185(n+1))`
-/

namespace A080430.P11527997128368694426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A011185 (n + 1)).toNat

end

end A080430.P11527997128368694426

/-!
# A080431: Even numbers such that all a(i)*a(j) are distinct.

The programs for A080431, there is no canonical definition to state claims against.
-/

/-! ## A080431.P352186426141251876

`2*A066724(1+n)`
-/

namespace A080431.P352186426141251876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A066724 (1 + n)

end

end A080431.P352186426141251876

/-! ## A080431.P6211085550364974493

`4*A066724(Δ[n²]-n)/2`
-/

namespace A080431.P6211085550364974493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 * ((A066724 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat : ℚ) / 2)

end

end A080431.P6211085550364974493

/-! ## A080431.P15972932047177312565

`4*A066724(Δ[n*n]-n)/2`
-/

namespace A080431.P15972932047177312565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A066724 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat : ℚ) / 2

end

end A080431.P15972932047177312565

/-! ## A080431.P769685347021996346

`A066724(n+1)+A066724(n+1)`
-/

namespace A080431.P769685347021996346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066724 (n + 1) + A066724 (n + 1)

end

end A080431.P769685347021996346

/-! ## A080431.P15533215435626593800

`A004277(A066724(n+1))`
-/

namespace A080431.P15533215435626593800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A066724 (n + 1)).toNat

end

end A080431.P15533215435626593800

/-! ## A080431.P8995492839622072021

`A004275(A066724(n+1)+1)`
-/

namespace A080431.P8995492839622072021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A066724 (n + 1) + 1).toNat

end

end A080431.P8995492839622072021

/-! ## A080431.P793367648117202169

`A005843(A066724(Δ[n²]-n))`
-/

namespace A080431.P793367648117202169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A066724 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat).toNat

end

end A080431.P793367648117202169

/-!
# A080432: Even numbers such that all a(i) + a(j) are distinct.

The programs for A080432, there is no canonical definition to state claims against.
-/

/-! ## A080432.P15017858931379227975

`2*(1+A010672(n))`
-/

namespace A080432.P15017858931379227975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 + A010672 n)

end

end A080432.P15017858931379227975

/-! ## A080432.P11969333154970066988

`2*A011185(1+n)`
-/

namespace A080432.P11969333154970066988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011185 (1 + n)

end

end A080432.P11969333154970066988

/-! ## A080432.P2830998454462013235

`A011185(n+1)+A010672(n)+1`
-/

namespace A080432.P2830998454462013235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011185 (n + 1) + (A010672 n + 1)

end

end A080432.P2830998454462013235

/-! ## A080432.P3929331448487823917

`A011185(n+1)+A011185(1+n)`
-/

namespace A080432.P3929331448487823917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011185 (n + 1) + A011185 (1 + n)

end

end A080432.P3929331448487823917

/-! ## A080432.P9728989173838918589

`2*(n-(A023443(n)-A010672(n)))`
-/

namespace A080432.P9728989173838918589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) - (A023443 n - A010672 n))

end

end A080432.P9728989173838918589

/-! ## A080432.P11137975855356627873

`2*(A005282(n+1)-A133097(n+1))`
-/

namespace A080432.P11137975855356627873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A005282 (n + 1) - A133097 (n + 1))

end

end A080432.P11137975855356627873

/-! ## A080432.P1780172795234177741

`A080430(1+n)+1`
-/

namespace A080432.P1780172795234177741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080430 (1 + n) + 1

end

end A080432.P1780172795234177741

/-! ## A080432.P16269475159763712194

`A004277(A010672(n)+1)`
-/

namespace A080432.P16269475159763712194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A010672 n + 1).toNat

end

end A080432.P16269475159763712194

/-! ## A080432.P11067208484978161560

`A014681(A080430(n+1))`
-/

namespace A080432.P11067208484978161560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A080430 (n + 1)).toNat

end

end A080432.P11067208484978161560

/-!
# A080436: Smallest multiple of n obtained by inserting digits between every pair of digits of n. If n is a k-digit number then there are (k-1) places where digit insertion takes place and a(n) contains at least 2k-1 digits.

The programs for A080436, there is no canonical definition to state claims against.
-/

/-! ## A080436.P11871984942090462342

`A088472(A061511(n+1))`
-/

namespace A080436.P11871984942090462342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088472 (A061511 (n + 1)).toNat

end

end A080436.P11871984942090462342

/-! ## A080436.P11612751660076498907

`(n+1)^2^A288116(n)`
-/

namespace A080436.P11612751660076498907
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((2 : ℚ) ^ (A288116 n : ℤ) : ℝ)

end

end A080436.P11612751660076498907

/-! ## A080436.P15462162782824315531

`(n+1)^∑[A102242(n²)]`
-/

namespace A080436.P15462162782824315531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102242 (n ^ 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A080436.P15462162782824315531

/-! ## A080436.P18764550462042314

`(n+1)^∑[A103588(n²)]`
-/

namespace A080436.P18764550462042314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103588 (n ^ 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A080436.P18764550462042314

/-!
# A080437: For n < 5, a(n) = n-th prime. For n >= 5, let m = n-th prime. If m is a k-digit prime then a(n) = smallest prime obtained by inserting at least one digit between every pair of digits of m. There are (k-1) places where digit insertion takes place and a(n) contains at least 2k-1 digits.

The programs for A080437, there is no canonical definition to state claims against.
-/

/-! ## A080437.P4612451660704217834

`p?[or(A055649(n), A185037(n))]`
-/

namespace A080437.P4612451660704217834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A055649 n) (A185037 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080437.P4612451660704217834

/-! ## A080437.P11530483108999030678

`p?[or(A055649(n), A185237(n))]`
-/

namespace A080437.P11530483108999030678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A055649 n) (A185237 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080437.P11530483108999030678

/-! ## A080437.P16963979611500353734

`p?[or(A055649(n), A210709(n))]`
-/

namespace A080437.P16963979611500353734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A055649 n) (A210709 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080437.P16963979611500353734

/-! ## A080437.P3081342882529356955

`p?[A171120(∑[A098378(n+1)])]`
-/

namespace A080437.P3081342882529356955
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098378 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171120 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A080437.P3081342882529356955

/-! ## A080437.P16749892990195447190

`∩[A042966(n+1), A171120(n+1)]`
-/

namespace A080437.P16749892990195447190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171120 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080437.P16749892990195447190

/-!
# A080438: Smallest square obtained by inserting one or more digits between every pair of consecutive digits of n^2.

The programs for A080438, there is no canonical definition to state claims against.
-/

/-! ## A080438.P13678315749123013614

`∑[A103997(A051301(n))]²`
-/

namespace A080438.P13678315749123013614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103997 (A051301 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A080438.P13678315749123013614

/-! ## A080438.P8636191047305036804

`∑[A097403(A073364(n+1))]²`
-/

namespace A080438.P8636191047305036804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097403 (A073364 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A080438.P8636191047305036804

/-!
# A080443: Largest prime factor of 3^n+2.

The programs for A080443, there is no canonical definition to state claims against.
-/

/-! ## A080443.P4130818706561741106

`A006530(2+3^n)`
-/

namespace A080443.P4130818706561741106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 + 3 ^ n)

end

end A080443.P4130818706561741106

/-! ## A080443.P752934005582149797

`A088387(2+3^n)`
-/

namespace A080443.P752934005582149797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088387 (2 + 3 ^ n)

end

end A080443.P752934005582149797

/-! ## A080443.P17205500014177692504

`∏{p}[A034699(2+3^n), #]`
-/

namespace A080443.P17205500014177692504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (2 + 3 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A080443.P17205500014177692504

/-! ## A080443.P720292751264582262

`or(1, A006530(A259821(n)))`
-/

namespace A080443.P720292751264582262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A006530 (A259821 n).toNat)

end

end A080443.P720292751264582262

/-! ## A080443.P15866272723867784236

`A034699(A007947(3^n+2))`
-/

namespace A080443.P15866272723867784236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (A007947 (3 ^ n + 2)).toNat

end

end A080443.P15866272723867784236

/-!
# A080444: Write n A001055(n) times.

The programs for A080444, there is no canonical definition to state claims against.
-/

/-! ## A080444.P193497386726561246

`fp[A096276(n)]`
-/

namespace A080444.P193497386726561246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096276 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A080444.P193497386726561246

/-! ## A080444.P16982484407793357047

`∑[char[∑[A001055(1+n)]]]+1`
-/

namespace A080444.P16982484407793357047
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A080444.P16982484407793357047

/-! ## A080444.P4765967789286022776

`∑[char[∑[A028422(1+n)+1]]]+1`
-/

namespace A080444.P4765967789286022776
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028422 (1 + n) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A080444.P4765967789286022776

/-! ## A080444.P16044280161857208028

`comp[∑[A001055(n+1)]+n]-n+1`
-/

namespace A080444.P16044280161857208028
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ) + 1

end

end A080444.P16044280161857208028

/-! ## A080444.P4896288465288656476

`char[A096276(A244989(n+1))]+a(n-1)` with `a(0)=1`
-/

namespace A080444.P4896288465288656476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096276 (A244989 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + a (n - 1)

end

end A080444.P4896288465288656476

/-! ## A080444.P13914967632244625166

`A064553(A080688(n+1))`
-/

namespace A080444.P13914967632244625166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064553 (A080688 (n + 1)).toNat

end

end A080444.P13914967632244625166

/-! ## A080444.P17598445840281172686

`A003963(A378175(n+1))`
-/

namespace A080444.P17598445840281172686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A378175 (n + 1)).toNat

end

end A080444.P17598445840281172686

/-! ## A080444.P18267642867627942454

`∑[char[∑[A347438((n+1)²)]]]+1`
-/

namespace A080444.P18267642867627942454
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347438 ((n + 1) ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A080444.P18267642867627942454

/-! ## A080444.P5468336342766185188

`A146288(A402356(n+1))`
-/

namespace A080444.P5468336342766185188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146288 (A402356 (n + 1)).toNat

end

end A080444.P5468336342766185188

/-!
# A080445: a(1) = 1, a(n) = smallest (nontrivial) multiple of a(n-1) containing n digits, a(n) not equal to 10*a(n-1).

The programs for A080445, there is no canonical definition to state claims against.
-/

/-! ## A080445.P13154905876793021006

`(10-A011582(A150335(n)))*a(n-1)` with `a(0)=1`
-/

namespace A080445.P13154905876793021006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (10 - A011582 (A150335 n).toNat) * a (n - 1)

end

end A080445.P13154905876793021006

/-! ## A080445.P4478079197568533206

`∏[A358082(A027745(∑{e}[n+1, #]))]`
-/

namespace A080445.P4478079197568533206
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358082 (A027745 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A080445.P4478079197568533206

/-! ## A080445.P6348382638389843001

`∏[A351997(A000684(∑{e}[n+1, #]+1))]`
-/

namespace A080445.P6348382638389843001
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351997 (A000684 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A080445.P6348382638389843001

/-!
# A080446: a(1) = 2, a(n) = smallest (nontrivial) multiple of a(n-1) containing n digits, a(n) not equal to 10*a(n-1).

The programs for A080446, there is no canonical definition to state claims against.
-/

/-! ## A080446.P15350601933388583489

`and(-2, A080447(n+1))`
-/

namespace A080446.P15350601933388583489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A080447 (n + 1))

end

end A080446.P15350601933388583489

/-! ## A080446.P8741851802702467950

`xor(-8, -A080450(n+1))`
-/

namespace A080446.P8741851802702467950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-8) (-A080450 (n + 1))

end

end A080446.P8741851802702467950

/-! ## A080446.P14327348243688140087

`A080448(n%a(n-1)+1)` with `a(0)=2`
-/

namespace A080446.P14327348243688140087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A080448 (Int.tmod (n : ℤ) (a (n - 1)) + 1).toNat

end

end A080446.P14327348243688140087

/-! ## A080446.P2121205123871640905

`A080448(n+1)/floor((n+2)/(n+1))`
-/

namespace A080446.P2121205123871640905
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080448 (n + 1) : ℚ) / (⌊(n + 2 : ℚ) / (n + 1 : ℚ)⌋ : ℚ)

end

end A080446.P2121205123871640905

/-! ## A080446.P11789451012486342920

`A080447(n+1)-A000007(n)`
-/

namespace A080446.P11789451012486342920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080447 (n + 1) - A000007 n

end

end A080446.P11789451012486342920

/-! ## A080446.P15399961398415484436

`A080448(n+1)-A000038(n)`
-/

namespace A080446.P15399961398415484436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080448 (n + 1) - A000038 n

end

end A080446.P15399961398415484436

/-!
# A080447: a(1) = 3, a(n) = smallest (nontrivial) multiple of a(n-1) containing n digits, a(n) not equal to 10*a(n-1).

The programs for A080447, there is no canonical definition to state claims against.
-/

/-! ## A080447.P5479144095683748827

`floor(A080446(n+1)+acot(n))`
-/

namespace A080447.P5479144095683748827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A080446 (n + 1) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A080447.P5479144095683748827

/-! ## A080447.P16414288347550449110

`3*floor(A080448(n+1)/3)`
-/

namespace A080447.P16414288347550449110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ⌊(A080448 (n + 1) : ℚ) / 3⌋

end

end A080447.P16414288347550449110

/-! ## A080447.P4485665341891156888

`lcm(a(n-1), A080450(n+1))` with `a(0)=3`
-/

namespace A080447.P4485665341891156888
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Int.lcm (a (n - 1) : ℤ) (A080450 (n + 1))

end

end A080447.P4485665341891156888

/-! ## A080447.P9154862998859219429

`A080446(n+1)+A000007(n)`
-/

namespace A080447.P9154862998859219429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080446 (n + 1) + A000007 n

end

end A080447.P9154862998859219429

/-! ## A080447.P13558552871152449451

`A080448(n+1)-A000007(n)`
-/

namespace A080447.P13558552871152449451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080448 (n + 1) - A000007 n

end

end A080447.P13558552871152449451

/-! ## A080447.P4251712551227687662

`or(A000122(n)², A080446(n+1))`
-/

namespace A080447.P4251712551227687662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000122 n ^ 2) (A080446 (n + 1))

end

end A080447.P4251712551227687662

/-! ## A080447.P10777711481555506576

`or(A084099(n)², A080446(n+1))`
-/

namespace A080447.P10777711481555506576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A084099 n ^ 2) (A080446 (n + 1))

end

end A080447.P10777711481555506576

/-! ## A080447.P650859026105149987

`A080448(n+1)-char[A165478(n)]`
-/

namespace A080447.P650859026105149987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165478 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080448 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A080447.P650859026105149987

/-! ## A080447.P12388155551643652066

`A154272(n+3)+A080446(n+1)`
-/

namespace A080447.P12388155551643652066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (n + 3) + A080446 (n + 1)

end

end A080447.P12388155551643652066

/-! ## A080447.P15467637903533336911

`A130706(2*n)+A080446(n+1)`
-/

namespace A080447.P15467637903533336911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 (2 * n) + A080446 (n + 1)

end

end A080447.P15467637903533336911

/-! ## A080447.P671155955944956581

`A080446(n+1)+A000038(n)/2`
-/

namespace A080447.P671155955944956581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080446 (n + 1) : ℚ) + (A000038 n : ℚ) / 2

end

end A080447.P671155955944956581

/-! ## A080447.P15595475192030906755

`A080448(n+1)-A000038(n)/2`
-/

namespace A080447.P15595475192030906755
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080448 (n + 1) : ℚ) - (A000038 n : ℚ) / 2

end

end A080447.P15595475192030906755

/-!
# A080448: a(1) = 4, a(n) = smallest (nontrivial) multiple of a(n-1) containing n digits, a(n) not equal to 10*a(n-1). Also a(n) is not divisible by 10.

The programs for A080448, there is no canonical definition to state claims against.
-/

/-! ## A080448.P10526334387326657741

`lcm(4, A080446(1+n))`
-/

namespace A080448.P10526334387326657741
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A080446 (1 + n))

end

end A080448.P10526334387326657741

/-! ## A080448.P3775968889129328366

`and(-3, A080450(n+1))`
-/

namespace A080448.P3775968889129328366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (A080450 (n + 1))

end

end A080448.P3775968889129328366

/-! ## A080448.P15477284367139186574

`2*ceil(A080447(n+1)/2)`
-/

namespace A080448.P15477284367139186574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈(A080447 (n + 1) : ℚ) / 2⌉

end

end A080448.P15477284367139186574

/-! ## A080448.P17074737504791856661

`A080450(n%a(n-1)+1)` with `a(0)=4`
-/

namespace A080448.P17074737504791856661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A080450 (Int.tmod (n : ℤ) (a (n - 1)) + 1).toNat

end

end A080448.P17074737504791856661

/-! ## A080448.P2735409599303724166

`A080447(1+n)+A000007(n)`
-/

namespace A080448.P2735409599303724166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080447 (1 + n) + A000007 n

end

end A080448.P2735409599303724166

/-! ## A080448.P16205681277809597091

`A080446(n+1)+A000038(n)`
-/

namespace A080448.P16205681277809597091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080446 (n + 1) + A000038 n

end

end A080448.P16205681277809597091

/-! ## A080448.P1026844949121843607

`A080450(n+1)-A000038(n)`
-/

namespace A080448.P1026844949121843607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080450 (n + 1) - A000038 n

end

end A080448.P1026844949121843607

/-! ## A080448.P5713910052048075556

`(A000007(n)+1)*A080446(n+1)`
-/

namespace A080448.P5713910052048075556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 n + 1) * A080446 (n + 1)

end

end A080448.P5713910052048075556

/-!
# A080449: a(1) = 5, a(n) = smallest (nontrivial) multiple of a(n-1) containing n digits, a(n) not equal to 10*a(n-1). Also a(n) is not divisible by 10.

The programs for A080449, there is no canonical definition to state claims against.
-/

/-! ## A080449.P18164785828030493032

`∏[A225660(A213207(∑[6*n]))]`
-/

namespace A080449.P18164785828030493032
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225660 (A213207 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A080449.P18164785828030493032

/-!
# A080450: a(1) = 6, a(n) = smallest (nontrivial) multiple of a(n-1) containing n digits, a(n) not equal to 10*a(n-1). Also a(n) is not divisible by 10.

The programs for A080450, there is no canonical definition to state claims against.
-/

/-! ## A080450.P9981870839825091936

`lcm(2, A080447(1+n))`
-/

namespace A080450.P9981870839825091936
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A080447 (1 + n))

end

end A080450.P9981870839825091936

/-! ## A080450.P2172069966224623799

`lcm(3, A080446(1+n))`
-/

namespace A080450.P2172069966224623799
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (A080446 (1 + n))

end

end A080450.P2172069966224623799

/-! ## A080450.P11744748357168926440

`A080448(n+1)+floor((n+2)/(a(n-1)/(n+3)+2))` with `a(0)=6`
-/

namespace A080450.P11744748357168926440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  A080448 (n + 1) + ⌊(n + 2 : ℚ) / ((a (n - 1) : ℚ) / (n + 3 : ℚ) + 2)⌋

end

end A080450.P11744748357168926440

/-! ## A080450.P3866721161769276976

`or(4, A080446(A000027(1+n)))`
-/

namespace A080450.P3866721161769276976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 4 (A080446 (A000027 (1 + n)).toNat)

end

end A080450.P3866721161769276976

/-! ## A080450.P14047198254191442200

`A080448(n+1)+A000038(n)`
-/

namespace A080450.P14047198254191442200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080448 (n + 1) + A000038 n

end

end A080450.P14047198254191442200

/-! ## A080450.P565803172734052443

`A080446(n+1)+A000038(n)²`
-/

namespace A080450.P565803172734052443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080446 (n + 1) + A000038 n ^ 2

end

end A080450.P565803172734052443

/-! ## A080450.P9856987302559455921

`(A000007(n)+1)*A080447(n+1)`
-/

namespace A080450.P9856987302559455921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000007 n + 1) * A080447 (n + 1)

end

end A080450.P9856987302559455921

/-! ## A080450.P5834875859627783588

`A080448(n+1)+2*A000007(n)`
-/

namespace A080450.P5834875859627783588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080448 (n + 1) + 2 * A000007 n

end

end A080450.P5834875859627783588

/-!
# A080451: a(1) = 7, a(n) = smallest (nontrivial) multiple of a(n-1) containing n digits, a(n) not equal to 10*a(n-1).

The programs for A080451, there is no canonical definition to state claims against.
-/

/-! ## A080451.P4888280479371731651

`A080452(1+n)-A130706(n)`
-/

namespace A080451.P4888280479371731651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080452 (1 + n) - A130706 n

end

end A080451.P4888280479371731651

/-! ## A080451.P12342150766709387704

`A080452(n+1)-A000079(n)%4`
-/

namespace A080451.P12342150766709387704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080452 (n + 1) - Int.tmod (A000079 n) 4

end

end A080451.P12342150766709387704

/-! ## A080451.P6272515640429340616

`A080452(n+1)-A278253(n+1)%3`
-/

namespace A080451.P6272515640429340616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080452 (n + 1) - Int.tmod (A278253 (n + 1)) 3

end

end A080451.P6272515640429340616

/-! ## A080451.P6374197928017863750

`A080452(n+1)-A080453(n+1)%4`
-/

namespace A080451.P6374197928017863750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080452 (n + 1) - Int.tmod (A080453 (n + 1)) 4

end

end A080451.P6374197928017863750

/-! ## A080451.P2905294770065539107

`A080452(n+1)-A049084(A124485(n+1))`
-/

namespace A080451.P2905294770065539107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080452 (n + 1) - A049084 (A124485 (n + 1)).toNat

end

end A080451.P2905294770065539107

/-! ## A080451.P12678535511476265521

`A080452(n+1)-lcm(A000122(n), A010815(n))`
-/

namespace A080451.P12678535511476265521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080452 (n + 1) - (Int.lcm (A000122 n) (A010815 n) : ℤ)

end

end A080451.P12678535511476265521

/-!
# A080452: a(1) = 8, a(n) = smallest (nontrivial) multiple of a(n-1) containing n digits, a(n) not equal to 10*a(n-1).

The programs for A080452, there is no canonical definition to state claims against.
-/

/-! ## A080452.P6639234147002582542

`C(2, n²)+A080451(n+1)`
-/

namespace A080452.P6639234147002582542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n ^ 2) : ℤ) + A080451 (n + 1)

end

end A080452.P6639234147002582542

/-! ## A080452.P10845426207879053002

`A130706(n)+A080451(n+1)`
-/

namespace A080452.P10845426207879053002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 n + A080451 (n + 1)

end

end A080452.P10845426207879053002

/-! ## A080452.P10113677629627083700

`A080451(1+n)+A000079(n)%4`
-/

namespace A080452.P10113677629627083700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080451 (1 + n) + Int.tmod (A000079 n) 4

end

end A080452.P10113677629627083700

/-! ## A080452.P3399205362611502277

`A080451(n+1)+A278253(n+1)%3`
-/

namespace A080452.P3399205362611502277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080451 (n + 1) + Int.tmod (A278253 (n + 1)) 3

end

end A080452.P3399205362611502277

/-! ## A080452.P12643178879211459949

`A080451(n+1)+A080453(n+1)%4`
-/

namespace A080452.P12643178879211459949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080451 (n + 1) + Int.tmod (A080453 (n + 1)) 4

end

end A080452.P12643178879211459949

/-! ## A080452.P12262597782337454409

`A080451(n+1)+and(A059129(n), A080451(n+1))`
-/

namespace A080452.P12262597782337454409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080451 (n + 1) + Int.land (A059129 n) (A080451 (n + 1))

end

end A080452.P12262597782337454409

/-!
# A080453: a(1) = 9, a(n) = smallest (nontrivial) multiple of a(n-1) containing n digits, a(n) not equal to 10*a(n-1).

The programs for A080453, there is no canonical definition to state claims against.
-/

/-! ## A080453.P10542098102278666505

`A080447(n+1)+C(4, A052957(n))`
-/

namespace A080453.P10542098102278666505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080447 (n + 1) + (Nat.choose 4 (A052957 n).toNat : ℤ)

end

end A080453.P10542098102278666505

/-! ## A080453.P3543801006069062795

`A080446(n+1)+A080451(n+1)%8`
-/

namespace A080453.P3543801006069062795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080446 (n + 1) + Int.tmod (A080451 (n + 1)) 8

end

end A080453.P3543801006069062795

/-! ## A080453.P3318882172904243166

`lcm(3, A080446(n+1))+3*A130706(n)`
-/

namespace A080453.P3318882172904243166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 (A080446 (n + 1)) : ℤ) + 3 * A130706 n

end

end A080453.P3318882172904243166

/-! ## A080453.P13449615309554874219

`A161435(A123239(n+1))+A080448(n+1)`
-/

namespace A080453.P13449615309554874219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161435 (A123239 (n + 1)).toNat + A080448 (n + 1)

end

end A080453.P13449615309554874219

/-! ## A080453.P14450025025680810811

`A080447(n+1)+lcm(A130706(n), A278253(2*n+3))`
-/

namespace A080453.P14450025025680810811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080447 (n + 1) + (Int.lcm (A130706 n) (A278253 (2 * n + 3)) : ℤ)

end

end A080453.P14450025025680810811

/-! ## A080453.P565815686489184683

`A161435(∑[A278253(n+1)])+A080450(n+1)`
-/

namespace A080453.P565815686489184683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161435 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A080450 (n + 1)

end

end A080453.P565815686489184683

/-! ## A080453.P13340128058164437564

`A161435(A193507(n+1))+A080448(n+1)`
-/

namespace A080453.P13340128058164437564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161435 (A193507 (n + 1)).toNat + A080448 (n + 1)

end

end A080453.P13340128058164437564

/-! ## A080453.P2911520558339248514

`A161435(A193507(n+1))+and(-3, A080450(n+1))`
-/

namespace A080453.P2911520558339248514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161435 (A193507 (n + 1)).toNat + Int.land (-3) (A080450 (n + 1))

end

end A080453.P2911520558339248514

/-! ## A080453.P116730761152156280

`A161435(A193507(n+1))+A080447(1+n)+A000007(n)`
-/

namespace A080453.P116730761152156280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161435 (A193507 (n + 1)).toNat + (A080447 (1 + n) + A000007 n)

end

end A080453.P116730761152156280

/-! ## A080453.P16201376677494287366

`A161435(A193507(n+1))+A080446(n+1)+A000038(n)`
-/

namespace A080453.P16201376677494287366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161435 (A193507 (n + 1)).toNat + (A080446 (n + 1) + A000038 n)

end

end A080453.P16201376677494287366

/-!
# A080455: a(1)=1; for n>1, a(n) = a(n-1) if n is already in the sequence, a(n) = a(n-1) + 4 otherwise.

The programs for A080455, the canonical program `A080455.P13405805235993438621` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080455 has offset 1).

The definition of A080455 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080455.P13884799667056584299

`ogf((1+4x+4x^2+4x^3-x^4)/(1-x-x^4+x^5))`
-/

namespace A080455.P13884799667056584299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 4, 4, -1] [1, -1, 0, 0, -1, 1] n

end

end A080455.P13884799667056584299

namespace A080455

/-- `ogf((1+4x+4x^2+4x^3-x^4)/(1-x-x^4+x^5))` -/
def P13884799667056584299.Spec : Prop :=
  ∀ n, P13884799667056584299.a n = A080455 (n + 1)

end A080455

/-! ## A080455.P13405805235993438621

`4*(n+1)+1-4*floor((n+4)/4)`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080455

/-- `4*(n+1)+1-4*floor((n+4)/4)` -/
def P13405805235993438621.Spec : Prop :=
  ∀ n, P13405805235993438621.a n = A080455 (n + 1)

theorem P13405805235993438621.correct : P13405805235993438621.Spec := by
  intro n
  simp only [A080455, Nat.add_sub_cancel]

end A080455

/-! ## A080455.P18445176980298941755

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=5, a(2)=9, a(3)=13, a(4)=13`
-/

namespace A080455.P18445176980298941755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 9, 13, 13] fun n a =>
  a (n - 1) + a (n - 4) - a (n - 5)

end

end A080455.P18445176980298941755

namespace A080455

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P18445176980298941755.Spec : Prop :=
  ∀ n, P18445176980298941755.a n = A080455 (n + 1)

end A080455

/-! ## A080455.P14409993139011926094

`4-or(3, -(3*n))`
-/

namespace A080455.P14409993139011926094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - Int.lor 3 (-(3 * n : ℤ))

end

end A080455.P14409993139011926094

namespace A080455

/-- `4-or(3, -(3*n))` -/
def P14409993139011926094.Spec : Prop :=
  ∀ n, P14409993139011926094.a n = A080455 (n + 1)

end A080455

/-! ## A080455.P16538218606065939631

`or(1, ∑[5-gcd(4, n)])`
-/

namespace A080455.P16538218606065939631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (Nat.gcd 4 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080455.P16538218606065939631

namespace A080455

/-- `or(1, ∑[5-gcd(4, n)])` -/
def P16538218606065939631.Spec : Prop :=
  ∀ n, P16538218606065939631.a n = A080455 (n + 1)

end A080455

/-! ## A080455.P6473150562747748467

`∑[and(4, -n²)]+1`
-/

namespace A080455.P6473150562747748467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 4 (-(n ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A080455.P6473150562747748467

namespace A080455

/-- `∑[and(4, -n²)]+1` -/
def P6473150562747748467.Spec : Prop :=
  ∀ n, P6473150562747748467.a n = A080455 (n + 1)

end A080455

/-! ## A080455.P7700863307332535787

`fp[-(or(3, -n)/3)]`
-/

namespace A080455.P7700863307332535787
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((Int.lor 3 (-(n : ℤ)) : ℚ) / 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080455.P7700863307332535787

namespace A080455

/-- `fp[-(or(3, -n)/3)]` -/
def P7700863307332535787.Spec : Prop :=
  ∀ n, (P7700863307332535787.a n : ℤ) = A080455 (n + 1)

end A080455

/-! ## A080455.P13220058042714124068

`or(3, 3*(n+1))-2`
-/

namespace A080455.P13220058042714124068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 (3 * (n + 1)) : ℤ) - 2

end

end A080455.P13220058042714124068

namespace A080455

/-- `or(3, 3*(n+1))-2` -/
def P13220058042714124068.Spec : Prop :=
  ∀ n, P13220058042714124068.a n = A080455 (n + 1)

end A080455

/-! ## A080455.P3306977450898179354

`xor(2, or(3, 3*(n+1)))`
-/

namespace A080455.P3306977450898179354
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (Nat.lor 3 (3 * (n + 1)))

end

end A080455.P3306977450898179354

namespace A080455

/-- `xor(2, or(3, 3*(n+1)))` -/
def P3306977450898179354.Spec : Prop :=
  ∀ n, (P3306977450898179354.a n : ℤ) = A080455 (n + 1)

end A080455

/-! ## A080455.P3920582754394745114

`n%4+3*n+1`
-/

namespace A080455.P3920582754394745114
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 4 + 3 * n + 1

end

end A080455.P3920582754394745114

namespace A080455

/-- `n%4+3*n+1` -/
def P3920582754394745114.Spec : Prop :=
  ∀ n, (P3920582754394745114.a n : ℤ) = A080455 (n + 1)

end A080455

/-! ## A080455.P5716304593821118221

`∑[and(2, lcm(2, n))²]+1`
-/

namespace A080455.P5716304593821118221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (Nat.lcm 2 n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A080455.P5716304593821118221

namespace A080455

/-- `∑[and(2, lcm(2, n))²]+1` -/
def P5716304593821118221.Spec : Prop :=
  ∀ n, (P5716304593821118221.a n : ℤ) = A080455 (n + 1)

end A080455

/-! ## A080455.P3751581721534419964

`a(n-4)+12` with `a(0)=1, a(1)=5, a(2)=9, a(3)=13`
-/

namespace A080455.P3751581721534419964
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 9, 13] fun n a =>
  a (n - 4) + 12

end

end A080455.P3751581721534419964

namespace A080455

/-- `a(n-4)+12` -/
def P3751581721534419964.Spec : Prop :=
  ∀ n, (P3751581721534419964.a n : ℤ) = A080455 (n + 1)

end A080455

/-! ## A080455.P13758516296921489563

`and(3*(n+1), -4)+1`
-/

namespace A080455.P13758516296921489563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (3 * (n + 1) : ℤ) (-4) + 1

end

end A080455.P13758516296921489563

namespace A080455

/-- `and(3*(n+1), -4)+1` -/
def P13758516296921489563.Spec : Prop :=
  ∀ n, P13758516296921489563.a n = A080455 (n + 1)

end A080455

/-! ## A080455.P13465810232158758000

`fp[(or(3, n-1)-2)/3]`
-/

namespace A080455.P13465810232158758000
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 3 ((n : ℤ) - 1) - 2 : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080455.P13465810232158758000

namespace A080455

/-- `fp[(or(3, n-1)-2)/3]` -/
def P13465810232158758000.Spec : Prop :=
  ∀ n, (P13465810232158758000.a n : ℤ) = A080455 (n + 1)

end A080455

/-! ## A080455.P14447417801445003185

`fp[(xor(3, n-1)-2)/3]`
-/

namespace A080455.P14447417801445003185
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor 3 ((n : ℤ) - 1) - 2 : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080455.P14447417801445003185

namespace A080455

/-- `fp[(xor(3, n-1)-2)/3]` -/
def P14447417801445003185.Spec : Prop :=
  ∀ n, (P14447417801445003185.a n : ℤ) = A080455 (n + 1)

end A080455

/-! ## A080455.P2815196170613625721

`5*(n+1)-record[xor(4, n)]`
-/

namespace A080455.P2815196170613625721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 4 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * (n + 1) : ℤ) - (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ)

end

end A080455.P2815196170613625721

namespace A080455

/-- `5*(n+1)-record[xor(4, n)]` -/
def P2815196170613625721.Spec : Prop :=
  ∀ n, P2815196170613625721.a n = A080455 (n + 1)

end A080455

/-! ## A080455.P9283511566657872824

`fp[n/(and(3, n-1)+3)]`
-/

namespace A080455.P9283511566657872824
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.land 3 ((n : ℤ) - 1) + 3 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080455.P9283511566657872824

namespace A080455

/-- `fp[n/(and(3, n-1)+3)]` -/
def P9283511566657872824.Spec : Prop :=
  ∀ n, (P9283511566657872824.a n : ℤ) = A080455 (n + 1)

end A080455

/-! ## A080455.P17697837323422357379

`fp[(n-and(3, n-1))/3]`
-/

namespace A080455.P17697837323422357379
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - Int.land 3 ((n : ℤ) - 1) : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080455.P17697837323422357379

namespace A080455

/-- `fp[(n-and(3, n-1))/3]` -/
def P17697837323422357379.Spec : Prop :=
  ∀ n, (P17697837323422357379.a n : ℤ) = A080455 (n + 1)

end A080455

/-! ## A080455.P8879647948410724379

`fp[n/(lcm(4, n+3)-n)]`
-/

namespace A080455.P8879647948410724379
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((Nat.lcm 4 (n + 3) : ℤ) - (n : ℤ) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080455.P8879647948410724379

namespace A080455

/-- `fp[n/(lcm(4, n+3)-n)]` -/
def P8879647948410724379.Spec : Prop :=
  ∀ n, (P8879647948410724379.a n : ℤ) = A080455 (n + 1)

end A080455

/-! ## A080455.P17399923842140973156

`fp[n/xor(-n, -(n+3))]`
-/

namespace A080455.P17399923842140973156
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.xor (-(n : ℤ)) (-(n + 3 : ℤ)) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080455.P17399923842140973156

namespace A080455

/-- `fp[n/xor(-n, -(n+3))]` -/
def P17399923842140973156.Spec : Prop :=
  ∀ n, (P17399923842140973156.a n : ℤ) = A080455 (n + 1)

end A080455

/-!
# A080456: a(1) = a(2) = 2; for n > 2, a(n) = a(n-1) if n is already in the sequence, a(n) = a(n-1) + 4 otherwise.

The programs for A080456, the canonical program `A080456.P13600502269770630097` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080456 has offset 1).

The definition of A080456 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080456.P8558407901400001478

`ogf((2+4x^2+4x^3+2x^4+4x^5-4x^6)/(1-x-x^4+x^5))`
-/

namespace A080456.P8558407901400001478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, 4, 4, 2, 4, -4] [1, -1, 0, 0, -1, 1] n

end

end A080456.P8558407901400001478

namespace A080456

/-- `ogf((2+4x^2+4x^3+2x^4+4x^5-4x^6)/(1-x-x^4+x^5))` -/
def P8558407901400001478.Spec : Prop :=
  ∀ n, P8558407901400001478.a n = A080456 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8558407901400001478.correct : P8558407901400001478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080456, Nat.add_sub_cancel, A080456.P8558407901400001478.a, A080456.P13600502269770630097.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080456

/-! ## A080456.P13600502269770630097

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=2, a(1)=2, a(2)=6, a(3)=10, a(4)=14, a(5)=18, a(6)=18`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080456

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P13600502269770630097.Spec : Prop :=
  ∀ n, P13600502269770630097.a n = A080456 (n + 1)

theorem P13600502269770630097.correct : P13600502269770630097.Spec := by
  intro n
  simp only [A080456, Nat.add_sub_cancel]

end A080456

/-! ## A080456.P4717503824046450206

`abs((n-2)%4+3*n)`
-/

namespace A080456.P4717503824046450206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod ((n : ℤ) - 2) 4 + (3 * n : ℤ)|

end

end A080456.P4717503824046450206

namespace A080456

/-- `abs((n-2)%4+3*n)` -/
def P4717503824046450206.Spec : Prop :=
  ∀ n, P4717503824046450206.a n = A080456 (n + 1)

end A080456

/-! ## A080456.P3809754725214523592

`∑[floor(a(n-4))]` with `a(0)=2, a(1)=0, a(2)=4, a(3)=4, a(4)=4, a(5)=4, a(6)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A080456.P3809754725214523592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 4, 4, 4, 4, 0] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080456.P3809754725214523592

namespace A080456

/-- `∑[floor(a(n-4))]` -/
def P3809754725214523592.Spec : Prop :=
  ∀ n, (P3809754725214523592.a n : ℤ) = A080456 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3809754725214523592.correct : P3809754725214523592.Spec := by
  sequence_tactic Tactics.keepers_merged [A080456] [A080456.P3809754725214523592.f1, A080456.P3809754725214523592.a, A080456.P13600502269770630097.a] []

end A080456

/-! ## A080456.P7675564326893870073

`(a(n-1)+n)%4+3*n` with `a(0)=2, a(1)=2`
-/

namespace A080456.P7675564326893870073
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n a =>
  (a (n - 1) + n) % 4 + 3 * n

end

end A080456.P7675564326893870073

namespace A080456

/-- `(a(n-1)+n)%4+3*n` -/
def P7675564326893870073.Spec : Prop :=
  ∀ n, (P7675564326893870073.a n : ℤ) = A080456 (n + 1)

end A080456

/-! ## A080456.P10990062385167481959

`and(3, a(n-1)+n)+3*n` with `a(0)=2, a(1)=2`
-/

namespace A080456.P10990062385167481959
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n a =>
  Nat.land 3 (a (n - 1) + n) + 3 * n

end

end A080456.P10990062385167481959

namespace A080456

/-- `and(3, a(n-1)+n)+3*n` -/
def P10990062385167481959.Spec : Prop :=
  ∀ n, (P10990062385167481959.a n : ℤ) = A080456 (n + 1)

end A080456

/-! ## A080456.P5397641527593587064

`and(3, a(n-1)+n)+n+n+n` with `a(0)=2, a(1)=2`
-/

namespace A080456.P5397641527593587064
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n a =>
  Nat.land 3 (a (n - 1) + n) + n + n + n

end

end A080456.P5397641527593587064

namespace A080456

/-- `and(3, a(n-1)+n)+n+n+n` -/
def P5397641527593587064.Spec : Prop :=
  ∀ n, (P5397641527593587064.a n : ℤ) = A080456 (n + 1)

end A080456

/-! ## A080456.P6242451645674831351

`a(n-1)+3-or(3, a(n-1)-3*n)` with `a(0)=2, a(1)=2`
-/

namespace A080456.P6242451645674831351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 1) + (3 - Int.lor 3 (a (n - 1) - (3 * n : ℤ)))

end

end A080456.P6242451645674831351

namespace A080456

/-- `a(n-1)+3-or(3, a(n-1)-3*n)` -/
def P6242451645674831351.Spec : Prop :=
  ∀ n, P6242451645674831351.a n = A080456 (n + 1)

end A080456

/-! ## A080456.P7827360754942183047

`3-(or(3, a(n-1)-3*n)-a(n-1))` with `a(0)=2, a(1)=2`
-/

namespace A080456.P7827360754942183047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  3 - (Int.lor 3 (a (n - 1) - (3 * n : ℤ)) - a (n - 1))

end

end A080456.P7827360754942183047

namespace A080456

/-- `3-(or(3, a(n-1)-3*n)-a(n-1))` -/
def P7827360754942183047.Spec : Prop :=
  ∀ n, P7827360754942183047.a n = A080456 (n + 1)

end A080456

/-! ## A080456.P17308029054704675333

`or(2, ∑[and(6, A266449(n))])`
-/

namespace A080456.P17308029054704675333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 6 (A266449 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080456.P17308029054704675333

namespace A080456

/-- `or(2, ∑[and(6, A266449(n))])` -/
def P17308029054704675333.Spec : Prop :=
  ∀ n, P17308029054704675333.a n = A080456 (n + 1)

end A080456

/-! ## A080456.P4288496867571658230

`A014601(A014601(n)-A018837(n))+2`
-/

namespace A080456.P4288496867571658230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014601 (A014601 n - A018837 n).toNat + 2

end

end A080456.P4288496867571658230

namespace A080456

/-- `A014601(A014601(n)-A018837(n))+2` -/
def P4288496867571658230.Spec : Prop :=
  ∀ n, P4288496867571658230.a n = A080456 (n + 1)

end A080456

/-! ## A080456.P6069095182350003051

`2*A267458(A267530(n)+n)`
-/

namespace A080456.P6069095182350003051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A267458 (A267530 n + (n : ℤ)).toNat

end

end A080456.P6069095182350003051

namespace A080456

/-- `2*A267458(A267530(n)+n)` -/
def P6069095182350003051.Spec : Prop :=
  ∀ n, P6069095182350003051.a n = A080456 (n + 1)

end A080456

/-! ## A080456.P9813851253996685364

`2*A109613(lt[A347558(n+1), A347538(n+7)])`
-/

namespace A080456.P9813851253996685364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347558 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347538 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A109613 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A080456.P9813851253996685364

namespace A080456

/-- `2*A109613(lt[A347558(n+1), A347538(n+7)])` -/
def P9813851253996685364.Spec : Prop :=
  ∀ n, P9813851253996685364.a n = A080456 (n + 1)

end A080456

/-! ## A080456.P11814924498713408197

`or(2, ∑[A267160(A267160(2*n))])`
-/

namespace A080456.P11814924498713408197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267160 (A267160 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080456.P11814924498713408197

namespace A080456

/-- `or(2, ∑[A267160(A267160(2*n))])` -/
def P11814924498713408197.Spec : Prop :=
  ∀ n, P11814924498713408197.a n = A080456 (n + 1)

end A080456

/-! ## A080456.P964382637387673742

`A016825(A002265(3*n+1)%A255047(n))`
-/

namespace A080456.P964382637387673742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 (Int.tmod (A002265 (3 * n + 1)) (A255047 n)).toNat

end

end A080456.P964382637387673742

namespace A080456

/-- `A016825(A002265(3*n+1)%A255047(n))` -/
def P964382637387673742.Spec : Prop :=
  ∀ n, P964382637387673742.a n = A080456 (n + 1)

end A080456

/-! ## A080456.P1527916812182031915

`and(A080457(n+1), A143960(n+1))`
-/

namespace A080456.P1527916812182031915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A080457 (n + 1)) (A143960 (n + 1))

end

end A080456.P1527916812182031915

namespace A080456

/-- `and(A080457(n+1), A143960(n+1))` -/
def P1527916812182031915.Spec : Prop :=
  ∀ n, P1527916812182031915.a n = A080456 (n + 1)

end A080456

/-! ## A080456.P11110629173699174835

`and(3*n+1, A086573(n)-2)+2`
-/

namespace A080456.P11110629173699174835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (3 * n + 1 : ℤ) (A086573 n - 2) + 2

end

end A080456.P11110629173699174835

namespace A080456

/-- `and(3*n+1, A086573(n)-2)+2` -/
def P11110629173699174835.Spec : Prop :=
  ∀ n, P11110629173699174835.a n = A080456 (n + 1)

end A080456

/-!
# A080457: a(1)=3; for n>1, a(n)=a(n-1) if n is already in the sequence, a(n)=a(n-1)+4 otherwise.

The programs for A080457, the canonical program `A080457.P249132887982472549` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080457 has offset 1).

The definition of A080457 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080457.P2983362071662641465

`ogf((3+4x+4x^3+x^4)/(1-x-x^4+x^5))`
-/

namespace A080457.P2983362071662641465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 4, 0, 4, 1] [1, -1, 0, 0, -1, 1] n

end

end A080457.P2983362071662641465

namespace A080457

/-- `ogf((3+4x+4x^3+x^4)/(1-x-x^4+x^5))` -/
def P2983362071662641465.Spec : Prop :=
  ∀ n, P2983362071662641465.a n = A080457 (n + 1)

end A080457

/-! ## A080457.P249132887982472549

`3+4*(n-1-floor((n-2)/4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080457

/-- `3+4*(n-1-floor((n-2)/4))` -/
def P249132887982472549.Spec : Prop :=
  ∀ n, P249132887982472549.a n = A080457 (n + 1)

theorem P249132887982472549.correct : P249132887982472549.Spec := by
  intro n
  simp only [A080457, Nat.add_sub_cancel]

end A080457

/-! ## A080457.P1806352966835810594

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=3, a(1)=7, a(2)=7, a(3)=11, a(4)=15`
-/

namespace A080457.P1806352966835810594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 7, 7, 11, 15] fun n a =>
  a (n - 1) + a (n - 4) - a (n - 5)

end

end A080457.P1806352966835810594

namespace A080457

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P1806352966835810594.Spec : Prop :=
  ∀ n, P1806352966835810594.a n = A080457 (n + 1)

end A080457

/-! ## A080457.P716417925073650274

`or(3, 1+3*n)`
-/

namespace A080457.P716417925073650274
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (1 + 3 * n)

end

end A080457.P716417925073650274

namespace A080457

/-- `or(3, 1+3*n)` -/
def P716417925073650274.Spec : Prop :=
  ∀ n, (P716417925073650274.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P10759989625443315698

`fp[or(3, n)/3]+3`
-/

namespace A080457.P10759989625443315698
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 n : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 + 3

end

end A080457.P10759989625443315698

namespace A080457

/-- `fp[or(3, n)/3]+3` -/
def P10759989625443315698.Spec : Prop :=
  ∀ n, (P10759989625443315698.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P2303635369943296506

`fp[or(3, n-3)/3]`
-/

namespace A080457.P2303635369943296506
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 3 ((n : ℤ) - 3) : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080457.P2303635369943296506

namespace A080457

/-- `fp[or(3, n-3)/3]` -/
def P2303635369943296506.Spec : Prop :=
  ∀ n, (P2303635369943296506.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P11884041928278972234

`fp[xor(3, n)/3]+3`
-/

namespace A080457.P11884041928278972234
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 3 n : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 + 3

end

end A080457.P11884041928278972234

namespace A080457

/-- `fp[xor(3, n)/3]+3` -/
def P11884041928278972234.Spec : Prop :=
  ∀ n, (P11884041928278972234.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P15871940832790121673

`fp[xor(3, n-3)/3]`
-/

namespace A080457.P15871940832790121673
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor 3 ((n : ℤ) - 3) : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080457.P15871940832790121673

namespace A080457

/-- `fp[xor(3, n-3)/3]` -/
def P15871940832790121673.Spec : Prop :=
  ∀ n, (P15871940832790121673.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P14970695933869920209

`xor(3, fp[xor(3, n)/3])`
-/

namespace A080457.P14970695933869920209
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 3 n : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0)

end

end A080457.P14970695933869920209

namespace A080457

/-- `xor(3, fp[xor(3, n)/3])` -/
def P14970695933869920209.Spec : Prop :=
  ∀ n, (P14970695933869920209.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P7734205197807186530

`abs(or(3, Δ[n²]+n))`
-/

namespace A080457.P7734205197807186530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 3 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n : ℤ))|

end

end A080457.P7734205197807186530

namespace A080457

/-- `abs(or(3, Δ[n²]+n))` -/
def P7734205197807186530.Spec : Prop :=
  ∀ n, P7734205197807186530.a n = A080457 (n + 1)

end A080457

/-! ## A080457.P2743778962456512424

`∑[and(4, n²-2)]-1`
-/

namespace A080457.P2743778962456512424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 4 ((n ^ 2 : ℤ) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A080457.P2743778962456512424

namespace A080457

/-- `∑[and(4, n²-2)]-1` -/
def P2743778962456512424.Spec : Prop :=
  ∀ n, P2743778962456512424.a n = A080457 (n + 1)

end A080457

/-! ## A080457.P16722770773777524679

`a(n-4)+12` with `a(0)=3, a(1)=7, a(2)=7, a(3)=11`
-/

namespace A080457.P16722770773777524679
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 7, 7, 11] fun n a =>
  a (n - 4) + 12

end

end A080457.P16722770773777524679

namespace A080457

/-- `a(n-4)+12` -/
def P16722770773777524679.Spec : Prop :=
  ∀ n, (P16722770773777524679.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P10406505686543891592

`and(3*(n+3), -4)-5`
-/

namespace A080457.P10406505686543891592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (3 * (n + 3) : ℤ) (-4) - 5

end

end A080457.P10406505686543891592

namespace A080457

/-- `and(3*(n+3), -4)-5` -/
def P10406505686543891592.Spec : Prop :=
  ∀ n, P10406505686543891592.a n = A080457 (n + 1)

end A080457

/-! ## A080457.P8527049853433912576

`fp[(n-and(3, n+1))/3]`
-/

namespace A080457.P8527049853433912576
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - (Nat.land 3 (n + 1) : ℤ) : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080457.P8527049853433912576

namespace A080457

/-- `fp[(n-and(3, n+1))/3]` -/
def P8527049853433912576.Spec : Prop :=
  ∀ n, (P8527049853433912576.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P17159334286304056438

`∑[floor(a(n-4))]` with `a(0)=3, a(1)=4, a(2)=0, a(3)=4, a(4)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A080457.P17159334286304056438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 4, 0, 4, 4] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080457.P17159334286304056438

namespace A080457

/-- `∑[floor(a(n-4))]` -/
def P17159334286304056438.Spec : Prop :=
  ∀ n, (P17159334286304056438.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P16292996233125199866

`(n+2)%4+3*n+1`
-/

namespace A080457.P16292996233125199866
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) % 4 + 3 * n + 1

end

end A080457.P16292996233125199866

namespace A080457

/-- `(n+2)%4+3*n+1` -/
def P16292996233125199866.Spec : Prop :=
  ∀ n, (P16292996233125199866.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P1716472455358629742

`xor(3, and(2*n+1+n, -4))`
-/

namespace A080457.P1716472455358629742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (Int.land (2 * n + 1 + n : ℤ) (-4))

end

end A080457.P1716472455358629742

namespace A080457

/-- `xor(3, and(2*n+1+n, -4))` -/
def P1716472455358629742.Spec : Prop :=
  ∀ n, P1716472455358629742.a n = A080457 (n + 1)

end A080457

/-! ## A080457.P16151720414740370198

`∑[(a(n-4)/2)²]` with `a(0)=3, a(1)=4, a(2)=0, a(3)=4, a(4)=4`
-/

namespace A080457.P16151720414740370198
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [3, 4, 0, 4, 4] fun n f1 =>
  (f1 (n - 4) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080457.P16151720414740370198

namespace A080457

/-- `∑[(a(n-4)/2)²]` -/
def P16151720414740370198.Spec : Prop :=
  ∀ n, P16151720414740370198.a n = (A080457 (n + 1) : ℚ)

end A080457

/-! ## A080457.P15862724398769267990

`and(3, n+2)+2*n+1+n`
-/

namespace A080457.P15862724398769267990
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 3 (n + 2) + (2 * n + 1) + n

end

end A080457.P15862724398769267990

namespace A080457

/-- `and(3, n+2)+2*n+1+n` -/
def P15862724398769267990.Spec : Prop :=
  ∀ n, (P15862724398769267990.a n : ℤ) = A080457 (n + 1)

end A080457

/-! ## A080457.P10583876954619138437

`fp[(2*n+1-lcm(4, n+1))/3]`
-/

namespace A080457.P10583876954619138437
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1 : ℤ) - (Nat.lcm 4 (n + 1) : ℤ) : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080457.P10583876954619138437

namespace A080457

/-- `fp[(2*n+1-lcm(4, n+1))/3]` -/
def P10583876954619138437.Spec : Prop :=
  ∀ n, (P10583876954619138437.a n : ℤ) = A080457 (n + 1)

end A080457

/-!
# A080458: a(1)=4; for n>1, a(n)=a(n-1) if n is already in the sequence, a(n)=a(n-1)+4 otherwise.

The programs for A080458, the canonical program `A080458.P908684321239742397` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080458 has offset 1).

The definition of A080458 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080458.P12935821407263722082

`ogf((4+4x+4x^2)/(1-x-x^4+x^5))`
-/

namespace A080458.P12935821407263722082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 4, 4] [1, -1, 0, 0, -1, 1] n

end

end A080458.P12935821407263722082

namespace A080458

/-- `ogf((4+4x+4x^2)/(1-x-x^4+x^5))` -/
def P12935821407263722082.Spec : Prop :=
  ∀ n, P12935821407263722082.a n = A080458 (n + 1)

end A080458

/-! ## A080458.P908684321239742397

`4+4*(n-1-floor((n-3)/4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080458

/-- `4+4*(n-1-floor((n-3)/4))` -/
def P908684321239742397.Spec : Prop :=
  ∀ n, P908684321239742397.a n = A080458 (n + 1)

theorem P908684321239742397.correct : P908684321239742397.Spec := by
  intro n
  simp only [A080458, Nat.add_sub_cancel]

end A080458

/-! ## A080458.P6303903807078935860

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=4, a(1)=8, a(2)=12, a(3)=12, a(4)=16`
-/

namespace A080458.P6303903807078935860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 8, 12, 12, 16] fun n a =>
  a (n - 1) + a (n - 4) - a (n - 5)

end

end A080458.P6303903807078935860

namespace A080458

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P6303903807078935860.Spec : Prop :=
  ∀ n, P6303903807078935860.a n = A080458 (n + 1)

end A080458

/-! ## A080458.P7950064620690032588

`(6*(n+1)-(-1)^(n+1)-2*sqrt(2)*sin(π*(n+1)/2+π/4)+3)/2`
-/

namespace A080458.P7950064620690032588
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((6 * (n + 1) : ℤ) - (-1) ^ (n + 1) : ℝ) - 2 * Real.sqrt (2 : ℝ) * Real.sin (Real.pi * (n + 1 : ℝ) / 2 + Real.pi / 4) + 3) / 2

end

end A080458.P7950064620690032588

namespace A080458

/-- `(6*(n+1)-(-1)^(n+1)-2*sqrt(2)*sin(π*(n+1)/2+π/4)+3)/2` -/
def P7950064620690032588.Spec : Prop :=
  ∀ n, P7950064620690032588.a n = (A080458 (n + 1) : ℝ)

end A080458

/-! ## A080458.P10795015851451780257

`∑[4-Δ[or(3, n)]]`
-/

namespace A080458.P10795015851451780257
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080458.P10795015851451780257

namespace A080458

/-- `∑[4-Δ[or(3, n)]]` -/
def P10795015851451780257.Spec : Prop :=
  ∀ n, P10795015851451780257.a n = A080458 (n + 1)

end A080458

/-! ## A080458.P12976746306087758184

`∑[and(4, ∑[gcd(4, n)])]`
-/

namespace A080458.P12976746306087758184
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 4 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 4 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080458.P12976746306087758184

namespace A080458

/-- `∑[and(4, ∑[gcd(4, n)])]` -/
def P12976746306087758184.Spec : Prop :=
  ∀ n, (P12976746306087758184.a n : ℤ) = A080458 (n + 1)

end A080458

/-! ## A080458.P11653477563876786711

`and(-4, 3*(n+2))`
-/

namespace A080458.P11653477563876786711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-4) (3 * (n + 2) : ℤ)

end

end A080458.P11653477563876786711

namespace A080458

/-- `and(-4, 3*(n+2))` -/
def P11653477563876786711.Spec : Prop :=
  ∀ n, P11653477563876786711.a n = A080458 (n + 1)

end A080458

/-! ## A080458.P4540405488978708145

`∑[and(4, or(4, n)+1)]`
-/

namespace A080458.P4540405488978708145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 4 (Nat.lor 4 n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080458.P4540405488978708145

namespace A080458

/-- `∑[and(4, or(4, n)+1)]` -/
def P4540405488978708145.Spec : Prop :=
  ∀ n, (P4540405488978708145.a n : ℤ) = A080458 (n + 1)

end A080458

/-! ## A080458.P5911498168303577415

`∑[and(4, and(3, n)-3)]`
-/

namespace A080458.P5911498168303577415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 4 ((Nat.land 3 n : ℤ) - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080458.P5911498168303577415

namespace A080458

/-- `∑[and(4, and(3, n)-3)]` -/
def P5911498168303577415.Spec : Prop :=
  ∀ n, P5911498168303577415.a n = A080458 (n + 1)

end A080458

/-! ## A080458.P3547445052824856704

`fp[(or(3, n)-5)/3]`
-/

namespace A080458.P3547445052824856704
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 3 n : ℤ) - 5 : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080458.P3547445052824856704

namespace A080458

/-- `fp[(or(3, n)-5)/3]` -/
def P3547445052824856704.Spec : Prop :=
  ∀ n, (P3547445052824856704.a n : ℤ) = A080458 (n + 1)

end A080458

/-! ## A080458.P13525374497037521966

`fp[(xor(3, n)-5)/3]`
-/

namespace A080458.P13525374497037521966
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.xor 3 n : ℤ) - 5 : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080458.P13525374497037521966

namespace A080458

/-- `fp[(xor(3, n)-5)/3]` -/
def P13525374497037521966.Spec : Prop :=
  ∀ n, (P13525374497037521966.a n : ℤ) = A080458 (n + 1)

end A080458

/-! ## A080458.P6568111319068205831

`∑[and(4, -(n+1)²)]`
-/

namespace A080458.P6568111319068205831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 4 (-((n + 1) ^ 2 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080458.P6568111319068205831

namespace A080458

/-- `∑[and(4, -(n+1)²)]` -/
def P6568111319068205831.Spec : Prop :=
  ∀ n, P6568111319068205831.a n = A080458 (n + 1)

end A080458

/-! ## A080458.P12570095350628385715

`∑[C(4, xor(n, n+1))]`
-/

namespace A080458.P12570095350628385715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 4 (Nat.xor n (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080458.P12570095350628385715

namespace A080458

/-- `∑[C(4, xor(n, n+1))]` -/
def P12570095350628385715.Spec : Prop :=
  ∀ n, (P12570095350628385715.a n : ℤ) = A080458 (n + 1)

end A080458

/-! ## A080458.P5559755603944979658

`or(3, 3*(n+2))-3`
-/

namespace A080458.P5559755603944979658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 (3 * (n + 2)) : ℤ) - 3

end

end A080458.P5559755603944979658

namespace A080458

/-- `or(3, 3*(n+2))-3` -/
def P5559755603944979658.Spec : Prop :=
  ∀ n, P5559755603944979658.a n = A080458 (n + 1)

end A080458

/-! ## A080458.P13532830239516717744

`xor(3, or(3, 3*(n+2)))`
-/

namespace A080458.P13532830239516717744
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (Nat.lor 3 (3 * (n + 2)))

end

end A080458.P13532830239516717744

namespace A080458

/-- `xor(3, or(3, 3*(n+2)))` -/
def P13532830239516717744.Spec : Prop :=
  ∀ n, (P13532830239516717744.a n : ℤ) = A080458 (n + 1)

end A080458

/-! ## A080458.P11317668764766629613

`∑[(lcm(2, n+1)%4)²]`
-/

namespace A080458.P11317668764766629613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (n + 1) % 4) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080458.P11317668764766629613

namespace A080458

/-- `∑[(lcm(2, n+1)%4)²]` -/
def P11317668764766629613.Spec : Prop :=
  ∀ n, (P11317668764766629613.a n : ℤ) = A080458 (n + 1)

end A080458

/-! ## A080458.P14707341372434834576

`∑[lcm(4, (3-n)²%8)]`
-/

namespace A080458.P14707341372434834576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (Int.tmod ((3 - (n : ℤ)) ^ 2) 8)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080458.P14707341372434834576

namespace A080458

/-- `∑[lcm(4, (3-n)²%8)]` -/
def P14707341372434834576.Spec : Prop :=
  ∀ n, (P14707341372434834576.a n : ℤ) = A080458 (n + 1)

end A080458

/-! ## A080458.P3111149107378680464

`a(n-4)+12` with `a(0)=4, a(1)=8, a(2)=12, a(3)=12`
-/

namespace A080458.P3111149107378680464
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 8, 12, 12] fun n a =>
  a (n - 4) + 12

end

end A080458.P3111149107378680464

namespace A080458

/-- `a(n-4)+12` -/
def P3111149107378680464.Spec : Prop :=
  ∀ n, (P3111149107378680464.a n : ℤ) = A080458 (n + 1)

end A080458

/-! ## A080458.P1931316618942677557

`∑[floor(a(n-4))]` with `a(0)=4, a(1)=4, a(2)=4, a(3)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A080458.P1931316618942677557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 4, 4, 0] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080458.P1931316618942677557

namespace A080458

/-- `∑[floor(a(n-4))]` -/
def P1931316618942677557.Spec : Prop :=
  ∀ n, (P1931316618942677557.a n : ℤ) = A080458 (n + 1)

end A080458

/-! ## A080458.P13552026282418063924

`4*(n+1)-fp[xor(3, n)]`
-/

namespace A080458.P13552026282418063924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) - (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ)

end

end A080458.P13552026282418063924

namespace A080458

/-- `4*(n+1)-fp[xor(3, n)]` -/
def P13552026282418063924.Spec : Prop :=
  ∀ n, P13552026282418063924.a n = A080458 (n + 1)

end A080458

/-!
# A080459: Trans-Harshad numerals: base-10 numerals that represent positive Harshad numbers in every base in which they occur.

The programs for A080459, there is no canonical definition to state claims against.
-/

/-! ## A080459.P17677517224617556298

`∩[A113586(n+1), A328273(n+1)]`
-/

namespace A080459.P17677517224617556298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113586 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080459.P17677517224617556298

/-! ## A080459.P9970238408589059394

`∩[A113586(n+1), A357769(n+1)]`
-/

namespace A080459.P9970238408589059394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113586 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080459.P9970238408589059394

/-! ## A080459.P8556188706041741655

`∩[A125289(n+1), A357769(n+1)]`
-/

namespace A080459.P8556188706041741655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125289 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080459.P8556188706041741655

/-! ## A080459.P10885679953667889609

`eq[A000007(n), A347470(n)]`
-/

namespace A080459.P10885679953667889609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347470 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A080459.P10885679953667889609

/-!
# A080460: a(1) = 2; for n > 1, a(n) = a(n-1) if n is already in the sequence, a(n) = a(n-1) + 4 otherwise.

The programs for A080460, the canonical program `A080460.P4419522860548821570` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080460 has offset 1).

The definition of A080460 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080460.P2415134443956004331

`ogf((2+4x^2+4x^3+2x^4)/(1-x-x^4+x^5))`
-/

namespace A080460.P2415134443956004331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, 4, 4, 2] [1, -1, 0, 0, -1, 1] n

end

end A080460.P2415134443956004331

namespace A080460

/-- `ogf((2+4x^2+4x^3+2x^4)/(1-x-x^4+x^5))` -/
def P2415134443956004331.Spec : Prop :=
  ∀ n, P2415134443956004331.a n = A080460 (n + 1)

end A080460

/-! ## A080460.P4419522860548821570

`2+4*(n-1-floor((n-1)/4))`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080460

/-- `2+4*(n-1-floor((n-1)/4))` -/
def P4419522860548821570.Spec : Prop :=
  ∀ n, P4419522860548821570.a n = A080460 (n + 1)

theorem P4419522860548821570.correct : P4419522860548821570.Spec := by
  intro n
  simp only [A080460, Nat.add_sub_cancel]

end A080460

/-! ## A080460.P9284198794915053616

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=2, a(1)=2, a(2)=6, a(3)=10, a(4)=14`
-/

namespace A080460.P9284198794915053616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 6, 10, 14] fun n a =>
  a (n - 1) + a (n - 4) - a (n - 5)

end

end A080460.P9284198794915053616

namespace A080460

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P9284198794915053616.Spec : Prop :=
  ∀ n, P9284198794915053616.a n = A080460 (n + 1)

end A080460

/-! ## A080460.P1570183829665271031

`(6*(n+1)-(-1)^(n+1)+2*sqrt(2)*sin(π*(n+1)/2+π/4)-5)/2`
-/

namespace A080460.P1570183829665271031
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((6 * (n + 1) : ℤ) - (-1) ^ (n + 1) : ℝ) + 2 * Real.sqrt (2 : ℝ) * Real.sin (Real.pi * (n + 1 : ℝ) / 2 + Real.pi / 4) - 5) / 2

end

end A080460.P1570183829665271031

namespace A080460

/-- `(6*(n+1)-(-1)^(n+1)+2*sqrt(2)*sin(π*(n+1)/2+π/4)-5)/2` -/
def P1570183829665271031.Spec : Prop :=
  ∀ n, P1570183829665271031.a n = (A080460 (n + 1) : ℝ)

end A080460

/-! ## A080460.P92202049404282770

`or(3, 3*n)-1`
-/

namespace A080460.P92202049404282770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 (3 * n) : ℤ) - 1

end

end A080460.P92202049404282770

namespace A080460

/-- `or(3, 3*n)-1` -/
def P92202049404282770.Spec : Prop :=
  ∀ n, P92202049404282770.a n = A080460 (n + 1)

end A080460

/-! ## A080460.P10977148076740128232

`xor(1, or(3, 3*n))`
-/

namespace A080460.P10977148076740128232
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (Nat.lor 3 (3 * n))

end

end A080460.P10977148076740128232

namespace A080460

/-- `xor(1, or(3, 3*n))` -/
def P10977148076740128232.Spec : Prop :=
  ∀ n, (P10977148076740128232.a n : ℤ) = A080460 (n + 1)

end A080460

/-! ## A080460.P15620911580566331728

`or(2, and(3*n, -2))`
-/

namespace A080460.P15620911580566331728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (Int.land (3 * n : ℤ) (-2))

end

end A080460.P15620911580566331728

namespace A080460

/-- `or(2, and(3*n, -2))` -/
def P15620911580566331728.Spec : Prop :=
  ∀ n, P15620911580566331728.a n = A080460 (n + 1)

end A080460

/-! ## A080460.P14196211019907404534

`and(3*n, -4)+2`
-/

namespace A080460.P14196211019907404534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (3 * n : ℤ) (-4) + 2

end

end A080460.P14196211019907404534

namespace A080460

/-- `and(3*n, -4)+2` -/
def P14196211019907404534.Spec : Prop :=
  ∀ n, P14196211019907404534.a n = A080460 (n + 1)

end A080460

/-! ## A080460.P14816504543658112706

`xor(2, and(3*n, -4))`
-/

namespace A080460.P14816504543658112706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (Int.land (3 * n : ℤ) (-4))

end

end A080460.P14816504543658112706

namespace A080460

/-- `xor(2, and(3*n, -4))` -/
def P14816504543658112706.Spec : Prop :=
  ∀ n, P14816504543658112706.a n = A080460 (n + 1)

end A080460

/-! ## A080460.P14409883717170011783

`or(2, comp[or(2, n)]+n)`
-/

namespace A080460.P14409883717170011783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)

end

end A080460.P14409883717170011783

namespace A080460

/-- `or(2, comp[or(2, n)]+n)` -/
def P14409883717170011783.Spec : Prop :=
  ∀ n, (P14409883717170011783.a n : ℤ) = A080460 (n + 1)

end A080460

/-! ## A080460.P3840248604592158584

`fp[and(n+2, -4)/3]`
-/

namespace A080460.P3840248604592158584
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n + 2 : ℤ) (-4) : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080460.P3840248604592158584

namespace A080460

/-- `fp[and(n+2, -4)/3]` -/
def P3840248604592158584.Spec : Prop :=
  ∀ n, (P3840248604592158584.a n : ℤ) = A080460 (n + 1)

end A080460

/-! ## A080460.P17078929941915030674

`a(n-4)+12` with `a(0)=2, a(1)=2, a(2)=6, a(3)=10`
-/

namespace A080460.P17078929941915030674
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 6, 10] fun n a =>
  a (n - 4) + 12

end

end A080460.P17078929941915030674

namespace A080460

/-- `a(n-4)+12` -/
def P17078929941915030674.Spec : Prop :=
  ∀ n, (P17078929941915030674.a n : ℤ) = A080460 (n + 1)

end A080460

/-! ## A080460.P8742261153932597386

`fp[or(3, n+2)/3-1]`
-/

namespace A080460.P8742261153932597386
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 (n + 2) : ℚ) / 3 - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080460.P8742261153932597386

namespace A080460

/-- `fp[or(3, n+2)/3-1]` -/
def P8742261153932597386.Spec : Prop :=
  ∀ n, (P8742261153932597386.a n : ℤ) = A080460 (n + 1)

end A080460

/-! ## A080460.P17620124098145469497

`fp[xor(3, n+2)/3-1]`
-/

namespace A080460.P17620124098145469497
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 3 (n + 2) : ℚ) / 3 - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A080460.P17620124098145469497

namespace A080460

/-- `fp[xor(3, n+2)/3-1]` -/
def P17620124098145469497.Spec : Prop :=
  ∀ n, (P17620124098145469497.a n : ℤ) = A080460 (n + 1)

end A080460

/-! ## A080460.P15323732383618086392

`∑[and(4, -(n-1)²)]-2`
-/

namespace A080460.P15323732383618086392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 4 (-(((n : ℤ) - 1) ^ 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A080460.P15323732383618086392

namespace A080460

/-- `∑[and(4, -(n-1)²)]-2` -/
def P15323732383618086392.Spec : Prop :=
  ∀ n, P15323732383618086392.a n = A080460 (n + 1)

end A080460

/-! ## A080460.P3318578290846710730

`∑[floor(a(n-4))]` with `a(0)=2, a(1)=0, a(2)=4, a(3)=4, a(4)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A080460.P3318578290846710730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 4, 4, 4] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080460.P3318578290846710730

namespace A080460

/-- `∑[floor(a(n-4))]` -/
def P3318578290846710730.Spec : Prop :=
  ∀ n, (P3318578290846710730.a n : ℤ) = A080460 (n + 1)

end A080460

/-! ## A080460.P17482069459767387985

`∑[and(2, lcm(2, n-1))²]-2`
-/

namespace A080460.P17482069459767387985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (Int.lcm 2 ((n : ℤ) - 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 2

end

end A080460.P17482069459767387985

namespace A080460

/-- `∑[and(2, lcm(2, n-1))²]-2` -/
def P17482069459767387985.Spec : Prop :=
  ∀ n, P17482069459767387985.a n = A080460 (n + 1)

end A080460

/-! ## A080460.P2831559416544076732

`xor(2*n, (n+2)%4)+n`
-/

namespace A080460.P2831559416544076732
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) ((n + 2) % 4) + n

end

end A080460.P2831559416544076732

namespace A080460

/-- `xor(2*n, (n+2)%4)+n` -/
def P2831559416544076732.Spec : Prop :=
  ∀ n, (P2831559416544076732.a n : ℤ) = A080460 (n + 1)

end A080460

/-! ## A080460.P3895806465311745775

`xor(2*n, and(3, n+2))+n`
-/

namespace A080460.P3895806465311745775
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) (Nat.land 3 (n + 2)) + n

end

end A080460.P3895806465311745775

namespace A080460

/-- `xor(2*n, and(3, n+2))+n` -/
def P3895806465311745775.Spec : Prop :=
  ∀ n, (P3895806465311745775.a n : ℤ) = A080460 (n + 1)

end A080460

/-! ## A080460.P12472649498555590179

`or(2, ∑[∑[ogf((2x+4x^2)/(1+x))]])`
-/

namespace A080460.P12472649498555590179
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 4] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080460.P12472649498555590179

namespace A080460

/-- `or(2, ∑[∑[ogf((2x+4x^2)/(1+x))]])` -/
def P12472649498555590179.Spec : Prop :=
  ∀ n, P12472649498555590179.a n = A080460 (n + 1)

end A080460

/-!
# A080462: Define f(k) = floor(k/ sum of the digits of k). Let f(f(...(n))) = m where m is divisible by the sum of the digits of m. Then a(n)= one more than the least number of steps to obtain m.

The programs for A080462, the canonical program `A080462.P5777153116900023695` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080462 has offset 1).

The definition of A080462 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A080462.P1844186219853936592

`A136441(C(A136441(n), A144261(n+1)))`
-/

namespace A080462.P1844186219853936592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136441 (Nat.choose (A136441 n).toNat (A144261 (n + 1)).toNat)

end

end A080462.P1844186219853936592

namespace A080462

/-- `A136441(C(A136441(n), A144261(n+1)))` -/
def P1844186219853936592.Spec : Prop :=
  ∀ n, P1844186219853936592.a n = A080462 (n + 1)

end A080462

/-! ## A080462.P5777153116900023695

`A327491(A188641(n+1)+A033205(3*n+1))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A080462

/-- `A327491(A188641(n+1)+A033205(3*n+1))` -/
def P5777153116900023695.Spec : Prop :=
  ∀ n, P5777153116900023695.a n = A080462 (n + 1)

theorem P5777153116900023695.correct : P5777153116900023695.Spec := by
  intro n
  simp only [A080462, Nat.add_sub_cancel]

end A080462

/-! ## A080462.P8639592760542134864

`C(2, A195860(n+1))!`
-/

namespace A080462.P8639592760542134864
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.choose 2 (A195860 (n + 1)).toNat)

end

end A080462.P8639592760542134864

namespace A080462

/-- `C(2, A195860(n+1))!` -/
def P8639592760542134864.Spec : Prop :=
  ∀ n, (P8639592760542134864.a n : ℤ) = A080462 (n + 1)

end A080462

/-! ## A080462.P6372765126594583196

`A174353(A195860(n+1))`
-/

namespace A080462.P6372765126594583196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174353 (A195860 (n + 1)).toNat

end

end A080462.P6372765126594583196

namespace A080462

/-- `A174353(A195860(n+1))` -/
def P6372765126594583196.Spec : Prop :=
  ∀ n, P6372765126594583196.a n = A080462 (n + 1)

end A080462

/-! ## A080462.P15029687063492652569

`A156264(A195860(n+1)+6)`
-/

namespace A080462.P15029687063492652569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156264 (A195860 (n + 1) + 6).toNat

end

end A080462.P15029687063492652569

namespace A080462

/-- `A156264(A195860(n+1)+6)` -/
def P15029687063492652569.Spec : Prop :=
  ∀ n, P15029687063492652569.a n = A080462 (n + 1)

end A080462

/-! ## A080462.P12969564868182680883

`A043290(A195860(n+1)+16)`
-/

namespace A080462.P12969564868182680883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043290 (A195860 (n + 1) + 16).toNat

end

end A080462.P12969564868182680883

namespace A080462

/-- `A043290(A195860(n+1)+16)` -/
def P12969564868182680883.Spec : Prop :=
  ∀ n, P12969564868182680883.a n = A080462 (n + 1)

end A080462

/-! ## A080462.P10296060220301346819

`A000041(C(2, A195860(n+1)))`
-/

namespace A080462.P10296060220301346819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (Nat.choose 2 (A195860 (n + 1)).toNat)

end

end A080462.P10296060220301346819

namespace A080462

/-- `A000041(C(2, A195860(n+1)))` -/
def P10296060220301346819.Spec : Prop :=
  ∀ n, P10296060220301346819.a n = A080462 (n + 1)

end A080462

/-! ## A080462.P18386224791969531292

`A000108(C(2, A195860(n+1)))`
-/

namespace A080462.P18386224791969531292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (Nat.choose 2 (A195860 (n + 1)).toNat)

end

end A080462.P18386224791969531292

namespace A080462

/-- `A000108(C(2, A195860(n+1)))` -/
def P18386224791969531292.Spec : Prop :=
  ∀ n, P18386224791969531292.a n = A080462 (n + 1)

end A080462

/-! ## A080462.P12756481185731613483

`A000142(C(2, A195860(n+1)))`
-/

namespace A080462.P12756481185731613483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (Nat.choose 2 (A195860 (n + 1)).toNat)

end

end A080462.P12756481185731613483

namespace A080462

/-- `A000142(C(2, A195860(n+1)))` -/
def P12756481185731613483.Spec : Prop :=
  ∀ n, P12756481185731613483.a n = A080462 (n + 1)

end A080462

/-! ## A080462.P8283467421582354199

`A355281(C(2, A195860(n+1)))`
-/

namespace A080462.P8283467421582354199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355281 (Nat.choose 2 (A195860 (n + 1)).toNat)

end

end A080462.P8283467421582354199

namespace A080462

/-- `A355281(C(2, A195860(n+1)))` -/
def P8283467421582354199.Spec : Prop :=
  ∀ n, P8283467421582354199.a n = A080462 (n + 1)

end A080462

/-! ## A080462.P16495798284505920957

`A364258(C(2, A195860(n+1)))`
-/

namespace A080462.P16495798284505920957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364258 (Nat.choose 2 (A195860 (n + 1)).toNat)

end

end A080462.P16495798284505920957

namespace A080462

/-- `A364258(C(2, A195860(n+1)))` -/
def P16495798284505920957.Spec : Prop :=
  ∀ n, P16495798284505920957.a n = A080462 (n + 1)

end A080462

/-!
# A080464: Product of the two numbers formed by alternate digits of n.

The programs for A080464, there is no canonical definition to state claims against.
-/

/-! ## A080464.P11516926519745928032

`A111707(A073731(n))`
-/

namespace A080464.P11516926519745928032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111707 (A073731 (n + 10)).toNat

end

end A080464.P11516926519745928032

/-! ## A080464.P7249249842064453203

`A115300(A241946(n+1))`
-/

namespace A080464.P7249249842064453203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115300 (A241946 (n + 1)).toNat

end

end A080464.P7249249842064453203

/-! ## A080464.P1406329106513294190

`A000030(A073731(n))*A010879(n)`
-/

namespace A080464.P1406329106513294190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 (A073731 (n + 10)).toNat * A010879 n

end

end A080464.P1406329106513294190

/-!
# A080466: Multiples of 11 in which the even positioned digits from left are even and the odd positioned ones are odd.

The programs for A080466, there is no canonical definition to state claims against.
-/

/-! ## A080466.P13846264464801015137

`∩[A376692(n+1), A008593(n)]`
-/

namespace A080466.P13846264464801015137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376692 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080466.P13846264464801015137

/-! ## A080466.P15398770563952971383

`∩[A036301(n+1), A376692(n+1)]`
-/

namespace A080466.P15398770563952971383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376692 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080466.P15398770563952971383

/-! ## A080466.P18229024168497915634

`∩[A135499(n+1), A376692(n+1)]`
-/

namespace A080466.P18229024168497915634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135499 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376692 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080466.P18229024168497915634

/-! ## A080466.P9634151316881845076

`∩[A036301(n+1), A345498(A281445(n+1))]`
-/

namespace A080466.P9634151316881845076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345498 (A281445 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080466.P9634151316881845076

/-! ## A080466.P13492695248925594473

`∩[A036301(n+1), A308237(n+1)]`
-/

namespace A080466.P13492695248925594473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036301 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308237 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080466.P13492695248925594473

/-!
# A080467: Multiples of 11 in which the even positioned digits from left are odd and the odd positioned ones are even.

The programs for A080467, there is no canonical definition to state claims against.
-/

/-! ## A080467.P16216574651898250163

`∩[A062285(n+1), 11*n]`
-/

namespace A080467.P16216574651898250163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062285 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A080467.P16216574651898250163

/-! ## A080467.P5549456525370811288

`∩[A008593(n), A062285(n+1)]`
-/

namespace A080467.P5549456525370811288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062285 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A080467.P5549456525370811288

/-!
# A080468: a(n) = A080578(n)-2n.

The programs for A080468, the canonical program `A080468.P3042349121008537224` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080468 has offset 2).

The definition of A080468 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080468.P3042349121008537224

`A080578(n+2)-2*(n+2)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A080468

/-- `A080578(n+2)-2*(n+2)` -/
def P3042349121008537224.Spec : Prop :=
  ∀ n, P3042349121008537224.a n = A080468 (n + 2)

theorem P3042349121008537224.correct : P3042349121008537224.Spec := by
  intro n
  simp only [A080468, Nat.add_sub_cancel]

end A080468

/-! ## A080468.P13215012033252395759

`comp[a(floor(n/2))+n]%(n+1)` with `a(0)=0`
-/

namespace A080468.P13215012033252395759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % (n + 1)

end

end A080468.P13215012033252395759

namespace A080468

/-- `comp[a(floor(n/2))+n]%(n+1)` -/
def P13215012033252395759.Spec : Prop :=
  ∀ n, (P13215012033252395759.a n : ℤ) = A080468 (n + 2)

end A080468

/-! ## A080468.P3401229571728309448

`comp[a(floor(n/2))+n]-2*n` with `a(0)=-2`
-/

namespace A080468.P3401229571728309448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (2 * n : ℤ)

end

end A080468.P3401229571728309448

namespace A080468

/-- `comp[a(floor(n/2))+n]-2*n` -/
def P3401229571728309448.Spec : Prop :=
  ∀ n, P3401229571728309448.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P5775707315787801845

`comp[a(floor(n/2))+n]-n-n` with `a(0)=-2`
-/

namespace A080468.P5775707315787801845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ) - (n : ℤ)

end

end A080468.P5775707315787801845

namespace A080468

/-- `comp[a(floor(n/2))+n]-n-n` -/
def P5775707315787801845.Spec : Prop :=
  ∀ n, P5775707315787801845.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P6435952016859957552

`2*∑[char[∑[val(n+1, 2)+1]]]-n`
-/

namespace A080468.P6435952016859957552
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 2 + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - (n : ℤ)

end

end A080468.P6435952016859957552

namespace A080468

/-- `2*∑[char[∑[val(n+1, 2)+1]]]-n` -/
def P6435952016859957552.Spec : Prop :=
  ∀ n, P6435952016859957552.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P10091537627783981209

`comp[val(n, 2)-a(n-1)]-2*n` with `a(0)=2, a(1)=2`
-/

namespace A080468.P10091537627783981209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  (SequenceMachineLib.valuation n 2 : ℤ) - f1 (n - 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (2 * n : ℤ)

end

end A080468.P10091537627783981209

namespace A080468

/-- `comp[val(n, 2)-a(n-1)]-2*n` -/
def P10091537627783981209.Spec : Prop :=
  ∀ n, P10091537627783981209.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P9578370455298926469

`A100661(n+1)-1`
-/

namespace A080468.P9578370455298926469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100661 (n + 1) - 1

end

end A080468.P9578370455298926469

namespace A080468

/-- `A100661(n+1)-1` -/
def P9578370455298926469.Spec : Prop :=
  ∀ n, P9578370455298926469.a n = A080468 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9578370455298926469.correct : P9578370455298926469.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A080468] [A080468.P9578370455298926469.a, A080468.P3042349121008537224.a] [A080578, A080578.P12551959427107631853.a, A100661, A100661.P7812073447938409122.a]

end A080468

/-! ## A080468.P17864176507472903699

`n-2*A234016(n)`
-/

namespace A080468.P17864176507472903699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2 * A234016 n

end

end A080468.P17864176507472903699

namespace A080468

/-- `n-2*A234016(n)` -/
def P17864176507472903699.Spec : Prop :=
  ∀ n, P17864176507472903699.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P4915413060625523690

`comp[A005187(n)]%(n+1)`
-/

namespace A080468.P4915413060625523690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n % (n + 1)

end

end A080468.P4915413060625523690

namespace A080468

/-- `comp[A005187(n)]%(n+1)` -/
def P4915413060625523690.Spec : Prop :=
  ∀ n, (P4915413060625523690.a n : ℤ) = A080468 (n + 2)

end A080468

/-! ## A080468.P10311635542177589241

`A055938(n+1)%(n+1)`
-/

namespace A080468.P10311635542177589241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055938 (n + 1)) (n + 1 : ℤ)

end

end A080468.P10311635542177589241

namespace A080468

/-- `A055938(n+1)%(n+1)` -/
def P10311635542177589241.Spec : Prop :=
  ∀ n, P10311635542177589241.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P14564843048671989937

`∑[2*A079559(n)-1]-1`
-/

namespace A080468.P14564843048671989937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A079559 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A080468.P14564843048671989937

namespace A080468

/-- `∑[2*A079559(n)-1]-1` -/
def P14564843048671989937.Spec : Prop :=
  ∀ n, P14564843048671989937.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P17311926416431457976

`n-∑[2*A308187(n+1)]`
-/

namespace A080468.P17311926416431457976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A308187 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080468.P17311926416431457976

namespace A080468

/-- `n-∑[2*A308187(n+1)]` -/
def P17311926416431457976.Spec : Prop :=
  ∀ n, P17311926416431457976.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P12075474706437643372

`n-∑[log2(A308188(n+1)²)]`
-/

namespace A080468.P12075474706437643372
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A308188 (n + 1) ^ 2 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080468.P12075474706437643372

namespace A080468

/-- `n-∑[log2(A308188(n+1)²)]` -/
def P12075474706437643372.Spec : Prop :=
  ∀ n, P12075474706437643372.a n = (A080468 (n + 2) : ℝ)

end A080468

/-! ## A080468.P7249068335956891494

`A045412(n+1)-(2*n+3)`
-/

namespace A080468.P7249068335956891494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045412 (n + 1) - (2 * n + 3 : ℤ)

end

end A080468.P7249068335956891494

namespace A080468

/-- `A045412(n+1)-(2*n+3)` -/
def P7249068335956891494.Spec : Prop :=
  ∀ n, P7249068335956891494.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P1553623780231243509

`A000120(A339451(n))`
-/

namespace A080468.P1553623780231243509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A339451 n).toNat

end

end A080468.P1553623780231243509

namespace A080468

/-- `A000120(A339451(n))` -/
def P1553623780231243509.Spec : Prop :=
  ∀ n, P1553623780231243509.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P3991876739715508689

`A055938(n+1)-A005843(n+1)`
-/

namespace A080468.P3991876739715508689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055938 (n + 1) - A005843 (n + 1)

end

end A080468.P3991876739715508689

namespace A080468

/-- `A055938(n+1)-A005843(n+1)` -/
def P3991876739715508689.Spec : Prop :=
  ∀ n, P3991876739715508689.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P11257091515475629696

`A257126(n+1)-(A048881(n)+1)`
-/

namespace A080468.P11257091515475629696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257126 (n + 1) - (A048881 n + 1)

end

end A080468.P11257091515475629696

namespace A080468

/-- `A257126(n+1)-(A048881(n)+1)` -/
def P11257091515475629696.Spec : Prop :=
  ∀ n, P11257091515475629696.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P5013759846067711375

`A055938(n+1)-A317440(n+1)`
-/

namespace A080468.P5013759846067711375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055938 (n + 1) - A317440 (n + 1)

end

end A080468.P5013759846067711375

namespace A080468

/-- `A055938(n+1)-A317440(n+1)` -/
def P5013759846067711375.Spec : Prop :=
  ∀ n, P5013759846067711375.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P6643591961465651806

`A045412(n+1)%A144396(n+1)`
-/

namespace A080468.P6643591961465651806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045412 (n + 1)) (A144396 (n + 1))

end

end A080468.P6643591961465651806

namespace A080468

/-- `A045412(n+1)%A144396(n+1)` -/
def P6643591961465651806.Spec : Prop :=
  ∀ n, P6643591961465651806.a n = A080468 (n + 2)

end A080468

/-! ## A080468.P13231294962350084932

`A055938(n+1)+A005187(n)-A086343(n+1)`
-/

namespace A080468.P13231294962350084932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055938 (n + 1) + A005187 n - A086343 (n + 1)

end

end A080468.P13231294962350084932

namespace A080468

/-- `A055938(n+1)+A005187(n)-A086343(n+1)` -/
def P13231294962350084932.Spec : Prop :=
  ∀ n, P13231294962350084932.a n = A080468 (n + 2)

end A080468

/-!
# A080471: a(n) is the smallest Fibonacci number that is obtained by placing digits anywhere in n; a(n) = n if n is a Fibonacci number.

The programs for A080471, there is no canonical definition to state claims against.
-/

/-! ## A080471.P10895682769687676378

`A023184(n+1)%A172278(A227845(n))`
-/

namespace A080471.P10895682769687676378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023184 (n + 1)) (A172278 (A227845 n).toNat)

end

end A080471.P10895682769687676378

/-! ## A080471.P11945010172429156945

`A281618(A052330(n))`
-/

namespace A080471.P11945010172429156945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281618 (A052330 n).toNat

end

end A080471.P11945010172429156945

/-!
# A080472: a(n) = smallest triangular number that is obtained by placing digits anywhere in n; a(n) = n if n is a triangular number.

The programs for A080472, there is no canonical definition to state claims against.
-/

/-! ## A080472.P364989963507424631

`A118389(∑[A287377(n)])`
-/

namespace A080472.P364989963507424631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287377 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118389 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A080472.P364989963507424631

/-!
# A080473: a(n) = sum of the products of taking n-1 numbers from the next n numbers. The next n numbers can be grouped like this (1), (2,3), (4,5,6), (7,8,9,10),... and a(n) is the (sum of the reciprocals of all members) multiplied by (the product of all members).

The programs for A080473, there is no canonical definition to state claims against.
-/

/-! ## A080473.P7884834775191276221

`A057003(n+1)*A081971(n+1)/A082681(n+1)`
-/

namespace A080473.P7884834775191276221
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057003 (n + 1) * A081971 (n + 1) : ℚ) / (A082681 (n + 1) : ℚ)

end

end A080473.P7884834775191276221

/-! ## A080473.P3050540832035707495

`A093905(A176145(n+4))`
-/

namespace A080473.P3050540832035707495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093905 (A176145 (n + 4)).toNat

end

end A080473.P3050540832035707495

/-!
# A080476: Floor( geometric mean of next n numbers ).

The programs for A080476, the canonical program `A080476.P12238013472229502131` is in `Seq.B000.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A080476 has offset 1).

The definition of A080476 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A080476.P14868231433003396585

`ogf((1+2x^3-x^4)/(1-2x+2x^3-x^4))`
-/

namespace A080476.P14868231433003396585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 2, -1] [1, -2, 0, 2, -1] n

end

end A080476.P14868231433003396585

namespace A080476

/-- `ogf((1+2x^3-x^4)/(1-2x+2x^3-x^4))` -/
def P14868231433003396585.Spec : Prop :=
  ∀ n, P14868231433003396585.a n = A080476 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14868231433003396585.correct : P14868231433003396585.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A080476, Nat.add_sub_cancel, A080476.P14868231433003396585.a, A080476.P12238013472229502131.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A080476

/-! ## A080476.P12238013472229502131

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8, a(4)=12`

The canonical program, it is in `Seq.B000.C015`.
-/

namespace A080476

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P12238013472229502131.Spec : Prop :=
  ∀ n, P12238013472229502131.a n = A080476 (n + 1)

theorem P12238013472229502131.correct : P12238013472229502131.Spec := by
  intro n
  simp only [A080476, Nat.add_sub_cancel]

end A080476

/-! ## A080476.P12051814240206619017

`floor(cosh(log((n+1)²)))`
-/

namespace A080476.P12051814240206619017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (Real.log ((n + 1) ^ 2 : ℝ))⌋

end

end A080476.P12051814240206619017

namespace A080476

/-- `floor(cosh(log((n+1)²)))` -/
def P12051814240206619017.Spec : Prop :=
  ∀ n, P12051814240206619017.a n = A080476 (n + 1)

end A080476

/-! ## A080476.P5407334846725766068

`∑[n]+round(cosh(log(acot(n))))`
-/

namespace A080476.P5407334846725766068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + SequenceMachineLib.roundAway (Real.cosh (Real.log (SequenceMachineLib.acot (n : ℝ))))

end

end A080476.P5407334846725766068

namespace A080476

/-- `∑[n]+round(cosh(log(acot(n))))` -/
def P5407334846725766068.Spec : Prop :=
  ∀ n, P5407334846725766068.a n = A080476 (n + 1)

end A080476

/-! ## A080476.P2119597333753798879

`record[ceil(abs((1-n²)/2))]`
-/

namespace A080476.P2119597333753798879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|(1 - (n ^ 2 : ℤ) : ℚ) / 2|⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A080476.P2119597333753798879

namespace A080476

/-- `record[ceil(abs((1-n²)/2))]` -/
def P2119597333753798879.Spec : Prop :=
  ∀ n, P2119597333753798879.a n = A080476 (n + 1)

end A080476

/-! ## A080476.P2322463393919104677

`round((n+2)/(2*acot(n)))`
-/

namespace A080476.P2322463393919104677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 2 : ℝ) / (2 * SequenceMachineLib.acot (n : ℝ)))

end

end A080476.P2322463393919104677

namespace A080476

/-- `round((n+2)/(2*acot(n)))` -/
def P2322463393919104677.Spec : Prop :=
  ∀ n, P2322463393919104677.a n = A080476 (n + 1)

end A080476

/-! ## A080476.P1229688894135871153

`floor(1/sin(2/(n+1)²))`
-/

namespace A080476.P1229688894135871153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / Real.sin (2 / ((n + 1) ^ 2 : ℚ) : ℝ)⌋

end

end A080476.P1229688894135871153

namespace A080476

/-- `floor(1/sin(2/(n+1)²))` -/
def P1229688894135871153.Spec : Prop :=
  ∀ n, P1229688894135871153.a n = A080476 (n + 1)

end A080476

/-! ## A080476.P17960811751703361774

`floor(2/atan((2/(n+1))²))`
-/

namespace A080476.P17960811751703361774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / Real.arctan ((2 / (n + 1 : ℚ)) ^ 2 : ℝ)⌋

end

end A080476.P17960811751703361774

namespace A080476

/-- `floor(2/atan((2/(n+1))²))` -/
def P17960811751703361774.Spec : Prop :=
  ∀ n, P17960811751703361774.a n = A080476 (n + 1)

end A080476

/-! ## A080476.P1522115817856445036

`floor(1/tanh(2/(n+1)²))`
-/

namespace A080476.P1522115817856445036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / Real.tanh (2 / ((n + 1) ^ 2 : ℚ) : ℝ)⌋

end

end A080476.P1522115817856445036

namespace A080476

/-- `floor(1/tanh(2/(n+1)²))` -/
def P1522115817856445036.Spec : Prop :=
  ∀ n, P1522115817856445036.a n = A080476 (n + 1)

end A080476

/-! ## A080476.P2763787008999421502

`ceil(2/sinh(2/(n+1))²)`
-/

namespace A080476.P2763787008999421502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / Real.sinh (2 / (n + 1 : ℚ) : ℝ) ^ 2⌉

end

end A080476.P2763787008999421502

namespace A080476

/-- `ceil(2/sinh(2/(n+1))²)` -/
def P2763787008999421502.Spec : Prop :=
  ∀ n, P2763787008999421502.a n = A080476 (n + 1)

end A080476

/-! ## A080476.P10113865729900390565

`floor(2/acot(((n+1)/2)²))`
-/

namespace A080476.P10113865729900390565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (((n + 1 : ℚ) / 2) ^ 2 : ℝ)⌋

end

end A080476.P10113865729900390565

namespace A080476

/-- `floor(2/acot(((n+1)/2)²))` -/
def P10113865729900390565.Spec : Prop :=
  ∀ n, P10113865729900390565.a n = A080476 (n + 1)

end A080476

/-! ## A080476.P14308242801782235393

`ceil(abs((ϕ-(n+1)²)/2))`
-/

namespace A080476.P14308242801782235393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|(Real.goldenRatio - ((n + 1) ^ 2 : ℝ)) / 2|⌉

end

end A080476.P14308242801782235393

namespace A080476

/-- `ceil(abs((ϕ-(n+1)²)/2))` -/
def P14308242801782235393.Spec : Prop :=
  ∀ n, P14308242801782235393.a n = A080476 (n + 1)

end A080476

/-! ## A080476.P1145855964339545992

`∑[n%a(n-1)+n]` with `a(0)=1`
-/

namespace A080476.P1145855964339545992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  n % f1 (n - 1) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080476.P1145855964339545992

namespace A080476

/-- `∑[n%a(n-1)+n]` -/
def P1145855964339545992.Spec : Prop :=
  ∀ n, (P1145855964339545992.a n : ℤ) = A080476 (n + 1)

end A080476

/-! ## A080476.P18313579985048487658

`∑[a(n-2)+2]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4`
-/

namespace A080476.P18313579985048487658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 4] fun n f1 =>
  f1 (n - 2) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080476.P18313579985048487658

namespace A080476

/-- `∑[a(n-2)+2]` -/
def P18313579985048487658.Spec : Prop :=
  ∀ n, (P18313579985048487658.a n : ℤ) = A080476 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18313579985048487658.correct : P18313579985048487658.Spec := by
  sequence_tactic Tactics.keepers_merged [A080476] [A080476.P18313579985048487658.f1, A080476.P18313579985048487658.a, A080476.P12238013472229502131.a] []

end A080476

/-! ## A080476.P4981912347149860955

`a(n-2)+2*n` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A080476.P4981912347149860955
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  a (n - 2) + 2 * n

end

end A080476.P4981912347149860955

namespace A080476

/-- `a(n-2)+2*n` -/
def P4981912347149860955.Spec : Prop :=
  ∀ n, (P4981912347149860955.a n : ℤ) = A080476 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4981912347149860955.correct : P4981912347149860955.Spec := by
  sequence_tactic Tactics.keepers_merged [A080476] [A080476.P4981912347149860955.a, A080476.P12238013472229502131.a] []

end A080476

/-! ## A080476.P890816560894108678

`a(n-2)+n+n` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A080476.P890816560894108678
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  a (n - 2) + n + n

end

end A080476.P890816560894108678

namespace A080476

/-- `a(n-2)+n+n` -/
def P890816560894108678.Spec : Prop :=
  ∀ n, (P890816560894108678.a n : ℤ) = A080476 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P890816560894108678.correct : P890816560894108678.Spec := by
  sequence_tactic Tactics.keepers_merged [A080476] [A080476.P890816560894108678.a, A080476.P12238013472229502131.a] []

end A080476

/-! ## A080476.P5688843361861621557

`∑[2*n]-a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A080476.P5688843361861621557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1)

end

end A080476.P5688843361861621557

namespace A080476

/-- `∑[2*n]-a(n-1)` -/
def P5688843361861621557.Spec : Prop :=
  ∀ n, P5688843361861621557.a n = A080476 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5688843361861621557.correct : P5688843361861621557.Spec := by
  sequence_tactic Tactics.keepers_merged [A080476] [A080476.P5688843361861621557.f1, A080476.P5688843361861621557.a, A080476.P12238013472229502131.a] []

end A080476

/-! ## A080476.P5229687267754888803

`n-(a(n-1)-n²)` with `a(0)=1, a(1)=2`
-/

namespace A080476.P5229687267754888803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℤ) - (a (n - 1) - (n ^ 2 : ℤ))

end

end A080476.P5229687267754888803

namespace A080476

/-- `n-(a(n-1)-n²)` -/
def P5229687267754888803.Spec : Prop :=
  ∀ n, P5229687267754888803.a n = A080476 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5229687267754888803.correct : P5229687267754888803.Spec := by
  sequence_tactic Tactics.keepers_merged [A080476] [A080476.P5229687267754888803.a, A080476.P12238013472229502131.a] []

end A080476

/-! ## A080476.P9363691937068307287

`∑[∑[2-a(n-1)]]` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`
-/

namespace A080476.P9363691937068307287
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 2] fun n f2 =>
  2 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A080476.P9363691937068307287

namespace A080476

/-- `∑[∑[2-a(n-1)]]` -/
def P9363691937068307287.Spec : Prop :=
  ∀ n, P9363691937068307287.a n = A080476 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9363691937068307287.correct : P9363691937068307287.Spec := by
  sequence_tactic Tactics.keepers_merged [A080476] [A080476.P9363691937068307287.f2, A080476.P9363691937068307287.f1, A080476.P9363691937068307287.a, A080476.P12238013472229502131.a] []

end A080476

/-! ## A080476.P16911311605735789238

`((n+1)²-(n-1)%2)/2`
-/

namespace A080476.P16911311605735789238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) - Int.tmod ((n : ℤ) - 1) 2 : ℚ) / 2

end

end A080476.P16911311605735789238

namespace A080476

/-- `((n+1)²-(n-1)%2)/2` -/
def P16911311605735789238.Spec : Prop :=
  ∀ n, P16911311605735789238.a n = (A080476 (n + 1) : ℚ)

end A080476

/-!
# A080477: Weight distribution of [120,60,20] double circulant code.

The programs for A080477, there is no canonical definition to state claims against.
-/

/-! ## A080477.P15328962419293713338

`C(∏{p}[n+1, #%n], n+1)*A005117(A000975(3*n+1))`
-/

namespace A080477.P15328962419293713338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (∏ p ∈ Nat.primeFactors (f1 n), p % n) (n + 1) : ℤ) * A005117 (A000975 (3 * n + 1)).toNat

end

end A080477.P15328962419293713338

/-! ## A080477.P11184022524921730048

`A121579(A087640(n))*A261139(n)`
-/

namespace A080477.P11184022524921730048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121579 (A087640 n).toNat * A261139 n

end

end A080477.P11184022524921730048

/-!
# A080478: Square roots of A062067(n).

The programs for A080478, there is no canonical definition to state claims against.
-/

/-! ## A080478.P14736627903058819637

`sqrt(A062067(1+n))`
-/

namespace A080478.P14736627903058819637
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062067 (1 + n) : ℝ)

end

end A080478.P14736627903058819637

/-! ## A080478.P15868300625891242653

`root(A062067(n+1), 2)`
-/

namespace A080478.P15868300625891242653
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A062067 (n + 1) : ℝ) ^ (1 / (2 : ℝ))

end

end A080478.P15868300625891242653

/-! ## A080478.P14800652962897579519

`A089489(a(n-1))` with `a(0)=1`
-/

namespace A080478.P14800652962897579519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A089489 (a (n - 1)).toNat

end

end A080478.P14800652962897579519

/-! ## A080478.P7252301180170745627

`A056926(A062067(n+1))`
-/

namespace A080478.P7252301180170745627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A062067 (n + 1)).toNat

end

end A080478.P7252301180170745627

/-! ## A080478.P3352516566905225245

`A018851(A062067(n+1))`
-/

namespace A080478.P3352516566905225245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018851 (A062067 (n + 1)).toNat

end

end A080478.P3352516566905225245

/-!
# A080480: Largest number formed by using all the digits (with multiplicity) of next n numbers.

The programs for A080480, there is no canonical definition to state claims against.
-/

/-! ## A080480.P13210786794001617555

`A081991(∑[A081992(n+1)])`
-/

namespace A080480.P13210786794001617555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081992 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081991 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A080480.P13210786794001617555

/-!
# A080481: Concatenation of next n numbers (a(1) = 0).

The programs for A080481, there is no canonical definition to state claims against.
-/

/-! ## A080481.P1905609186869193742

`3*A080482(n+1)`
-/

namespace A080481.P1905609186869193742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A080482 (n + 1)

end

end A080481.P1905609186869193742

/-! ## A080481.P16776606099457915969

`lcm(A071866(A002110(n)), A080482(n+1))`
-/

namespace A080481.P16776606099457915969
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A071866 (A002110 n).toNat) (A080482 (n + 1))

end

end A080481.P16776606099457915969

/-!
# A080482: a(n) = A080481(n)/3.

The programs for A080482, there is no canonical definition to state claims against.
-/

/-! ## A080482.P6315037035578423691

`A080481(n+1)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A080482.P6315037035578423691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080481 (n + 1) : ℚ) / 3

end

end A080482.P6315037035578423691

/-!
# A080483: Reverse concatenation of next n numbers with a(1) = 0.

The programs for A080483, there is no canonical definition to state claims against.
-/

/-! ## A080483.P11355458366477595325

`3*A080484(n+1)`
-/

namespace A080483.P11355458366477595325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A080484 (n + 1)

end

end A080483.P11355458366477595325

/-! ## A080483.P12976610251339741801

`lcm(A080484(n+1), A112755(A252212(n+1)))`
-/

namespace A080483.P12976610251339741801
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A080484 (n + 1)) (A112755 (A252212 (n + 1)).toNat)

end

end A080483.P12976610251339741801

/-!
# A080484: a(n) = A080483(n)/3.

The programs for A080484, there is no canonical definition to state claims against.
-/

/-! ## A080484.P14516260729055056968

`A080483(n+1)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A080484.P14516260729055056968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080483 (n + 1) : ℚ) / 3

end

end A080484.P14516260729055056968

/-!
# A080485: a(1) = 1; thereafter a(n) = a(n-1) + a(n-1)^(n-1).

The programs for A080485, there is no canonical definition to state claims against.
-/

/-! ## A080485.P2783609056676497449

`a(n-1)+a(n-1)^n` with `a(0)=1, a(1)=1`
-/

namespace A080485.P2783609056676497449
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + a (n - 1) ^ n

end

end A080485.P2783609056676497449

/-!
# A080487: a(1) =2, a(n) = smallest multiple of a(n-1) (not equal to 10^k*a(n-1)) obtained by inserting digits anywhere in a(n-1).

The programs for A080487, there is no canonical definition to state claims against.
-/

/-! ## A080487.P558194631063810717

`A080491(n+1)/A038712(A006318(n+1))`
-/

namespace A080487.P558194631063810717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080491 (n + 1) : ℚ) / (A038712 (A006318 (n + 1)).toNat : ℚ)

end

end A080487.P558194631063810717

/-!
# A080494: a(1) =9, a(n) = smallest multiple of a(n-1) (not equal to 10^k*a(n-1)) obtained by inserting digits anywhere in a(n-1).

The programs for A080494, there is no canonical definition to state claims against.
-/

/-! ## A080494.P5016147469582531621

`A077710(∑[A338915(2*n+1)!])`
-/

namespace A080494.P5016147469582531621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A338915 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077710 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A080494.P5016147469582531621

/-!
# A080495: a(1) = 1, a(2) = 12, a(n) = smallest multiple of a(n-1) beginning with the least significant digit of a(n-1).

The programs for A080495, there is no canonical definition to state claims against.
-/

/-! ## A080495.P6908877251545294719

`∏[A080496(n+1)]/A080496(n+1)`
-/

namespace A080495.P6908877251545294719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080496 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A080496 (n + 1) : ℚ)

end

end A080495.P6908877251545294719

/-!
# A080497: a(n) = (n-p_1)(n-p_2)...(n-p_k) where p_k is the k-th prime and is also the largest prime < n.

The programs for A080497, there is no canonical definition to state claims against.
-/

/-! ## A080497.P1154679408431123163

`A028421(C(n, 2))/A080498(n+1)`
-/

namespace A080497.P1154679408431123163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028421 (Nat.choose n 2) : ℚ) / (A080498 (n + 1) : ℚ)

end

end A080497.P1154679408431123163

/-! ## A080497.P5619983938600797008

`A086520(n²)!/A080498(n+1)`
-/

namespace A080497.P5619983938600797008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A086520 (n ^ 2)).toNat : ℚ) / (A080498 (n + 1) : ℚ)

end

end A080497.P5619983938600797008

/-! ## A080497.P8565123221065237491

`log2(A011782(n))!/A080498(n+1)`
-/

namespace A080497.P8565123221065237491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat : ℚ) / (A080498 (n + 1) : ℚ)

end

end A080497.P8565123221065237491

/-! ## A080497.P9897065311567202755

`∏{p}[A034386(abs(1-n)), 1-#+n]`
-/

namespace A080497.P9897065311567202755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (1 - (p : ℤ) + (n : ℤ))

end

end A080497.P9897065311567202755

/-!
# A080498: a(n) = (n-c_1)(n-c_2)...(n-c_k) where c_k is the k-th composite number and is also the largest composite number < n.

The programs for A080498, there is no canonical definition to state claims against.
-/

/-! ## A080498.P12396464167841471980

`A086520(n²)!/A080497(n+1)`
-/

namespace A080498.P12396464167841471980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A086520 (n ^ 2)).toNat : ℚ) / (A080497 (n + 1) : ℚ)

end

end A080498.P12396464167841471980

/-! ## A080498.P9837011944061137615

`A000142(A028310(n)-1)/A080497(n+1)`
-/

namespace A080498.P9837011944061137615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (A028310 n - 1).toNat : ℚ) / (A080497 (n + 1) : ℚ)

end

end A080498.P9837011944061137615

/-! ## A080498.P10898250372692639473

`A000142(n)/(A028310(n)*A080497(n+1))`
-/

namespace A080498.P10898250372692639473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 n : ℚ) / (A028310 n * A080497 (n + 1) : ℚ)

end

end A080498.P10898250372692639473

/-! ## A080498.P2428785774645133618

`A028310(A000142(n)/A080497(n+1))/A028310(n)`
-/

namespace A080498.P2428785774645133618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028310 (SequenceMachineLib.roundAway ((A000142 n : ℚ) / (A080497 (n + 1) : ℚ))).toNat : ℚ) / (A028310 n : ℚ)

end

end A080498.P2428785774645133618

/-! ## A080498.P2559387229047232070

`A284750(A006882(n))`
-/

namespace A080498.P2559387229047232070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284750 (A006882 n).toNat

end

end A080498.P2559387229047232070

