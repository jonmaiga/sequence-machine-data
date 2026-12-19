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
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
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
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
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
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A375101: a(0) = 1; a(n+1) = 10*a(n) + A010888(a(n)), where A010888 = digital root.

The programs for A375101, the canonical program `A375101.P212862942212985410` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375101 has offset 0).

The definition of A375101 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A375101.P212862942212985410

`ogf((1+x^2+3x^3+4x^4)/(1-11x+10x^2+x^3-11x^4+10x^5))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375101

/-- `ogf((1+x^2+3x^3+4x^4)/(1-11x+10x^2+x^3-11x^4+10x^5))` -/
def P212862942212985410.Spec : Prop :=
  ∀ n, P212862942212985410.a n = A375101 n

theorem P212862942212985410.correct : P212862942212985410.Spec := by
  intro n
  simp only [A375101]

end A375101

/-! ## A375101.P11400647313826812826

`a(n-1)*10+dr(a(n-1))` with `a(0)=1`
-/

namespace A375101.P11400647313826812826
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * 10 + SequenceMachineLib.digitalRoot (a (n - 1) : ℤ)

end

end A375101.P11400647313826812826

namespace A375101

/-- `a(n-1)*10+dr(a(n-1))` -/
def P11400647313826812826.Spec : Prop :=
  ∀ n, (P11400647313826812826.a n : ℤ) = A375101 n

end A375101

/-! ## A375101.P10462808572277256675

`A029898(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A375101.P10462808572277256675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A029898 n + 10 * a (n - 1)

end

end A375101.P10462808572277256675

namespace A375101

/-- `A029898(n)+10*a(n-1)` -/
def P10462808572277256675.Spec : Prop :=
  ∀ n, P10462808572277256675.a n = A375101 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10462808572277256675.correct : P10462808572277256675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375101] [A375101.P10462808572277256675.a, A375101.P212862942212985410.a] [A029898, A029898.P18338770899237512004.a]

end A375101

/-!
# A375105: a(n) = (2*n)^(n-2)*(2*n)!/n!.

The programs for A375105, the canonical program `A375105.P2494780272850455092` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375105 has offset 1).

The definition of A375105 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A375105.P2494780272850455092

`(2*(n+1))^(n-1)*(2*(n+1))!/(n+1)!`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375105

/-- `(2*(n+1))^(n-1)*(2*(n+1))!/(n+1)!` -/
def P2494780272850455092.Spec : Prop :=
  ∀ n, P2494780272850455092.a n = (A375105 (n + 1) : ℚ)

end A375105

/-! ## A375105.P3966313998492463651

`A069720(n+1)*A152684(n+1)`
-/

namespace A375105.P3966313998492463651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069720 (n + 1) * A152684 (n + 1)

end

end A375105.P3966313998492463651

namespace A375105

/-- `A069720(n+1)*A152684(n+1)` -/
def P3966313998492463651.Spec : Prop :=
  ∀ n, P3966313998492463651.a n = A375105 (n + 1)

end A375105

/-!
# A375106: Expansion of Sum_{k in Z} x^k / (1 - x^(7*k+3)).

The programs for A375106, the canonical program `A375106.P7559096786302579084` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375106 has offset 0).

The definition of A375106 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375106.P7559096786302579084

`A363851(n+1)-A363856(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A375106

/-- `A363851(n+1)-A363856(n+1)` -/
def P7559096786302579084.Spec : Prop :=
  ∀ n, P7559096786302579084.a n = A375106 n

theorem P7559096786302579084.correct : P7559096786302579084.Spec := by
  intro n
  simp only [A375106]

end A375106

/-! ## A375106.P7931396857461908916

`A010872(A195849(n)^3)`
-/

namespace A375106.P7931396857461908916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A195849 n ^ 3).toNat

end

end A375106.P7931396857461908916

namespace A375106

/-- `A010872(A195849(n)^3)` -/
def P7931396857461908916.Spec : Prop :=
  ∀ n, P7931396857461908916.a n = A375106 n

end A375106

/-! ## A375106.P10013375654972542773

`A195849(n)%A112046(A070875(n+3))`
-/

namespace A375106.P10013375654972542773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A195849 n) (A112046 (A070875 (n + 3)).toNat)

end

end A375106.P10013375654972542773

namespace A375106

/-- `A195849(n)%A112046(A070875(n+3))` -/
def P10013375654972542773.Spec : Prop :=
  ∀ n, P10013375654972542773.a n = A375106 n

end A375106

/-! ## A375106.P11220637163658249880

`A336569(A388718(n+1)+A074816(n+2))`
-/

namespace A375106.P11220637163658249880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336569 (A388718 (n + 1) + A074816 (n + 2)).toNat

end

end A375106.P11220637163658249880

namespace A375106

/-- `A336569(A388718(n+1)+A074816(n+2))` -/
def P11220637163658249880.Spec : Prop :=
  ∀ n, P11220637163658249880.a n = A375106 n

end A375106

/-! ## A375106.P10182892320399030257

`A324967(A219048(n+3)+A167759(n+1))`
-/

namespace A375106.P10182892320399030257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324967 (A219048 (n + 3) + A167759 (n + 1)).toNat

end

end A375106.P10182892320399030257

namespace A375106

/-- `A324967(A219048(n+3)+A167759(n+1))` -/
def P10182892320399030257.Spec : Prop :=
  ∀ n, P10182892320399030257.a n = A375106 n

end A375106

/-!
# A375107: Expansion of Sum_{k in Z} x^(2*k) / (1 - x^(7*k+3)).

The programs for A375107, the canonical program `A375107.P16653102152346914502` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375107 has offset 0).

The definition of A375107 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375107.P16653102152346914502

`A363859(n+1)-A363860(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A375107

/-- `A363859(n+1)-A363860(n+1)` -/
def P16653102152346914502.Spec : Prop :=
  ∀ n, P16653102152346914502.a n = A375107 n

theorem P16653102152346914502.correct : P16653102152346914502.Spec := by
  intro n
  simp only [A375107]

end A375107

/-! ## A375107.P3975549459051065946

`A363859(n+1)+A057428(n)*A363860(n+1)`
-/

namespace A375107.P3975549459051065946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363859 (n + 1) + A057428 n * A363860 (n + 1)

end

end A375107.P3975549459051065946

namespace A375107

/-- `A363859(n+1)+A057428(n)*A363860(n+1)` -/
def P3975549459051065946.Spec : Prop :=
  ∀ n, P3975549459051065946.a n = A375107 n

end A375107

/-! ## A375107.P4813910767793660632

`A318370(A054040(n+2))+A057428(n)`
-/

namespace A375107.P4813910767793660632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318370 (A054040 (n + 2)).toNat + A057428 n

end

end A375107.P4813910767793660632

namespace A375107

/-- `A318370(A054040(n+2))+A057428(n)` -/
def P4813910767793660632.Spec : Prop :=
  ∀ n, P4813910767793660632.a n = A375107 n

end A375107

/-! ## A375107.P3576199553852123812

`A067255(2*(n+1))-A342753(A001358(2*(n+1)))`
-/

namespace A375107.P3576199553852123812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067255 (2 * (n + 1)) - A342753 (A001358 (2 * (n + 1))).toNat

end

end A375107.P3576199553852123812

namespace A375107

/-- `A067255(2*(n+1))-A342753(A001358(2*(n+1)))` -/
def P3576199553852123812.Spec : Prop :=
  ∀ n, P3576199553852123812.a n = A375107 n

end A375107

/-!
# A375108: Expansion of Sum_{k in Z} x^(3*k) / (1 - x^(7*k+3)).

The programs for A375108, the canonical program `A375108.P3999526629064181679` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375108 has offset 0).

The definition of A375108 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375108.P3999526629064181679

`A363887(2+n)-A363888(n+2)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A375108

/-- `A363887(2+n)-A363888(n+2)` -/
def P3999526629064181679.Spec : Prop :=
  ∀ n, P3999526629064181679.a n = A375108 n

theorem P3999526629064181679.correct : P3999526629064181679.Spec := by
  intro n
  simp only [A375108]

end A375108

/-!
# A375109: Number of distinct products i*j with 1 <= i, j <= n which are not the sum of two numbers between 1 and n.

The programs for A375109, there is no canonical definition to state claims against.
-/

/-! ## A375109.P4689317462551853630

`A373716(n+1)+A108954(n+1)`
-/

namespace A375109.P4689317462551853630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373716 (n + 1) + A108954 (n + 1)

end

end A375109.P4689317462551853630

/-! ## A375109.P5372639847606118209

`A263995(1+n)-Δ[n²]`
-/

namespace A375109.P5372639847606118209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263995 (1 + n) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A375109.P5372639847606118209

/-! ## A375109.P1509065409872186842

`A263995(n+1)-(n+1)-n`
-/

namespace A375109.P1509065409872186842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263995 (n + 1) - (n + 1 : ℤ) - (n : ℤ)

end

end A375109.P1509065409872186842

/-!
# A375110: Lexicographically earliest sequence of positive integers such that the pairs (a(n) mod a(n+1), a(n+1)) are all distinct.

The programs for A375110, there is no canonical definition to state claims against.
-/

/-! ## A375110.P223293190050348530

`A000120(A000005(3*n+2)*A119746(n+1))`
-/

namespace A375110.P223293190050348530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A000005 (3 * n + 2) * A119746 (n + 1)).toNat

end

end A375110.P223293190050348530

/-!
# A375111: a(n) = A375110(n) mod A375110(n+1).

The programs for A375111, there is no canonical definition to state claims against.
-/

/-! ## A375111.P7350744392425531236

`A375110(n+1)%A375110(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A375111.P7350744392425531236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A375110 (n + 1)) (A375110 (n + 2))

end

end A375111.P7350744392425531236

/-! ## A375111.P3304751024589854616

`A002262(A375113(1+n)-1)`
-/

namespace A375111.P3304751024589854616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A375113 (1 + n) - 1).toNat

end

end A375111.P3304751024589854616

/-! ## A375111.P9664922156658036976

`A227189(A220125(n+1))`
-/

namespace A375111.P9664922156658036976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227189 (A220125 (n + 1)).toNat

end

end A375111.P9664922156658036976

/-! ## A375111.P13930710687401925579

`and(A022559(A225546(n+1)), A185283(n))`
-/

namespace A375111.P13930710687401925579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A022559 (A225546 (n + 1)).toNat) (A185283 n)

end

end A375111.P13930710687401925579

/-! ## A375111.P13969598028040981232

`A119427(A319794(n))%A104413(3*n+7)`
-/

namespace A375111.P13969598028040981232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A119427 (A319794 n).toNat) (A104413 (3 * n + 7))

end

end A375111.P13969598028040981232

/-!
# A375112: Triangle T(n, k), n > 0, k = 0..n-1, read by rows; T(n, k) is the unique m such that A375110(m+1) = n and A375110(m) mod A375110(m+1) = k.

The programs for A375112, there is no canonical definition to state claims against.
-/

/-! ## A375112.P7392191180004916737

`fo[A375113(n+1)-1]+1`
-/

namespace A375112.P7392191180004916737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375113 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A375112.P7392191180004916737

/-!
# A375113: Inverse permutation to A375112.

The programs for A375113, there is no canonical definition to state claims against.
-/

/-! ## A375113.P822092193246844095

`fo[A375112(n+1)-1]+1`
-/

namespace A375113.P822092193246844095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375112 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A375113.P822092193246844095

/-!
# A375114: Lexicographically earliest sequence of positive integers such that the pairs (gcd(a(n), a(n+1)), a(n+1)) are all distinct.

The programs for A375114, there is no canonical definition to state claims against.
-/

/-! ## A375114.P18095415352080125235

`A015748(A212804(n))+A004526(n)`
-/

namespace A375114.P18095415352080125235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015748 (A212804 n).toNat + A004526 n

end

end A375114.P18095415352080125235

/-! ## A375114.P17011680498520189478

`A334968(A224956(n)-A325768(n))`
-/

namespace A375114.P17011680498520189478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334968 (A224956 n - A325768 n).toNat

end

end A375114.P17011680498520189478

/-!
# A375115: Lexicographically earliest sequence of positive integers such that the pairs (a(n) AND a(n+1), a(n+1)) are all distinct (where AND denotes the bitwise AND operator).

The programs for A375115, there is no canonical definition to state claims against.
-/

/-! ## A375115.P2322650545558022116

`row(row(A369064(A023896(n+1))))`
-/

namespace A375115.P2322650545558022116
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A369064 (A023896 (n + 1)).toNat).toNat)

end

end A375115.P2322650545558022116

/-! ## A375115.P13707771628980048837

`A109129(A030427(n+1)-A117958(n))`
-/

namespace A375115.P13707771628980048837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (A030427 (n + 1) - A117958 n).toNat

end

end A375115.P13707771628980048837

/-! ## A375115.P16869992821774423686

`A056239(n+1)-A127245(A276085(n+2))`
-/

namespace A375115.P16869992821774423686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - A127245 (A276085 (n + 2)).toNat

end

end A375115.P16869992821774423686

/-! ## A375115.P10854550970502726469

`A080791(A000079(n)-A318847(n+1))`
-/

namespace A375115.P10854550970502726469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 (A000079 n - A318847 (n + 1)).toNat

end

end A375115.P10854550970502726469

/-! ## A375115.P4036712181264763833

`A130571(A014682(n))%A130572(A077168(n))`
-/

namespace A375115.P4036712181264763833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130571 (A014682 n).toNat) (A130572 (A077168 n).toNat)

end

end A375115.P4036712181264763833

/-!
# A375116: Maximum number of squares covered (i.e., attacked) by 3 independent (i.e., nonattacking) queens on an n X n chessboard.

The programs for A375116, the canonical program `A375116.P4312675760091197692` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375116 has offset 4).

The definition of A375116 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A375116.P4312675760091197692

`ogf((16+9x-6x^2+x^3+x^5+x^6+2x^8)/(1-x-x^2+x^3))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375116

/-- `ogf((16+9x-6x^2+x^3+x^5+x^6+2x^8)/(1-x-x^2+x^3))` -/
def P4312675760091197692.Spec : Prop :=
  ∀ n, P4312675760091197692.a n = A375116 (n + 4)

theorem P4312675760091197692.correct : P4312675760091197692.Spec := by
  intro n
  simp only [A375116, Nat.add_sub_cancel]

end A375116

/-! ## A375116.P6719066746410621276

`A376732(C(n+4, 2)+3)`
-/

namespace A375116.P6719066746410621276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376732 (Nat.choose (n + 4) 2 + 3)

end

end A375116.P6719066746410621276

namespace A375116

/-- `A376732(C(n+4, 2)+3)` -/
def P6719066746410621276.Spec : Prop :=
  ∀ n, P6719066746410621276.a n = A375116 (n + 4)

end A375116

/-!
# A375117: Irregular triangle of positive integers, read by rows, the elements of the n-th row being the nonzero remainders, in increasing order, when the Euclidean algorithm is applied to 2^n-1 and n.

The programs for A375117, there is no canonical definition to state claims against.
-/

/-! ## A375117.P8676384375704741871

`gcd(A093366(3*n+1), A399377(A325008(n+1)))`
-/

namespace A375117.P8676384375704741871
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A093366 (3 * n + 1)) (A399377 (A325008 (n + 1)).toNat)

end

end A375117.P8676384375704741871

/-!
# A375120: Number of complete binary unordered tree-factorizations of n.

The programs for A375120, there is no canonical definition to state claims against.
-/

/-! ## A375120.P1841318664324707423

`A085201(A369713(1+n))`
-/

namespace A375120.P1841318664324707423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085201 (A369713 (1 + n)).toNat

end

end A375120.P1841318664324707423

/-! ## A375120.P2453177632606638802

`A000930(A055212(n+1)%A176301(n+1))`
-/

namespace A375120.P2453177632606638802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000930 (Int.tmod (A055212 (n + 1)) (A176301 (n + 1))).toNat

end

end A375120.P2453177632606638802

/-! ## A375120.P8030849495152805957

`A364185(A140773(n+1)%A322336(n+1))`
-/

namespace A375120.P8030849495152805957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364185 (Int.tmod (A140773 (n + 1)) (A322336 (n + 1))).toNat

end

end A375120.P8030849495152805957

/-! ## A375120.P7438181100690171692

`A043561(A163820(n+1))`
-/

namespace A375120.P7438181100690171692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043561 (A163820 (n + 1)).toNat

end

end A375120.P7438181100690171692

/-!
# A375121: Number of odd reduced Latin squares of order n.

The programs for A375121, there is no canonical definition to state claims against.
-/

/-! ## A375121.P18261309471154940470

`A000315(n+1)-A375141(n+1)`
-/

namespace A375121.P18261309471154940470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000315 (n + 1) - A375141 (n + 1)

end

end A375121.P18261309471154940470

/-! ## A375121.P14896266286304661900

`A001009(∑[n+1])-A375141(n+1)`
-/

namespace A375121.P14896266286304661900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001009 (∑ j ∈ Finset.range (n + 1), f1 j) - A375141 (n + 1)

end

end A375121.P14896266286304661900

/-! ## A375121.P15942255839528836820

`A057997(n+1)/(n+1)-A375141(n+1)`
-/

namespace A375121.P15942255839528836820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057997 (n + 1) : ℚ) / (n + 1 : ℚ) - (A375141 (n + 1) : ℚ)

end

end A375121.P15942255839528836820

/-!
# A375123: Weakly increasing run-leader transformation for standard compositions.

The programs for A375123, there is no canonical definition to state claims against.
-/

/-! ## A375123.P17811702268806821096

`A375125(A373948(n))`
-/

namespace A375123.P17811702268806821096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375125 (A373948 n).toNat

end

end A375123.P17811702268806821096

/-! ## A375123.P2627978553038419138

`A038615(A171159(n+4)+1)%(n+1)`
-/

namespace A375123.P2627978553038419138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038615 (A171159 (n + 4) + 1).toNat) (n + 1 : ℤ)

end

end A375123.P2627978553038419138

/-! ## A375123.P7832906599600820926

`gcd(n%A001223(A230551(n+1)), A124760(n))`
-/

namespace A375123.P7832906599600820926
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.tmod (n : ℤ) (A001223 (A230551 (n + 1)).toNat)) (A124760 n)

end

end A375123.P7832906599600820926

/-! ## A375123.P9748388394260961865

`A133966(3*(n+1)/2^val(n+1, 2))%(n+1)`
-/

namespace A375123.P9748388394260961865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A133966 (SequenceMachineLib.roundAway ((3 * (n + 1) : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat) (n + 1 : ℤ)

end

end A375123.P9748388394260961865

/-! ## A375123.P18024066629470924516

`A373948(C(n, A033630(n)))`
-/

namespace A375123.P18024066629470924516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373948 (Nat.choose n (A033630 n).toNat)

end

end A375123.P18024066629470924516

/-!
# A375124: Weakly decreasing run-leader transformation for standard compositions.

The programs for A375124, there is no canonical definition to state claims against.
-/

/-! ## A375124.P11958582225585891350

`A375126(A373948(n))`
-/

namespace A375124.P11958582225585891350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375126 (A373948 n).toNat

end

end A375124.P11958582225585891350

/-! ## A375124.P17451614776184034169

`A322250(n+1)%A007953(A199932(n+1))`
-/

namespace A375124.P17451614776184034169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A322250 (n + 1)) (A007953 (A199932 (n + 1)).toNat)

end

end A375124.P17451614776184034169

/-! ## A375124.P401619252944876137

`A373948(lcm(∏{p}[1+n, #-1], A373948(n)))`
-/

namespace A375124.P401619252944876137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373948 (Int.lcm (∏ p ∈ Nat.primeFactors (f1 n), ((p : ℤ) - 1)) (A373948 n))

end

end A375124.P401619252944876137

/-! ## A375124.P14651197070499580739

`gcd(A345948(n+1)*n, A385023(2*n+1))`
-/

namespace A375124.P14651197070499580739
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A345948 (n + 1) * (n : ℤ)) (A385023 (2 * n + 1))

end

end A375124.P14651197070499580739

/-! ## A375124.P1302058227434045300

`A327076(n+1)-A350388(A289526(n))`
-/

namespace A375124.P1302058227434045300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327076 (n + 1) - A350388 (A289526 n).toNat

end

end A375124.P1302058227434045300

/-!
# A375126: Strictly decreasing run-leader transformation for standard compositions.

The programs for A375126, there is no canonical definition to state claims against.
-/

/-! ## A375126.P11444884758142875403

`A295126(n+1)-A003557(A177735(n))`
-/

namespace A375126.P11444884758142875403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295126 (n + 1) - A003557 (A177735 n).toNat

end

end A375126.P11444884758142875403

/-! ## A375126.P2725499140222363138

`A295126(n+1)-A158388(A327265(n))`
-/

namespace A375126.P2725499140222363138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295126 (n + 1) - A158388 (A327265 n).toNat

end

end A375126.P2725499140222363138

/-! ## A375126.P8103624303558723756

`A295126(n+1)+A057428(A039828(n+2))`
-/

namespace A375126.P8103624303558723756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295126 (n + 1) + A057428 (A039828 (n + 2)).toNat

end

end A375126.P8103624303558723756

/-! ## A375126.P4470992084153000260

`A295126(n+1)-A158388(A094144(n+1))`
-/

namespace A375126.P4470992084153000260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295126 (n + 1) - A158388 (A094144 (n + 1)).toNat

end

end A375126.P4470992084153000260

/-!
# A375127: The anti-run-leader transformation for standard compositions.

The programs for A375127, there is no canonical definition to state claims against.
-/

/-! ## A375127.P1032407959409933922

`A375125(A375126(n))%A018884(n+3)`
-/

namespace A375127.P1032407959409933922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A375125 (A375126 n).toNat) (A018884 (n + 3))

end

end A375127.P1032407959409933922

/-! ## A375127.P6798183734667791371

`A375125(A375126(n)%A374638(3*(n+1)))`
-/

namespace A375127.P6798183734667791371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375125 (Int.tmod (A375126 n) (A374638 (3 * (n + 1)))).toNat

end

end A375127.P6798183734667791371

/-! ## A375127.P12028664473633513272

`A375125(A375126(n)%A001771(n+1))`
-/

namespace A375127.P12028664473633513272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375125 (Int.tmod (A375126 n) (A001771 (n + 1))).toNat

end

end A375127.P12028664473633513272

/-! ## A375127.P12274264703596126724

`A375125(A375126(n)%A327265(n))`
-/

namespace A375127.P12274264703596126724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375125 (Int.tmod (A375126 n) (A327265 n)).toNat

end

end A375127.P12274264703596126724

/-! ## A375127.P11897416721229508023

`A375125(A375126(n)+A348800(n))`
-/

namespace A375127.P11897416721229508023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375125 (A375126 n + A348800 n).toNat

end

end A375127.P11897416721229508023

/-!
# A375128: Irregular triangle read by rows where row n lists the minima of maximal strictly increasing runs in the weakly increasing prime indices of n.

The programs for A375128, there is no canonical definition to state claims against.
-/

/-! ## A375128.P775924359366113596

`A055396(A015919(n+3)*A128651(n+2))`
-/

namespace A375128.P775924359366113596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A015919 (n + 3) * A128651 (n + 2)).toNat

end

end A375128.P775924359366113596

/-! ## A375128.P8665534993808727112

`A055396(A001132(n+1)*A128651(n+2))`
-/

namespace A375128.P8665534993808727112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A001132 (n + 1) * A128651 (n + 2)).toNat

end

end A375128.P8665534993808727112

/-!
# A375129: Number of combinatorially distinct ways to dissect a rectangle into n rectangles, taking into account the ordering of the lines that extend the sides.

The programs for A375129, there is no canonical definition to state claims against.
-/

/-! ## A375129.P6068193833440188097

`floor((A059843(n!*A326702(n)+1)-n)/2)`
-/

namespace A375129.P6068193833440188097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A059843 ((Nat.factorial n : ℤ) * A326702 n + 1).toNat - (n : ℤ) : ℚ) / 2⌋

end

end A375129.P6068193833440188097

/-! ## A375129.P5658101999623991296

`A037027(n)+A004526(A099237(n))`
-/

namespace A375129.P5658101999623991296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037027 n + A004526 (A099237 n).toNat

end

end A375129.P5658101999623991296

/-! ## A375129.P8967562366112546916

`A339218(A119330(n))+A000142(n)`
-/

namespace A375129.P8967562366112546916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339218 (A119330 n).toNat + A000142 n

end

end A375129.P8967562366112546916

/-!
# A375130: Number of nonaligned dissections of a rectangle into n rectangles.

The programs for A375130, there is no canonical definition to state claims against.
-/

/-! ## A375130.P14935054170827883435

`or(A197433(n), A222758(A000142(n)))`
-/

namespace A375130.P14935054170827883435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A197433 n) (A222758 (A000142 n).toNat)

end

end A375130.P14935054170827883435

/-! ## A375130.P4018091368322679570

`or(A230295(A001426(n)), A280937(n))`
-/

namespace A375130.P4018091368322679570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A230295 (A001426 n).toNat) (A280937 n)

end

end A375130.P4018091368322679570

/-! ## A375130.P5727858923717643508

`or(A038119(n+1), A332296(A332296(n)))`
-/

namespace A375130.P5727858923717643508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A038119 (n + 1)) (A332296 (A332296 n).toNat)

end

end A375130.P5727858923717643508

/-!
# A375131: Number of trivalent dissections of a rectangle into n rectangles.

The programs for A375131, there is no canonical definition to state claims against.
-/

/-! ## A375131.P15497612519261489672

`A000142(n)-A233864(A221409(n))`
-/

namespace A375131.P15497612519261489672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A233864 (A221409 n).toNat

end

end A375131.P15497612519261489672

/-! ## A375131.P5336296238230664144

`A000142(n)-A088526(A174702(n+1))`
-/

namespace A375131.P5336296238230664144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A088526 (A174702 (n + 1)).toNat

end

end A375131.P5336296238230664144

/-! ## A375131.P8699730355237302075

`A360462(n)-A088526(A174702(n+1))`
-/

namespace A375131.P8699730355237302075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360462 n - A088526 (A174702 (n + 1)).toNat

end

end A375131.P8699730355237302075

/-!
# A375132: Number of nonaligned trivalent dissections of a rectangle into n rectangles.

The programs for A375132, there is no canonical definition to state claims against.
-/

/-! ## A375132.P14769234129896386870

`A189663(A072774(n+1)+A004211(n))`
-/

namespace A375132.P14769234129896386870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189663 (A072774 (n + 1) + A004211 n).toNat

end

end A375132.P14769234129896386870

/-! ## A375132.P15322518691616580642

`A219652(A000670(n))+A092661(n+1)`
-/

namespace A375132.P15322518691616580642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219652 (A000670 n).toNat + A092661 (n + 1)

end

end A375132.P15322518691616580642

/-!
# A375133: Number of integer partitions of n whose maximal anti-runs have distinct maxima.

The programs for A375133, there is no canonical definition to state claims against.
-/

/-! ## A375133.P14530201251946857129

`A000041(n)-A375401(n)`
-/

namespace A375133.P14530201251946857129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A375401 n

end

end A375133.P14530201251946857129

/-! ## A375133.P7698970907171787290

`A213598(n)-A375401(n)`
-/

namespace A375133.P7698970907171787290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 n - A375401 n

end

end A375133.P7698970907171787290

/-! ## A375133.P13236634548520597670

`∑[A002865(n)]-A375401(n)`
-/

namespace A375133.P13236634548520597670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A375401 n

end

end A375133.P13236634548520597670

/-! ## A375133.P7006922554886801153

`A238343(A000217(n))-A375401(n)`
-/

namespace A375133.P7006922554886801153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238343 (A000217 n).toNat - A375401 n

end

end A375133.P7006922554886801153

/-! ## A375133.P10327629011357506871

`A375134(n)+A375404(n)-A375401(n)`
-/

namespace A375133.P10327629011357506871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375134 n + (A375404 n - A375401 n)

end

end A375133.P10327629011357506871

/-!
# A375134: Number of integer partitions of n whose maximal anti-runs have distinct minima.

The programs for A375134, there is no canonical definition to state claims against.
-/

/-! ## A375134.P2907765146196350543

`A000041(n)-A375404(n)`
-/

namespace A375134.P2907765146196350543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A375404 n

end

end A375134.P2907765146196350543

/-! ## A375134.P6019813589216991612

`A213598(n)-A375404(n)`
-/

namespace A375134.P6019813589216991612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 n - A375404 n

end

end A375134.P6019813589216991612

/-! ## A375134.P2321973219307267422

`A058398(A001844(n))-A375404(n)`
-/

namespace A375134.P2321973219307267422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058398 (A001844 n).toNat - A375404 n

end

end A375134.P2321973219307267422

/-! ## A375134.P1135609143572253282

`A001055(A000079(n))-A375404(n)`
-/

namespace A375134.P1135609143572253282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (A000079 n).toNat - A375404 n

end

end A375134.P1135609143572253282

/-!
# A375135: Number of integer compositions of n whose leaders of maximal strictly increasing runs are not weakly decreasing.

The programs for A375135, there is no canonical definition to state claims against.
-/

/-! ## A375135.P9384143147395070480

`A011782(n)-A374697(n)`
-/

namespace A375135.P9384143147395070480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A374697 n

end

end A375135.P9384143147395070480

/-! ## A375135.P1845968558481909783

`A039991(∑[n])-A374697(n)`
-/

namespace A375135.P1845968558481909783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039991 (∑ j ∈ Finset.range (n + 1), f1 j) - A374697 n

end

end A375135.P1845968558481909783

/-! ## A375135.P16238096563418763719

`A189076(n)+A374636(n)-A374697(n)`
-/

namespace A375135.P16238096563418763719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189076 n + (A374636 n - A374697 n)

end

end A375135.P16238096563418763719

/-! ## A375135.P16496104841240641360

`A000010(A000079(n))-A374697(n)`
-/

namespace A375135.P16496104841240641360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A000079 n).toNat - A374697 n

end

end A375135.P16496104841240641360

/-! ## A375135.P421396800439246831

`A000010(A060546(2*n))-A374697(n)`
-/

namespace A375135.P421396800439246831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A060546 (2 * n)).toNat - A374697 n

end

end A375135.P421396800439246831

/-!
# A375136: Number of maximal strictly increasing runs in the weakly increasing prime factors of n.

The programs for A375136, the canonical program `A375136.P12794075087779853218` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375136 has offset 1).

The definition of A375136 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375136.P12935701458701966427

`ceil(∑{e}[n+1, #-n/(n+1)])`
-/

namespace A375136.P12935701458701966427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℚ) - (n : ℚ) / (n + 1 : ℚ))⌉

end

end A375136.P12935701458701966427

namespace A375136

/-- `ceil(∑{e}[n+1, #-n/(n+1)])` -/
def P12935701458701966427.Spec : Prop :=
  ∀ n, P12935701458701966427.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P4900715633577420529

`(∑{e}[1+n, #-1]+1)%(n+1)`
-/

namespace A375136.P4900715633577420529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1) + 1) (n + 1 : ℤ)

end

end A375136.P4900715633577420529

namespace A375136

/-- `(∑{e}[1+n, #-1]+1)%(n+1)` -/
def P4900715633577420529.Spec : Prop :=
  ∀ n, P4900715633577420529.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P7993418100566940139

`∑{e}[n+1, #]-floor(∑{p}[1+n, root(γ, #)])`
-/

namespace A375136.P7993418100566940139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) - ⌊∑ p ∈ Nat.primeFactors (f2 n), Real.eulerMascheroniConstant ^ (1 / (p : ℝ))⌋

end

end A375136.P7993418100566940139

namespace A375136

/-- `∑{e}[n+1, #]-floor(∑{p}[1+n, root(γ, #)])` -/
def P7993418100566940139.Spec : Prop :=
  ∀ n, P7993418100566940139.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P6563138093206180126

`∑{e}[1+n, #-1]+char[gcd(floor((n+1)/2), n+1)]`
-/

namespace A375136.P6563138093206180126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊(n + 1 : ℚ) / 2⌋ (n + 1 : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1) + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A375136.P6563138093206180126

namespace A375136

/-- `∑{e}[1+n, #-1]+char[gcd(floor((n+1)/2), n+1)]` -/
def P6563138093206180126.Spec : Prop :=
  ∀ n, P6563138093206180126.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P12794075087779853218

`∑{e}[A217434(n+1), #]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A375136

/-- `∑{e}[A217434(n+1), #]` -/
def P12794075087779853218.Spec : Prop :=
  ∀ n, (P12794075087779853218.a n : ℤ) = A375136 (n + 1)

theorem P12794075087779853218.correct : P12794075087779853218.Spec := by
  intro n
  simp only [A375136, Nat.add_sub_cancel]

end A375136

/-! ## A375136.P1341822205493390707

`(A046660(n+1)+1)%(n+1)`
-/

namespace A375136.P1341822205493390707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046660 (n + 1) + 1) (n + 1 : ℤ)

end

end A375136.P1341822205493390707

namespace A375136

/-- `(A046660(n+1)+1)%(n+1)` -/
def P1341822205493390707.Spec : Prop :=
  ∀ n, P1341822205493390707.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P3528469501623561355

`A001222(A217434(n+1))`
-/

namespace A375136.P3528469501623561355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A217434 (n + 1)).toNat

end

end A375136.P3528469501623561355

namespace A375136

/-- `A001222(A217434(n+1))` -/
def P3528469501623561355.Spec : Prop :=
  ∀ n, P3528469501623561355.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P1196704756170607769

`A057427(n)+A046660(n+1)`
-/

namespace A375136.P1196704756170607769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + A046660 (n + 1)

end

end A375136.P1196704756170607769

namespace A375136

/-- `A057427(n)+A046660(n+1)` -/
def P1196704756170607769.Spec : Prop :=
  ∀ n, P1196704756170607769.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P16842045082783998366

`A046660(n+1)-A057428(n)`
-/

namespace A375136.P16842045082783998366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (n + 1) - A057428 n

end

end A375136.P16842045082783998366

namespace A375136

/-- `A046660(n+1)-A057428(n)` -/
def P16842045082783998366.Spec : Prop :=
  ∀ n, P16842045082783998366.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P12250722523515278924

`A046660(n+1)+1-A000007(n)`
-/

namespace A375136.P12250722523515278924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (n + 1) + (1 - A000007 n)

end

end A375136.P12250722523515278924

namespace A375136

/-- `A046660(n+1)+1-A000007(n)` -/
def P12250722523515278924.Spec : Prop :=
  ∀ n, P12250722523515278924.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P10398522023518523771

`A001222(n+1)-A297155(n+1)`
-/

namespace A375136.P10398522023518523771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A297155 (n + 1)

end

end A375136.P10398522023518523771

namespace A375136

/-- `A001222(n+1)-A297155(n+1)` -/
def P10398522023518523771.Spec : Prop :=
  ∀ n, P10398522023518523771.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P1294409138188927962

`A113901(n+1)%A073093(n+1)`
-/

namespace A375136.P1294409138188927962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A113901 (n + 1)) (A073093 (n + 1))

end

end A375136.P1294409138188927962

namespace A375136

/-- `A113901(n+1)%A073093(n+1)` -/
def P1294409138188927962.Spec : Prop :=
  ∀ n, P1294409138188927962.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P15816270416583488899

`A046660(n+1)+n/A028310(n)`
-/

namespace A375136.P15816270416583488899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046660 (n + 1) : ℚ) + (n : ℚ) / (A028310 n : ℚ)

end

end A375136.P15816270416583488899

namespace A375136

/-- `A046660(n+1)+n/A028310(n)` -/
def P15816270416583488899.Spec : Prop :=
  ∀ n, P15816270416583488899.a n = (A375136 (n + 1) : ℚ)

end A375136

/-! ## A375136.P5799837003700292741

`A046660(n+1)+A001221(A020639(n+1))`
-/

namespace A375136.P5799837003700292741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (n + 1) + A001221 (A020639 (n + 1)).toNat

end

end A375136.P5799837003700292741

namespace A375136

/-- `A046660(n+1)+A001221(A020639(n+1))` -/
def P5799837003700292741.Spec : Prop :=
  ∀ n, P5799837003700292741.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P2390450029871451921

`A051903(A007947(n+1))+A046660(n+1)`
-/

namespace A375136.P2390450029871451921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A007947 (n + 1)).toNat + A046660 (n + 1)

end

end A375136.P2390450029871451921

namespace A375136

/-- `A051903(A007947(n+1))+A046660(n+1)` -/
def P2390450029871451921.Spec : Prop :=
  ∀ n, P2390450029871451921.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P8922358723060868468

`A046660(n+1)+A001221(A061142(n+1))`
-/

namespace A375136.P8922358723060868468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (n + 1) + A001221 (A061142 (n + 1)).toNat

end

end A375136.P8922358723060868468

namespace A375136

/-- `A046660(n+1)+A001221(A061142(n+1))` -/
def P8922358723060868468.Spec : Prop :=
  ∀ n, P8922358723060868468.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P4353334007273094279

`A001222(n+1)-A070824(A034444(n+1))`
-/

namespace A375136.P4353334007273094279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A070824 (A034444 (n + 1)).toNat

end

end A375136.P4353334007273094279

namespace A375136

/-- `A001222(n+1)-A070824(A034444(n+1))` -/
def P4353334007273094279.Spec : Prop :=
  ∀ n, P4353334007273094279.a n = A375136 (n + 1)

end A375136

/-! ## A375136.P3927890589570315764

`A051903(n+1)+A046660(n+1)-A066301(n+1)`
-/

namespace A375136.P3927890589570315764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1) + A046660 (n + 1) - A066301 (n + 1)

end

end A375136.P3927890589570315764

namespace A375136

/-- `A051903(n+1)+A046660(n+1)-A066301(n+1)` -/
def P3927890589570315764.Spec : Prop :=
  ∀ n, P3927890589570315764.a n = A375136 (n + 1)

end A375136

/-!
# A375137: Numbers k such that the k-th composition in standard order (row k of A066099) matches the dashed pattern 1-32.

The programs for A375137, there is no canonical definition to state claims against.
-/

/-! ## A375137.P12296211186784752365

`∩[A335480(n+1), A375139(n+1)]`
-/

namespace A375137.P12296211186784752365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335480 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375139 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375137.P12296211186784752365

/-! ## A375137.P14852303921529875820

`A335480(A381035(n+1)%A050678(n+4))`
-/

namespace A375137.P14852303921529875820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335480 (Int.tmod (A381035 (n + 1)) (A050678 (n + 4))).toNat

end

end A375137.P14852303921529875820

/-! ## A375137.P4711735939741942499

`A335480(A355547(n+1))`
-/

namespace A375137.P4711735939741942499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335480 (A355547 (n + 1)).toNat

end

end A375137.P4711735939741942499

/-! ## A375137.P15643988997523314824

`record[A335480(A374740(n)+A004197(n))]`
-/

namespace A375137.P15643988997523314824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335480 (A374740 n + A004197 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375137.P15643988997523314824

/-!
# A375138: Numbers k such that the k-th composition in standard order (row k of A066099) matches the dashed pattern 23-1.

The programs for A375138, there is no canonical definition to state claims against.
-/

/-! ## A375138.P4496055704639013779

`∩[A023768(n+1), A335482(n+1)]`
-/

namespace A375138.P4496055704639013779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375138.P4496055704639013779

/-! ## A375138.P183653067695230331

`∩[A296752(n+1), A335482(n+1)]`
-/

namespace A375138.P183653067695230331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296752 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375138.P183653067695230331

/-! ## A375138.P16792828944080080475

`∩[A023794(n+1), A335482(n+1)]`
-/

namespace A375138.P16792828944080080475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023794 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375138.P16792828944080080475

/-! ## A375138.P12705698240047699917

`A335482(A090240(n+1)%A167202(n+1))`
-/

namespace A375138.P12705698240047699917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335482 (Int.tmod (A090240 (n + 1)) (A167202 (n + 1))).toNat

end

end A375138.P12705698240047699917

/-!
# A375140: Number of integer compositions of n whose leaders of weakly increasing runs are not strictly decreasing.

The programs for A375140, there is no canonical definition to state claims against.
-/

/-! ## A375140.P2829394143993607067

`2^n-A188920(n+1)`
-/

namespace A375140.P2829394143993607067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A188920 (n + 1)

end

end A375140.P2829394143993607067

/-! ## A375140.P9756339790729077549

`A000051(n)-(A188920(n+1)+1)`
-/

namespace A375140.P9756339790729077549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A188920 (n + 1) + 1)

end

end A375140.P9756339790729077549

/-! ## A375140.P17028225598520063104

`A006127(n)-(A188920(n+1)+n)`
-/

namespace A375140.P17028225598520063104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006127 n - (A188920 (n + 1) + (n : ℤ))

end

end A375140.P17028225598520063104

/-! ## A375140.P7560453276853242745

`A189076(n+1)+A374636(n+1)-A188920(n+1)`
-/

namespace A375140.P7560453276853242745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189076 (n + 1) + (A374636 (n + 1) - A188920 (n + 1))

end

end A375140.P7560453276853242745

/-!
# A375141: Number of even reduced Latin squares of order n.

The programs for A375141, there is no canonical definition to state claims against.
-/

/-! ## A375141.P4982217184586821930

`A000315(n+1)-A375121(n+1)`
-/

namespace A375141.P4982217184586821930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000315 (n + 1) - A375121 (n + 1)

end

end A375141.P4982217184586821930

/-! ## A375141.P10001611389022626925

`A001009(∑[n+1])-A375121(n+1)`
-/

namespace A375141.P10001611389022626925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001009 (∑ j ∈ Finset.range (n + 1), f1 j) - A375121 (n + 1)

end

end A375141.P10001611389022626925

/-! ## A375141.P9853743486107832329

`A057997(n+1)/(n+1)-A375121(n+1)`
-/

namespace A375141.P9853743486107832329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057997 (n + 1) : ℚ) / (n + 1 : ℚ) - (A375121 (n + 1) : ℚ)

end

end A375141.P9853743486107832329

/-!
# A375142: Numbers whose powerful part (A057521) is a power of a squarefree number that is larger than 1 (A072777).

The programs for A375142, the canonical program `A375142.P12759265207830795448` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375142 has offset 1).

The definition of A375142 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3618 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375142.P12759265207830795448

`eq[1, A071625(A003557(n+1))]+1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A375142

/-- `eq[1, A071625(A003557(n+1))]+1` -/
def P12759265207830795448.Spec : Prop :=
  ∀ n, (P12759265207830795448.a n : ℤ) = A375142 (n + 1)

theorem P12759265207830795448.correct : P12759265207830795448.Spec := by
  intro n
  simp only [A375142, Nat.add_sub_cancel]

end A375142

/-! ## A375142.P4917912789870306176

`eq[1, A340373(A181819(1+n))]+1`
-/

namespace A375142.P4917912789870306176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340373 (A181819 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375142.P4917912789870306176

namespace A375142

/-- `eq[1, A340373(A181819(1+n))]+1` -/
def P4917912789870306176.Spec : Prop :=
  ∀ n, (P4917912789870306176.a n : ℤ) = A375142 (n + 1)

end A375142

/-!
# A375143: Numbers whose prime factorization has a minimum exponent that is larger than 1 and is 1 less than the maximum exponent.

The programs for A375143, there is no canonical definition to state claims against.
-/

/-! ## A375143.P9565969354085774159

`filter[A001694(1+n), A062977(#)]`
-/

namespace A375143.P9565969354085774159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A062977 (f1 j).toNat = 1) n)

end

end A375143.P9565969354085774159

/-! ## A375143.P1240613481203547860

`filter[A325241(n+1), A380439(#)]`
-/

namespace A375143.P1240613481203547860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325241 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380439 (f1 j).toNat = 1) n)

end

end A375143.P1240613481203547860

/-! ## A375143.P7805414517072918735

`filter[A325241(n+1), A380440(#)]`
-/

namespace A375143.P7805414517072918735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325241 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380440 (f1 j).toNat = 1) n)

end

end A375143.P7805414517072918735

/-! ## A375143.P15081330844949424970

`∩[A001694(n+1), A325241(n+1)]`
-/

namespace A375143.P15081330844949424970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325241 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375143.P15081330844949424970

/-! ## A375143.P12238829321808267486

`∩[A046099(n+1), A325241(n+1)]`
-/

namespace A375143.P12238829321808267486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325241 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375143.P12238829321808267486

/-! ## A375143.P4721586026680517101

`∩[A052486(n+1), A325241(n+1)]`
-/

namespace A375143.P4721586026680517101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325241 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375143.P4721586026680517101

/-! ## A375143.P17521947220931397789

`∩[A059172(n+1), A325241(n+1)]`
-/

namespace A375143.P17521947220931397789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325241 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375143.P17521947220931397789

/-! ## A375143.P4697355240401896379

`∩[A072412(n+1), A325241(n+1)]`
-/

namespace A375143.P4697355240401896379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072412 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325241 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375143.P4697355240401896379

/-! ## A375143.P12187352747189172524

`∩[A074451(n+1), A325241(n+1)]`
-/

namespace A375143.P12187352747189172524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074451 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325241 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375143.P12187352747189172524

/-! ## A375143.P4316145284974673218

`∩[A102834(n+1), A325241(n+1)]`
-/

namespace A375143.P4316145284974673218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325241 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375143.P4316145284974673218

/-!
# A375144: Numbers whose prime factorization has exactly two exponents that equal 2 and has no higher exponents.

The programs for A375144, the canonical program `A375144.P11032156288611190920` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375144 has offset 1).

The definition of A375144 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375144.P14214234181835342387

`∩[A338539(n+1), A386797(n+1)]`
-/

namespace A375144.P14214234181835342387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386797 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375144.P14214234181835342387

namespace A375144

/-- `∩[A338539(n+1), A386797(n+1)]` -/
def P14214234181835342387.Spec : Prop :=
  ∀ n, (P14214234181835342387.a n : ℤ) = A375144 (n + 1)

end A375144

/-! ## A375144.P14127716186743291165

`∩[A036785(n+1), A195086(n+1)]`
-/

namespace A375144.P14127716186743291165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375144.P14127716186743291165

namespace A375144

/-- `∩[A036785(n+1), A195086(n+1)]` -/
def P14127716186743291165.Spec : Prop :=
  ∀ n, (P14127716186743291165.a n : ℤ) = A375144 (n + 1)

end A375144

/-! ## A375144.P17242535784268083864

`∩[A072413(n+1), A195086(n+1)]`
-/

namespace A375144.P17242535784268083864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375144.P17242535784268083864

namespace A375144

/-- `∩[A072413(n+1), A195086(n+1)]` -/
def P17242535784268083864.Spec : Prop :=
  ∀ n, (P17242535784268083864.a n : ℤ) = A375144 (n + 1)

end A375144

/-! ## A375144.P12211446083246184425

`∩[A082295(n+1), A195086(n+1)]`
-/

namespace A375144.P12211446083246184425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082295 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375144.P12211446083246184425

namespace A375144

/-- `∩[A082295(n+1), A195086(n+1)]` -/
def P12211446083246184425.Spec : Prop :=
  ∀ n, (P12211446083246184425.a n : ℤ) = A375144 (n + 1)

end A375144

/-! ## A375144.P13058567413177002020

`∩[A195086(n+1), A338539(n+1)]`
-/

namespace A375144.P13058567413177002020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375144.P13058567413177002020

namespace A375144

/-- `∩[A195086(n+1), A338539(n+1)]` -/
def P13058567413177002020.Spec : Prop :=
  ∀ n, (P13058567413177002020.a n : ℤ) = A375144 (n + 1)

end A375144

/-! ## A375144.P15499345847791695500

`∩[A195086(n+1), A377563(n+1)]`
-/

namespace A375144.P15499345847791695500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377563 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375144.P15499345847791695500

namespace A375144

/-- `∩[A195086(n+1), A377563(n+1)]` -/
def P15499345847791695500.Spec : Prop :=
  ∀ n, (P15499345847791695500.a n : ℤ) = A375144 (n + 1)

end A375144

/-! ## A375144.P5154603387591101749

`∩[A195086(n+1), A377817(n+1)]`
-/

namespace A375144.P5154603387591101749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377817 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375144.P5154603387591101749

namespace A375144

/-- `∩[A195086(n+1), A377817(n+1)]` -/
def P5154603387591101749.Spec : Prop :=
  ∀ n, (P5154603387591101749.a n : ℤ) = A375144 (n + 1)

end A375144

/-! ## A375144.P13206607197777900095

`∩[A195086(n+1), A386797(n+1)]`
-/

namespace A375144.P13206607197777900095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386797 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375144.P13206607197777900095

namespace A375144

/-- `∩[A195086(n+1), A386797(n+1)]` -/
def P13206607197777900095.Spec : Prop :=
  ∀ n, (P13206607197777900095.a n : ℤ) = A375144 (n + 1)

end A375144

/-! ## A375144.P9857567406246335050

`filter[A195086(n+1), A212793(#)]`
-/

namespace A375144.P9857567406246335050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A375144.P9857567406246335050

namespace A375144

/-- `filter[A195086(n+1), A212793(#)]` -/
def P9857567406246335050.Spec : Prop :=
  ∀ n, P9857567406246335050.a n = A375144 (n + 1)

end A375144

/-! ## A375144.P17215228723450907379

`filter[A195086(n+1), A355823(#)]`
-/

namespace A375144.P17215228723450907379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355823 (f1 j).toNat = 1) n)

end

end A375144.P17215228723450907379

namespace A375144

/-- `filter[A195086(n+1), A355823(#)]` -/
def P17215228723450907379.Spec : Prop :=
  ∀ n, P17215228723450907379.a n = A375144 (n + 1)

end A375144

/-! ## A375144.P4553516802184198486

`filter[A195086(n+1), A355825(#)]`
-/

namespace A375144.P4553516802184198486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355825 (f1 j).toNat = 1) n)

end

end A375144.P4553516802184198486

namespace A375144

/-- `filter[A195086(n+1), A355825(#)]` -/
def P4553516802184198486.Spec : Prop :=
  ∀ n, P4553516802184198486.a n = A375144 (n + 1)

end A375144

/-! ## A375144.P11032156288611190920

`filter[A338539(n+1), A212793(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A375144

/-- `filter[A338539(n+1), A212793(#)]` -/
def P11032156288611190920.Spec : Prop :=
  ∀ n, P11032156288611190920.a n = A375144 (n + 1)

theorem P11032156288611190920.correct : P11032156288611190920.Spec := by
  intro n
  simp only [A375144, Nat.add_sub_cancel]

end A375144

/-! ## A375144.P17583580360514109468

`filter[A195086(n+1), A359429(#)]`
-/

namespace A375144.P17583580360514109468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A375144.P17583580360514109468

namespace A375144

/-- `filter[A195086(n+1), A359429(#)]` -/
def P17583580360514109468.Spec : Prop :=
  ∀ n, P17583580360514109468.a n = A375144 (n + 1)

end A375144

/-! ## A375144.P6406778316537174554

`filter[A195086(n+1), A380454(#)]`
-/

namespace A375144.P6406778316537174554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380454 (f1 j).toNat = 1) n)

end

end A375144.P6406778316537174554

namespace A375144

/-- `filter[A195086(n+1), A380454(#)]` -/
def P6406778316537174554.Spec : Prop :=
  ∀ n, P6406778316537174554.a n = A375144 (n + 1)

end A375144

/-! ## A375144.P12699580422439074863

`filter[A386797(n+1), A212793(#)]`
-/

namespace A375144.P12699580422439074863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386797 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A212793 (f1 j).toNat = 1) n)

end

end A375144.P12699580422439074863

namespace A375144

/-- `filter[A386797(n+1), A212793(#)]` -/
def P12699580422439074863.Spec : Prop :=
  ∀ n, P12699580422439074863.a n = A375144 (n + 1)

end A375144

/-! ## A375144.P2643577249723767663

`filter[A338539(n+1), A359429(#)]`
-/

namespace A375144.P2643577249723767663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A375144.P2643577249723767663

namespace A375144

/-- `filter[A338539(n+1), A359429(#)]` -/
def P2643577249723767663.Spec : Prop :=
  ∀ n, P2643577249723767663.a n = A375144 (n + 1)

end A375144

/-! ## A375144.P7331213022189999630

`filter[A386797(n+1), A359429(#)]`
-/

namespace A375144.P7331213022189999630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386797 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A375144.P7331213022189999630

namespace A375144

/-- `filter[A386797(n+1), A359429(#)]` -/
def P7331213022189999630.Spec : Prop :=
  ∀ n, P7331213022189999630.a n = A375144 (n + 1)

end A375144

/-! ## A375144.P4579844211818161448

`∩[A048111(n+1), A195086(n+1)]`
-/

namespace A375144.P4579844211818161448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048111 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375144.P4579844211818161448

namespace A375144

/-- `∩[A048111(n+1), A195086(n+1)]` -/
def P4579844211818161448.Spec : Prop :=
  ∀ n, (P4579844211818161448.a n : ℤ) = A375144 (n + 1)

end A375144

/-! ## A375144.P9429536639277862556

`filter[A195086(n+1), A353470(#)]`
-/

namespace A375144.P9429536639277862556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353470 (f1 j).toNat = 1) n)

end

end A375144.P9429536639277862556

namespace A375144

/-- `filter[A195086(n+1), A353470(#)]` -/
def P9429536639277862556.Spec : Prop :=
  ∀ n, P9429536639277862556.a n = A375144 (n + 1)

end A375144

/-! ## A375144.P12108261526738993118

`filter[A195086(n+1), A353625(#)]`
-/

namespace A375144.P12108261526738993118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195086 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353625 (f1 j).toNat = 1) n)

end

end A375144.P12108261526738993118

namespace A375144

/-- `filter[A195086(n+1), A353625(#)]` -/
def P12108261526738993118.Spec : Prop :=
  ∀ n, P12108261526738993118.a n = A375144 (n + 1)

end A375144

/-!
# A375145: Numbers whose prime factorization has exactly one exponent that is larger than 2.

The programs for A375145, the canonical program `A375145.P4922130066098864515` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375145 has offset 1).

The definition of A375145 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8078 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375145.P4922130066098864515

`eq[1, A295659(n+1)]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A375145

/-- `eq[1, A295659(n+1)]+1` -/
def P4922130066098864515.Spec : Prop :=
  ∀ n, (P4922130066098864515.a n : ℤ) = A375145 (n + 1)

theorem P4922130066098864515.correct : P4922130066098864515.Spec := by
  intro n
  simp only [A375145, Nat.add_sub_cancel]

end A375145

/-! ## A375145.P16433268326839235992

`filter[A002808(1+n), A295659(#)]`
-/

namespace A375145.P16433268326839235992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295659 (f1 j).toNat = 1) n)

end

end A375145.P16433268326839235992

namespace A375145

/-- `filter[A002808(1+n), A295659(#)]` -/
def P16433268326839235992.Spec : Prop :=
  ∀ n, P16433268326839235992.a n = A375145 (n + 1)

end A375145

/-! ## A375145.P11138402931218404357

`eq[2, A368248(n+1)]+1`
-/

namespace A375145.P11138402931218404357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368248 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A375145.P11138402931218404357

namespace A375145

/-- `eq[2, A368248(n+1)]+1` -/
def P11138402931218404357.Spec : Prop :=
  ∀ n, (P11138402931218404357.a n : ℤ) = A375145 (n + 1)

end A375145

/-! ## A375145.P15186107911791014462

`∪[A074451(n+1), A345193(n+1)]`
-/

namespace A375145.P15186107911791014462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074451 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A375145.P15186107911791014462

namespace A375145

/-- `∪[A074451(n+1), A345193(n+1)]` -/
def P15186107911791014462.Spec : Prop :=
  ∀ n, (P15186107911791014462.a n : ℤ) = A375145 (n + 1)

end A375145

/-! ## A375145.P6230948723446540652

`∪[A345193(n+1), A362148(n+1)]`
-/

namespace A375145.P6230948723446540652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345193 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362148 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A375145.P6230948723446540652

namespace A375145

/-- `∪[A345193(n+1), A362148(n+1)]` -/
def P6230948723446540652.Spec : Prop :=
  ∀ n, (P6230948723446540652.a n : ℤ) = A375145 (n + 1)

end A375145

/-! ## A375145.P2595123103033040612

`∪[A345193(n+1), A377844(n+1)]`
-/

namespace A375145.P2595123103033040612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345193 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377844 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A375145.P2595123103033040612

namespace A375145

/-- `∪[A345193(n+1), A377844(n+1)]` -/
def P2595123103033040612.Spec : Prop :=
  ∀ n, (P2595123103033040612.a n : ℤ) = A375145 (n + 1)

end A375145

/-!
# A375146: Numbers whose prime factorization has exactly one exponent that is larger than 3.

The programs for A375146, the canonical program `A375146.P15868328872555913811` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375146 has offset 1).

The definition of A375146 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3758 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375146.P15868328872555913811

`eq[1, A295884(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A375146

/-- `eq[1, A295884(n+1)]+1` -/
def P15868328872555913811.Spec : Prop :=
  ∀ n, (P15868328872555913811.a n : ℤ) = A375146 (n + 1)

theorem P15868328872555913811.correct : P15868328872555913811.Spec := by
  intro n
  simp only [A375146, Nat.add_sub_cancel]

end A375146

/-!
# A375148: Expansion of Sum_{k in Z} x^k / (1 - x^(7*k+2)).

The programs for A375148, the canonical program `A375148.P8970796879858898226` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375148 has offset 0).

The definition of A375148 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375148.P8970796879858898226

`A363852(1+n)-A363857(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A375148

/-- `A363852(1+n)-A363857(n+1)` -/
def P8970796879858898226.Spec : Prop :=
  ∀ n, P8970796879858898226.a n = A375148 n

theorem P8970796879858898226.correct : P8970796879858898226.Spec := by
  intro n
  simp only [A375148]

end A375148

/-! ## A375148.P3361480447238269041

`A363795(A017017(n)-1)-A363807(A017005(n))`
-/

namespace A375148.P3361480447238269041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363795 (A017017 n - 1).toNat - A363807 (A017005 n).toNat

end

end A375148.P3361480447238269041

namespace A375148

/-- `A363795(A017017(n)-1)-A363807(A017005(n))` -/
def P3361480447238269041.Spec : Prop :=
  ∀ n, P3361480447238269041.a n = A375148 n

end A375148

/-! ## A375148.P3845358371958131457

`C(A040001(n), A133500(A163088(n)))`
-/

namespace A375148.P3845358371958131457
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A040001 n).toNat (A133500 (A163088 n).toNat).toNat

end

end A375148.P3845358371958131457

namespace A375148

/-- `C(A040001(n), A133500(A163088(n)))` -/
def P3845358371958131457.Spec : Prop :=
  ∀ n, (P3845358371958131457.a n : ℤ) = A375148 n

end A375148

/-! ## A375148.P6753152493509494629

`A002325(A112798(C(∑[n]+4, 2)+4))`
-/

namespace A375148.P6753152493509494629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002325 (A112798 (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 4) 2 + 4)).toNat

end

end A375148.P6753152493509494629

namespace A375148

/-- `A002325(A112798(C(∑[n]+4, 2)+4))` -/
def P6753152493509494629.Spec : Prop :=
  ∀ n, P6753152493509494629.a n = A375148 n

end A375148

/-! ## A375148.P1318904635152308223

`A053838(A342728(n)^A053838(n))`
-/

namespace A375148.P1318904635152308223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053838 (SequenceMachineLib.roundAway ((A342728 n : ℚ) ^ (A053838 n : ℤ))).toNat

end

end A375148.P1318904635152308223

namespace A375148

/-- `A053838(A342728(n)^A053838(n))` -/
def P1318904635152308223.Spec : Prop :=
  ∀ n, P1318904635152308223.a n = A375148 n

end A375148

/-!
# A375149: Expansion of Sum_{k in Z} x^k / (1 - x^(7*k+4)).

The programs for A375149, the canonical program `A375149.P15885919979434386850` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375149 has offset 0).

The definition of A375149 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375149.P15885919979434386850

`A363850(1+n)-A363855(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A375149

/-- `A363850(1+n)-A363855(n+1)` -/
def P15885919979434386850.Spec : Prop :=
  ∀ n, P15885919979434386850.a n = A375149 n

theorem P15885919979434386850.correct : P15885919979434386850.Spec := by
  intro n
  simp only [A375149]

end A375149

/-! ## A375149.P15918389522449904071

`A279061(7*(n+1)-3)-A363855(n+1)`
-/

namespace A375149.P15918389522449904071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279061 (7 * (n + 1) - 3) - A363855 (n + 1)

end

end A375149.P15918389522449904071

namespace A375149

/-- `A279061(7*(n+1)-3)-A363855(n+1)` -/
def P15918389522449904071.Spec : Prop :=
  ∀ n, P15918389522449904071.a n = A375149 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15918389522449904071.correct : P15918389522449904071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375149] [A375149.P15918389522449904071.a, A375149.P15885919979434386850.a] [A279061, A279061.P5329778650763394169.f1, A279061.P5329778650763394169.a, A363850, A363850.P5431407368653199520.a, A363855, A363855.P11323486377278081280.a, A082784, A082784.P13357688651719004354.a, A363805, A363805.P1591649303551179484.f1, A363805.P1591649303551179484.a]

end A375149

/-! ## A375149.P16631446532266248559

`A363806(7*(n+1)-3)-A363855(n+1)`
-/

namespace A375149.P16631446532266248559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363806 (7 * (n + 1) - 3) - A363855 (n + 1)

end

end A375149.P16631446532266248559

namespace A375149

/-- `A363806(7*(n+1)-3)-A363855(n+1)` -/
def P16631446532266248559.Spec : Prop :=
  ∀ n, P16631446532266248559.a n = A375149 n

end A375149

/-! ## A375149.P2258706185848711677

`A279061(7*(n+1)-3)-A363808(7*(n+1)-3)`
-/

namespace A375149.P2258706185848711677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279061 (7 * (n + 1) - 3) - A363808 (7 * (n + 1) - 3)

end

end A375149.P2258706185848711677

namespace A375149

/-- `A279061(7*(n+1)-3)-A363808(7*(n+1)-3)` -/
def P2258706185848711677.Spec : Prop :=
  ∀ n, P2258706185848711677.a n = A375149 n

end A375149

/-! ## A375149.P2978449802358239793

`A063056(A028640(n))-A363855(n+1)`
-/

namespace A375149.P2978449802358239793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063056 (A028640 n).toNat - A363855 (n + 1)

end

end A375149.P2978449802358239793

namespace A375149

/-- `A063056(A028640(n))-A363855(n+1)` -/
def P2978449802358239793.Spec : Prop :=
  ∀ n, P2978449802358239793.a n = A375149 n

end A375149

/-!
# A375150: Expansion of Sum_{k in Z} x^k / (1 - x^(7*k+5)).

The programs for A375150, the canonical program `A375150.P910805378827683235` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375150 has offset 0).

The definition of A375150 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375150.P910805378827683235

`A362845(n+1)-A363854(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A375150

/-- `A362845(n+1)-A363854(n+1)` -/
def P910805378827683235.Spec : Prop :=
  ∀ n, P910805378827683235.a n = A375150 n

theorem P910805378827683235.correct : P910805378827683235.Spec := by
  intro n
  simp only [A375150]

end A375150

/-! ## A375150.P1156229462408601384

`A373336(A017041(n))`
-/

namespace A375150.P1156229462408601384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373336 (A017041 n).toNat

end

end A375150.P1156229462408601384

namespace A375150

/-- `A373336(A017041(n))` -/
def P1156229462408601384.Spec : Prop :=
  ∀ n, P1156229462408601384.a n = A375150 n

end A375150

/-! ## A375150.P8280975104551073928

`A279061(A017017(n)+2)-A363854(n+1)`
-/

namespace A375150.P8280975104551073928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279061 (A017017 n + 2).toNat - A363854 (n + 1)

end

end A375150.P8280975104551073928

namespace A375150

/-- `A279061(A017017(n)+2)-A363854(n+1)` -/
def P8280975104551073928.Spec : Prop :=
  ∀ n, P8280975104551073928.a n = A375150 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8280975104551073928.correct : P8280975104551073928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375150] [A375150.P8280975104551073928.a, A375150.P910805378827683235.a] [A017017, A017017.P16632027915442464889.a, A279061, A279061.P5329778650763394169.f1, A279061.P5329778650763394169.a, A362845, A362845.P17536639591038917226.a, A363854, A363854.P10747963757695572000.a, A082784, A082784.P13357688651719004354.a, A363808, A363808.P3028635677623268450.f1, A363808.P3028635677623268450.a]

end A375150

/-! ## A375150.P5904644192678437454

`A279061(A047883(n+1)+1)-A363854(n+1)`
-/

namespace A375150.P5904644192678437454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279061 (A047883 (n + 1) + 1).toNat - A363854 (n + 1)

end

end A375150.P5904644192678437454

namespace A375150

/-- `A279061(A047883(n+1)+1)-A363854(n+1)` -/
def P5904644192678437454.Spec : Prop :=
  ∀ n, P5904644192678437454.a n = A375150 n

end A375150

/-!
# A375155: a(n) = 2*a(n-1) + 1 for a(n-1) not prime, otherwise a(n) = prime(n) - 1; with a(1) = 147.

The programs for A375155, the canonical program `A375155.P2900107506833668113` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375155 has offset 1).

The definition of A375155 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 325 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375155.P2900107506833668113

`74*2^(n+1)-1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375155

/-- `74*2^(n+1)-1` -/
def P2900107506833668113.Spec : Prop :=
  ∀ n, P2900107506833668113.a n = A375155 (n + 1)

theorem P2900107506833668113.correct : P2900107506833668113.Spec := by
  intro n
  simp only [A375155, Nat.add_sub_cancel]

end A375155

/-! ## A375155.P12059821886369682419

`xor(1, 2*a(n-1))` with `a(0)=147`
-/

namespace A375155.P12059821886369682419
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [147] fun n a =>
  Nat.xor 1 (2 * a (n - 1))

end

end A375155.P12059821886369682419

namespace A375155

/-- `xor(1, 2*a(n-1))` -/
def P12059821886369682419.Spec : Prop :=
  ∀ n, (P12059821886369682419.a n : ℤ) = A375155 (n + 1)

end A375155

/-! ## A375155.P10138132847712563897

`or(2, 2*a(n-1)-1)` with `a(0)=147`
-/

namespace A375155.P10138132847712563897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [147] fun n a =>
  Int.lor 2 (2 * a (n - 1) - 1)

end

end A375155.P10138132847712563897

namespace A375155

/-- `or(2, 2*a(n-1)-1)` -/
def P10138132847712563897.Spec : Prop :=
  ∀ n, P10138132847712563897.a n = A375155 (n + 1)

end A375155

/-! ## A375155.P13133272732717825821

`A171390(n+3)`
-/

namespace A375155.P13133272732717825821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171390 (n + 3)

end

end A375155.P13133272732717825821

namespace A375155

/-- `A171390(n+3)` -/
def P13133272732717825821.Spec : Prop :=
  ∀ n, P13133272732717825821.a n = A375155 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13133272732717825821.correct : P13133272732717825821.Spec := by
  intro n
  simp only [A375155, Nat.add_sub_cancel, A375155.P13133272732717825821.a, A375155.P2900107506833668113.a, A171390, A171390.P1204949123831550913.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A375155

/-!
# A375156: In the binary expansion of n: expand bits 1 -> 01 and 0 -> x0 from most to least significant, where x is the complement of the previous bit from n.

The programs for A375156, the canonical program `A375156.P5944505907265701600` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375156 has offset 0).

The definition of A375156 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 256 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375156.P5944505907265701600

`and(A003188(A374625(n)), A374625(n))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A375156

/-- `and(A003188(A374625(n)), A374625(n))` -/
def P5944505907265701600.Spec : Prop :=
  ∀ n, P5944505907265701600.a n = A375156 n

theorem P5944505907265701600.correct : P5944505907265701600.Spec := by
  intro n
  simp only [A375156]

end A375156

/-! ## A375156.P5922314407350590460

`A339597(2*a(floor(n/2))+1-n%2)` with `a(0)=2, a(1)=1`
-/

namespace A375156.P5922314407350590460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  A339597 (2 * a ⌊(n : ℚ) / 2⌋.toNat + 1 - ((n % 2 : ℕ) : ℤ)).toNat

end

end A375156.P5922314407350590460

namespace A375156

/-- `A339597(2*a(floor(n/2))+1-n%2)` -/
def P5922314407350590460.Spec : Prop :=
  ∀ n, P5922314407350590460.a n = A375156 n

end A375156

/-! ## A375156.P8954086644038233834

`A179821(A374625(n))`
-/

namespace A375156.P8954086644038233834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179821 (A374625 n).toNat

end

end A375156.P8954086644038233834

namespace A375156

/-- `A179821(A374625(n))` -/
def P8954086644038233834.Spec : Prop :=
  ∀ n, P8954086644038233834.a n = A375156 n

end A375156

/-!
# A375158: Expansion of Sum_{k in Z} x^(2*k) / (1 - x^(7*k+2)).

The programs for A375158, there is no canonical definition to state claims against.
-/

/-! ## A375158.P14676753181936074550

`A363885(n+1)-A363886(n+1)`
-/

namespace A375158.P14676753181936074550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363885 (n + 1) - A363886 (n + 1)

end

end A375158.P14676753181936074550

/-! ## A375158.P8874442515720761551

`A363885(n+1)+A057428(n)*A363886(n+1)`
-/

namespace A375158.P8874442515720761551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363885 (n + 1) + A057428 n * A363886 (n + 1)

end

end A375158.P8874442515720761551

/-! ## A375158.P4601141394716333338

`A363795(A082206(3*n+2))%A001358(n+1)-A363886(n+1)`
-/

namespace A375158.P4601141394716333338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A363795 (A082206 (3 * n + 2)).toNat) (A001358 (n + 1)) - A363886 (n + 1)

end

end A375158.P4601141394716333338

/-! ## A375158.P9925349166991300678

`A363885(n+1)-A092178(A329133(3*n+4))%A134866(3*(n+1))`
-/

namespace A375158.P9925349166991300678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363885 (n + 1) - Int.tmod (A092178 (A329133 (3 * n + 4)).toNat) (A134866 (3 * (n + 1)))

end

end A375158.P9925349166991300678

/-! ## A375158.P5073401379148911364

`A260390(A288668(n))+A260390(n+1)-A363886(n+1)`
-/

namespace A375158.P5073401379148911364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260390 (A288668 n).toNat + A260390 (n + 1) - A363886 (n + 1)

end

end A375158.P5073401379148911364

/-!
# A375159: Expansion of Sum_{k in Z} x^(4*k) / (1 - x^(7*k+2)).

The programs for A375159, there is no canonical definition to state claims against.
-/

/-! ## A375159.P4508471725223592645

`A359769(n+1)+A321396(A071949(n))`
-/

namespace A375159.P4508471725223592645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359769 (n + 1) + A321396 (A071949 n).toNat

end

end A375159.P4508471725223592645

/-! ## A375159.P13817693992669949801

`A271224(A154117(n))-A285383(n+1)`
-/

namespace A375159.P13817693992669949801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271224 (A154117 n).toNat - A285383 (n + 1)

end

end A375159.P13817693992669949801

/-!
# A375162: Non-prime-power orders of groups for which there exists at least one group G of order k such that |Aut(G)|/GCD(|Aut(G)|,k)=(k/GCD(|Aut(G)|,k))-1. Non-prime-power terms of A374666.

The programs for A375162, there is no canonical definition to state claims against.
-/

/-! ## A375162.P5138253482817996990

`filter[A374666(n+1), A143731(#)]`
-/

namespace A375162.P5138253482817996990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374666 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A143731 (f1 j).toNat = 1) n)

end

end A375162.P5138253482817996990

/-! ## A375162.P1109877223718515668

`filter[A374666(n+1), A210455(#)]`
-/

namespace A375162.P1109877223718515668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374666 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A210455 (f1 j).toNat = 1) n)

end

end A375162.P1109877223718515668

/-! ## A375162.P9605170057890506856

`filter[A374666(n+1), A294936(#)]`
-/

namespace A375162.P9605170057890506856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374666 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294936 (f1 j).toNat = 1) n)

end

end A375162.P9605170057890506856

/-! ## A375162.P5046762624550225944

`filter[A374666(n+1), A294937(#)]`
-/

namespace A375162.P5046762624550225944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374666 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294937 (f1 j).toNat = 1) n)

end

end A375162.P5046762624550225944

/-! ## A375162.P8527800358830417124

`filter[A374666(n+1), A323170(#)]`
-/

namespace A375162.P8527800358830417124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374666 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323170 (f1 j).toNat = 1) n)

end

end A375162.P8527800358830417124

/-!
# A375163: Expansion of 1/((1 + x)^7 - 2*x^7).

The programs for A375163, the canonical program `A375163.P15569553421236479719` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375163 has offset 0).

The definition of A375163 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1+7x+21x^2+35x^3+35x^4+21x^5+7x^6-x^7))` (program `A375163.P15569553421236479719`, by `A375163.P15569553421236479719.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A375163.P15569553421236479719

`ogf(1/(1+7x+21x^2+35x^3+35x^4+21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375163

/-- `ogf(1/(1+7x+21x^2+35x^3+35x^4+21x^5+7x^6-x^7))` -/
def P15569553421236479719.Spec : Prop :=
  ∀ n, P15569553421236479719.a n = A375163 n

theorem P15569553421236479719.correct : P15569553421236479719.Spec := by
  intro n
  simp only [A375163]

end A375163

/-! ## A375163.P18017372961428608647

`(-1)^n*∑{#}[floor(n/7), (-2)^#*C(n+6, 7*#+6)]`
-/

namespace A375163.P18017372961428608647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 7⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ k ∈ Finset.range (f1 n + 1).toNat, (-2) ^ k * (Nat.choose (n + 6) (7 * k + 6) : ℤ))

end

end A375163.P18017372961428608647

namespace A375163

/-- `(-1)^n*∑{#}[floor(n/7), (-2)^#*C(n+6, 7*#+6)]` -/
def P18017372961428608647.Spec : Prop :=
  ∀ n, P18017372961428608647.a n = A375163 n

end A375163

/-! ## A375163.P14606803562437287659

`A341025(A096592(n))+A049018(n)`
-/

namespace A375163.P14606803562437287659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341025 ((A096592 n).toNat + 120) + A049018 n

end

end A375163.P14606803562437287659

namespace A375163

/-- `A341025(A096592(n))+A049018(n)` -/
def P14606803562437287659.Spec : Prop :=
  ∀ n, P14606803562437287659.a n = A375163 n

end A375163

/-! ## A375163.P3317918426218821693

`A341591(A306941(n+1))+A049018(n)`
-/

namespace A375163.P3317918426218821693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341591 (A306941 (n + 1)).toNat + A049018 n

end

end A375163.P3317918426218821693

namespace A375163

/-- `A341591(A306941(n+1))+A049018(n)` -/
def P3317918426218821693.Spec : Prop :=
  ∀ n, P3317918426218821693.a n = A375163 n

end A375163

/-!
# A375164: Expansion of 1/((1 - x)^4 - 2*x^4).

The programs for A375164, the canonical program `A375164.P10639509186260998875` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375164 has offset 0).

The definition of A375164 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3-x^4))` (program `A375164.P10639509186260998875`, by `A375164.P10639509186260998875.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A375164.P10639509186260998875

`ogf(1/(1-4x+6x^2-4x^3-x^4))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375164

/-- `ogf(1/(1-4x+6x^2-4x^3-x^4))` -/
def P10639509186260998875.Spec : Prop :=
  ∀ n, P10639509186260998875.a n = A375164 n

theorem P10639509186260998875.correct : P10639509186260998875.Spec := by
  intro n
  simp only [A375164]

end A375164

/-! ## A375164.P13321569577354213343

`4*a(n-1)-6*a(n-2)+4*a(n-3)+a(n-4)` with `a(0)=1, a(1)=4, a(2)=10, a(3)=20`
-/

namespace A375164.P13321569577354213343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 10, 20] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) + a (n - 4)

end

end A375164.P13321569577354213343

namespace A375164

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)+a(n-4)` -/
def P13321569577354213343.Spec : Prop :=
  ∀ n, P13321569577354213343.a n = A375164 n

/-- Found by the tactic `generating_function`. -/
theorem P13321569577354213343.correct : P13321569577354213343.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A375164, Nat.add_sub_cancel, A375164.P13321569577354213343.a, A375164.P10639509186260998875.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A375164

/-! ## A375164.P12538332603545775808

`∑{#}[floor(n/4), 2^#*C(n+3, 4*#+3)]`
-/

namespace A375164.P12538332603545775808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 2 ^ k * Nat.choose (n + 3) (4 * k + 3)

end

end A375164.P12538332603545775808

namespace A375164

/-- `∑{#}[floor(n/4), 2^#*C(n+3, 4*#+3)]` -/
def P12538332603545775808.Spec : Prop :=
  ∀ n, (P12538332603545775808.a n : ℤ) = A375164 n

end A375164

/-! ## A375164.P9406721322931369370

`∑[∑[A119330(n)]]`
-/

namespace A375164.P9406721322931369370
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119330 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375164.P9406721322931369370

namespace A375164

/-- `∑[∑[A119330(n)]]` -/
def P9406721322931369370.Spec : Prop :=
  ∀ n, P9406721322931369370.a n = A375164 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9406721322931369370.correct : P9406721322931369370.Spec := by
  sequence_tactic Tactics.window7_closers_references [A375164] [A375164.P9406721322931369370.f2, A375164.P9406721322931369370.f1, A375164.P9406721322931369370.a, A375164.P10639509186260998875.a] [A119330, A119330.P5686165316048851339.a]

end A375164

/-! ## A375164.P4718303924174197300

`∑[∑[∑[A097081(n)]]]`
-/

namespace A375164.P4718303924174197300
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097081 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375164.P4718303924174197300

namespace A375164

/-- `∑[∑[∑[A097081(n)]]]` -/
def P4718303924174197300.Spec : Prop :=
  ∀ n, P4718303924174197300.a n = A375164 n

end A375164

/-! ## A375164.P17163565814787169914

`Δ[A093406(n+1)/2]`
-/

namespace A375164.P17163565814787169914
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093406 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375164.P17163565814787169914

namespace A375164

/-- `Δ[A093406(n+1)/2]` -/
def P17163565814787169914.Spec : Prop :=
  ∀ n, P17163565814787169914.a n = (A375164 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17163565814787169914.correct : P17163565814787169914.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A375164, Nat.add_sub_cancel, A375164.P17163565814787169914.f1, A375164.P17163565814787169914.a, A375164.P10639509186260998875.a, A093406, A093406.P7933679172267748246.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -4, 6, -4, -1] [1] [1, -4, 6, -4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A375164

/-! ## A375164.P1887269632238986278

`Δ[A097081(n+3)]/2`
-/

namespace A375164.P1887269632238986278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097081 (n + 3)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A375164.P1887269632238986278

namespace A375164

/-- `Δ[A097081(n+3)]/2` -/
def P1887269632238986278.Spec : Prop :=
  ∀ n, P1887269632238986278.a n = (A375164 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1887269632238986278.correct : P1887269632238986278.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A375164, Nat.add_sub_cancel, A375164.P1887269632238986278.f1, A375164.P1887269632238986278.a, A375164.P10639509186260998875.a, A097081, A097081.P10614382462665051394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -4, 6, -4, -1] [1] [1, -4, 6, -4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A375164

/-!
# A375165: Expansion of 1/((1 - x)^6 - 2*x^6).

The programs for A375165, the canonical program `A375165.P13237381023632046051` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375165 has offset 0).

The definition of A375165 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+15x^2-20x^3+15x^4-6x^5-x^6))` (program `A375165.P13237381023632046051`, by `A375165.P13237381023632046051.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A375165.P13237381023632046051

`ogf(1/(1-6x+15x^2-20x^3+15x^4-6x^5-x^6))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375165

/-- `ogf(1/(1-6x+15x^2-20x^3+15x^4-6x^5-x^6))` -/
def P13237381023632046051.Spec : Prop :=
  ∀ n, P13237381023632046051.a n = A375165 n

theorem P13237381023632046051.correct : P13237381023632046051.Spec := by
  intro n
  simp only [A375165]

end A375165

/-! ## A375165.P15883688997943705524

`∑{#}[floor(n/6), 2^#*C(n+5, 6*#+5)]`
-/

namespace A375165.P15883688997943705524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 2 ^ k * Nat.choose (n + 5) (6 * k + 5)

end

end A375165.P15883688997943705524

namespace A375165

/-- `∑{#}[floor(n/6), 2^#*C(n+5, 6*#+5)]` -/
def P15883688997943705524.Spec : Prop :=
  ∀ n, (P15883688997943705524.a n : ℤ) = A375165 n

end A375165

/-! ## A375165.P9471720659376163572

`A025428(A000142(n))+A008498(n)`
-/

namespace A375165.P9471720659376163572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025428 (A000142 n).toNat + A008498 n

end

end A375165.P9471720659376163572

namespace A375165

/-- `A025428(A000142(n))+A008498(n)` -/
def P9471720659376163572.Spec : Prop :=
  ∀ n, P9471720659376163572.a n = A375165 n

end A375165

/-!
# A375166: Nonsquares congruent to {0, 1, 4, 7} modulo 9.

The programs for A375166, the canonical program `A375166.P18035883621876868002` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375166 has offset 1).

The definition of A375166 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375166.P18035883621876868002

`filter[A056991(1+n), A049240(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A375166

/-- `filter[A056991(1+n), A049240(#)]` -/
def P18035883621876868002.Spec : Prop :=
  ∀ n, P18035883621876868002.a n = A375166 (n + 1)

theorem P18035883621876868002.correct : P18035883621876868002.Spec := by
  intro n
  simp only [A375166, Nat.add_sub_cancel]

end A375166

/-! ## A375166.P1126430906214029745

`filter[A242660(2+n), A049240(#)]`
-/

namespace A375166.P1126430906214029745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242660 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A375166.P1126430906214029745

namespace A375166

/-- `filter[A242660(2+n), A049240(#)]` -/
def P1126430906214029745.Spec : Prop :=
  ∀ n, P1126430906214029745.a n = A375166 (n + 1)

end A375166

/-! ## A375166.P5266501525936619000

`comp[∪[n², A268226(n+1)]]`
-/

namespace A375166.P5266501525936619000
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268226 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A375166.P5266501525936619000

namespace A375166

/-- `comp[∪[n², A268226(n+1)]]` -/
def P5266501525936619000.Spec : Prop :=
  ∀ n, (P5266501525936619000.a n : ℤ) = A375166 (n + 1)

end A375166

/-! ## A375166.P2872623197040832114

`∩[A000037(n+1), A056991(n+1)]`
-/

namespace A375166.P2872623197040832114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375166.P2872623197040832114

namespace A375166

/-- `∩[A000037(n+1), A056991(n+1)]` -/
def P2872623197040832114.Spec : Prop :=
  ∀ n, (P2872623197040832114.a n : ℤ) = A375166 (n + 1)

end A375166

/-! ## A375166.P2611226576384254101

`∩[A000037(n+1), A242660(n+1)]`
-/

namespace A375166.P2611226576384254101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242660 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375166.P2611226576384254101

namespace A375166

/-- `∩[A000037(n+1), A242660(n+1)]` -/
def P2611226576384254101.Spec : Prop :=
  ∀ n, (P2611226576384254101.a n : ℤ) = A375166 (n + 1)

end A375166

/-! ## A375166.P4241516122226895185

`filter[A056991(n+1), A267594(#)]`
-/

namespace A375166.P4241516122226895185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267594 (f1 j).toNat = 1) n)

end

end A375166.P4241516122226895185

namespace A375166

/-- `filter[A056991(n+1), A267594(#)]` -/
def P4241516122226895185.Spec : Prop :=
  ∀ n, P4241516122226895185.a n = A375166 (n + 1)

end A375166

/-! ## A375166.P1325901669764307568

`filter[A056991(n+1), A267635(#)]`
-/

namespace A375166.P1325901669764307568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267635 (f1 j).toNat = 1) n)

end

end A375166.P1325901669764307568

namespace A375166

/-- `filter[A056991(n+1), A267635(#)]` -/
def P1325901669764307568.Spec : Prop :=
  ∀ n, P1325901669764307568.a n = A375166 (n + 1)

end A375166

/-! ## A375166.P418763695388395262

`filter[A242660(n+2), A267594(#)]`
-/

namespace A375166.P418763695388395262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242660 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267594 (f1 j).toNat = 1) n)

end

end A375166.P418763695388395262

namespace A375166

/-- `filter[A242660(n+2), A267594(#)]` -/
def P418763695388395262.Spec : Prop :=
  ∀ n, P418763695388395262.a n = A375166 (n + 1)

end A375166

/-! ## A375166.P4019502513268678707

`filter[A242660(n+2), A267635(#)]`
-/

namespace A375166.P4019502513268678707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242660 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267635 (f1 j).toNat = 1) n)

end

end A375166.P4019502513268678707

namespace A375166

/-- `filter[A242660(n+2), A267635(#)]` -/
def P4019502513268678707.Spec : Prop :=
  ∀ n, P4019502513268678707.a n = A375166 (n + 1)

end A375166

/-!
# A375167: Expansion of e.g.f. 1 / (1 + x * log(1 - x^2/2)).

The programs for A375167, there is no canonical definition to state claims against.
-/

/-! ## A375167.P4028054790338747360

`A333381(n²+8)*A375586(n)`
-/

namespace A375167.P4028054790338747360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333381 (n ^ 2 + 8) * A375586 n

end

end A375167.P4028054790338747360

/-! ## A375167.P779199850092689439

`abs(A375557(n)%A007810(n+1))`
-/

namespace A375167.P779199850092689439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A375557 n) (A007810 (n + 1))|

end

end A375167.P779199850092689439

/-! ## A375167.P1490729156316755219

`A184848(A065953(n))*A351155(n)`
-/

namespace A375167.P1490729156316755219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184848 (A065953 n).toNat * A351155 n

end

end A375167.P1490729156316755219

/-! ## A375167.P2395008281821694248

`A351155(n)*A382890(A053556(n))`
-/

namespace A375167.P2395008281821694248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351155 n * A382890 (A053556 n).toNat

end

end A375167.P2395008281821694248

/-! ## A375167.P8364011683004392637

`A245933(A245931(n))*A351155(n)`
-/

namespace A375167.P8364011683004392637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245933 (A245931 n).toNat * A351155 n

end

end A375167.P8364011683004392637

/-!
# A375169: Expansion of (1 - x) / ((1 - x)^3 - x^4).

The programs for A375169, the canonical program `A375169.P11868272808290279653` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375169 has offset 0).

The definition of A375169 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-3x+3x^2-x^3-x^4))` (program `A375169.P11868272808290279653`, by `A375169.P11868272808290279653.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A375169.P11868272808290279653

`ogf((1-x)/(1-3x+3x^2-x^3-x^4))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375169

/-- `ogf((1-x)/(1-3x+3x^2-x^3-x^4))` -/
def P11868272808290279653.Spec : Prop :=
  ∀ n, P11868272808290279653.a n = A375169 n

theorem P11868272808290279653.correct : P11868272808290279653.Spec := by
  intro n
  simp only [A375169]

end A375169

/-! ## A375169.P13098437961648839749

`3*a(n-1)-3*a(n-2)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4`
-/

namespace A375169.P13098437961648839749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 4)

end

end A375169.P13098437961648839749

namespace A375169

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+a(n-4)` -/
def P13098437961648839749.Spec : Prop :=
  ∀ n, P13098437961648839749.a n = A375169 n

/-- Found by the tactic `generating_function`. -/
theorem P13098437961648839749.correct : P13098437961648839749.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A375169, Nat.add_sub_cancel, A375169.P13098437961648839749.a, A375169.P11868272808290279653.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A375169

/-! ## A375169.P11569838103037578607

`∑{#}[floor(n/4), C(n+1-#, n-4*#)]`
-/

namespace A375169.P11569838103037578607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n + 1 : ℤ) - (k : ℤ)).toNat ((n : ℤ) - (4 * k : ℤ)).toNat

end

end A375169.P11569838103037578607

namespace A375169

/-- `∑{#}[floor(n/4), C(n+1-#, n-4*#)]` -/
def P11569838103037578607.Spec : Prop :=
  ∀ n, (P11569838103037578607.a n : ℤ) = A375169 n

end A375169

/-! ## A375169.P18076866206988953844

`∑[A003522(n)]`
-/

namespace A375169.P18076866206988953844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375169.P18076866206988953844

namespace A375169

/-- `∑[A003522(n)]` -/
def P18076866206988953844.Spec : Prop :=
  ∀ n, P18076866206988953844.a n = A375169 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18076866206988953844.correct : P18076866206988953844.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A375169, Nat.add_sub_cancel, A375169.P18076866206988953844.f1, A375169.P18076866206988953844.a, A375169.P11868272808290279653.a, A003522, A003522.P15991022858637231627.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1] [1, -3, 3, -1, -1] [1, -1] [1, -4, 6, -4, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A375169

/-! ## A375169.P13566036207305862951

`∑[A017817(3*n)]`
-/

namespace A375169.P13566036207305862951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017817 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375169.P13566036207305862951

namespace A375169

/-- `∑[A017817(3*n)]` -/
def P13566036207305862951.Spec : Prop :=
  ∀ n, P13566036207305862951.a n = A375169 n

end A375169

/-! ## A375169.P10609759041519621531

`A127838(3*(n+3))`
-/

namespace A375169.P10609759041519621531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127838 (3 * (n + 3))

end

end A375169.P10609759041519621531

namespace A375169

/-- `A127838(3*(n+3))` -/
def P10609759041519621531.Spec : Prop :=
  ∀ n, P10609759041519621531.a n = A375169 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10609759041519621531.correct : P10609759041519621531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375169] [A375169.P10609759041519621531.a, A375169.P11868272808290279653.a] [A127838, A127838.P14786684091954905119.a]

end A375169

/-! ## A375169.P10540489884817389788

`A017817(3*(n+1)+1)`
-/

namespace A375169.P10540489884817389788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017817 (3 * (n + 1) + 1)

end

end A375169.P10540489884817389788

namespace A375169

/-- `A017817(3*(n+1)+1)` -/
def P10540489884817389788.Spec : Prop :=
  ∀ n, P10540489884817389788.a n = A375169 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10540489884817389788.correct : P10540489884817389788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A375169] [A375169.P10540489884817389788.a, A375169.P11868272808290279653.a] [A017817, A017817.P4242853834404923870.a]

end A375169

/-! ## A375169.P16243005919521282354

`Δ[Δ[A003522(n+2)]]`
-/

namespace A375169.P16243005919521282354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003522 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A375169.P16243005919521282354

namespace A375169

/-- `Δ[Δ[A003522(n+2)]]` -/
def P16243005919521282354.Spec : Prop :=
  ∀ n, P16243005919521282354.a n = A375169 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16243005919521282354.correct : P16243005919521282354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A375169, Nat.add_sub_cancel, A375169.P16243005919521282354.f2, A375169.P16243005919521282354.f1, A375169.P16243005919521282354.a, A375169.P11868272808290279653.a, A003522, A003522.P15991022858637231627.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -3, 3, -1, -1] [1] [1, -3, 3, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A375169

/-!
# A375170: Primes that can be expressed as the sum of a prime and twice a positive square.

The programs for A375170, there is no canonical definition to state claims against.
-/

/-! ## A375170.P1838457877428676680

`lt[A001065(n+1), A046922(n+1)]+1`
-/

namespace A375170.P1838457877428676680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046922 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A375170.P1838457877428676680

/-! ## A375170.P11777032715478205935

`lt[A005451(n+1), A046922(1+n)]+1`
-/

namespace A375170.P11777032715478205935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046922 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A375170.P11777032715478205935

/-! ## A375170.P6886827424945690074

`lt[A351245(n+1), A046922(n+1)]+1`
-/

namespace A375170.P6886827424945690074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351245 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046922 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A375170.P6886827424945690074

/-! ## A375170.P6750427946505487613

`lt[A191558(n+1)+1, A046922(n+1)]+1`
-/

namespace A375170.P6750427946505487613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046922 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A375170.P6750427946505487613

/-! ## A375170.P13142312012978875845

`lt[A022144(A191558(n+1)), A046922(n+1)]+1`
-/

namespace A375170.P13142312012978875845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022144 (A191558 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046922 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A375170.P13142312012978875845

/-! ## A375170.P13891055796844792632

`A000040(lt[A177764(n+4), A252373(n+1)])`
-/

namespace A375170.P13891055796844792632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177764 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252373 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A375170.P13891055796844792632

/-!
# A375172: Expansion of e.g.f. exp( x^2/(1-x)^3 ) / (1-x).

The programs for A375172, the canonical program `A375172.P6829762868543901843` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375172 has offset 0).

The definition of A375172 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A375172.P6829762868543901843

`n!*∑{#}[floor(n/2), C(n+#, n-2*#)/#!]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375172

/-- `n!*∑{#}[floor(n/2), C(n+#, n-2*#)/#!]` -/
def P6829762868543901843.Spec : Prop :=
  ∀ n, P6829762868543901843.a n = (A375172 n : ℚ)

end A375172

/-! ## A375172.P3401535547938451987

`A386514(n)+n*a(n-1)` with `a(0)=1`
-/

namespace A375172.P3401535547938451987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A386514 n + (n : ℤ) * a (n - 1)

end

end A375172.P3401535547938451987

namespace A375172

/-- `A386514(n)+n*a(n-1)` -/
def P3401535547938451987.Spec : Prop :=
  ∀ n, P3401535547938451987.a n = A375172 n

end A375172

/-!
# A375173: Expansion of e.g.f. exp( (1/(1 - 4*x)^(1/2) - 1)/2 ).

The programs for A375173, there is no canonical definition to state claims against.
-/

/-! ## A375173.P5421342332895278292

`A008621(∑[2*(3*n-2)*a(n-1)-(3*n-5)²*a(n-2)])` with `a(0)=0, a(1)=3`
-/

namespace A375173.P5421342332895278292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  2 * ((3 * n : ℤ) - 2) * f1 (n - 1) - ((3 * n : ℤ) - 5) ^ 2 * f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A375173.P5421342332895278292

/-!
# A375174: Expansion of e.g.f. exp( (1/(1 - 9*x)^(1/3) - 1)/3 ).

The programs for A375174, there is no canonical definition to state claims against.
-/

/-! ## A375174.P5539735471993368898

`A287326(A152552(n))`
-/

namespace A375174.P5539735471993368898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287326 (A152552 n).toNat

end

end A375174.P5539735471993368898

/-!
# A375175: Expansion of e.g.f. exp( (exp( (exp(4*x) - 1)/2 ) - 1)/2 ).

The programs for A375175, there is no canonical definition to state claims against.
-/

/-! ## A375175.P12788377052006412972

`A157134(A329657(n+1))`
-/

namespace A375175.P12788377052006412972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157134 (A329657 (n + 1)).toNat

end

end A375175.P12788377052006412972

/-!
# A375176: Expansion of e.g.f. exp( (exp( (exp(9*x) - 1)/3 ) - 1)/3 ).

The programs for A375176, there is no canonical definition to state claims against.
-/

/-! ## A375176.P5647899265380549692

`A240835(A173018(n)+A120607(n))`
-/

namespace A375176.P5647899265380549692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240835 (A173018 n + A120607 n).toNat

end

end A375176.P5647899265380549692

/-!
# A375177: a(n) = 1/(n + 1)^2 * Sum_{k = 1..n+1} (k^4)*binomial(n+1, k)^2.

The programs for A375177, the canonical program `A375177.P17608628702811475380` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375177 has offset 1).

The definition of A375177 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A375177.P17608628702811475380

`1/(n+1)²*∑{#}[n+1-1, (#+1)^4*C(n+1, #+1)²]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375177

/-- `1/(n+1)²*∑{#}[n+1-1, (#+1)^4*C(n+1, #+1)²]` -/
def P17608628702811475380.Spec : Prop :=
  ∀ n, P17608628702811475380.a n = (A375177 (n + 1) : ℚ)

end A375177

/-! ## A375177.P17845045903573206518

`A037966(n)+A037965(n+1)`
-/

namespace A375177.P17845045903573206518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037966 n + A037965 (n + 1)

end

end A375177.P17845045903573206518

namespace A375177

/-- `A037966(n)+A037965(n+1)` -/
def P17845045903573206518.Spec : Prop :=
  ∀ n, P17845045903573206518.a n = A375177 (n + 1)

end A375177

/-! ## A375177.P10926397022682190987

`A074334(n+1)/(n+1)²`
-/

namespace A375177.P10926397022682190987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074334 (n + 1) : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A375177.P10926397022682190987

namespace A375177

/-- `A074334(n+1)/(n+1)²` -/
def P10926397022682190987.Spec : Prop :=
  ∀ n, P10926397022682190987.a n = (A375177 (n + 1) : ℚ)

end A375177

/-! ## A375177.P6802290818976737179

`A074334(n+1)/A037965(n+1)*A000108(n)`
-/

namespace A375177.P6802290818976737179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074334 (n + 1) : ℚ) / (A037965 (n + 1) : ℚ) * (A000108 n : ℚ)

end

end A375177.P6802290818976737179

namespace A375177

/-- `A074334(n+1)/A037965(n+1)*A000108(n)` -/
def P6802290818976737179.Spec : Prop :=
  ∀ n, P6802290818976737179.a n = (A375177 (n + 1) : ℚ)

end A375177

/-! ## A375177.P15685848380534536281

`A074334(n+1)/A037966(n+1)*A000984(n)`
-/

namespace A375177.P15685848380534536281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074334 (n + 1) : ℚ) / (A037966 (n + 1) : ℚ) * (A000984 n : ℚ)

end

end A375177.P15685848380534536281

namespace A375177

/-- `A074334(n+1)/A037966(n+1)*A000984(n)` -/
def P15685848380534536281.Spec : Prop :=
  ∀ n, P15685848380534536281.a n = (A375177 (n + 1) : ℚ)

end A375177

/-! ## A375177.P14208136196818563729

`A157169(∑[4*n])`
-/

namespace A375177.P14208136196818563729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157169 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A375177.P14208136196818563729

namespace A375177

/-- `A157169(∑[4*n])` -/
def P14208136196818563729.Spec : Prop :=
  ∀ n, P14208136196818563729.a n = A375177 (n + 1)

end A375177

/-!
# A375178: a(n) = Sum_{k = 0..n-1} binomial(n+k-1, k)^3 (same as A112028 with an extra 0 at the start).

The programs for A375178, the canonical program `A375178.P10710314725211004299` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375178 has offset 0).

The definition of A375178 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, C(n+#-1, #)^3]` (program `A375178.P10710314725211004299`, by `A375178.P10710314725211004299.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A375178.P10710314725211004299

`∑{#}[n-1, C(n+#-1, #)^3]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375178

/-- `∑{#}[n-1, C(n+#-1, #)^3]` -/
def P10710314725211004299.Spec : Prop :=
  ∀ n, (P10710314725211004299.a n : ℤ) = A375178 n

theorem P10710314725211004299.correct : P10710314725211004299.Spec := by
  intro n
  simp only [A375178]

end A375178

/-! ## A375178.P15553758708923691698

`A112028(n-A057427(n))-char[(8*n)²]`
-/

namespace A375178.P15553758708923691698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (8 * n) ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112028 ((n : ℤ) - A057427 n).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A375178.P15553758708923691698

namespace A375178

/-- `A112028(n-A057427(n))-char[(8*n)²]` -/
def P15553758708923691698.Spec : Prop :=
  ∀ n, P15553758708923691698.a n = A375178 n

end A375178

/-! ## A375178.P8183014102631935598

`A000225(n)%2*A112028(n-A057427(n))`
-/

namespace A375178.P8183014102631935598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000225 n) 2 * A112028 ((n : ℤ) - A057427 n).toNat

end

end A375178.P8183014102631935598

namespace A375178

/-- `A000225(n)%2*A112028(n-A057427(n))` -/
def P8183014102631935598.Spec : Prop :=
  ∀ n, P8183014102631935598.a n = A375178 n

end A375178

/-! ## A375178.P17210263901267794693

`n/A028310(n)*A112028(n-A057427(n))`
-/

namespace A375178.P17210263901267794693
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A028310 n : ℚ) * (A112028 ((n : ℤ) - A057427 n).toNat : ℚ)

end

end A375178.P17210263901267794693

namespace A375178

/-- `n/A028310(n)*A112028(n-A057427(n))` -/
def P17210263901267794693.Spec : Prop :=
  ∀ n, P17210263901267794693.a n = (A375178 n : ℚ)

end A375178

/-! ## A375178.P6074878636993413687

`char[A237270(n+1)]*A112028(n-A057427(n))`
-/

namespace A375178.P6074878636993413687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237270 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A112028 ((n : ℤ) - A057427 n).toNat

end

end A375178.P6074878636993413687

namespace A375178

/-- `char[A237270(n+1)]*A112028(n-A057427(n))` -/
def P6074878636993413687.Spec : Prop :=
  ∀ n, P6074878636993413687.a n = A375178 n

end A375178

/-! ## A375178.P14805110067288570574

`n*A112028(n-A057427(n))/A028310(n)`
-/

namespace A375178.P14805110067288570574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A112028 ((n : ℤ) - A057427 n).toNat : ℚ) / (A028310 n : ℚ)

end

end A375178.P14805110067288570574

namespace A375178

/-- `n*A112028(n-A057427(n))/A028310(n)` -/
def P14805110067288570574.Spec : Prop :=
  ∀ n, P14805110067288570574.a n = (A375178 n : ℚ)

end A375178

/-! ## A375178.P14289852137543984383

`A112028(n-A057427(n))%A000172(2*n)`
-/

namespace A375178.P14289852137543984383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112028 ((n : ℤ) - A057427 n).toNat) (A000172 (2 * n))

end

end A375178.P14289852137543984383

namespace A375178

/-- `A112028(n-A057427(n))%A000172(2*n)` -/
def P14289852137543984383.Spec : Prop :=
  ∀ n, P14289852137543984383.a n = A375178 n

end A375178

/-!
# A375179: a(n) = Sum_{k = 0..n-1} (-1)^(n+k+1)*binomial(2*n, k)^3.

The programs for A375179, the canonical program `A375179.P7410531122366111473` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375179 has offset 0).

The definition of A375179 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, (-1)^(n+#+1)*C(2*n, #)^3]` (program `A375179.P7410531122366111473`, by `A375179.P7410531122366111473.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A375179.P7410531122366111473

`∑{#}[n-1, (-1)^(n+#+1)*C(2*n, #)^3]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375179

/-- `∑{#}[n-1, (-1)^(n+#+1)*C(2*n, #)^3]` -/
def P7410531122366111473.Spec : Prop :=
  ∀ n, P7410531122366111473.a n = A375179 n

theorem P7410531122366111473.correct : P7410531122366111473.Spec := by
  intro n
  simp only [A375179]

end A375179

/-! ## A375179.P18442458498759480496

`(A002897(n)-A006480(n))/2`
-/

namespace A375179.P18442458498759480496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002897 n - A006480 n : ℚ) / 2

end

end A375179.P18442458498759480496

namespace A375179

/-- `(A002897(n)-A006480(n))/2` -/
def P18442458498759480496.Spec : Prop :=
  ∀ n, P18442458498759480496.a n = (A375179 n : ℚ)

end A375179

/-!
# A375180: a(n) = Sum_{k = 0..n-1} (-1)^(n+k+1)*binomial(3*n, k)^3.

The programs for A375180, the canonical program `A375180.P4238230925718772753` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375180 has offset 0).

The definition of A375180 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, (-1)^(n+#+1)*C(3*n, #)^3]` (program `A375180.P4238230925718772753`, by `A375180.P4238230925718772753.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A375180.P4238230925718772753

`∑{#}[n-1, (-1)^(n+#+1)*C(3*n, #)^3]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375180

/-- `∑{#}[n-1, (-1)^(n+#+1)*C(3*n, #)^3]` -/
def P4238230925718772753.Spec : Prop :=
  ∀ n, P4238230925718772753.a n = A375180 n

theorem P4238230925718772753.correct : P4238230925718772753.Spec := by
  intro n
  simp only [A375180]

end A375180

/-!
# A375181: Inverse binomial transform of A376277.

The programs for A375181, there is no canonical definition to state claims against.
-/

/-! ## A375181.P6628238025278691880

`∑{#}[n, (-1)^(n-#)*C(n, #)*A376277(#)]`
-/

namespace A375181.P6628238025278691880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A376277 k : ℚ)

end

end A375181.P6628238025278691880

/-! ## A375181.P14824191191850717646

`A100196(A006402(n+2))`
-/

namespace A375181.P14824191191850717646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A006402 (n + 2)).toNat

end

end A375181.P14824191191850717646

/-! ## A375181.P1892562104919882462

`A247908(A247908(n*a(n-1)))` with `a(0)=1`
-/

namespace A375181.P1892562104919882462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A247908 (A247908 ((n : ℤ) * a (n - 1)).toNat).toNat

end

end A375181.P1892562104919882462

/-! ## A375181.P16372484198413632083

`A226762(A000108(n)+A000070(n))`
-/

namespace A375181.P16372484198413632083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (A000108 n + A000070 n).toNat

end

end A375181.P16372484198413632083

/-! ## A375181.P4132001061349392254

`A024417(A293518(n)+A148193(n))`
-/

namespace A375181.P4132001061349392254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A293518 n + A148193 n).toNat

end

end A375181.P4132001061349392254

/-!
# A375182: Slowest increasing sequence of semiprimes such that the differences of successive terms are distinct.

The programs for A375182, there is no canonical definition to state claims against.
-/

/-! ## A375182.P3807587060699817601

`A054395(lt[A198982(n+1), A005843(n)])`
-/

namespace A375182.P3807587060699817601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198982 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A375182.P3807587060699817601

/-! ## A375182.P8552063210077358880

`A001358(lt[A236829(3*n+8), A345167(3*n+2)])`
-/

namespace A375182.P8552063210077358880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236829 (3 * n + 8)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345167 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A375182.P8552063210077358880

/-!
# A375183: In the binary expansion of n, complement bits at even positions and to the right of a 1 (the most significant bit corresponding to position 1).

The programs for A375183, the canonical program `A375183.P6442371015820757928` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375183 has offset 0).

The definition of A375183 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8192 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375183.P6442371015820757928

`xor(n, A377414(floor(n/2)))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A375183

/-- `xor(n, A377414(floor(n/2)))` -/
def P6442371015820757928.Spec : Prop :=
  ∀ n, P6442371015820757928.a n = A375183 n

theorem P6442371015820757928.correct : P6442371015820757928.Spec := by
  intro n
  simp only [A375183]

end A375183

/-! ## A375183.P14989930064649956353

`xor(n, A286548(n-A377415(n)))`
-/

namespace A375183.P14989930064649956353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A286548 ((n : ℤ) - A377415 n).toNat)

end

end A375183.P14989930064649956353

namespace A375183

/-- `xor(n, A286548(n-A377415(n)))` -/
def P14989930064649956353.Spec : Prop :=
  ∀ n, P14989930064649956353.a n = A375183 n

end A375183

/-! ## A375183.P3849207103499810145

`A375184(A165199(n))`
-/

namespace A375183.P3849207103499810145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375184 (A165199 n).toNat

end

end A375183.P3849207103499810145

namespace A375183

/-- `A375184(A165199(n))` -/
def P3849207103499810145.Spec : Prop :=
  ∀ n, P3849207103499810145.a n = A375183 n

end A375183

/-! ## A375183.P15488797834855020647

`A245443(A193231(A375184(n)))`
-/

namespace A375183.P15488797834855020647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245443 (A193231 (A375184 n).toNat).toNat

end

end A375183.P15488797834855020647

namespace A375183

/-- `A245443(A193231(A375184(n)))` -/
def P15488797834855020647.Spec : Prop :=
  ∀ n, P15488797834855020647.a n = A375183 n

end A375183

/-! ## A375183.P2936957616016870994

`A063946(A375184(A193231(A245444(A063946(n)))))`
-/

namespace A375183.P2936957616016870994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063946 (A375184 (A193231 (A245444 (A063946 n).toNat).toNat).toNat).toNat

end

end A375183.P2936957616016870994

namespace A375183

/-- `A063946(A375184(A193231(A245444(A063946(n)))))` -/
def P2936957616016870994.Spec : Prop :=
  ∀ n, P2936957616016870994.a n = A375183 n

end A375183

/-!
# A375184: In the binary expansion of n, complement bits at even positions and to the right of a 0 (the most significant bit corresponding to position 1).

The programs for A375184, the canonical program `A375184.P6361993029201309949` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375184 has offset 0).

The definition of A375184 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1024 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375184.P6361993029201309949

`A375183(A165199(n))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A375184

/-- `A375183(A165199(n))` -/
def P6361993029201309949.Spec : Prop :=
  ∀ n, P6361993029201309949.a n = A375184 n

theorem P6361993029201309949.correct : P6361993029201309949.Spec := by
  intro n
  simp only [A375184]

end A375184

/-! ## A375184.P12359104941777752774

`A245443(A193231(A375183(n)))`
-/

namespace A375184.P12359104941777752774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245443 (A193231 (A375183 n).toNat).toNat

end

end A375184.P12359104941777752774

namespace A375184

/-- `A245443(A193231(A375183(n)))` -/
def P12359104941777752774.Spec : Prop :=
  ∀ n, P12359104941777752774.a n = A375184 n

end A375184

/-! ## A375184.P1562391725810645819

`A063946(A375183(A193231(A245444(A063946(n)))))`
-/

namespace A375184.P1562391725810645819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063946 (A375183 (A193231 (A245444 (A063946 n).toNat).toNat).toNat).toNat

end

end A375184.P1562391725810645819

namespace A375184

/-- `A063946(A375183(A193231(A245444(A063946(n)))))` -/
def P1562391725810645819.Spec : Prop :=
  ∀ n, P1562391725810645819.a n = A375184 n

end A375184

/-! ## A375184.P18327891578627709933

`A193231(A245444(A375183(A193231(A193231(n)))))`
-/

namespace A375184.P18327891578627709933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193231 (A245444 (A375183 (A193231 (A193231 n).toNat).toNat).toNat).toNat

end

end A375184.P18327891578627709933

namespace A375184

/-- `A193231(A245444(A375183(A193231(A193231(n)))))` -/
def P18327891578627709933.Spec : Prop :=
  ∀ n, P18327891578627709933.a n = A375184 n

end A375184

/-!
# A375185: Number of subsets of {1,2,...,n} such that no two elements differ by 1, 2, 3, or 5.

The programs for A375185, the canonical program `A375185.P14050459311278268511` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375185 has offset 0).

The definition of A375185 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A375185.P7754772932630906721

`ogf((1+x+x^2+x^3+x^5)/(1-x-x^4+x^5-x^6))`
-/

namespace A375185.P7754772932630906721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1, 0, 1] [1, -1, 0, 0, -1, 1, -1] n

end

end A375185.P7754772932630906721

namespace A375185

/-- `ogf((1+x+x^2+x^3+x^5)/(1-x-x^4+x^5-x^6))` -/
def P7754772932630906721.Spec : Prop :=
  ∀ n, P7754772932630906721.a n = A375185 n

/-- Found by the tactic `generating_function`. -/
theorem P7754772932630906721.correct : P7754772932630906721.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A375185, Nat.add_sub_cancel, A375185.P7754772932630906721.a, A375185.P14050459311278268511.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A375185

/-! ## A375185.P14050459311278268511

`a(n-1)+a(n-4)-a(n-5)+a(n-6)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=7`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375185

/-- `a(n-1)+a(n-4)-a(n-5)+a(n-6)` -/
def P14050459311278268511.Spec : Prop :=
  ∀ n, P14050459311278268511.a n = A375185 n

theorem P14050459311278268511.correct : P14050459311278268511.Spec := by
  intro n
  simp only [A375185]

end A375185

/-! ## A375185.P17644244145632986349

`A000267(A367223(n)+A000045(n))`
-/

namespace A375185.P17644244145632986349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A367223 n + A000045 n).toNat

end

end A375185.P17644244145632986349

namespace A375185

/-- `A000267(A367223(n)+A000045(n))` -/
def P17644244145632986349.Spec : Prop :=
  ∀ n, P17644244145632986349.a n = A375185 n

end A375185

/-! ## A375185.P5470563093122523226

`A002024(Δ[row(A002573(2*n+3))])`
-/

namespace A375185.P5470563093122523226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A002573 (2 * n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A375185.P5470563093122523226

namespace A375185

/-- `A002024(Δ[row(A002573(2*n+3))])` -/
def P5470563093122523226.Spec : Prop :=
  ∀ n, P5470563093122523226.a n = A375185 n

end A375185

/-! ## A375185.P3085268807712407055

`A227568(A287439(n))`
-/

namespace A375185.P3085268807712407055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227568 (A287439 n).toNat

end

end A375185.P3085268807712407055

namespace A375185

/-- `A227568(A287439(n))` -/
def P3085268807712407055.Spec : Prop :=
  ∀ n, P3085268807712407055.a n = A375185 n

end A375185

/-!
# A375186: Number of subsets of {1,2,...,n} such that no two elements differ by 1, 2, 4, or 5.

The programs for A375186, the canonical program `A375186.P15841188888946693863` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375186 has offset 0).

The definition of A375186 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A375186.P9399190956783673748

`ogf((1+x+x^2+x^4+x^5)/(1-x-x^3+x^4-x^6))`
-/

namespace A375186.P9399190956783673748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 0, 1, 1] [1, -1, 0, -1, 1, 0, -1] n

end

end A375186.P9399190956783673748

namespace A375186

/-- `ogf((1+x+x^2+x^4+x^5)/(1-x-x^3+x^4-x^6))` -/
def P9399190956783673748.Spec : Prop :=
  ∀ n, P9399190956783673748.a n = A375186 n

/-- Found by the tactic `generating_function`. -/
theorem P9399190956783673748.correct : P9399190956783673748.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A375186, Nat.add_sub_cancel, A375186.P9399190956783673748.a, A375186.P15841188888946693863.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A375186

/-! ## A375186.P15841188888946693863

`a(n-1)+a(n-3)-a(n-4)+a(n-6)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=6, a(5)=8`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A375186

/-- `a(n-1)+a(n-3)-a(n-4)+a(n-6)` -/
def P15841188888946693863.Spec : Prop :=
  ∀ n, P15841188888946693863.a n = A375186 n

theorem P15841188888946693863.correct : P15841188888946693863.Spec := by
  intro n
  simp only [A375186]

end A375186

/-! ## A375186.P4744822954116141253

`A252743(A022166(2*n+3))+A094988(2*n+3)`
-/

namespace A375186.P4744822954116141253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252743 (A022166 (2 * n + 3)).toNat + A094988 (2 * n + 3)

end

end A375186.P4744822954116141253

namespace A375186

/-- `A252743(A022166(2*n+3))+A094988(2*n+3)` -/
def P4744822954116141253.Spec : Prop :=
  ∀ n, P4744822954116141253.a n = A375186 n

end A375186

/-! ## A375186.P15048189098972532716

`∑[A188817(A107587(n))]`
-/

namespace A375186.P15048189098972532716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188817 (A107587 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A375186.P15048189098972532716

namespace A375186

/-- `∑[A188817(A107587(n))]` -/
def P15048189098972532716.Spec : Prop :=
  ∀ n, P15048189098972532716.a n = A375186 n

end A375186

/-! ## A375186.P6485483277670951815

`A252474(A206742(n)+n)`
-/

namespace A375186.P6485483277670951815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252474 (A206742 n + (n : ℤ)).toNat

end

end A375186.P6485483277670951815

namespace A375186

/-- `A252474(A206742(n)+n)` -/
def P6485483277670951815.Spec : Prop :=
  ∀ n, P6485483277670951815.a n = A375186 n

end A375186

/-!
# A375187: Number of unitary square divisors of n!.

The programs for A375187, the canonical program `A375187.P11918681915645195329` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A375187 has offset 0).

The definition of A375187 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A375187.P11918681915645195329

`2^A348841(A028310(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A375187

/-- `2^A348841(A028310(n))` -/
def P11918681915645195329.Spec : Prop :=
  ∀ n, P11918681915645195329.a n = (A375187 n : ℚ)

end A375187

/-! ## A375187.P703697377875277261

`2^A348841(A278105(n+1)+n)`
-/

namespace A375187.P703697377875277261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A348841 (A278105 (n + 1) + (n : ℤ)).toNat : ℤ)

end

end A375187.P703697377875277261

namespace A375187

/-- `2^A348841(A278105(n+1)+n)` -/
def P703697377875277261.Spec : Prop :=
  ∀ n, P703697377875277261.a n = (A375187 n : ℚ)

end A375187

/-! ## A375187.P4117757415703115746

`∏{e}[A240502(n), #+1]`
-/

namespace A375187.P4117757415703115746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240502 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A375187.P4117757415703115746

namespace A375187

/-- `∏{e}[A240502(n), #+1]` -/
def P4117757415703115746.Spec : Prop :=
  ∀ n, (P4117757415703115746.a n : ℤ) = A375187 n

end A375187

/-! ## A375187.P16942168128889118583

`∏{p}[A240502(n), A000005(#)]`
-/

namespace A375187.P16942168128889118583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240502 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000005 p

end

end A375187.P16942168128889118583

namespace A375187

/-- `∏{p}[A240502(n), A000005(#)]` -/
def P16942168128889118583.Spec : Prop :=
  ∀ n, P16942168128889118583.a n = A375187 n

end A375187

/-! ## A375187.P1046190320978408605

`∏{p}[A240502(n), A293226(#)]`
-/

namespace A375187.P1046190320978408605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240502 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A293226 p

end

end A375187.P1046190320978408605

namespace A375187

/-- `∏{p}[A240502(n), A293226(#)]` -/
def P1046190320978408605.Spec : Prop :=
  ∀ n, P1046190320978408605.a n = A375187 n

end A375187

/-!
# A375195: Numbers k such that A025487(k) and A025487(k+1) have an equal number of divisors.

The programs for A375195, there is no canonical definition to state claims against.
-/

/-! ## A375195.P7826459446369062387

`eq[A146288(n+1), A146288(n+2)]+1`
-/

namespace A375195.P7826459446369062387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146288 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146288 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A375195.P7826459446369062387

/-! ## A375195.P6280269605241478649

`A085089(A375196(n+1))`
-/

namespace A375195.P6280269605241478649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085089 (A375196 (n + 1)).toNat

end

end A375195.P6280269605241478649

/-! ## A375195.P11207547997192959208

`A101296(A375196(A224401(A085836(n+1))))`
-/

namespace A375195.P11207547997192959208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101296 (A375196 (A224401 (A085836 (n + 1)).toNat).toNat).toNat

end

end A375195.P11207547997192959208

/-!
# A375196: Smaller of two successive terms of A025487 that have an equal number of divisors.

The programs for A375196, there is no canonical definition to state claims against.
-/

/-! ## A375196.P852336238953202520

`A025487(A375195(n+1))`
-/

namespace A375196.P852336238953202520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (A375195 (n + 1)).toNat

end

end A375196.P852336238953202520

/-!
# A375197: Terms k in A025487 such that k-1 and k+1 are twin primes.

The programs for A375197, there is no canonical definition to state claims against.
-/

/-! ## A375197.P17988516546583547445

`A025487(A375198(n+1))`
-/

namespace A375197.P17988516546583547445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (A375198 (n + 1)).toNat

end

end A375197.P17988516546583547445

/-! ## A375197.P2368148158875471492

`∩[A344385(n+1), A384530(n+1)]`
-/

namespace A375197.P2368148158875471492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384530 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375197.P2368148158875471492

/-! ## A375197.P9760773707407654768

`∩[A025487(n+1), A384530(n+1)]`
-/

namespace A375197.P9760773707407654768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384530 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375197.P9760773707407654768

/-! ## A375197.P2674079611876231710

`∩[A025487(n+1), A401769(n+1)]`
-/

namespace A375197.P2674079611876231710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375197.P2674079611876231710

/-! ## A375197.P8954665090509456764

`∩[A344385(n+1), A401769(n+1)]`
-/

namespace A375197.P8954665090509456764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401769 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A375197.P8954665090509456764

/-!
# A375198: Numbers k such that A025487(k)-1 and A025487(k)+1 are twin primes.

The programs for A375198, there is no canonical definition to state claims against.
-/

/-! ## A375198.P12187094139701333421

`A085089(A375197(n+1))`
-/

namespace A375198.P12187094139701333421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085089 (A375197 (n + 1)).toNat

end

end A375198.P12187094139701333421

/-! ## A375198.P7175611453098095824

`record[A330752(A014574(n+1))]`
-/

namespace A375198.P7175611453098095824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330752 (A014574 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A375198.P7175611453098095824

/-!
# A375199: Number of groups G of order n such that |N(G)| <> |Z(G)|, where N(G) is the intersection of the normalizers of all subgroups of G and Z(G) is the center of G.

The programs for A375199, there is no canonical definition to state claims against.
-/

/-! ## A375199.P10360567687747019079

`A357807(n+1)%A318667(n+1)`
-/

namespace A375199.P10360567687747019079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A357807 (n + 1)) (A318667 (n + 1))

end

end A375199.P10360567687747019079

/-! ## A375199.P18425490168666131475

`A352831(A281118(n+1))%∏{e}[n+1, (-2)^#/2]`
-/

namespace A375199.P18425490168666131475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A352831 (A281118 (n + 1)).toNat) (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), ((-2) ^ Nat.factorization (f1 n) p : ℚ) / 2))

end

end A375199.P18425490168666131475

/-! ## A375199.P4429474482685176118

`A393520(n+1)%A317941(n+1)`
-/

namespace A375199.P4429474482685176118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A393520 (n + 1)) (A317941 (n + 1))

end

end A375199.P4429474482685176118

/-! ## A375199.P152713695096913791

`A128249(n+1)%A317941(n+1)`
-/

namespace A375199.P152713695096913791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A128249 (n + 1)) (A317941 (n + 1))

end

end A375199.P152713695096913791

/-! ## A375199.P12980955936350379133

`A067029(A050361(n+1))*A137865(2*(n+1))`
-/

namespace A375199.P12980955936350379133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067029 (A050361 (n + 1)).toNat * A137865 (2 * (n + 1))

end

end A375199.P12980955936350379133

