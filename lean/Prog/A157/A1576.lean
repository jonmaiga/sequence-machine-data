import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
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
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C052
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
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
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
import Seq.B005.C000
import Seq.B005.C001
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A157600: Half the number of length n integer sequences with sum zero and sum of squares 9248.

The programs for A157600, there is no canonical definition to state claims against.
-/

/-! ## A157600.P18139602562287610747

`lcm(A007948(A157536(n+2)), A157549(n+2))`
-/

namespace A157600.P18139602562287610747
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007948 (A157536 (n + 2)).toNat) (A157549 (n + 2))

end

end A157600.P18139602562287610747

/-!
# A157602: Half the number of length n integer sequences with sum zero and sum of squares 9800.

The programs for A157602, there is no canonical definition to state claims against.
-/

/-! ## A157602.P4319562227884254146

`lcm(A000027(A157542(n+2)), A157546(n+2))`
-/

namespace A157602.P4319562227884254146
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000027 (A157542 (n + 2)).toNat) (A157546 (n + 2))

end

end A157602.P4319562227884254146

/-!
# A157603: Triangle read by rows: T(n,k) = 1 for k <= n/2, T(n,k)=A055248 otherwise.

The programs for A157603, there is no canonical definition to state claims against.
-/

/-! ## A157603.P17062145497866290376

`A055248(n*ceil(sqrt(8*(n+1)))%2)`
-/

namespace A157603.P17062145497866290376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055248 ((n : ℤ) * Int.tmod ⌈Real.sqrt (8 * (n + 1) : ℝ)⌉ 2).toNat

end

end A157603.P17062145497866290376

/-! ## A157603.P16180178693891758294

`A125230(n*A101688(n))`
-/

namespace A157603.P16180178693891758294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125230 ((n : ℤ) * A101688 n).toNat

end

end A157603.P16180178693891758294

/-! ## A157603.P9064810863066721846

`A135224(n*A101688(n))`
-/

namespace A157603.P9064810863066721846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135224 ((n : ℤ) * A101688 n).toNat

end

end A157603.P9064810863066721846

/-! ## A157603.P4313591978576563761

`A055248(n)^A187034(n)²`
-/

namespace A157603.P4313591978576563761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055248 n : ℚ) ^ (A187034 n ^ 2 : ℤ)

end

end A157603.P4313591978576563761

/-! ## A157603.P3254320096035158504

`gcd(A055248(n), A155076(n+1))`
-/

namespace A157603.P3254320096035158504
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055248 n) (A155076 (n + 1))

end

end A157603.P3254320096035158504

/-! ## A157603.P2810404923139791688

`gcd(A155077(n+1), A322428(n+1))`
-/

namespace A157603.P2810404923139791688
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A155077 (n + 1)) (A322428 (n + 1))

end

end A157603.P2810404923139791688

/-! ## A157603.P17168245925449069441

`gcd(A055248(n), A073097(A105868(n)))`
-/

namespace A157603.P17168245925449069441
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055248 n) (A073097 (A105868 n).toNat)

end

end A157603.P17168245925449069441

/-!
# A157605: a(2)=1. a(n) = the largest integer coprime to a(n-1) and less than the n-th Fibonacci number.

The programs for A157605, there is no canonical definition to state claims against.
-/

/-! ## A157605.P5529550795805288399

`A202278(n+2)-A001221(comp[∑[n-1]])`
-/

namespace A157605.P5529550795805288399
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202278 (n + 2) - A001221 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A157605.P5529550795805288399

/-! ## A157605.P12814183267859331890

`A003293(n)-A363807(A000108(n))`
-/

namespace A157605.P12814183267859331890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003293 n - A363807 (A000108 n).toNat

end

end A157605.P12814183267859331890

/-! ## A157605.P14864784297489745514

`A074317(n+1)-A130654(A042523(n))`
-/

namespace A157605.P14864784297489745514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074317 (n + 1) - A130654 (A042523 n).toNat

end

end A157605.P14864784297489745514

/-! ## A157605.P13570959073406451794

`A000045(n+2)-A071625(A197459(n+2))`
-/

namespace A157605.P13570959073406451794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) - A071625 (A197459 (n + 2)).toNat

end

end A157605.P13570959073406451794

/-! ## A157605.P7277888385738597181

`A351115(A359672(n))`
-/

namespace A157605.P7277888385738597181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351115 (A359672 n).toNat

end

end A157605.P7277888385738597181

/-!
# A157606: a(1)=1. a(n) = the largest integer coprime to a(n-1) and less than n^2.

The programs for A157606, there is no canonical definition to state claims against.
-/

/-! ## A157606.P13790174060103143448

`A347535(n+1)-A001511(A000285(n))`
-/

namespace A157606.P13790174060103143448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347535 (n + 1) - A001511 (A000285 n).toNat

end

end A157606.P13790174060103143448

/-! ## A157606.P5787913903378270165

`A347535(n+1)-A001511(A242497(n+1))`
-/

namespace A157606.P5787913903378270165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347535 (n + 1) - A001511 (A242497 (n + 1)).toNat

end

end A157606.P5787913903378270165

/-! ## A157606.P1042009060138994632

`(n+1)²-A001221(A152608(2*n+1))`
-/

namespace A157606.P1042009060138994632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A001221 (A152608 (2 * n + 1)).toNat

end

end A157606.P1042009060138994632

/-! ## A157606.P9889267847753151643

`(n+1)²-A115583(a(n-1))` with `a(0)=1`
-/

namespace A157606.P9889267847753151643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 1) ^ 2 : ℤ) - A115583 (a (n - 1)).toNat

end

end A157606.P9889267847753151643

/-! ## A157606.P12487151782446250562

`(n+1)²-A069283(A143036(n+1)+1)`
-/

namespace A157606.P12487151782446250562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A069283 (A143036 (n + 1) + 1).toNat

end

end A157606.P12487151782446250562

/-!
# A157608: Array read by antidiagonals, giving number of fixed hexagonal polyominoes of height up to n/2 and with hexagonal cell count k.

The programs for A157608, there is no canonical definition to state claims against.
-/

/-! ## A157608.P9591439549332277766

`A319573(xor(A178249(n+1), A242447(n)))`
-/

namespace A157608.P9591439549332277766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319573 (Int.xor (A178249 (n + 1)) (A242447 n)).toNat

end

end A157608.P9591439549332277766

/-! ## A157608.P9733029496009461616

`A353434(n)-A010054(A157726(n))`
-/

namespace A157608.P9733029496009461616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353434 n - A010054 (A157726 n).toNat

end

end A157608.P9733029496009461616

/-! ## A157608.P10147107418549678867

`A350529(n)-A242249(Δ[A360305(3*n+4)])`
-/

namespace A157608.P10147107418549678867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360305 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350529 n - A242249 (f1 (n + 1) - f1 n).toNat

end

end A157608.P10147107418549678867

/-! ## A157608.P4869615325750335146

`A350529(n)-A318757(Δ[A360305(3*n+4)])`
-/

namespace A157608.P4869615325750335146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360305 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350529 n - A318757 (f1 (n + 1) - f1 n).toNat

end

end A157608.P4869615325750335146

/-! ## A157608.P14869292100250643561

`A167439(A194794(n+1))`
-/

namespace A157608.P14869292100250643561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167439 (A194794 (n + 1)).toNat

end

end A157608.P14869292100250643561

/-!
# A157609: a(n) = 2662*n - 22.

The programs for A157609, the canonical program `A157609.P2204194649633606552` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157609 has offset 1).

The definition of A157609 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157609.P2204194649633606552

`2*11*A158130(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157609

/-- `2*11*A158130(n+1)` -/
def P2204194649633606552.Spec : Prop :=
  ∀ n, P2204194649633606552.a n = A157609 (n + 1)

theorem P2204194649633606552.correct : P2204194649633606552.Spec := by
  intro n
  simp only [A157609, Nat.add_sub_cancel]

end A157609

/-!
# A157610: a(n) = 29282*n^2 - 484*n + 1.

The programs for A157610, the canonical program `A157610.P244768068460791271` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157610 has offset 1).

The definition of A157610 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157610.P244768068460791271

`2*A158130(n+1)²-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157610

/-- `2*A158130(n+1)²-1` -/
def P244768068460791271.Spec : Prop :=
  ∀ n, P244768068460791271.a n = A157610 (n + 1)

theorem P244768068460791271.correct : P244768068460791271.Spec := by
  intro n
  simp only [A157610, Nat.add_sub_cancel]

end A157610

/-! ## A157610.P3910410982975046283

`round(sqrt(A157040(n+1))*A157609(n+1))`
-/

namespace A157610.P3910410982975046283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A157040 (n + 1) : ℝ) * (A157609 (n + 1) : ℝ))

end

end A157610.P3910410982975046283

namespace A157610

/-- `round(sqrt(A157040(n+1))*A157609(n+1))` -/
def P3910410982975046283.Spec : Prop :=
  ∀ n, P3910410982975046283.a n = A157610 (n + 1)

end A157610

/-! ## A157610.P13218497946420004532

`A157614(2*(n+1))%(1-A157614(n+1))`
-/

namespace A157610.P13218497946420004532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157614 (2 * (n + 1))) (1 - A157614 (n + 1))

end

end A157610.P13218497946420004532

namespace A157610

/-- `A157614(2*(n+1))%(1-A157614(n+1))` -/
def P13218497946420004532.Spec : Prop :=
  ∀ n, P13218497946420004532.a n = A157610 (n + 1)

end A157610

/-! ## A157610.P16076270398979473182

`(A157614(2*n+2)+3)%A157614(n+1)`
-/

namespace A157610.P16076270398979473182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157614 (2 * n + 2) + 3) (A157614 (n + 1))

end

end A157610.P16076270398979473182

namespace A157610

/-- `(A157614(2*n+2)+3)%A157614(n+1)` -/
def P16076270398979473182.Spec : Prop :=
  ∀ n, P16076270398979473182.a n = A157610 (n + 1)

end A157610

/-! ## A157610.P5239619917855667462

`2*A017510(A017509(n))-1`
-/

namespace A157610.P5239619917855667462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A017510 (A017509 n).toNat - 1

end

end A157610.P5239619917855667462

namespace A157610

/-- `2*A017510(A017509(n))-1` -/
def P5239619917855667462.Spec : Prop :=
  ∀ n, P5239619917855667462.a n = A157610 (n + 1)

end A157610

/-! ## A157610.P14840736681604777971

`2*A017510(sqrt(A017510(n)))-1`
-/

namespace A157610.P14840736681604777971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A017510 (SequenceMachineLib.roundAway (Real.sqrt (A017510 n : ℝ))).toNat - 1

end

end A157610.P14840736681604777971

namespace A157610

/-- `2*A017510(sqrt(A017510(n)))-1` -/
def P14840736681604777971.Spec : Prop :=
  ∀ n, P14840736681604777971.a n = A157610 (n + 1)

end A157610

/-! ## A157610.P10935377389773852949

`A056220(11*11*(n+1)-1)`
-/

namespace A157610.P10935377389773852949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 (11 * (11 * (n + 1)) - 1)

end

end A157610.P10935377389773852949

namespace A157610

/-- `A056220(11*11*(n+1)-1)` -/
def P10935377389773852949.Spec : Prop :=
  ∀ n, P10935377389773852949.a n = A157610 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10935377389773852949.correct : P10935377389773852949.Spec := by
  sequence_tactic Tactics.window7_closers_references [A157610] [A157610.P10935377389773852949.a, A157610.P244768068460791271.a] [A056220, A056220.P5045014962229294692.a, A158130, A158130.P15621035192484013902.a]

end A157610

/-!
# A157612: Number of factorizations of n! into distinct factors.

The programs for A157612, there is no canonical definition to state claims against.
-/

/-! ## A157612.P7947793401111431170

`A045778(A000142(n))`
-/

namespace A157612.P7947793401111431170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045778 (A000142 n).toNat

end

end A157612.P7947793401111431170

/-! ## A157612.P17484205089108525281

`A318286(A325508(n))`
-/

namespace A157612.P17484205089108525281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318286 (A325508 n).toNat

end

end A157612.P17484205089108525281

/-! ## A157612.P4504045840113040448

`A050323(A085089(n!))`
-/

namespace A157612.P4504045840113040448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050323 (A085089 (Nat.factorial n)).toNat

end

end A157612.P4504045840113040448

/-! ## A157612.P13735234683158856622

`A045778(n!)`
-/

namespace A157612.P13735234683158856622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045778 (Nat.factorial n)

end

end A157612.P13735234683158856622

/-!
# A157613: a(n) = 2662*n + 22.

The programs for A157613, the canonical program `A157613.P2609012577081051597` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157613 has offset 1).

The definition of A157613 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157613.P2609012577081051597

`11*(A157958(n+1)+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157613

/-- `11*(A157958(n+1)+1)` -/
def P2609012577081051597.Spec : Prop :=
  ∀ n, P2609012577081051597.a n = A157613 (n + 1)

theorem P2609012577081051597.correct : P2609012577081051597.Spec := by
  intro n
  simp only [A157613, Nat.add_sub_cancel]

end A157613

/-!
# A157614: a(n) = 29282*n^2 + 484*n + 1.

The programs for A157614, the canonical program `A157614.P5119007553735552971` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157614 has offset 1).

The definition of A157614 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157614.P5119007553735552971

`2*A158131(1+n)²-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157614

/-- `2*A158131(1+n)²-1` -/
def P5119007553735552971.Spec : Prop :=
  ∀ n, P5119007553735552971.a n = A157614 (n + 1)

theorem P5119007553735552971.correct : P5119007553735552971.Spec := by
  intro n
  simp only [A157614, Nat.add_sub_cancel]

end A157614

/-! ## A157614.P9680877582197921620

`round(sqrt(A181679(n+1))*A157613(n+1))`
-/

namespace A157614.P9680877582197921620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A181679 (n + 1) : ℝ) * (A157613 (n + 1) : ℝ))

end

end A157614.P9680877582197921620

namespace A157614

/-- `round(sqrt(A181679(n+1))*A157613(n+1))` -/
def P9680877582197921620.Spec : Prop :=
  ∀ n, P9680877582197921620.a n = A157614 (n + 1)

end A157614

/-! ## A157614.P16981090691419201256

`A157610(n+1)+Δ[A017390(A005408(n))]`
-/

namespace A157614.P16981090691419201256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017390 (A005408 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157610 (n + 1) + (f1 (n + 1) - f1 n)

end

end A157614.P16981090691419201256

namespace A157614

/-- `A157610(n+1)+Δ[A017390(A005408(n))]` -/
def P16981090691419201256.Spec : Prop :=
  ∀ n, P16981090691419201256.a n = A157614 (n + 1)

end A157614

/-! ## A157614.P8392861768251464109

`A056220(A158131(n+1))`
-/

namespace A157614.P8392861768251464109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 (A158131 (n + 1)).toNat

end

end A157614.P8392861768251464109

namespace A157614

/-- `A056220(A158131(n+1))` -/
def P8392861768251464109.Spec : Prop :=
  ∀ n, P8392861768251464109.a n = A157614 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8392861768251464109.correct : P8392861768251464109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157614] [A157614.P8392861768251464109.a, A157614.P5119007553735552971.a] [A056220, A056220.P5045014962229294692.a, A158131, A158131.P7083311342497824103.a]

end A157614

/-!
# A157615: On an n X n board, a(n) is the maximal number of squares covered by a self-avoiding path made of alternated vertical and horizontal unitary steps.

The programs for A157615, there is no canonical definition to state claims against.
-/

/-! ## A157615.P18212352767498514062

`abs(lcm(2, 1-n)-(n+1)²)`
-/

namespace A157615.P18212352767498514062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Int.lcm 2 (1 - (n : ℤ)) : ℤ) - ((n + 1) ^ 2 : ℤ)|

end

end A157615.P18212352767498514062

/-! ## A157615.P1499897488810334371

`(n+1)²-lcm(n-1, ceil(atan(n)))`
-/

namespace A157615.P1499897488810334371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - (Int.lcm ((n : ℤ) - 1) ⌈Real.arctan (n : ℝ)⌉ : ℤ)

end

end A157615.P1499897488810334371

/-! ## A157615.P1517241644860108889

`n^(a(n-1)%2)+n²+2` with `a(0)=1`
-/

namespace A157615.P1517241644860108889
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n ^ (a (n - 1) % 2) + (n ^ 2 + 2)

end

end A157615.P1517241644860108889

/-! ## A157615.P6296451075917159142

`n^and(1, a(n-1))+n²+2` with `a(0)=1`
-/

namespace A157615.P6296451075917159142
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n ^ Nat.land 1 (a (n - 1)) + n ^ 2 + 2

end

end A157615.P6296451075917159142

/-! ## A157615.P13132450701890294097

`or(3, n²)+n*and(1, a(n-1))` with `a(0)=1`
-/

namespace A157615.P13132450701890294097
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 3 (n ^ 2) + n * Nat.land 1 (a (n - 1))

end

end A157615.P13132450701890294097

/-!
# A157616: On an n X n board, a(n) is the maximal number of squares covered by a self-avoiding path that starts from a corner and is made of alternated vertical and horizontal unitary steps.

The programs for A157616, there is no canonical definition to state claims against.
-/

/-! ## A157616.P1475991023420617420

`∑[comp[2*n+3]]+lcm(2, n)+1`
-/

namespace A157616.P1475991023420617420
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (Nat.lcm 2 n + 1)

end

end A157616.P1475991023420617420

/-! ## A157616.P18128651721605300172

`∑[char[1]+Δ[n²]]-n*gcd(2, n)`
-/

namespace A157616.P18128651721605300172
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n * Nat.gcd 2 n : ℤ)

end

end A157616.P18128651721605300172

/-! ## A157616.P7496236666339069451

`Δ[floor(n/2)²]+ceil(n/acot(n))+1`
-/

namespace A157616.P7496236666339069451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (⌈(n : ℝ) / SequenceMachineLib.acot (n : ℝ)⌉ + 1)

end

end A157616.P7496236666339069451

/-! ## A157616.P9680896337201219848

`∑[char[1]+Δ[n²]]-n*(2-n%2)`
-/

namespace A157616.P9680896337201219848
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ) * (2 - ((n % 2 : ℕ) : ℤ))

end

end A157616.P9680896337201219848

/-! ## A157616.P2141580627566737210

`and(1, n)+n²+(n^n)%(n+1)+1`
-/

namespace A157616.P2141580627566737210
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n + n ^ 2 + (n ^ n % (n + 1) + 1)

end

end A157616.P2141580627566737210

/-!
# A157617: On an n X n board, a(n) is the maximal number of squares covered by a self-avoiding cycle made of alternated vertical and horizontal unit length steps.

The programs for A157617, there is no canonical definition to state claims against.
-/

/-! ## A157617.P11669521255311108129

`A168273(A001481(∑[n+1]+1)+1)-A168273(n²+1)`
-/

namespace A157617.P11669521255311108129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168273 (A001481 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + 1).toNat - A168273 (n ^ 2 + 1)

end

end A157617.P11669521255311108129

/-!
# A157618: a(n) = 625*n^2 - 886*n + 314.

The programs for A157618, the canonical program `A157618.P15931031172331667564` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157618 has offset 1).

The definition of A157618 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `625*(n+1)²-886*(n+1)+314` (program `A157618.P15931031172331667564`, by `A157618.P15931031172331667564.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157618.P3129730416292010438

`ogf((53+883x+314x^2)/(1-3x+3x^2-x^3))`
-/

namespace A157618.P3129730416292010438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [53, 883, 314] [1, -3, 3, -1] n

end

end A157618.P3129730416292010438

namespace A157618

/-- `ogf((53+883x+314x^2)/(1-3x+3x^2-x^3))` -/
def P3129730416292010438.Spec : Prop :=
  ∀ n, P3129730416292010438.a n = A157618 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3129730416292010438.correct : P3129730416292010438.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157618, Nat.add_sub_cancel, A157618.P3129730416292010438.a, A157618.P15931031172331667564.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157618

/-! ## A157618.P15931031172331667564

`625*(n+1)²-886*(n+1)+314`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157618

/-- `625*(n+1)²-886*(n+1)+314` -/
def P15931031172331667564.Spec : Prop :=
  ∀ n, P15931031172331667564.a n = A157618 (n + 1)

theorem P15931031172331667564.correct : P15931031172331667564.Spec := by
  intro n
  simp only [A157618, Nat.add_sub_cancel]

end A157618

/-! ## A157618.P265178367563927624

`round((A157620(n+1)/A157619(n+1))²)`
-/

namespace A157618.P265178367563927624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((A157620 (n + 1) : ℚ) / (A157619 (n + 1) : ℚ)) ^ 2)

end

end A157618.P265178367563927624

namespace A157618

/-- `round((A157620(n+1)/A157619(n+1))²)` -/
def P265178367563927624.Spec : Prop :=
  ∀ n, P265178367563927624.a n = A157618 (n + 1)

end A157618

/-!
# A157619: a(n) = 31250*n - 22150.

The programs for A157619, there is no canonical definition to state claims against.
-/

/-! ## A157619.P16867497915525929998

`round(A157620(n+1)/sqrt(A157618(n+1)))`
-/

namespace A157619.P16867497915525929998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A157620 (n + 1) : ℝ) / Real.sqrt (A157618 (n + 1) : ℝ))

end

end A157619.P16867497915525929998

/-!
# A157620: a(n) = 781250*n^2 - 1107500*n + 392499.

The programs for A157620, there is no canonical definition to state claims against.
-/

/-! ## A157620.P15688064298240155091

`round(sqrt(A157618(n+1))*A157619(n+1))`
-/

namespace A157620.P15688064298240155091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A157618 (n + 1) : ℝ) * (A157619 (n + 1) : ℝ))

end

end A157620.P15688064298240155091

/-! ## A157620.P715259131294941412

`A154358(Δ[A153785(n)]+3)`
-/

namespace A157620.P715259131294941412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153785 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154358 (f1 (n + 1) - f1 n + 3).toNat

end

end A157620.P715259131294941412

/-!
# A157621: a(n) = 625n^2 - 364n + 53.

The programs for A157621, the canonical program `A157621.P17750167928939028073` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157621 has offset 1).

The definition of A157621 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `625*(n+1)²-364*(n+1)+53` (program `A157621.P17750167928939028073`, by `A157621.P17750167928939028073.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157621.P5065685334212026339

`ogf((314+883x+53x^2)/(1-3x+3x^2-x^3))`
-/

namespace A157621.P5065685334212026339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [314, 883, 53] [1, -3, 3, -1] n

end

end A157621.P5065685334212026339

namespace A157621

/-- `ogf((314+883x+53x^2)/(1-3x+3x^2-x^3))` -/
def P5065685334212026339.Spec : Prop :=
  ∀ n, P5065685334212026339.a n = A157621 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5065685334212026339.correct : P5065685334212026339.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157621, Nat.add_sub_cancel, A157621.P5065685334212026339.a, A157621.P17750167928939028073.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157621

/-! ## A157621.P17750167928939028073

`625*(n+1)²-364*(n+1)+53`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157621

/-- `625*(n+1)²-364*(n+1)+53` -/
def P17750167928939028073.Spec : Prop :=
  ∀ n, P17750167928939028073.a n = A157621 (n + 1)

theorem P17750167928939028073.correct : P17750167928939028073.Spec := by
  intro n
  simp only [A157621, Nat.add_sub_cancel]

end A157621

/-! ## A157621.P18375009296447598560

`round((A157623(n+1)/A157622(n+1))²)`
-/

namespace A157621.P18375009296447598560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((A157623 (n + 1) : ℚ) / (A157622 (n + 1) : ℚ)) ^ 2)

end

end A157621.P18375009296447598560

namespace A157621

/-- `round((A157623(n+1)/A157622(n+1))²)` -/
def P18375009296447598560.Spec : Prop :=
  ∀ n, P18375009296447598560.a n = A157621 (n + 1)

end A157621

/-!
# A157622: a(n) = 31250*n - 9100.

The programs for A157622, there is no canonical definition to state claims against.
-/

/-! ## A157622.P2508831049763037482

`round(A157623(n+1)/sqrt(A157621(n+1)))`
-/

namespace A157622.P2508831049763037482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A157623 (n + 1) : ℝ) / Real.sqrt (A157621 (n + 1) : ℝ))

end

end A157622.P2508831049763037482

/-!
# A157623: a(n) = 781250*n^2 - 455000*n + 66249.

The programs for A157623, there is no canonical definition to state claims against.
-/

/-! ## A157623.P17942291617600907495

`round(sqrt(A157621(n+1))*A157622(n+1))`
-/

namespace A157623.P17942291617600907495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A157621 (n + 1) : ℝ) * (A157622 (n + 1) : ℝ))

end

end A157623.P17942291617600907495

/-! ## A157623.P14929193959421556242

`A154359(Δ[A263231(1+n)])`
-/

namespace A157623.P14929193959421556242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263231 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154359 (f1 (n + 1) - f1 n).toNat

end

end A157623.P14929193959421556242

/-!
# A157625: Product of the composite numbers between n+1 and 2n, both inclusive.

The programs for A157625, the canonical program `A157625.P6248619431147432614` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157625 has offset 1).

The definition of A157625 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157625.P6248619431147432614

`(n+1)!*A000984(n+1)*A034386(n+1)/A034386(2*(n+1))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A157625

/-- `(n+1)!*A000984(n+1)*A034386(n+1)/A034386(2*(n+1))` -/
def P6248619431147432614.Spec : Prop :=
  ∀ n, P6248619431147432614.a n = (A157625 (n + 1) : ℚ)

end A157625

/-! ## A157625.P10337750536481367747

`(n+1)!*A263931(n+1)`
-/

namespace A157625.P10337750536481367747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) * A263931 (n + 1)

end

end A157625.P10337750536481367747

namespace A157625

/-- `(n+1)!*A263931(n+1)` -/
def P10337750536481367747.Spec : Prop :=
  ∀ n, P10337750536481367747.a n = A157625 (n + 1)

end A157625

/-! ## A157625.P3923751741880231852

`A000142(n+1)*A263931(n+1)`
-/

namespace A157625.P3923751741880231852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1) * A263931 (n + 1)

end

end A157625.P3923751741880231852

namespace A157625

/-- `A000142(n+1)*A263931(n+1)` -/
def P3923751741880231852.Spec : Prop :=
  ∀ n, P3923751741880231852.a n = A157625 (n + 1)

end A157625

/-! ## A157625.P11695234241110686280

`A000142(n+1)*A182923(2*(n+1))`
-/

namespace A157625.P11695234241110686280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1) * A182923 (2 * (n + 1))

end

end A157625.P11695234241110686280

namespace A157625

/-- `A000142(n+1)*A182923(2*(n+1))` -/
def P11695234241110686280.Spec : Prop :=
  ∀ n, P11695234241110686280.a n = A157625 (n + 1)

end A157625

/-! ## A157625.P11023112166902646649

`A000142(n+1)*A212791(2*(n+1))`
-/

namespace A157625.P11023112166902646649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (n + 1) * A212791 (2 * (n + 1))

end

end A157625.P11023112166902646649

namespace A157625

/-- `A000142(n+1)*A212791(2*(n+1))` -/
def P11023112166902646649.Spec : Prop :=
  ∀ n, P11023112166902646649.a n = A157625 (n + 1)

end A157625

/-! ## A157625.P11893008732315068169

`A000142(n+1)/A261130(n+1)*A000984(n+1)`
-/

namespace A157625.P11893008732315068169
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (n + 1) : ℚ) / (A261130 (n + 1) : ℚ) * (A000984 (n + 1) : ℚ)

end

end A157625.P11893008732315068169

namespace A157625

/-- `A000142(n+1)/A261130(n+1)*A000984(n+1)` -/
def P11893008732315068169.Spec : Prop :=
  ∀ n, P11893008732315068169.a n = (A157625 (n + 1) : ℚ)

end A157625

/-! ## A157625.P15248216119347562052

`A073840(n+1)/A049614(n+1)*A049614(n)`
-/

namespace A157625.P15248216119347562052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073840 (n + 1) : ℚ) / (A049614 (n + 1) : ℚ) * (A049614 n : ℚ)

end

end A157625.P15248216119347562052

namespace A157625

/-- `A073840(n+1)/A049614(n+1)*A049614(n)` -/
def P15248216119347562052.Spec : Prop :=
  ∀ n, P15248216119347562052.a n = (A157625 (n + 1) : ℚ)

end A157625

/-! ## A157625.P17344052284137755817

`A000142(n+1)*A000984(n+1)/A261130(n+1)`
-/

namespace A157625.P17344052284137755817
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (n + 1) * A000984 (n + 1) : ℚ) / (A261130 (n + 1) : ℚ)

end

end A157625.P17344052284137755817

namespace A157625

/-- `A000142(n+1)*A000984(n+1)/A261130(n+1)` -/
def P17344052284137755817.Spec : Prop :=
  ∀ n, P17344052284137755817.a n = (A157625 (n + 1) : ℚ)

end A157625

/-!
# A157626: a(n) = 100*n^2 - 151*n + 57.

The programs for A157626, the canonical program `A157626.P2623146090325781425` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157626 has offset 1).

The definition of A157626 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `100*(n+1)²-151*(n+1)+57` (program `A157626.P2623146090325781425`, by `A157626.P2623146090325781425.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157626.P4438610984260554606

`ogf((6+137x+57x^2)/(1-3x+3x^2-x^3))`
-/

namespace A157626.P4438610984260554606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 137, 57] [1, -3, 3, -1] n

end

end A157626.P4438610984260554606

namespace A157626

/-- `ogf((6+137x+57x^2)/(1-3x+3x^2-x^3))` -/
def P4438610984260554606.Spec : Prop :=
  ∀ n, P4438610984260554606.a n = A157626 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4438610984260554606.correct : P4438610984260554606.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157626, Nat.add_sub_cancel, A157626.P4438610984260554606.a, A157626.P2623146090325781425.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157626

/-! ## A157626.P2623146090325781425

`100*(n+1)²-151*(n+1)+57`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157626

/-- `100*(n+1)²-151*(n+1)+57` -/
def P2623146090325781425.Spec : Prop :=
  ∀ n, P2623146090325781425.a n = A157626 (n + 1)

theorem P2623146090325781425.correct : P2623146090325781425.Spec := by
  intro n
  simp only [A157626, Nat.add_sub_cancel]

end A157626

/-! ## A157626.P12097189253082535444

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=6, a(1)=155, a(2)=504`
-/

namespace A157626.P12097189253082535444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 155, 504] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A157626.P12097189253082535444

namespace A157626

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P12097189253082535444.Spec : Prop :=
  ∀ n, P12097189253082535444.a n = A157626 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P12097189253082535444.correct : P12097189253082535444.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A157626, Nat.add_sub_cancel, A157626.P12097189253082535444.a, A157626.P2623146090325781425.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A157626, Nat.add_sub_cancel, A157626.P12097189253082535444.a, A157626.P2623146090325781425.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A157626

/-! ## A157626.P2177572604129949660

`ceil((sqrt(a(n-1))+10)²)` with `a(0)=6`
-/

namespace A157626.P2177572604129949660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  ⌈(Real.sqrt (a (n - 1) : ℝ) + 10) ^ 2⌉

end

end A157626.P2177572604129949660

namespace A157626

/-- `ceil((sqrt(a(n-1))+10)²)` -/
def P2177572604129949660.Spec : Prop :=
  ∀ n, P2177572604129949660.a n = A157626 (n + 1)

end A157626

/-! ## A157626.P587153759530343162

`round((sqrt(a(n-1))+10)²)` with `a(0)=6`
-/

namespace A157626.P587153759530343162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (a (n - 1) : ℝ) + 10) ^ 2)

end

end A157626.P587153759530343162

namespace A157626

/-- `round((sqrt(a(n-1))+10)²)` -/
def P587153759530343162.Spec : Prop :=
  ∀ n, P587153759530343162.a n = A157626 (n + 1)

end A157626

/-! ## A157626.P800438913529866240

`(A215146(n)+A016813(n+1))*A016813(n)`
-/

namespace A157626.P800438913529866240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A215146 n + A016813 (n + 1)) * A016813 n

end

end A157626.P800438913529866240

namespace A157626

/-- `(A215146(n)+A016813(n+1))*A016813(n)` -/
def P800438913529866240.Spec : Prop :=
  ∀ n, P800438913529866240.a n = A157626 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P800438913529866240.correct : P800438913529866240.Spec := by
  intro n
  simp only [A157626, Nat.add_sub_cancel, A157626.P800438913529866240.a, A157626.P2623146090325781425.a, A016813, A016813.P15626904835145642280.a, A215146, A215146.P15413588575788200673.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157626

/-! ## A157626.P3281733812520364391

`A022282(A016813(n))/2`
-/

namespace A157626.P3281733812520364391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022282 (A016813 n).toNat : ℚ) / 2

end

end A157626.P3281733812520364391

namespace A157626

/-- `A022282(A016813(n))/2` -/
def P3281733812520364391.Spec : Prop :=
  ∀ n, P3281733812520364391.a n = (A157626 (n + 1) : ℚ)

end A157626

/-! ## A157626.P9777007736664549684

`A016861(A016861(n))*(4*n+1)`
-/

namespace A157626.P9777007736664549684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016861 (A016861 n).toNat * (4 * n + 1 : ℤ)

end

end A157626.P9777007736664549684

namespace A157626

/-- `A016861(A016861(n))*(4*n+1)` -/
def P9777007736664549684.Spec : Prop :=
  ∀ n, P9777007736664549684.a n = A157626 (n + 1)

end A157626

/-! ## A157626.P1489388958703433860

`A016813(n)*A016861(A016861(n))`
-/

namespace A157626.P1489388958703433860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n * A016861 (A016861 n).toNat

end

end A157626.P1489388958703433860

namespace A157626

/-- `A016813(n)*A016861(A016861(n))` -/
def P1489388958703433860.Spec : Prop :=
  ∀ n, P1489388958703433860.a n = A157626 (n + 1)

end A157626

/-! ## A157626.P11048853886311878183

`Δ[A000384(n)]*A016861(A016861(n))`
-/

namespace A157626.P11048853886311878183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000384 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A016861 (A016861 n).toNat

end

end A157626.P11048853886311878183

namespace A157626

/-- `Δ[A000384(n)]*A016861(A016861(n))` -/
def P11048853886311878183.Spec : Prop :=
  ∀ n, P11048853886311878183.a n = A157626 (n + 1)

end A157626

/-! ## A157626.P7319114758256565007

`(A008586(n)+1)*A016861(A016861(n))`
-/

namespace A157626.P7319114758256565007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008586 n + 1) * A016861 (A016861 n).toNat

end

end A157626.P7319114758256565007

namespace A157626

/-- `(A008586(n)+1)*A016861(A016861(n))` -/
def P7319114758256565007.Spec : Prop :=
  ∀ n, P7319114758256565007.a n = A157626 (n + 1)

end A157626

/-! ## A157626.P10231184348841057627

`(A016777(n)+n)*A016861(A016861(n))`
-/

namespace A157626.P10231184348841057627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A016777 n + (n : ℤ)) * A016861 (A016861 n).toNat

end

end A157626.P10231184348841057627

namespace A157626

/-- `(A016777(n)+n)*A016861(A016861(n))` -/
def P10231184348841057627.Spec : Prop :=
  ∀ n, P10231184348841057627.a n = A157626 (n + 1)

end A157626

/-! ## A157626.P8579888473355738292

`A016813(n)*A168282(A017293(n))`
-/

namespace A157626.P8579888473355738292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n * A168282 (A017293 n).toNat

end

end A157626.P8579888473355738292

namespace A157626

/-- `A016813(n)*A168282(A017293(n))` -/
def P8579888473355738292.Spec : Prop :=
  ∀ n, P8579888473355738292.a n = A157626 (n + 1)

end A157626

/-!
# A157627: a(n) = 8000n - 6040.

The programs for A157627, the canonical program `A157627.P13299627642857711962` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157627 has offset 1).

The definition of A157627 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2500 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157627.P13299627642857711962

`2*A157515(A016813(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157627

/-- `2*A157515(A016813(n))` -/
def P13299627642857711962.Spec : Prop :=
  ∀ n, P13299627642857711962.a n = A157627 (n + 1)

theorem P13299627642857711962.correct : P13299627642857711962.Spec := by
  intro n
  simp only [A157627, Nat.add_sub_cancel]

end A157627

/-!
# A157628: a(n) = 80000n^2 - 120800n + 45601.

The programs for A157628, the canonical program `A157628.P10806656981275621240` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157628 has offset 1).

The definition of A157628 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157628.P10806656981275621240

`round(sqrt(A157626(n+1))*A157627(n+1))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A157628

/-- `round(sqrt(A157626(n+1))*A157627(n+1))` -/
def P10806656981275621240.Spec : Prop :=
  ∀ n, P10806656981275621240.a n = A157628 (n + 1)

theorem P10806656981275621240.correct : P10806656981275621240.Spec := by
  intro n
  simp only [A157628, Nat.add_sub_cancel]

end A157628

/-! ## A157628.P245761756901500044

`A157516(4*n+1)`
-/

namespace A157628.P245761756901500044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157516 (4 * n + 1)

end

end A157628.P245761756901500044

namespace A157628

/-- `A157516(4*n+1)` -/
def P245761756901500044.Spec : Prop :=
  ∀ n, P245761756901500044.a n = A157628 (n + 1)

end A157628

/-! ## A157628.P14000086311200024448

`record[A157516(A165355(n)-n)]`
-/

namespace A157628.P14000086311200024448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157516 (A165355 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157628.P14000086311200024448

namespace A157628

/-- `record[A157516(A165355(n)-n)]` -/
def P14000086311200024448.Spec : Prop :=
  ∀ n, P14000086311200024448.a n = A157628 (n + 1)

end A157628

/-! ## A157628.P15454005913723526400

`A154374(8*n+2)`
-/

namespace A157628.P15454005913723526400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154374 (8 * n + 2)

end

end A157628.P15454005913723526400

namespace A157628

/-- `A154374(8*n+2)` -/
def P15454005913723526400.Spec : Prop :=
  ∀ n, P15454005913723526400.a n = A157628 (n + 1)

end A157628

/-! ## A157628.P12486515901714697330

`∩[A154374(n+1), A157337(n+1)]`
-/

namespace A157628.P12486515901714697330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154374 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157337 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157628.P12486515901714697330

namespace A157628

/-- `∩[A154374(n+1), A157337(n+1)]` -/
def P12486515901714697330.Spec : Prop :=
  ∀ n, (P12486515901714697330.a n : ℤ) = A157628 (n + 1)

end A157628

/-! ## A157628.P6092169074709843433

`∩[A157337(n+1), A157516(n+1)]`
-/

namespace A157628.P6092169074709843433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157337 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157516 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157628.P6092169074709843433

namespace A157628

/-- `∩[A157337(n+1), A157516(n+1)]` -/
def P6092169074709843433.Spec : Prop :=
  ∀ n, (P6092169074709843433.a n : ℤ) = A157628 (n + 1)

end A157628

/-! ## A157628.P3822639681369741960

`A069129(A008607(2*n+1)+A008607(2*n))`
-/

namespace A157628.P3822639681369741960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069129 (A008607 (2 * n + 1) + A008607 (2 * n)).toNat

end

end A157628.P3822639681369741960

namespace A157628

/-- `A069129(A008607(2*n+1)+A008607(2*n))` -/
def P3822639681369741960.Spec : Prop :=
  ∀ n, P3822639681369741960.a n = A157628 (n + 1)

end A157628

/-!
# A157629: A general recursion triangle with third part a power triangle:m=2; Power triangle: f(n,k,m)=If[n*k*(n - k) == 0, 1, n^m - (k^m + (n - k)^m)]; Recursion: A(n,k,m)=(m*(n - k) + 1)*A(n - 1, k - 1, m) + (m*k + 1)*A(n - 1, k, m) + m*f(n, k, m)*A(n - 2, k - 1, m).

The programs for A157629, there is no canonical definition to state claims against.
-/

/-! ## A157629.P7641740390740207666

`A276073(A022177(n))`
-/

namespace A157629.P7641740390740207666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276073 (A022177 n).toNat

end

end A157629.P7641740390740207666

/-! ## A157629.P18275292255485562133

`A277194(4*A185412(n))`
-/

namespace A157629.P18275292255485562133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277194 (4 * A185412 n).toNat

end

end A157629.P18275292255485562133

/-! ## A157629.P12281571707540021315

`A334266(A157181(n))+A157169(n)`
-/

namespace A157629.P12281571707540021315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334266 (A157181 n).toNat + A157169 n

end

end A157629.P12281571707540021315

/-! ## A157629.P9807501359522488813

`A300061(A060187(n+1)^A317302(n))`
-/

namespace A157629.P9807501359522488813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300061 (SequenceMachineLib.roundAway ((A060187 (n + 1) : ℚ) ^ (A317302 n : ℤ))).toNat

end

end A157629.P9807501359522488813

/-! ## A157629.P7755732741889313855

`A337201(A305826(n))`
-/

namespace A157629.P7755732741889313855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337201 (A305826 n).toNat

end

end A157629.P7755732741889313855

/-!
# A157630: A general recursion triangle with third part a power triangle:m=3; Power triangle: f(n,k,m)=If[n*k*(n - k) == 0, 1, n^m - (k^m + (n - k)^m)]; Recursion: A(n,k,m)=(m*(n - k) + 1)*A(n - 1, k - 1, m) + (m*k + 1)*A(n - 1, k, m) + m*f(n, k, m)*A(n - 2, k - 1, m).

The programs for A157630, there is no canonical definition to state claims against.
-/

/-! ## A157630.P3289618002587302147

`A230526(A032555(n+1))+A157150(n)`
-/

namespace A157630.P3289618002587302147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230526 (A032555 (n + 1)).toNat + A157150 n

end

end A157630.P3289618002587302147

/-! ## A157630.P7396371953207814368

`A006354(A318274(n)%A162046(n+1))`
-/

namespace A157630.P7396371953207814368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006354 (Int.tmod (A318274 n) (A162046 (n + 1))).toNat

end

end A157630.P7396371953207814368

/-! ## A157630.P7970820491860829729

`A382232(A096735(n+1))`
-/

namespace A157630.P7970820491860829729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382232 (A096735 (n + 1)).toNat

end

end A157630.P7970820491860829729

/-! ## A157630.P3786604778278508965

`A324749(A300946(n+1))`
-/

namespace A157630.P3786604778278508965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324749 (A300946 (n + 1)).toNat

end

end A157630.P3786604778278508965

/-!
# A157631: A general recursion triangle with third part a power triangle:m=4; Power triangle: f(n,k,m)=If[n*k*(n - k) == 0, 1, n^m - (k^m + (n - k)^m)]; Recursion: A(n,k,m)=(m*(n - k) + 1)*A(n - 1, k - 1, m) + (m*k + 1)*A(n - 1, k, m) + m*f(n, k, m)*A(n - 2, k - 1, m).

The programs for A157631, there is no canonical definition to state claims against.
-/

/-! ## A157631.P17279119331934528138

`A104182(A270256(n+1)+1)`
-/

namespace A157631.P17279119331934528138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104182 (A270256 (n + 1) + 1).toNat

end

end A157631.P17279119331934528138

/-! ## A157631.P5413129013741147518

`filter[A197648(2*(n+2)), A193592(#)]`
-/

namespace A157631.P5413129013741147518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197648 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A193592 (f1 j).toNat = 1) n)

end

end A157631.P5413129013741147518

/-! ## A157631.P18331250959389544757

`A123382(A074678(n*A048766(n)))`
-/

namespace A157631.P18331250959389544757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123382 (A074678 ((n : ℤ) * A048766 n).toNat).toNat

end

end A157631.P18331250959389544757

/-! ## A157631.P4985491073849317123

`A197648(A001221(n+2)*A008958(n))`
-/

namespace A157631.P4985491073849317123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197648 (A001221 (n + 2) * A008958 n).toNat

end

end A157631.P4985491073849317123

/-!
# A157632: Triangle T(n,m) read by rows: 1 in column m=0 and on the diagonal, else 3*n*m*(n-m).

The programs for A157632, the canonical program `A157632.P11981151673008096527` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157632 has offset 0).

The definition of A157632 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157632.P11981151673008096527

`A103452(n)²+A176284(n)-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157632

/-- `A103452(n)²+A176284(n)-1` -/
def P11981151673008096527.Spec : Prop :=
  ∀ n, P11981151673008096527.a n = A157632 n

theorem P11981151673008096527.correct : P11981151673008096527.Spec := by
  intro n
  simp only [A157632]

end A157632

/-! ## A157632.P15655905801092301877

`A176284(n)-A008611(Δ[A073424(n)]²)`
-/

namespace A157632.P15655905801092301877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176284 n - A008611 ((f1 (n + 1) - f1 n) ^ 2).toNat

end

end A157632.P15655905801092301877

namespace A157632

/-- `A176284(n)-A008611(Δ[A073424(n)]²)` -/
def P15655905801092301877.Spec : Prop :=
  ∀ n, P15655905801092301877.a n = A157632 n

end A157632

/-! ## A157632.P5290431102807176049

`A008458(floor(A157635(n)/2))`
-/

namespace A157632.P5290431102807176049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 ⌊(A157635 n : ℚ) / 2⌋.toNat

end

end A157632.P5290431102807176049

namespace A157632

/-- `A008458(floor(A157635(n)/2))` -/
def P5290431102807176049.Spec : Prop :=
  ∀ n, P5290431102807176049.a n = A157632 n

end A157632

/-! ## A157632.P10056012575968347357

`A008486(A003056(n)*A004247(n))`
-/

namespace A157632.P10056012575968347357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (A003056 n * A004247 n).toNat

end

end A157632.P10056012575968347357

namespace A157632

/-- `A008486(A003056(n)*A004247(n))` -/
def P10056012575968347357.Spec : Prop :=
  ∀ n, P10056012575968347357.a n = A157632 n

end A157632

/-! ## A157632.P11921821512162936260

`A055456(A176284(n))`
-/

namespace A157632.P11921821512162936260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055456 (A176284 n).toNat

end

end A157632.P11921821512162936260

namespace A157632

/-- `A055456(A176284(n))` -/
def P11921821512162936260.Spec : Prop :=
  ∀ n, P11921821512162936260.a n = A157632 n

end A157632

/-! ## A157632.P12549895992775767519

`A048671(3*A157635(n))`
-/

namespace A157632.P12549895992775767519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048671 (3 * A157635 n).toNat

end

end A157632.P12549895992775767519

namespace A157632

/-- `A048671(3*A157635(n))` -/
def P12549895992775767519.Spec : Prop :=
  ∀ n, P12549895992775767519.a n = A157632 n

end A157632

/-! ## A157632.P3069659683951856980

`A159966(3*A157635(n))`
-/

namespace A157632.P3069659683951856980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159966 (3 * A157635 n).toNat

end

end A157632.P3069659683951856980

namespace A157632

/-- `A159966(3*A157635(n))` -/
def P3069659683951856980.Spec : Prop :=
  ∀ n, P3069659683951856980.a n = A157632 n

end A157632

/-! ## A157632.P7119725029038104317

`A327529(3*A157635(n))`
-/

namespace A157632.P7119725029038104317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327529 (3 * A157635 n).toNat

end

end A157632.P7119725029038104317

namespace A157632

/-- `A327529(3*A157635(n))` -/
def P7119725029038104317.Spec : Prop :=
  ∀ n, P7119725029038104317.a n = A157632 n

end A157632

/-! ## A157632.P7175250100324364050

`A065190(or(1, A176284(n)))`
-/

namespace A157632.P7175250100324364050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (Int.lor 1 (A176284 n)).toNat

end

end A157632.P7175250100324364050

namespace A157632

/-- `A065190(or(1, A176284(n)))` -/
def P7175250100324364050.Spec : Prop :=
  ∀ n, P7175250100324364050.a n = A157632 n

end A157632

/-! ## A157632.P4192386912043809135

`A004442(3*A157635(n))-1`
-/

namespace A157632.P4192386912043809135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (3 * A157635 n).toNat - 1

end

end A157632.P4192386912043809135

namespace A157632

/-- `A004442(3*A157635(n))-1` -/
def P4192386912043809135.Spec : Prop :=
  ∀ n, P4192386912043809135.a n = A157632 n

end A157632

/-! ## A157632.P5999025846728583640

`A065033(2*(A176284(n)-1))`
-/

namespace A157632.P5999025846728583640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (2 * (A176284 n - 1)).toNat

end

end A157632.P5999025846728583640

namespace A157632

/-- `A065033(2*(A176284(n)-1))` -/
def P5999025846728583640.Spec : Prop :=
  ∀ n, P5999025846728583640.a n = A157632 n

end A157632

/-!
# A157633: Triangle T(n,m) read rows: 1 in column m=0 and on the diagonal, 2*m*(n-m)*(m^2-n*m+2*n^2) otherwise.

The programs for A157633, the canonical program `A157633.P6196470863883295893` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157633 has offset 0).

The definition of A157633 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157633.P6196470863883295893

`A176286(n)-A057427(A004247(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157633

/-- `A176286(n)-A057427(A004247(n))` -/
def P6196470863883295893.Spec : Prop :=
  ∀ n, P6196470863883295893.a n = A157633 n

theorem P6196470863883295893.correct : P6196470863883295893.Spec := by
  intro n
  simp only [A157633]

end A157633

/-! ## A157633.P15710237023445157835

`A176286(n)-A057979(A157654(n))`
-/

namespace A157633.P15710237023445157835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176286 n - A057979 (A157654 n).toNat

end

end A157633.P15710237023445157835

namespace A157633

/-- `A176286(n)-A057979(A157654(n))` -/
def P15710237023445157835.Spec : Prop :=
  ∀ n, P15710237023445157835.a n = A157633 n

end A157633

/-! ## A157633.P10606780494712762107

`A176286(n)-A105812(A287326(n))`
-/

namespace A157633.P10606780494712762107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176286 n - A105812 (A287326 n).toNat

end

end A157633.P10606780494712762107

namespace A157633

/-- `A176286(n)-A105812(A287326(n))` -/
def P10606780494712762107.Spec : Prop :=
  ∀ n, P10606780494712762107.a n = A157633 n

end A157633

/-! ## A157633.P10474242478189296793

`A176286(n)+A105812(A157635(n))`
-/

namespace A157633.P10474242478189296793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176286 n + A105812 (A157635 n).toNat

end

end A157633.P10474242478189296793

namespace A157633

/-- `A176286(n)+A105812(A157635(n))` -/
def P10474242478189296793.Spec : Prop :=
  ∀ n, P10474242478189296793.a n = A157633 n

end A157633

/-! ## A157633.P12579043111456767738

`A176286(n)+A105812(A157632(n))`
-/

namespace A157633.P12579043111456767738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176286 n + A105812 (A157632 n).toNat

end

end A157633.P12579043111456767738

namespace A157633

/-- `A176286(n)+A105812(A157632(n))` -/
def P12579043111456767738.Spec : Prop :=
  ∀ n, P12579043111456767738.a n = A157633 n

end A157633

/-! ## A157633.P6931041818432458911

`A176286(n)-A105812(A176284(n))`
-/

namespace A157633.P6931041818432458911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176286 n - A105812 (A176284 n).toNat

end

end A157633.P6931041818432458911

namespace A157633

/-- `A176286(n)-A105812(A176284(n))` -/
def P6931041818432458911.Spec : Prop :=
  ∀ n, P6931041818432458911.a n = A157633 n

end A157633

/-! ## A157633.P2802934601032664135

`A176286(n)-A001221(A152714(n))`
-/

namespace A157633.P2802934601032664135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176286 n - A001221 (A152714 n).toNat

end

end A157633.P2802934601032664135

namespace A157633

/-- `A176286(n)-A001221(A152714(n))` -/
def P2802934601032664135.Spec : Prop :=
  ∀ n, P2802934601032664135.a n = A157633 n

end A157633

/-! ## A157633.P6506717707376926176

`A176286(n)-A057427(A014473(n))`
-/

namespace A157633.P6506717707376926176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176286 n - A057427 (A014473 n).toNat

end

end A157633.P6506717707376926176

namespace A157633

/-- `A176286(n)-A057427(A014473(n))` -/
def P6506717707376926176.Spec : Prop :=
  ∀ n, P6506717707376926176.a n = A157633 n

end A157633

/-! ## A157633.P6337046116998178784

`A176286(n)-A267537(A028326(n))`
-/

namespace A157633.P6337046116998178784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176286 n - A267537 (A028326 n).toNat

end

end A157633.P6337046116998178784

namespace A157633

/-- `A176286(n)-A267537(A028326(n))` -/
def P6337046116998178784.Spec : Prop :=
  ∀ n, P6337046116998178784.a n = A157633 n

end A157633

/-! ## A157633.P17553386602134717282

`A004275(ceil(A176286(n)/2))`
-/

namespace A157633.P17553386602134717282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 ⌈(A176286 n : ℚ) / 2⌉.toNat

end

end A157633.P17553386602134717282

namespace A157633

/-- `A004275(ceil(A176286(n)/2))` -/
def P17553386602134717282.Spec : Prop :=
  ∀ n, P17553386602134717282.a n = A157633 n

end A157633

/-!
# A157634: Triangle T(n, k) = 1 if k = 0 or k = n, otherwise n^5 - k^5 - (n-k)^5, read by rows.

The programs for A157634, there is no canonical definition to state claims against.
-/

/-! ## A157634.P2946072614584425

`A181143(n)*A271647(A181143(n))`
-/

namespace A157634.P2946072614584425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181143 n * A271647 (A181143 n).toNat

end

end A157634.P2946072614584425

/-! ## A157634.P7711874314156734161

`lcm(A157638(n), A344291(A157638(n)))`
-/

namespace A157634.P7711874314156734161
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A157638 n) (A344291 (A157638 n).toNat)

end

end A157634.P7711874314156734161

/-! ## A157634.P12864913801744231262

`A212629(A232103(n+1))*A232103(n+1)`
-/

namespace A157634.P12864913801744231262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212629 (A232103 (n + 1)).toNat * A232103 (n + 1)

end

end A157634.P12864913801744231262

/-! ## A157634.P11983526070286906942

`A053589(C(15*n, floor(n/3)))`
-/

namespace A157634.P11983526070286906942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053589 (Nat.choose (15 * n) ⌊(n : ℚ) / 3⌋.toNat)

end

end A157634.P11983526070286906942

/-! ## A157634.P14532586776815084746

`∏{p}[(A036040(n+1)-1)*(n+1)!, #]`
-/

namespace A157634.P14532586776815084746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A036040 (n + 1) - 1) * (Nat.factorial (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A157634.P14532586776815084746

/-!
# A157635: Triangle read by rows: T(n,m) = 1 if n*m*(n-m) = 0, and n*m*(n-m) otherwise.

The programs for A157635, the canonical program `A157635.P5484707962841766784` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157635 has offset 0).

The definition of A157635 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157635.P5484707962841766784

`ceil(A157632(n)/3)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A157635

/-- `ceil(A157632(n)/3)` -/
def P5484707962841766784.Spec : Prop :=
  ∀ n, P5484707962841766784.a n = A157635 n

theorem P5484707962841766784.correct : P5484707962841766784.Spec := by
  intro n
  simp only [A157635]

end A157635

/-! ## A157635.P3220881499249050154

`A154325(n)*A157636(n)`
-/

namespace A157635.P3220881499249050154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154325 n * A157636 n

end

end A157635.P3220881499249050154

namespace A157635

/-- `A154325(n)*A157636(n)` -/
def P3220881499249050154.Spec : Prop :=
  ∀ n, P3220881499249050154.a n = A157635 n

end A157635

/-! ## A157635.P13393763734322257583

`A086461(n)*A318274(n)`
-/

namespace A157635.P13393763734322257583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086461 n * A318274 n

end

end A157635.P13393763734322257583

namespace A157635

/-- `A086461(n)*A318274(n)` -/
def P13393763734322257583.Spec : Prop :=
  ∀ n, P13393763734322257583.a n = A157635 n

end A157635

/-! ## A157635.P12494863506096136902

`(2-A103451(n))*A157636(n)`
-/

namespace A157635.P12494863506096136902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A103451 n) * A157636 n

end

end A157635.P12494863506096136902

namespace A157635

/-- `(2-A103451(n))*A157636(n)` -/
def P12494863506096136902.Spec : Prop :=
  ∀ n, P12494863506096136902.a n = A157635 n

end A157635

/-! ## A157635.P17738026077516449979

`(2-A103452(n)²)*A157636(n)`
-/

namespace A157635.P17738026077516449979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A103452 n ^ 2) * A157636 n

end

end A157635.P17738026077516449979

namespace A157635

/-- `(2-A103452(n)²)*A157636(n)` -/
def P17738026077516449979.Spec : Prop :=
  ∀ n, P17738026077516449979.a n = A157635 n

end A157635

/-! ## A157635.P6937629866692024970

`A103451(n)+A003056(n)*A004247(n)`
-/

namespace A157635.P6937629866692024970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103451 n + A003056 n * A004247 n

end

end A157635.P6937629866692024970

namespace A157635

/-- `A103451(n)+A003056(n)*A004247(n)` -/
def P6937629866692024970.Spec : Prop :=
  ∀ n, P6937629866692024970.a n = A157635 n

end A157635

/-! ## A157635.P12643451062336520245

`A176282(n)-A077028(n)%A176282(n)`
-/

namespace A157635.P12643451062336520245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176282 n - Int.tmod (A077028 n) (A176282 n)

end

end A157635.P12643451062336520245

namespace A157635

/-- `A176282(n)-A077028(n)%A176282(n)` -/
def P12643451062336520245.Spec : Prop :=
  ∀ n, P12643451062336520245.a n = A157635 n

end A157635

/-! ## A157635.P10316973278366679492

`A157636(n)+A157636(n)%A157637(n)`
-/

namespace A157635.P10316973278366679492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157636 n + Int.tmod (A157636 n) (A157637 n)

end

end A157635.P10316973278366679492

namespace A157635

/-- `A157636(n)+A157636(n)%A157637(n)` -/
def P10316973278366679492.Spec : Prop :=
  ∀ n, P10316973278366679492.a n = A157635 n

end A157635

/-! ## A157635.P110716852644766696

`A123108(2*A003056(n)*A004247(n))`
-/

namespace A157635.P110716852644766696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (2 * (A003056 n * A004247 n)).toNat

end

end A157635.P110716852644766696

namespace A157635

/-- `A123108(2*A003056(n)*A004247(n))` -/
def P110716852644766696.Spec : Prop :=
  ∀ n, P110716852644766696.a n = A157635 n

end A157635

/-! ## A157635.P12095438960651607899

`A051176(A157632(n))`
-/

namespace A157635.P12095438960651607899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051176 (A157632 n).toNat

end

end A157635.P12095438960651607899

namespace A157635

/-- `A051176(A157632(n))` -/
def P12095438960651607899.Spec : Prop :=
  ∀ n, P12095438960651607899.a n = A157635 n

end A157635

/-! ## A157635.P2722075554149583291

`A065033(A004523(A176284(n)))`
-/

namespace A157635.P2722075554149583291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A004523 (A176284 n).toNat).toNat

end

end A157635.P2722075554149583291

namespace A157635

/-- `A065033(A004523(A176284(n)))` -/
def P2722075554149583291.Spec : Prop :=
  ∀ n, P2722075554149583291.a n = A157635 n

end A157635

/-! ## A157635.P17602688227960312066

`A008611(A060000(A176284(n)+1))`
-/

namespace A157635.P17602688227960312066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A060000 (A176284 n + 1).toNat).toNat

end

end A157635.P17602688227960312066

namespace A157635

/-- `A008611(A060000(A176284(n)+1))` -/
def P17602688227960312066.Spec : Prop :=
  ∀ n, P17602688227960312066.a n = A157635 n

end A157635

/-! ## A157635.P3066962261432583942

`A002264(A060000(A176284(n)+2))`
-/

namespace A157635.P3066962261432583942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A060000 (A176284 n + 2).toNat).toNat

end

end A157635.P3066962261432583942

namespace A157635

/-- `A002264(A060000(A176284(n)+2))` -/
def P3066962261432583942.Spec : Prop :=
  ∀ n, P3066962261432583942.a n = A157635 n

end A157635

/-! ## A157635.P11955959510970717119

`A285870(A176284(n)+A103452(n)²)`
-/

namespace A157635.P11955959510970717119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285870 (A176284 n + A103452 n ^ 2).toNat

end

end A157635.P11955959510970717119

namespace A157635

/-- `A285870(A176284(n)+A103452(n)²)` -/
def P11955959510970717119.Spec : Prop :=
  ∀ n, P11955959510970717119.a n = A157635 n

end A157635

/-! ## A157635.P16409916950683972930

`A008620(A022433(A003056(n)*A004247(n)))`
-/

namespace A157635.P16409916950683972930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A022433 (A003056 n * A004247 n).toNat).toNat

end

end A157635.P16409916950683972930

namespace A157635

/-- `A008620(A022433(A003056(n)*A004247(n)))` -/
def P16409916950683972930.Spec : Prop :=
  ∀ n, P16409916950683972930.a n = A157635 n

end A157635

/-! ## A157635.P13672173882401167764

`A060789(2*A157632(n))`
-/

namespace A157635.P13672173882401167764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060789 (2 * A157632 n).toNat

end

end A157635.P13672173882401167764

namespace A157635

/-- `A060789(2*A157632(n))` -/
def P13672173882401167764.Spec : Prop :=
  ∀ n, P13672173882401167764.a n = A157635 n

end A157635

/-! ## A157635.P5086553984902943159

`A112689(2*A157632(n))`
-/

namespace A157635.P5086553984902943159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112689 (2 * A157632 n).toNat

end

end A157635.P5086553984902943159

namespace A157635

/-- `A112689(2*A157632(n))` -/
def P5086553984902943159.Spec : Prop :=
  ∀ n, P5086553984902943159.a n = A157635 n

end A157635

/-!
# A157636: Triangle read by rows: T(n, k) = 1 if k=0 or k=n, otherwise = n*k*(n-k)/2.

The programs for A157636, the canonical program `A157636.P9007390473919086256` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157636 has offset 0).

The definition of A157636 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157636.P9007390473919086256

`ceil(A157635(n)/2)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A157636

/-- `ceil(A157635(n)/2)` -/
def P9007390473919086256.Spec : Prop :=
  ∀ n, P9007390473919086256.a n = A157636 n

theorem P9007390473919086256.correct : P9007390473919086256.Spec := by
  intro n
  simp only [A157636]

end A157636

/-! ## A157636.P4710588290095082732

`ceil(A157632(n)/6)`
-/

namespace A157636.P4710588290095082732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157632 n : ℚ) / 6⌉

end

end A157636.P4710588290095082732

namespace A157636

/-- `ceil(A157632(n)/6)` -/
def P4710588290095082732.Spec : Prop :=
  ∀ n, P4710588290095082732.a n = A157636 n

end A157636

/-! ## A157636.P1750828600598252045

`A157635(n)/A154325(n)`
-/

namespace A157636.P1750828600598252045
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157635 n : ℚ) / (A154325 n : ℚ)

end

end A157636.P1750828600598252045

namespace A157636

/-- `A157635(n)/A154325(n)` -/
def P1750828600598252045.Spec : Prop :=
  ∀ n, P1750828600598252045.a n = (A157636 n : ℚ)

end A157636

/-! ## A157636.P12397468272996818133

`A004525(A157635(n))`
-/

namespace A157636.P12397468272996818133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A157635 n).toNat

end

end A157636.P12397468272996818133

namespace A157636

/-- `A004525(A157635(n))` -/
def P12397468272996818133.Spec : Prop :=
  ∀ n, P12397468272996818133.a n = A157636 n

end A157636

/-! ## A157636.P6018377641628779255

`A004526(A157635(n)+1)`
-/

namespace A157636.P6018377641628779255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A157635 n + 1).toNat

end

end A157636.P6018377641628779255

namespace A157636

/-- `A004526(A157635(n)+1)` -/
def P6018377641628779255.Spec : Prop :=
  ∀ n, P6018377641628779255.a n = A157636 n

end A157636

/-! ## A157636.P1588690567186822306

`A008619(A157635(n)-1)`
-/

namespace A157636.P1588690567186822306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A157635 n - 1).toNat

end

end A157636.P1588690567186822306

namespace A157636

/-- `A008619(A157635(n)-1)` -/
def P1588690567186822306.Spec : Prop :=
  ∀ n, P1588690567186822306.a n = A157636 n

end A157636

/-! ## A157636.P12718950208431032611

`A025480(lcm(2, A157635(n)))`
-/

namespace A157636.P12718950208431032611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (Int.lcm 2 (A157635 n))

end

end A157636.P12718950208431032611

namespace A157636

/-- `A025480(lcm(2, A157635(n)))` -/
def P12718950208431032611.Spec : Prop :=
  ∀ n, P12718950208431032611.a n = A157636 n

end A157636

/-! ## A157636.P7716540549302049587

`A123108(A003056(n)*A004247(n))`
-/

namespace A157636.P7716540549302049587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A003056 n * A004247 n).toNat

end

end A157636.P7716540549302049587

namespace A157636

/-- `A123108(A003056(n)*A004247(n))` -/
def P7716540549302049587.Spec : Prop :=
  ∀ n, P7716540549302049587.a n = A157636 n

end A157636

/-! ## A157636.P7361296579474357252

`A026741(A157635(n)%A051890(n))`
-/

namespace A157636.P7361296579474357252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (Int.tmod (A157635 n) (A051890 n)).toNat

end

end A157636.P7361296579474357252

namespace A157636

/-- `A026741(A157635(n)%A051890(n))` -/
def P7361296579474357252.Spec : Prop :=
  ∀ n, P7361296579474357252.a n = A157636 n

end A157636

/-! ## A157636.P10194440574803535094

`A060789(A157632(n))`
-/

namespace A157636.P10194440574803535094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060789 (A157632 n).toNat

end

end A157636.P10194440574803535094

namespace A157636

/-- `A060789(A157632(n))` -/
def P10194440574803535094.Spec : Prop :=
  ∀ n, P10194440574803535094.a n = A157636 n

end A157636

/-!
# A157638: Triangle of the elementwise product of binomial coefficients with q-binomial coefficients [n,k] for q = 2.

The programs for A157638, the canonical program `A157638.P4487463188860279648` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157638 has offset 0).

The definition of A157638 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157638.P7374793010556458991

`C(row(n), col(n))*A022166(C(row(n)+1, 2)+col(n))`
-/

namespace A157638.P7374793010556458991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A022166 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A157638.P7374793010556458991

namespace A157638

/-- `C(row(n), col(n))*A022166(C(row(n)+1, 2)+col(n))` -/
def P7374793010556458991.Spec : Prop :=
  ∀ n, P7374793010556458991.a n = A157638 n

end A157638

/-! ## A157638.P4487463188860279648

`row(n)!*A005329(row(n))/(col(n)!*A005329(col(n))*(row(n)-col(n))!*A005329(row(n)-col(n)))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157638

/-- `row(n)!*A005329(row(n))/(col(n)!*A005329(col(n))*(row(n)-col(n))!*A005329(row(n)-col(n)))` -/
def P4487463188860279648.Spec : Prop :=
  ∀ n, P4487463188860279648.a n = (A157638 n : ℚ)

end A157638

/-! ## A157638.P17790696583620256343

`C(row(n), col(n))*A022166(n)`
-/

namespace A157638.P17790696583620256343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A022166 n

end

end A157638.P17790696583620256343

namespace A157638

/-- `C(row(n), col(n))*A022166(n)` -/
def P17790696583620256343.Spec : Prop :=
  ∀ n, P17790696583620256343.a n = A157638 n

end A157638

/-! ## A157638.P5548245341391047155

`A007318(n)*A022166(n)`
-/

namespace A157638.P5548245341391047155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A022166 n

end

end A157638.P5548245341391047155

namespace A157638

/-- `A007318(n)*A022166(n)` -/
def P5548245341391047155.Spec : Prop :=
  ∀ n, P5548245341391047155.a n = A157638 n

end A157638

/-! ## A157638.P10715138496986002062

`abs(A022166(n)*A117440(n))`
-/

namespace A157638.P10715138496986002062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A022166 n * A117440 n|

end

end A157638.P10715138496986002062

namespace A157638

/-- `abs(A022166(n)*A117440(n))` -/
def P10715138496986002062.Spec : Prop :=
  ∀ n, P10715138496986002062.a n = A157638 n

end A157638

/-! ## A157638.P16078891725486116867

`abs(A022166(n)*A130595(n))`
-/

namespace A157638.P16078891725486116867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A022166 n * A130595 n|

end

end A157638.P16078891725486116867

namespace A157638

/-- `abs(A022166(n)*A130595(n))` -/
def P16078891725486116867.Spec : Prop :=
  ∀ n, P16078891725486116867.a n = A157638 n

end A157638

/-! ## A157638.P4459905139046062599

`sqrt(A008459(n))*A022166(n)`
-/

namespace A157638.P4459905139046062599
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A022166 n : ℝ)

end

end A157638.P4459905139046062599

namespace A157638

/-- `sqrt(A008459(n))*A022166(n)` -/
def P4459905139046062599.Spec : Prop :=
  ∀ n, P4459905139046062599.a n = (A157638 n : ℝ)

end A157638

/-! ## A157638.P10350874882124184402

`Δ[A102363(n)]*A022166(n)`
-/

namespace A157638.P10350874882124184402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A022166 n

end

end A157638.P10350874882124184402

namespace A157638

/-- `Δ[A102363(n)]*A022166(n)` -/
def P10350874882124184402.Spec : Prop :=
  ∀ n, P10350874882124184402.a n = A157638 n

end A157638

/-! ## A157638.P15414458952104242775

`(A014473(n)+1)*A022166(n)`
-/

namespace A157638.P15414458952104242775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A022166 n

end

end A157638.P15414458952104242775

namespace A157638

/-- `(A014473(n)+1)*A022166(n)` -/
def P15414458952104242775.Spec : Prop :=
  ∀ n, P15414458952104242775.a n = A157638 n

end A157638

/-! ## A157638.P11148603104011317359

`A022166(n)/2*A028326(n)`
-/

namespace A157638.P11148603104011317359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022166 n : ℚ) / 2 * (A028326 n : ℚ)

end

end A157638.P11148603104011317359

namespace A157638

/-- `A022166(n)/2*A028326(n)` -/
def P11148603104011317359.Spec : Prop :=
  ∀ n, P11148603104011317359.a n = (A157638 n : ℚ)

end A157638

/-! ## A157638.P8629680102327211867

`ceil(A134059(n)/3)*A022166(n)`
-/

namespace A157638.P8629680102327211867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉ * A022166 n

end

end A157638.P8629680102327211867

namespace A157638

/-- `ceil(A134059(n)/3)*A022166(n)` -/
def P8629680102327211867.Spec : Prop :=
  ∀ n, P8629680102327211867.a n = A157638 n

end A157638

/-! ## A157638.P12094061388528767496

`ceil(A134060(n)/3)*A022166(n)`
-/

namespace A157638.P12094061388528767496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134060 n : ℚ) / 3⌉ * A022166 n

end

end A157638.P12094061388528767496

namespace A157638

/-- `ceil(A134060(n)/3)*A022166(n)` -/
def P12094061388528767496.Spec : Prop :=
  ∀ n, P12094061388528767496.a n = A157638 n

end A157638

/-! ## A157638.P18195949020718282759

`A134059(A028310(n))/3*A022166(n)`
-/

namespace A157638.P18195949020718282759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134059 (A028310 n).toNat : ℚ) / 3 * (A022166 n : ℚ)

end

end A157638.P18195949020718282759

namespace A157638

/-- `A134059(A028310(n))/3*A022166(n)` -/
def P18195949020718282759.Spec : Prop :=
  ∀ n, P18195949020718282759.a n = (A157638 n : ℚ)

end A157638

/-! ## A157638.P8568908858935046746

`A022166(n)*A193554(lt[1, A193588(n)])`
-/

namespace A157638.P8568908858935046746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n * A193554 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A157638.P8568908858935046746

namespace A157638

/-- `A022166(n)*A193554(lt[1, A193588(n)])` -/
def P8568908858935046746.Spec : Prop :=
  ∀ n, P8568908858935046746.a n = A157638 n

end A157638

/-! ## A157638.P6200479577912294377

`(A285118(n)+A285116(n))*A022166(n)`
-/

namespace A157638.P6200479577912294377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A285118 n + A285116 n) * A022166 n

end

end A157638.P6200479577912294377

namespace A157638

/-- `(A285118(n)+A285116(n))*A022166(n)` -/
def P6200479577912294377.Spec : Prop :=
  ∀ n, P6200479577912294377.a n = A157638 n

end A157638

/-! ## A157638.P14597429881124225630

`A022166(n)*(A028276(n)-A028263(n))`
-/

namespace A157638.P14597429881124225630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022166 n * (A028276 n - A028263 n)

end

end A157638.P14597429881124225630

namespace A157638

/-- `A022166(n)*(A028276(n)-A028263(n))` -/
def P14597429881124225630.Spec : Prop :=
  ∀ n, P14597429881124225630.a n = A157638 n

end A157638

/-! ## A157638.P13115693470619050104

`gcd(A124927(n), A124928(n))*A022166(n)`
-/

namespace A157638.P13115693470619050104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A124927 n) (A124928 n) : ℤ) * A022166 n

end

end A157638.P13115693470619050104

namespace A157638

/-- `gcd(A124927(n), A124928(n))*A022166(n)` -/
def P13115693470619050104.Spec : Prop :=
  ∀ n, P13115693470619050104.a n = A157638 n

end A157638

/-! ## A157638.P13476807397888252428

`(A097805(n+1)+A097805(n))*A022166(n)`
-/

namespace A157638.P13476807397888252428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A097805 (n + 1) + A097805 n) * A022166 n

end

end A157638.P13476807397888252428

namespace A157638

/-- `(A097805(n+1)+A097805(n))*A022166(n)` -/
def P13476807397888252428.Spec : Prop :=
  ∀ n, P13476807397888252428.a n = A157638 n

end A157638

/-! ## A157638.P4914218967725289050

`C(A003056(n), A002260(n+1)-1)*A022166(n)`
-/

namespace A157638.P4914218967725289050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A003056 n).toNat (A002260 (n + 1) - 1).toNat : ℤ) * A022166 n

end

end A157638.P4914218967725289050

namespace A157638

/-- `C(A003056(n), A002260(n+1)-1)*A022166(n)` -/
def P4914218967725289050.Spec : Prop :=
  ∀ n, P4914218967725289050.a n = A157638 n

end A157638

/-! ## A157638.P10488546669620030389

`C(A003056(n), A004736(n+1)-1)*A022166(n)`
-/

namespace A157638.P10488546669620030389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A003056 n).toNat (A004736 (n + 1) - 1).toNat : ℤ) * A022166 n

end

end A157638.P10488546669620030389

namespace A157638

/-- `C(A003056(n), A004736(n+1)-1)*A022166(n)` -/
def P10488546669620030389.Spec : Prop :=
  ∀ n, P10488546669620030389.a n = A157638 n

end A157638

/-!
# A157639: Least number of points in a square n X n lattice from which all other points of the square are visible.

The programs for A157639, the canonical program `A157639.P1295929734158835735` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157639 has offset 1).

The definition of A157639 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157639.P2475709308686513287

`fp[exp(∑[n])+2]+1`
-/

namespace A157639.P2475709308686513287
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℝ) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 + 1

end

end A157639.P2475709308686513287

namespace A157639

/-- `fp[exp(∑[n])+2]+1` -/
def P2475709308686513287.Spec : Prop :=
  ∀ n, (P2475709308686513287.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P1295929734158835735

`fp[a(n-1)²-2]` with `a(0)=0, a(1)=3, a(2)=5`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157639

/-- `fp[a(n-1)²-2]` -/
def P1295929734158835735.Spec : Prop :=
  ∀ n, (P1295929734158835735.a n : ℤ) = A157639 (n + 1)

theorem P1295929734158835735.correct : P1295929734158835735.Spec := by
  intro n
  simp only [A157639, Nat.add_sub_cancel]

end A157639

/-! ## A157639.P17044990666120421238

`comp[∑[or(3, n^4)]]-n+1`
-/

namespace A157639.P17044990666120421238
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (n ^ 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) + 1

end

end A157639.P17044990666120421238

namespace A157639

/-- `comp[∑[or(3, n^4)]]-n+1` -/
def P17044990666120421238.Spec : Prop :=
  ∀ n, P17044990666120421238.a n = A157639 (n + 1)

end A157639

/-! ## A157639.P3206728209920824670

`fp[or((n+1)!-1, 2*n)]`
-/

namespace A157639.P3206728209920824670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((Nat.factorial (n + 1) : ℤ) - 1) (2 * n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A157639.P3206728209920824670

namespace A157639

/-- `fp[or((n+1)!-1, 2*n)]` -/
def P3206728209920824670.Spec : Prop :=
  ∀ n, (P3206728209920824670.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P5102383706397051499

`∑[char[n!-Δ[lcm(3, n)]%2]]`
-/

namespace A157639.P5102383706397051499
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - Int.tmod ((f3 (n + 1) : ℤ) - (f3 n : ℤ)) 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157639.P5102383706397051499

namespace A157639

/-- `∑[char[n!-Δ[lcm(3, n)]%2]]` -/
def P5102383706397051499.Spec : Prop :=
  ∀ n, (P5102383706397051499.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P5669794922200968369

`∑[char[lcm(4^col(n), n!)-1]]`
-/

namespace A157639.P5669794922200968369
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (4 ^ SequenceMachineLib.triCol n) (Nat.factorial n) : ℤ) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157639.P5669794922200968369

namespace A157639

/-- `∑[char[lcm(4^col(n), n!)-1]]` -/
def P5669794922200968369.Spec : Prop :=
  ∀ n, (P5669794922200968369.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P16483020720426848867

`∑[char[lcm(10, a(n-1))-7]]` with `a(0)=0, a(1)=5`
-/

namespace A157639.P16483020720426848867
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 5] fun n f2 =>
  (Int.lcm 10 (f2 (n - 1)) : ℤ) - 7

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157639.P16483020720426848867

namespace A157639

/-- `∑[char[lcm(10, a(n-1))-7]]` -/
def P16483020720426848867.Spec : Prop :=
  ∀ n, (P16483020720426848867.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P11026952901333437857

`∑[char[∑[or(2, (2*n)^n)]]]+1`
-/

namespace A157639.P11026952901333437857
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 ((2 * n) ^ n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A157639.P11026952901333437857

namespace A157639

/-- `∑[char[∑[or(2, (2*n)^n)]]]+1` -/
def P11026952901333437857.Spec : Prop :=
  ∀ n, (P11026952901333437857.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P3276365804382359333

`∑[char[∑[or(3, n^4)]-n]]+1`
-/

namespace A157639.P3276365804382359333
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (n ^ 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A157639.P3276365804382359333

namespace A157639

/-- `∑[char[∑[or(3, n^4)]-n]]+1` -/
def P3276365804382359333.Spec : Prop :=
  ∀ n, (P3276365804382359333.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P8214612367211297380

`fp[or(n, (n+1)!)-(n-1)²]`
-/

namespace A157639.P8214612367211297380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (Nat.factorial (n + 1)) : ℤ) - ((n : ℤ) - 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A157639.P8214612367211297380

namespace A157639

/-- `fp[or(n, (n+1)!)-(n-1)²]` -/
def P8214612367211297380.Spec : Prop :=
  ∀ n, (P8214612367211297380.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P6923058639151067292

`floor(3^atan(log((n%2)^n+n)))`
-/

namespace A157639.P6923058639151067292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℝ) ^ (Real.arctan (Real.log (((n % 2) ^ n + n : ℕ) : ℝ)))⌋

end

end A157639.P6923058639151067292

namespace A157639

/-- `floor(3^atan(log((n%2)^n+n)))` -/
def P6923058639151067292.Spec : Prop :=
  ∀ n, P6923058639151067292.a n = A157639 (n + 1)

end A157639

/-! ## A157639.P7920617004154060658

`fp[a(n-1)^(n-1)+ϕ]` with `a(0)=0, a(1)=3`
-/

namespace A157639.P7920617004154060658
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  f1 (n - 1) ^ ((n : ℤ) - 1 : ℤ) + Real.goldenRatio

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A157639.P7920617004154060658

namespace A157639

/-- `fp[a(n-1)^(n-1)+ϕ]` -/
def P7920617004154060658.Spec : Prop :=
  ∀ n, (P7920617004154060658.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P8638503516816729706

`∑[char[n!-Δ[xor(n, 2*n)]%2]]`
-/

namespace A157639.P8638503516816729706
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - Int.tmod ((f3 (n + 1) : ℤ) - (f3 n : ℤ)) 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157639.P8638503516816729706

namespace A157639

/-- `∑[char[n!-Δ[xor(n, 2*n)]%2]]` -/
def P8638503516816729706.Spec : Prop :=
  ∀ n, (P8638503516816729706.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P15278146795197390336

`a(ceil(log2(∑[n]+2)/2))+1` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A157639.P15278146795197390336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a ⌈Real.logb 2 ((∑ j ∈ Finset.range (n + 1), f1 j + 2 : ℕ) : ℝ) / 2⌉.toNat + 1

end

end A157639.P15278146795197390336

namespace A157639

/-- `a(ceil(log2(∑[n]+2)/2))+1` -/
def P15278146795197390336.Spec : Prop :=
  ∀ n, (P15278146795197390336.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P3853757132410233323

`∑[char[abs(2*n-5^n)+2]]+1`
-/

namespace A157639.P3853757132410233323
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - (5 ^ n : ℤ)| + 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A157639.P3853757132410233323

namespace A157639

/-- `∑[char[abs(2*n-5^n)+2]]+1` -/
def P3853757132410233323.Spec : Prop :=
  ∀ n, (P3853757132410233323.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P9512058320887179900

`fp[∑{d}[n+1, #]+(n-1)^(n+1)]`
-/

namespace A157639.P9512058320887179900
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ) + ((n : ℤ) - 1) ^ (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A157639.P9512058320887179900

namespace A157639

/-- `fp[∑{d}[n+1, #]+(n-1)^(n+1)]` -/
def P9512058320887179900.Spec : Prop :=
  ∀ n, (P9512058320887179900.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P10145018323565179338

`fp[abs((n+1)!-(2*n+1))+2*n]`
-/

namespace A157639.P10145018323565179338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.factorial (n + 1) : ℤ) - (2 * n + 1 : ℤ)| + (2 * n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A157639.P10145018323565179338

namespace A157639

/-- `fp[abs((n+1)!-(2*n+1))+2*n]` -/
def P10145018323565179338.Spec : Prop :=
  ∀ n, (P10145018323565179338.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P15217394024536659565

`∑[char[and(3, n-1)+7*a(n-1)]]` with `a(0)=0, a(1)=5, a(2)=3`
-/

namespace A157639.P15217394024536659565
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 5, 3] fun n f2 =>
  Int.land 3 ((n : ℤ) - 1) + 7 * f2 (n - 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157639.P15217394024536659565

namespace A157639

/-- `∑[char[and(3, n-1)+7*a(n-1)]]` -/
def P15217394024536659565.Spec : Prop :=
  ∀ n, (P15217394024536659565.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P6818712262957241788

`fp[∑[A006281(n)]]`
-/

namespace A157639.P6818712262957241788
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006281 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A157639.P6818712262957241788

namespace A157639

/-- `fp[∑[A006281(n)]]` -/
def P6818712262957241788.Spec : Prop :=
  ∀ n, (P6818712262957241788.a n : ℤ) = A157639 (n + 1)

end A157639

/-! ## A157639.P15270219458721616371

`floor(sqrt(3*A061555(n)))`
-/

namespace A157639.P15270219458721616371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (3 * A061555 n)

end

end A157639.P15270219458721616371

namespace A157639

/-- `floor(sqrt(3*A061555(n)))` -/
def P15270219458721616371.Spec : Prop :=
  ∀ n, P15270219458721616371.a n = A157639 (n + 1)

end A157639

/-!
# A157640: Triangle of the elementwise product of binomial coefficients with q-binomial coefficients [n,k] for q = 3.

The programs for A157640, the canonical program `A157640.P2972503603417622255` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157640 has offset 0).

The definition of A157640 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022167, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A157640.P2972503603417622255

`C(row(n), col(n))*A022167(C(row(n)+1, 2)+col(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157640

/-- `C(row(n), col(n))*A022167(C(row(n)+1, 2)+col(n))` -/
def P2972503603417622255.Spec : Prop :=
  ∀ n, P2972503603417622255.a n = A157640 n

theorem P2972503603417622255.correct : P2972503603417622255.Spec := by
  intro n
  simp only [A157640]

end A157640

/-! ## A157640.P13408591168006626172

`C(row(n), col(n))*A022167(n)`
-/

namespace A157640.P13408591168006626172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A022167 n

end

end A157640.P13408591168006626172

namespace A157640

/-- `C(row(n), col(n))*A022167(n)` -/
def P13408591168006626172.Spec : Prop :=
  ∀ n, P13408591168006626172.a n = A157640 n

end A157640

/-! ## A157640.P2388591640167711864

`A007318(n)*A022167(n)`
-/

namespace A157640.P2388591640167711864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A022167 n

end

end A157640.P2388591640167711864

namespace A157640

/-- `A007318(n)*A022167(n)` -/
def P2388591640167711864.Spec : Prop :=
  ∀ n, P2388591640167711864.a n = A157640 n

end A157640

/-! ## A157640.P10849164290247875604

`abs(A108086(n))*A022167(n)`
-/

namespace A157640.P10849164290247875604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 n| * A022167 n

end

end A157640.P10849164290247875604

namespace A157640

/-- `abs(A108086(n))*A022167(n)` -/
def P10849164290247875604.Spec : Prop :=
  ∀ n, P10849164290247875604.a n = A157640 n

end A157640

/-! ## A157640.P14057701202589232707

`abs(A117440(n))*A022167(n)`
-/

namespace A157640.P14057701202589232707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117440 n| * A022167 n

end

end A157640.P14057701202589232707

namespace A157640

/-- `abs(A117440(n))*A022167(n)` -/
def P14057701202589232707.Spec : Prop :=
  ∀ n, P14057701202589232707.a n = A157640 n

end A157640

/-! ## A157640.P2495143758993790327

`abs(A022167(n)*A130595(n))`
-/

namespace A157640.P2495143758993790327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A022167 n * A130595 n|

end

end A157640.P2495143758993790327

namespace A157640

/-- `abs(A022167(n)*A130595(n))` -/
def P2495143758993790327.Spec : Prop :=
  ∀ n, P2495143758993790327.a n = A157640 n

end A157640

/-! ## A157640.P6832233806629206756

`sqrt(A008459(n))*A022167(n)`
-/

namespace A157640.P6832233806629206756
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A022167 n : ℝ)

end

end A157640.P6832233806629206756

namespace A157640

/-- `sqrt(A008459(n))*A022167(n)` -/
def P6832233806629206756.Spec : Prop :=
  ∀ n, P6832233806629206756.a n = (A157640 n : ℝ)

end A157640

/-! ## A157640.P355154578604172216

`Δ[A102363(n)]*A022167(n)`
-/

namespace A157640.P355154578604172216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A022167 n

end

end A157640.P355154578604172216

namespace A157640

/-- `Δ[A102363(n)]*A022167(n)` -/
def P355154578604172216.Spec : Prop :=
  ∀ n, P355154578604172216.a n = A157640 n

end A157640

/-! ## A157640.P15525023476387238697

`(A014473(n)+1)*A022167(n)`
-/

namespace A157640.P15525023476387238697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A022167 n

end

end A157640.P15525023476387238697

namespace A157640

/-- `(A014473(n)+1)*A022167(n)` -/
def P15525023476387238697.Spec : Prop :=
  ∀ n, P15525023476387238697.a n = A157640 n

end A157640

/-! ## A157640.P13932912102048387816

`A022167(n)/2*A028326(n)`
-/

namespace A157640.P13932912102048387816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022167 n : ℚ) / 2 * (A028326 n : ℚ)

end

end A157640.P13932912102048387816

namespace A157640

/-- `A022167(n)/2*A028326(n)` -/
def P13932912102048387816.Spec : Prop :=
  ∀ n, P13932912102048387816.a n = (A157640 n : ℚ)

end A157640

/-! ## A157640.P9122878166060612304

`ceil(A134059(n)/3)*A022167(n)`
-/

namespace A157640.P9122878166060612304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉ * A022167 n

end

end A157640.P9122878166060612304

namespace A157640

/-- `ceil(A134059(n)/3)*A022167(n)` -/
def P9122878166060612304.Spec : Prop :=
  ∀ n, P9122878166060612304.a n = A157640 n

end A157640

/-! ## A157640.P12325524498139771942

`ceil(A134060(n)/3)*A022167(n)`
-/

namespace A157640.P12325524498139771942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134060 n : ℚ) / 3⌉ * A022167 n

end

end A157640.P12325524498139771942

namespace A157640

/-- `ceil(A134060(n)/3)*A022167(n)` -/
def P12325524498139771942.Spec : Prop :=
  ∀ n, P12325524498139771942.a n = A157640 n

end A157640

/-! ## A157640.P17377616003656502594

`A022167(n)*A178112(A185869(n+1))`
-/

namespace A157640.P17377616003656502594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n * A178112 (A185869 (n + 1)).toNat

end

end A157640.P17377616003656502594

namespace A157640

/-- `A022167(n)*A178112(A185869(n+1))` -/
def P17377616003656502594.Spec : Prop :=
  ∀ n, P17377616003656502594.a n = A157640 n

end A157640

/-! ## A157640.P14903792950393909035

`A134059(A028310(n))/3*A022167(n)`
-/

namespace A157640.P14903792950393909035
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134059 (A028310 n).toNat : ℚ) / 3 * (A022167 n : ℚ)

end

end A157640.P14903792950393909035

namespace A157640

/-- `A134059(A028310(n))/3*A022167(n)` -/
def P14903792950393909035.Spec : Prop :=
  ∀ n, P14903792950393909035.a n = (A157640 n : ℚ)

end A157640

/-! ## A157640.P11710087568993681384

`A022167(n)*A193554(lt[1, A193588(n)])`
-/

namespace A157640.P11710087568993681384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n * A193554 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A157640.P11710087568993681384

namespace A157640

/-- `A022167(n)*A193554(lt[1, A193588(n)])` -/
def P11710087568993681384.Spec : Prop :=
  ∀ n, P11710087568993681384.a n = A157640 n

end A157640

/-! ## A157640.P14671896793275290082

`(A285118(n)+A285116(n))*A022167(n)`
-/

namespace A157640.P14671896793275290082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A285118 n + A285116 n) * A022167 n

end

end A157640.P14671896793275290082

namespace A157640

/-- `(A285118(n)+A285116(n))*A022167(n)` -/
def P14671896793275290082.Spec : Prop :=
  ∀ n, P14671896793275290082.a n = A157640 n

end A157640

/-! ## A157640.P5584480609708156142

`A022167(n)*(A028276(n)-A028263(n))`
-/

namespace A157640.P5584480609708156142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 n * (A028276 n - A028263 n)

end

end A157640.P5584480609708156142

namespace A157640

/-- `A022167(n)*(A028276(n)-A028263(n))` -/
def P5584480609708156142.Spec : Prop :=
  ∀ n, P5584480609708156142.a n = A157640 n

end A157640

/-! ## A157640.P13753648767719990983

`A022167(n)/A022166(n)*A157638(n)`
-/

namespace A157640.P13753648767719990983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022167 n : ℚ) / (A022166 n : ℚ) * (A157638 n : ℚ)

end

end A157640.P13753648767719990983

namespace A157640

/-- `A022167(n)/A022166(n)*A157638(n)` -/
def P13753648767719990983.Spec : Prop :=
  ∀ n, P13753648767719990983.a n = (A157640 n : ℚ)

end A157640

/-! ## A157640.P7224513187508147901

`gcd(A124927(n), A124928(n))*A022167(n)`
-/

namespace A157640.P7224513187508147901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A124927 n) (A124928 n) : ℤ) * A022167 n

end

end A157640.P7224513187508147901

namespace A157640

/-- `gcd(A124927(n), A124928(n))*A022167(n)` -/
def P7224513187508147901.Spec : Prop :=
  ∀ n, P7224513187508147901.a n = A157640 n

end A157640

/-! ## A157640.P9016951120882883597

`C(A003056(n), A002260(n+1)-1)*A022167(n)`
-/

namespace A157640.P9016951120882883597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (A003056 n).toNat (A002260 (n + 1) - 1).toNat : ℤ) * A022167 n

end

end A157640.P9016951120882883597

namespace A157640

/-- `C(A003056(n), A002260(n+1)-1)*A022167(n)` -/
def P9016951120882883597.Spec : Prop :=
  ∀ n, P9016951120882883597.a n = A157640 n

end A157640

/-!
# A157641: Triangle of the elementwise product of binomial coefficients with q-binomial coefficients [n,k] for q = 4.

The programs for A157641, the canonical program `A157641.P740323439629606885` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157641 has offset 0).

The definition of A157641 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022168, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A157641.P740323439629606885

`C(row(n), col(n))*A022168(C(row(n)+1, 2)+col(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157641

/-- `C(row(n), col(n))*A022168(C(row(n)+1, 2)+col(n))` -/
def P740323439629606885.Spec : Prop :=
  ∀ n, P740323439629606885.a n = A157641 n

theorem P740323439629606885.correct : P740323439629606885.Spec := by
  intro n
  simp only [A157641]

end A157641

/-! ## A157641.P8542230453717028534

`C(row(n), col(n))*A022168(n)`
-/

namespace A157641.P8542230453717028534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A022168 n

end

end A157641.P8542230453717028534

namespace A157641

/-- `C(row(n), col(n))*A022168(n)` -/
def P8542230453717028534.Spec : Prop :=
  ∀ n, P8542230453717028534.a n = A157641 n

end A157641

/-! ## A157641.P13053851822100280389

`A007318(n)*A022168(n)`
-/

namespace A157641.P13053851822100280389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A022168 n

end

end A157641.P13053851822100280389

namespace A157641

/-- `A007318(n)*A022168(n)` -/
def P13053851822100280389.Spec : Prop :=
  ∀ n, P13053851822100280389.a n = A157641 n

end A157641

/-! ## A157641.P12304559533885223446

`abs(A022168(n)*A108086(n))`
-/

namespace A157641.P12304559533885223446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A022168 n * A108086 n|

end

end A157641.P12304559533885223446

namespace A157641

/-- `abs(A022168(n)*A108086(n))` -/
def P12304559533885223446.Spec : Prop :=
  ∀ n, P12304559533885223446.a n = A157641 n

end A157641

/-! ## A157641.P4911610032761274523

`abs(A117440(n))*A022168(n)`
-/

namespace A157641.P4911610032761274523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117440 n| * A022168 n

end

end A157641.P4911610032761274523

namespace A157641

/-- `abs(A117440(n))*A022168(n)` -/
def P4911610032761274523.Spec : Prop :=
  ∀ n, P4911610032761274523.a n = A157641 n

end A157641

/-! ## A157641.P7531072753362833814

`abs(A130595(n))*A022168(n)`
-/

namespace A157641.P7531072753362833814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n| * A022168 n

end

end A157641.P7531072753362833814

namespace A157641

/-- `abs(A130595(n))*A022168(n)` -/
def P7531072753362833814.Spec : Prop :=
  ∀ n, P7531072753362833814.a n = A157641 n

end A157641

/-! ## A157641.P6992445411630443637

`sqrt(A008459(n))*A022168(n)`
-/

namespace A157641.P6992445411630443637
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A022168 n : ℝ)

end

end A157641.P6992445411630443637

namespace A157641

/-- `sqrt(A008459(n))*A022168(n)` -/
def P6992445411630443637.Spec : Prop :=
  ∀ n, P6992445411630443637.a n = (A157641 n : ℝ)

end A157641

/-! ## A157641.P6499243415866680169

`Δ[A102363(n)]*A022168(n)`
-/

namespace A157641.P6499243415866680169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A022168 n

end

end A157641.P6499243415866680169

namespace A157641

/-- `Δ[A102363(n)]*A022168(n)` -/
def P6499243415866680169.Spec : Prop :=
  ∀ n, P6499243415866680169.a n = A157641 n

end A157641

/-! ## A157641.P4574908647737677810

`(A014473(n)+1)*A022168(n)`
-/

namespace A157641.P4574908647737677810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) * A022168 n

end

end A157641.P4574908647737677810

namespace A157641

/-- `(A014473(n)+1)*A022168(n)` -/
def P4574908647737677810.Spec : Prop :=
  ∀ n, P4574908647737677810.a n = A157641 n

end A157641

/-! ## A157641.P6979350364925307848

`A022168(n)/2*A028326(n)`
-/

namespace A157641.P6979350364925307848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022168 n : ℚ) / 2 * (A028326 n : ℚ)

end

end A157641.P6979350364925307848

namespace A157641

/-- `A022168(n)/2*A028326(n)` -/
def P6979350364925307848.Spec : Prop :=
  ∀ n, P6979350364925307848.a n = (A157641 n : ℚ)

end A157641

/-! ## A157641.P3862875373435276596

`A022168(n)*A097805(A014132(n+1))`
-/

namespace A157641.P3862875373435276596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 n * A097805 (A014132 (n + 1)).toNat

end

end A157641.P3862875373435276596

namespace A157641

/-- `A022168(n)*A097805(A014132(n+1))` -/
def P3862875373435276596.Spec : Prop :=
  ∀ n, P3862875373435276596.a n = A157641 n

end A157641

/-! ## A157641.P130877695933451870

`A022168(n)/A022166(n)*A157638(n)`
-/

namespace A157641.P130877695933451870
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022168 n : ℚ) / (A022166 n : ℚ) * (A157638 n : ℚ)

end

end A157641.P130877695933451870

namespace A157641

/-- `A022168(n)/A022166(n)*A157638(n)` -/
def P130877695933451870.Spec : Prop :=
  ∀ n, P130877695933451870.a n = (A157641 n : ℚ)

end A157641

/-! ## A157641.P15706938253515788182

`A022168(n)/A022167(n)*A157640(n)`
-/

namespace A157641.P15706938253515788182
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022168 n : ℚ) / (A022167 n : ℚ) * (A157640 n : ℚ)

end

end A157641.P15706938253515788182

namespace A157641

/-- `A022168(n)/A022167(n)*A157640(n)` -/
def P15706938253515788182.Spec : Prop :=
  ∀ n, P15706938253515788182.a n = (A157641 n : ℚ)

end A157641

/-! ## A157641.P6658917199549717258

`A004525(A028326(n))*A022168(n)`
-/

namespace A157641.P6658917199549717258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A028326 n).toNat * A022168 n

end

end A157641.P6658917199549717258

namespace A157641

/-- `A004525(A028326(n))*A022168(n)` -/
def P6658917199549717258.Spec : Prop :=
  ∀ n, P6658917199549717258.a n = A157641 n

end A157641

/-! ## A157641.P7281635216576618225

`A022168(n)*A032742(A134058(n))`
-/

namespace A157641.P7281635216576618225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 n * A032742 (A134058 n).toNat

end

end A157641.P7281635216576618225

namespace A157641

/-- `A022168(n)*A032742(A134058(n))` -/
def P7281635216576618225.Spec : Prop :=
  ∀ n, P7281635216576618225.a n = A157641 n

end A157641

/-!
# A157644: Indices of 3's in A090822.

The programs for A157644, there is no canonical definition to state claims against.
-/

/-! ## A157644.P1185309078513511755

`A157763(n)+a(n-1)` with `a(0)=9`
-/

namespace A157644.P1185309078513511755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  A157763 n + a (n - 1)

end

end A157644.P1185309078513511755

/-! ## A157644.P14509110760356306526

`∑[A157763(A028310(n))]`
-/

namespace A157644.P14509110760356306526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P14509110760356306526

/-! ## A157644.P7295942000310540964

`∑[A157763(A000007(n)+n)]`
-/

namespace A157644.P7295942000310540964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P7295942000310540964

/-! ## A157644.P11805203062080197990

`∑[A157763(A004277(n)-n)]`
-/

namespace A157644.P11805203062080197990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A004277 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P11805203062080197990

/-! ## A157644.P5353602445626388860

`∑[A157763(A008458(n)-5*n)]`
-/

namespace A157644.P5353602445626388860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A008458 n - (5 * n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P5353602445626388860

/-! ## A157644.P11053885200359406163

`∑[A157763(A008619(A004273(n)))]`
-/

namespace A157644.P11053885200359406163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A008619 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P11053885200359406163

/-! ## A157644.P13846708494160175152

`∑[A157763(A065033(2*n))]`
-/

namespace A157644.P13846708494160175152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A065033 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P13846708494160175152

/-! ## A157644.P15619890238477191157

`∑[A157763(A123108(2*n))]`
-/

namespace A157644.P15619890238477191157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A123108 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P15619890238477191157

/-! ## A157644.P5315906063625054941

`∑[A157763(A101279(2*n+1))]`
-/

namespace A157644.P5315906063625054941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A101279 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P5315906063625054941

/-! ## A157644.P6854422428567466937

`eq[3, A090822(n+1)]+1`
-/

namespace A157644.P6854422428567466937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090822 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A157644.P6854422428567466937

/-! ## A157644.P7962363160908368808

`eq[2, A000005(a(A090822(n)))]` with `a(0)=1, a(1)=8`
-/

namespace A157644.P7962363160908368808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n f2 =>
  A000005 (f2 (A090822 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157644.P7962363160908368808

/-! ## A157644.P4752183861324652767

`A065475(eq[3, A090822(n+1)])`
-/

namespace A157644.P4752183861324652767
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090822 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A157644.P4752183861324652767

/-! ## A157644.P747619858781821088

`eq[3, A090822(A233583(n+1))]`
-/

namespace A157644.P747619858781821088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090822 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157644.P747619858781821088

/-! ## A157644.P17778246082206261112

`∑[A157763(A134478(∑[n]))]`
-/

namespace A157644.P17778246082206261112
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A134478 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P17778246082206261112

/-! ## A157644.P17892452516942501151

`∑[A157763(A193739(∑[n]))]`
-/

namespace A157644.P17892452516942501151
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A193739 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P17892452516942501151

/-! ## A157644.P13387687064764729390

`∑[A157763(A003056(A000124(n)))]`
-/

namespace A157644.P13387687064764729390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A003056 (A000124 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P13387687064764729390

/-! ## A157644.P17554031572961388885

`∑[A157763(A137734(n²))]`
-/

namespace A157644.P17554031572961388885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A137734 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157644.P17554031572961388885

/-!
# A157645: A157644(n+39)-A157644(n).

The programs for A157645, there is no canonical definition to state claims against.
-/

/-! ## A157645.P397663880849652603

`A157644(n+40)-A157644(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A157645.P397663880849652603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157644 (n + 40) - A157644 (n + 1)

end

end A157645.P397663880849652603

/-! ## A157645.P13402770290528960842

`A157644(n+39+1)-A157644(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A157645.P13402770290528960842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157644 (n + 39 + 1) - A157644 (n + 1)

end

end A157645.P13402770290528960842

/-!
# A157646: Positive numbers y such that y^2 is of the form x^2 + (x+31)^2 with integer x.

The programs for A157646, the canonical program `A157646.P18116660838460927538` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157646 has offset 1).

The definition of A157646 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157646.P18116660838460927538

`6*a(n-3)-a(n-6)` with `a(0)=25, a(1)=31, a(2)=41, a(3)=109, a(4)=155, a(5)=221`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157646

/-- `6*a(n-3)-a(n-6)` -/
def P18116660838460927538.Spec : Prop :=
  ∀ n, P18116660838460927538.a n = A157646 (n + 1)

theorem P18116660838460927538.correct : P18116660838460927538.Spec := by
  intro n
  simp only [A157646, Nat.add_sub_cancel]

end A157646

/-! ## A157646.P4808211527893071415

`ogf((25+31x+41x^2-41x^3-31x^4-25x^5)/(1-6x^3+x^6))`
-/

namespace A157646.P4808211527893071415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [25, 31, 41, -41, -31, -25] [1, 0, 0, -6, 0, 0, 1] n

end

end A157646.P4808211527893071415

namespace A157646

/-- `ogf((25+31x+41x^2-41x^3-31x^4-25x^5)/(1-6x^3+x^6))` -/
def P4808211527893071415.Spec : Prop :=
  ∀ n, P4808211527893071415.a n = A157646 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4808211527893071415.correct : P4808211527893071415.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157646, Nat.add_sub_cancel, A157646.P4808211527893071415.a, A157646.P18116660838460927538.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A157646

/-! ## A157646.P10023949662454828258

`A159750(n+1)-A160055(n+1)%A160041(n+1)`
-/

namespace A157646.P10023949662454828258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159750 (n + 1) - Int.tmod (A160055 (n + 1)) (A160041 (n + 1))

end

end A157646.P10023949662454828258

namespace A157646

/-- `A159750(n+1)-A160055(n+1)%A160041(n+1)` -/
def P10023949662454828258.Spec : Prop :=
  ∀ n, P10023949662454828258.a n = A157646 (n + 1)

end A157646

/-! ## A157646.P9774580901401839772

`A160041(n+1)+A159750(n+1)-A160055(n+1)`
-/

namespace A157646.P9774580901401839772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160041 (n + 1) + A159750 (n + 1) - A160055 (n + 1)

end

end A157646.P9774580901401839772

namespace A157646

/-- `A160041(n+1)+A159750(n+1)-A160055(n+1)` -/
def P9774580901401839772.Spec : Prop :=
  ∀ n, P9774580901401839772.a n = A157646 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9774580901401839772.correct : P9774580901401839772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157646] [A157646.P9774580901401839772.a, A157646.P18116660838460927538.a] [A159750, A159750.P9727173333098446830.a, A160041, A160041.P14756072548959804615.a, A160055, A160055.P13294592917540011257.a]

end A157646

/-! ## A157646.P1726391448122260624

`A159809(n+1)+A159641(n+1)-A159896(n+1)`
-/

namespace A157646.P1726391448122260624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159809 (n + 1) + A159641 (n + 1) - A159896 (n + 1)

end

end A157646.P1726391448122260624

namespace A157646

/-- `A159809(n+1)+A159641(n+1)-A159896(n+1)` -/
def P1726391448122260624.Spec : Prop :=
  ∀ n, P1726391448122260624.a n = A157646 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1726391448122260624.correct : P1726391448122260624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157646] [A157646.P1726391448122260624.a, A157646.P18116660838460927538.a] [A159641, A159641.P14034088314337677657.a, A159809, A159809.P382331004779571588.a, A159896, A159896.P9667497785749430751.a]

end A157646

/-!
# A157650: Number of minimum geometric construction etches with compass of fixed opening and straightedge to find the centroid of n points.

The programs for A157650, there is no canonical definition to state claims against.
-/

/-! ## A157650.P16493239509508971063

`A316324(n+1)-A319443(A174503(n))`
-/

namespace A157650.P16493239509508971063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316324 (n + 1) - A319443 (A174503 n).toNat

end

end A157650.P16493239509508971063

/-! ## A157650.P12715524094801244642

`A000120(A027742(n+1))+4*n-A001221(A047363(n+2))`
-/

namespace A157650.P12715524094801244642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A027742 (n + 1)).toNat + (4 * n : ℤ) - A001221 (A047363 (n + 2)).toNat

end

end A157650.P12715524094801244642

/-!
# A157651: a(n) = 100*n^2 - 49*n + 6.

The programs for A157651, the canonical program `A157651.P17894242889737785624` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157651 has offset 1).

The definition of A157651 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `100*(n+1)²-49*(n+1)+6` (program `A157651.P17894242889737785624`, by `A157651.P17894242889737785624.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157651.P14143318151772091011

`ogf((57+137x+6x^2)/(1-3x+3x^2-x^3))`
-/

namespace A157651.P14143318151772091011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [57, 137, 6] [1, -3, 3, -1] n

end

end A157651.P14143318151772091011

namespace A157651

/-- `ogf((57+137x+6x^2)/(1-3x+3x^2-x^3))` -/
def P14143318151772091011.Spec : Prop :=
  ∀ n, P14143318151772091011.a n = A157651 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14143318151772091011.correct : P14143318151772091011.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157651, Nat.add_sub_cancel, A157651.P14143318151772091011.a, A157651.P17894242889737785624.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157651

/-! ## A157651.P17894242889737785624

`100*(n+1)²-49*(n+1)+6`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157651

/-- `100*(n+1)²-49*(n+1)+6` -/
def P17894242889737785624.Spec : Prop :=
  ∀ n, P17894242889737785624.a n = A157651 (n + 1)

theorem P17894242889737785624.correct : P17894242889737785624.Spec := by
  intro n
  simp only [A157651, Nat.add_sub_cancel]

end A157651

/-! ## A157651.P1733031852348138624

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=57, a(1)=308, a(2)=759`
-/

namespace A157651.P1733031852348138624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [57, 308, 759] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A157651.P1733031852348138624

namespace A157651

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P1733031852348138624.Spec : Prop :=
  ∀ n, P1733031852348138624.a n = A157651 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P1733031852348138624.correct : P1733031852348138624.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A157651, Nat.add_sub_cancel, A157651.P1733031852348138624.a, A157651.P17894242889737785624.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A157651, Nat.add_sub_cancel, A157651.P1733031852348138624.a, A157651.P17894242889737785624.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A157651

/-! ## A157651.P17948198273018289398

`(4*n+3)*(5*A016897(n)-1)`
-/

namespace A157651.P17948198273018289398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 3 : ℤ) * (5 * A016897 n - 1)

end

end A157651.P17948198273018289398

namespace A157651

/-- `(4*n+3)*(5*A016897(n)-1)` -/
def P17948198273018289398.Spec : Prop :=
  ∀ n, P17948198273018289398.a n = A157651 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17948198273018289398.correct : P17948198273018289398.Spec := by
  intro n
  simp only [A157651, Nat.add_sub_cancel, A157651.P17948198273018289398.a, A157651.P17894242889737785624.a, A016897, A016897.P9287350145607759688.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157651

/-! ## A157651.P3334081206396886703

`(5*A016873(n)+9)*A004767(n)`
-/

namespace A157651.P3334081206396886703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * A016873 n + 9) * A004767 n

end

end A157651.P3334081206396886703

namespace A157651

/-- `(5*A016873(n)+9)*A004767(n)` -/
def P3334081206396886703.Spec : Prop :=
  ∀ n, P3334081206396886703.a n = A157651 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3334081206396886703.correct : P3334081206396886703.Spec := by
  intro n
  simp only [A157651, Nat.add_sub_cancel, A157651.P3334081206396886703.a, A157651.P17894242889737785624.a, A004767, A004767.P13352534504447192883.a, A016873, A016873.P366335242068170250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157651

/-! ## A157651.P6006133412889786493

`(A156619(2*(n+1))+1)*(4*n+3)`
-/

namespace A157651.P6006133412889786493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A156619 (2 * (n + 1)) + 1) * (4 * n + 3 : ℤ)

end

end A157651.P6006133412889786493

namespace A157651

/-- `(A156619(2*(n+1))+1)*(4*n+3)` -/
def P6006133412889786493.Spec : Prop :=
  ∀ n, P6006133412889786493.a n = A157651 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6006133412889786493.correct : P6006133412889786493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157651] [A157651.P6006133412889786493.a, A157651.P17894242889737785624.a] [A156619, A156619.P16791312320456282629.a]

end A157651

/-! ## A157651.P12877210398477145239

`(A017605(2*n+1)+n)*(4*n+3)`
-/

namespace A157651.P12877210398477145239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A017605 (2 * n + 1) + (n : ℤ)) * (4 * n + 3 : ℤ)

end

end A157651.P12877210398477145239

namespace A157651

/-- `(A017605(2*n+1)+n)*(4*n+3)` -/
def P12877210398477145239.Spec : Prop :=
  ∀ n, P12877210398477145239.a n = A157651 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12877210398477145239.correct : P12877210398477145239.Spec := by
  intro n
  simp only [A157651, Nat.add_sub_cancel, A157651.P12877210398477145239.a, A157651.P17894242889737785624.a, A017605, A017605.P12903970419572684084.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157651

/-! ## A157651.P12331871931736546936

`(Δ[A000567(Δ[n²])]+n-1)*A004767(n)`
-/

namespace A157651.P12331871931736546936
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000567 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + ((n : ℤ) - 1)) * A004767 n

end

end A157651.P12331871931736546936

namespace A157651

/-- `(Δ[A000567(Δ[n²])]+n-1)*A004767(n)` -/
def P12331871931736546936.Spec : Prop :=
  ∀ n, P12331871931736546936.a n = A157651 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12331871931736546936.correct : P12331871931736546936.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157651] [A157651.P12331871931736546936.f2, A157651.P12331871931736546936.f1, A157651.P12331871931736546936.a, A157651.P17894242889737785624.a] [A000567, A000567.P17850767079432249295.a, A004767, A004767.P13352534504447192883.a]

end A157651

/-! ## A157651.P5498684436533054450

`A004767(n)*A016897(A016885(n))`
-/

namespace A157651.P5498684436533054450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n * A016897 (A016885 n).toNat

end

end A157651.P5498684436533054450

namespace A157651

/-- `A004767(n)*A016897(A016885(n))` -/
def P5498684436533054450.Spec : Prop :=
  ∀ n, P5498684436533054450.a n = A157651 (n + 1)

end A157651

/-! ## A157651.P7599570294577834426

`A004767(n)*A016897(A016897(n)-1)`
-/

namespace A157651.P7599570294577834426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n * A016897 (A016897 n - 1).toNat

end

end A157651.P7599570294577834426

namespace A157651

/-- `A004767(n)*A016897(A016897(n)-1)` -/
def P7599570294577834426.Spec : Prop :=
  ∀ n, P7599570294577834426.a n = A157651 (n + 1)

end A157651

/-! ## A157651.P10447897829888046391

`A004767(n)*A016897(A004767(n)+n)`
-/

namespace A157651.P10447897829888046391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n * A016897 (A004767 n + (n : ℤ)).toNat

end

end A157651.P10447897829888046391

namespace A157651

/-- `A004767(n)*A016897(A004767(n)+n)` -/
def P10447897829888046391.Spec : Prop :=
  ∀ n, P10447897829888046391.a n = A157651 (n + 1)

end A157651

/-!
# A157652: a(n) = 40*(200*n - 49).

The programs for A157652, the canonical program `A157652.P14864896554851956942` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157652 has offset 1).

The definition of A157652 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `40*(200*(n+1)-49)` (program `A157652.P14864896554851956942`, by `A157652.P14864896554851956942.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157652.P14864896554851956942

`40*(200*(n+1)-49)`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157652

/-- `40*(200*(n+1)-49)` -/
def P14864896554851956942.Spec : Prop :=
  ∀ n, P14864896554851956942.a n = A157652 (n + 1)

theorem P14864896554851956942.correct : P14864896554851956942.Spec := by
  intro n
  simp only [A157652, Nat.add_sub_cancel]

end A157652

/-!
# A157653: a(n) = 80000*n^2 - 39200*n + 4801.

The programs for A157653, the canonical program `A157653.P9609645503293129867` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157653 has offset 1).

The definition of A157653 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157653.P9609645503293129867

`round(sqrt(A157651(n+1))*A157652(n+1))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157653

/-- `round(sqrt(A157651(n+1))*A157652(n+1))` -/
def P9609645503293129867.Spec : Prop :=
  ∀ n, P9609645503293129867.a n = A157653 (n + 1)

theorem P9609645503293129867.correct : P9609645503293129867.Spec := by
  intro n
  simp only [A157653, Nat.add_sub_cancel]

end A157653

/-! ## A157653.P11745336951356810653

`A157511(4*n+3)`
-/

namespace A157653.P11745336951356810653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157511 (4 * n + 3)

end

end A157653.P11745336951356810653

namespace A157653

/-- `A157511(4*n+3)` -/
def P11745336951356810653.Spec : Prop :=
  ∀ n, P11745336951356810653.a n = A157653 (n + 1)

end A157653

/-! ## A157653.P12100612491938282549

`record[A157511(A059029(n+1))]`
-/

namespace A157653.P12100612491938282549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157511 (A059029 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157653.P12100612491938282549

namespace A157653

/-- `record[A157511(A059029(n+1))]` -/
def P12100612491938282549.Spec : Prop :=
  ∀ n, P12100612491938282549.a n = A157653 (n + 1)

end A157653

/-! ## A157653.P11545845791051670406

`A154375(8*n+6)`
-/

namespace A157653.P11545845791051670406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154375 (8 * n + 6)

end

end A157653.P11545845791051670406

namespace A157653

/-- `A154375(8*n+6)` -/
def P11545845791051670406.Spec : Prop :=
  ∀ n, P11545845791051670406.a n = A157653 (n + 1)

end A157653

/-! ## A157653.P3264694480511366759

`A157331(5*5*(n+1)-6)`
-/

namespace A157653.P3264694480511366759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157331 (5 * (5 * (n + 1)) - 6)

end

end A157653.P3264694480511366759

namespace A157653

/-- `A157331(5*5*(n+1)-6)` -/
def P3264694480511366759.Spec : Prop :=
  ∀ n, P3264694480511366759.a n = A157653 (n + 1)

end A157653

/-! ## A157653.P10753417262765256628

`∩[A154375(n+1), A157331(n+1)]`
-/

namespace A157653.P10753417262765256628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157331 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157653.P10753417262765256628

namespace A157653

/-- `∩[A154375(n+1), A157331(n+1)]` -/
def P10753417262765256628.Spec : Prop :=
  ∀ n, (P10753417262765256628.a n : ℤ) = A157653 (n + 1)

end A157653

/-! ## A157653.P2210371526631706498

`∩[A154375(n+1), A157436(n+1)]`
-/

namespace A157653.P2210371526631706498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157436 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157653.P2210371526631706498

namespace A157653

/-- `∩[A154375(n+1), A157436(n+1)]` -/
def P2210371526631706498.Spec : Prop :=
  ∀ n, (P2210371526631706498.a n : ℤ) = A157653 (n + 1)

end A157653

/-! ## A157653.P17435960274154536528

`∩[A157331(n+1), A157511(n+1)]`
-/

namespace A157653.P17435960274154536528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157331 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157653.P17435960274154536528

namespace A157653

/-- `∩[A157331(n+1), A157511(n+1)]` -/
def P17435960274154536528.Spec : Prop :=
  ∀ n, (P17435960274154536528.a n : ℤ) = A157653 (n + 1)

end A157653

/-! ## A157653.P15564938313914912057

`∩[A157436(n+1), A157511(n+1)]`
-/

namespace A157653.P15564938313914912057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157653.P15564938313914912057

namespace A157653

/-- `∩[A157436(n+1), A157511(n+1)]` -/
def P15564938313914912057.Spec : Prop :=
  ∀ n, (P15564938313914912057.a n : ℤ) = A157653 (n + 1)

end A157653

/-!
# A157654: Triangle T(n, k, m) = 1 if k = 0 or k = n, otherwise m*abs( (n-k)^(m-1) - k^(m-1) ), with m = 2, read by rows.

The programs for A157654, the canonical program `A157654.P18153573598594551310` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157654 has offset 0).

The definition of A157654 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157654.P18153573598594551310

`gcd(2*A049581(n), A103452(n))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157654

/-- `gcd(2*A049581(n), A103452(n))` -/
def P18153573598594551310.Spec : Prop :=
  ∀ n, (P18153573598594551310.a n : ℤ) = A157654 n

theorem P18153573598594551310.correct : P18153573598594551310.Spec := by
  intro n
  simp only [A157654]

end A157654

/-! ## A157654.P17931521293463825059

`gcd(2*A114327(n), Δ[A073424(n)])`
-/

namespace A157654.P17931521293463825059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A114327 n) (f1 (n + 1) - f1 n)

end

end A157654.P17931521293463825059

namespace A157654

/-- `gcd(2*A114327(n), Δ[A073424(n)])` -/
def P17931521293463825059.Spec : Prop :=
  ∀ n, (P17931521293463825059.a n : ℤ) = A157654 n

end A157654

/-! ## A157654.P4114463522030518343

`gcd(A005843(A049581(n)), A103452(n))`
-/

namespace A157654.P4114463522030518343
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005843 (A049581 n).toNat) (A103452 n)

end

end A157654.P4114463522030518343

namespace A157654

/-- `gcd(A005843(A049581(n)), A103452(n))` -/
def P4114463522030518343.Spec : Prop :=
  ∀ n, (P4114463522030518343.a n : ℤ) = A157654 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4114463522030518343.correct : P4114463522030518343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157654] [A157654.P4114463522030518343.a, A157654.P18153573598594551310.a] [A005843, A005843.P3167286115683555970.a, A049581, A049581.P10108526043471454015.a, A103452, A103452.P3230523001495895955.f1, A103452.P3230523001495895955.a]

end A157654

/-! ## A157654.P11946821869874874230

`∏{p}[A144464(n), #*A049581(n)]`
-/

namespace A157654.P11946821869874874230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (p : ℤ) * A049581 n

end

end A157654.P11946821869874874230

namespace A157654

/-- `∏{p}[A144464(n), #*A049581(n)]` -/
def P11946821869874874230.Spec : Prop :=
  ∀ n, P11946821869874874230.a n = A157654 n

end A157654

/-! ## A157654.P12134836113817159831

`and(A005268(A295205(n+1)), A295205(n+1))`
-/

namespace A157654.P12134836113817159831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005268 (A295205 (n + 1)).toNat) (A295205 (n + 1))

end

end A157654.P12134836113817159831

namespace A157654

/-- `and(A005268(A295205(n+1)), A295205(n+1))` -/
def P12134836113817159831.Spec : Prop :=
  ∀ n, P12134836113817159831.a n = A157654 n

end A157654

/-!
# A157657: a(1) = 1, a(n) = -mu(n) for n >= 2.

The programs for A157657, the canonical program `A157657.P1538413047181948395` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157657 has offset 1).

The definition of A157657 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157657.P8755911063319535225

`1-(∏{e}[1+n, -floor(1/#)]+1)%(n+1)`
-/

namespace A157657.P8755911063319535225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod (∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋) + 1) (n + 1 : ℤ)

end

end A157657.P8755911063319535225

namespace A157657

/-- `1-(∏{e}[1+n, -floor(1/#)]+1)%(n+1)` -/
def P8755911063319535225.Spec : Prop :=
  ∀ n, P8755911063319535225.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P1401504569386634142

`round(-(∏{p}[n+1, -#]/(n+3)))%(a(n-1)+4)` with `a(0)=1`
-/

namespace A157657.P1401504569386634142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (SequenceMachineLib.roundAway (-(((∏ p ∈ Nat.primeFactors (f1 n), (-(p : ℤ)) : ℤ) : ℚ) / (n + 3 : ℚ)))) (a (n - 1) + 4)

end

end A157657.P1401504569386634142

namespace A157657

/-- `round(-(∏{p}[n+1, -#]/(n+3)))%(a(n-1)+4)` -/
def P1401504569386634142.Spec : Prop :=
  ∀ n, P1401504569386634142.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P5455080080013879814

`(2-A326415(1+n))%2`
-/

namespace A157657.P5455080080013879814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 - A326415 (1 + n)) 2

end

end A157657.P5455080080013879814

namespace A157657

/-- `(2-A326415(1+n))%2` -/
def P5455080080013879814.Spec : Prop :=
  ∀ n, P5455080080013879814.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P13308016442642729816

`(2-A346234(n+1))%2`
-/

namespace A157657.P13308016442642729816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 - A346234 (n + 1)) 2

end

end A157657.P13308016442642729816

namespace A157657

/-- `(2-A346234(n+1))%2` -/
def P13308016442642729816.Spec : Prop :=
  ∀ n, P13308016442642729816.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P18166171140491339691

`(2-A346254(n+1))%2`
-/

namespace A157657.P18166171140491339691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 - A346254 (n + 1)) 2

end

end A157657.P18166171140491339691

namespace A157657

/-- `(2-A346254(n+1))%2` -/
def P18166171140491339691.Spec : Prop :=
  ∀ n, P18166171140491339691.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P44864459150271351

`-A008683(abs(1-n)+2)`
-/

namespace A157657.P44864459150271351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A008683 (|1 - (n : ℤ)| + 2).toNat

end

end A157657.P44864459150271351

namespace A157657

/-- `-A008683(abs(1-n)+2)` -/
def P44864459150271351.Spec : Prop :=
  ∀ n, P44864459150271351.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P9026642098342771003

`a(n-1)-A127440(n)` with `a(0)=1, a(1)=1`
-/

namespace A157657.P9026642098342771003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) - A127440 n

end

end A157657.P9026642098342771003

namespace A157657

/-- `a(n-1)-A127440(n)` -/
def P9026642098342771003.Spec : Prop :=
  ∀ n, P9026642098342771003.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P15285279968901404374

`abs(A008683(n+1)-n)-n`
-/

namespace A157657.P15285279968901404374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008683 (n + 1) - (n : ℤ)| - (n : ℤ)

end

end A157657.P15285279968901404374

namespace A157657

/-- `abs(A008683(n+1)-n)-n` -/
def P15285279968901404374.Spec : Prop :=
  ∀ n, P15285279968901404374.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P8387670554020655747

`Δ[a(n-1)-A008683(n)]` with `a(0)=0, a(1)=1`
-/

namespace A157657.P8387670554020655747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) - A008683 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157657.P8387670554020655747

namespace A157657

/-- `Δ[a(n-1)-A008683(n)]` -/
def P8387670554020655747.Spec : Prop :=
  ∀ n, P8387670554020655747.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P16591055047732968596

`A070747(A074823(n+1))`
-/

namespace A157657.P16591055047732968596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070747 (A074823 (n + 1)).toNat

end

end A157657.P16591055047732968596

namespace A157657

/-- `A070747(A074823(n+1))` -/
def P16591055047732968596.Spec : Prop :=
  ∀ n, P16591055047732968596.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P1538413047181948395

`A157658(n+1)+A000007(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157657

/-- `A157658(n+1)+A000007(n)` -/
def P1538413047181948395.Spec : Prop :=
  ∀ n, P1538413047181948395.a n = A157657 (n + 1)

theorem P1538413047181948395.correct : P1538413047181948395.Spec := by
  intro n
  simp only [A157657, Nat.add_sub_cancel]

end A157657

/-! ## A157657.P5228900176029270353

`A000038(n)-A008683(n+1)`
-/

namespace A157657.P5228900176029270353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n - A008683 (n + 1)

end

end A157657.P5228900176029270353

namespace A157657

/-- `A000038(n)-A008683(n+1)` -/
def P5228900176029270353.Spec : Prop :=
  ∀ n, P5228900176029270353.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P17065549614819032265

`A157658(2-A057427(n)+n)`
-/

namespace A157657.P17065549614819032265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157658 (2 - A057427 n + (n : ℤ)).toNat

end

end A157657.P17065549614819032265

namespace A157657

/-- `A157658(2-A057427(n)+n)` -/
def P17065549614819032265.Spec : Prop :=
  ∀ n, P17065549614819032265.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P5055531215730691794

`A008683(n+1)*A153881(n+1)`
-/

namespace A157657.P5055531215730691794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A153881 (n + 1)

end

end A157657.P5055531215730691794

namespace A157657

/-- `A008683(n+1)*A153881(n+1)` -/
def P5055531215730691794.Spec : Prop :=
  ∀ n, P5055531215730691794.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P14548404551866890169

`A008683(n+1)*A376139(n+1)`
-/

namespace A157657.P14548404551866890169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A376139 (n + 1)

end

end A157657.P14548404551866890169

namespace A157657

/-- `A008683(n+1)*A376139(n+1)` -/
def P14548404551866890169.Spec : Prop :=
  ∀ n, P14548404551866890169.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P11320706989775521484

`A008683((n+1)/A126773(n+1))`
-/

namespace A157657.P11320706989775521484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A126773 (n + 1) : ℚ))).toNat

end

end A157657.P11320706989775521484

namespace A157657

/-- `A008683((n+1)/A126773(n+1))` -/
def P11320706989775521484.Spec : Prop :=
  ∀ n, P11320706989775521484.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P1262887774477183619

`2*A000007(n)-A008683(n+1)`
-/

namespace A157657.P1262887774477183619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000007 n - A008683 (n + 1)

end

end A157657.P1262887774477183619

namespace A157657

/-- `2*A000007(n)-A008683(n+1)` -/
def P1262887774477183619.Spec : Prop :=
  ∀ n, P1262887774477183619.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P3708883546730545167

`C(2, A001844(n))-A008683(n+1)`
-/

namespace A157657.P3708883546730545167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (A001844 n).toNat : ℤ) - A008683 (n + 1)

end

end A157657.P3708883546730545167

namespace A157657

/-- `C(2, A001844(n))-A008683(n+1)` -/
def P3708883546730545167.Spec : Prop :=
  ∀ n, P3708883546730545167.a n = A157657 (n + 1)

end A157657

/-! ## A157657.P10808266611537591134

`(-A008683(n+1))^A000040(n+1)`
-/

namespace A157657.P10808266611537591134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-A008683 (n + 1) : ℚ) ^ (A000040 (n + 1) : ℤ)

end

end A157657.P10808266611537591134

namespace A157657

/-- `(-A008683(n+1))^A000040(n+1)` -/
def P10808266611537591134.Spec : Prop :=
  ∀ n, P10808266611537591134.a n = (A157657 (n + 1) : ℚ)

end A157657

/-! ## A157657.P16745052975323893329

`A270562(2*n+1)-A008683(n+1)`
-/

namespace A157657.P16745052975323893329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270562 (2 * n + 1) - A008683 (n + 1)

end

end A157657.P16745052975323893329

namespace A157657

/-- `A270562(2*n+1)-A008683(n+1)` -/
def P16745052975323893329.Spec : Prop :=
  ∀ n, P16745052975323893329.a n = A157657 (n + 1)

end A157657

/-!
# A157658: a(1) = 0, a(n) = -mu(n) for n >= 2.

The programs for A157658, the canonical program `A157658.P9261385800012601708` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157658 has offset 1).

The definition of A157658 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157658.P9261385800012601708

`round(-(∏{p}[n+1, -#]/(n+3)))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157658

/-- `round(-(∏{p}[n+1, -#]/(n+3)))` -/
def P9261385800012601708.Spec : Prop :=
  ∀ n, P9261385800012601708.a n = A157658 (n + 1)

theorem P9261385800012601708.correct : P9261385800012601708.Spec := by
  intro n
  simp only [A157658, Nat.add_sub_cancel]

end A157658

/-! ## A157658.P268429289605322110

`C(2, n+2)-∏{e}[n+1, -#!]%2`
-/

namespace A157658.P268429289605322110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 2) : ℤ) - Int.tmod (∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorial (Nat.factorization (f1 n) p) : ℤ))) 2

end

end A157658.P268429289605322110

namespace A157658

/-- `C(2, n+2)-∏{e}[n+1, -#!]%2` -/
def P268429289605322110.Spec : Prop :=
  ∀ n, P268429289605322110.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P4753481003195988792

`-(round(1/∏{e}[n+1, -#²])%(n+1))`
-/

namespace A157658.P4753481003195988792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.tmod (SequenceMachineLib.roundAway (1 / ((∏ p ∈ Nat.primeFactors (f1 n), (-(Nat.factorization (f1 n) p ^ 2 : ℤ)) : ℤ) : ℚ))) (n + 1 : ℤ)

end

end A157658.P4753481003195988792

namespace A157658

/-- `-(round(1/∏{e}[n+1, -#²])%(n+1))` -/
def P4753481003195988792.Spec : Prop :=
  ∀ n, P4753481003195988792.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P7937268826652576355

`-(round(∏{e}[n+1, -#^-2])%(n+1))`
-/

namespace A157658.P7937268826652576355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.tmod (SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (-((Nat.factorization (f1 n) p : ℚ) ^ (-2 : ℤ))))) (n + 1 : ℤ)

end

end A157658.P7937268826652576355

namespace A157658

/-- `-(round(∏{e}[n+1, -#^-2])%(n+1))` -/
def P7937268826652576355.Spec : Prop :=
  ∀ n, P7937268826652576355.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P4543911800040012559

`floor(2/(n+1))!-(∏{e}[n+1, -floor(1/#)]+1)`
-/

namespace A157658.P4543911800040012559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial ⌊2 / (n + 1 : ℚ)⌋.toNat : ℤ) - (∏ p ∈ Nat.primeFactors (f1 n), (-⌊1 / (Nat.factorization (f1 n) p : ℚ)⌋) + 1)

end

end A157658.P4543911800040012559

namespace A157658

/-- `floor(2/(n+1))!-(∏{e}[n+1, -floor(1/#)]+1)` -/
def P4543911800040012559.Spec : Prop :=
  ∀ n, P4543911800040012559.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P7708422479202512521

`min(A157657(n+1), n)`
-/

namespace A157658.P7708422479202512521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A157657 (n + 1)) (n : ℤ)

end

end A157658.P7708422479202512521

namespace A157658

/-- `min(A157657(n+1), n)` -/
def P7708422479202512521.Spec : Prop :=
  ∀ n, P7708422479202512521.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P8192722657658861587

`floor(acot(n)-A008683(n+1))`
-/

namespace A157658.P8192722657658861587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ) - (A008683 (n + 1) : ℝ)⌋

end

end A157658.P8192722657658861587

namespace A157658

/-- `floor(acot(n)-A008683(n+1))` -/
def P8192722657658861587.Spec : Prop :=
  ∀ n, P8192722657658861587.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P915431117948720263

`Δ[a(n-1)-A008683(n)]` with `a(0)=0, a(1)=0`
-/

namespace A157658.P915431117948720263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 1) - A008683 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157658.P915431117948720263

namespace A157658

/-- `Δ[a(n-1)-A008683(n)]` -/
def P915431117948720263.Spec : Prop :=
  ∀ n, P915431117948720263.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P11259307815882988140

`-A008683(C(4, n+3)!+n)`
-/

namespace A157658.P11259307815882988140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A008683 (Nat.factorial (Nat.choose 4 (n + 3)) + n)

end

end A157658.P11259307815882988140

namespace A157658

/-- `-A008683(C(4, n+3)!+n)` -/
def P11259307815882988140.Spec : Prop :=
  ∀ n, P11259307815882988140.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P5643256551132196993

`-A008683(C(3, n+2)+n+1)`
-/

namespace A157658.P5643256551132196993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A008683 (Nat.choose 3 (n + 2) + (n + 1))

end

end A157658.P5643256551132196993

namespace A157658

/-- `-A008683(C(3, n+2)+n+1)` -/
def P5643256551132196993.Spec : Prop :=
  ∀ n, P5643256551132196993.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P5384641597957349500

`C(2, n+2)-A008683(C(n+1, n))`
-/

namespace A157658.P5384641597957349500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 2) : ℤ) - A008683 (Nat.choose (n + 1) n)

end

end A157658.P5384641597957349500

namespace A157658

/-- `C(2, n+2)-A008683(C(n+1, n))` -/
def P5384641597957349500.Spec : Prop :=
  ∀ n, P5384641597957349500.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P6117702647639835091

`-A008683(ceil(4/(2*n+1)+n))`
-/

namespace A157658.P6117702647639835091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A008683 ⌈4 / (2 * n + 1 : ℚ) + (n : ℚ)⌉.toNat

end

end A157658.P6117702647639835091

namespace A157658

/-- `-A008683(ceil(4/(2*n+1)+n))` -/
def P6117702647639835091.Spec : Prop :=
  ∀ n, P6117702647639835091.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P5031026859368282700

`A292273(A046523(n+1))`
-/

namespace A157658.P5031026859368282700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292273 (A046523 (n + 1)).toNat

end

end A157658.P5031026859368282700

namespace A157658

/-- `A292273(A046523(n+1))` -/
def P5031026859368282700.Spec : Prop :=
  ∀ n, P5031026859368282700.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P11075377059285123664

`A000007(n)-A008683(n+1)`
-/

namespace A157658.P11075377059285123664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A008683 (n + 1)

end

end A157658.P11075377059285123664

namespace A157658

/-- `A000007(n)-A008683(n+1)` -/
def P11075377059285123664.Spec : Prop :=
  ∀ n, P11075377059285123664.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P17808397268071513787

`A054977(n)-A007423(n+1)`
-/

namespace A157658.P17808397268071513787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n - A007423 (n + 1)

end

end A157658.P17808397268071513787

namespace A157658

/-- `A054977(n)-A007423(n+1)` -/
def P17808397268071513787.Spec : Prop :=
  ∀ n, P17808397268071513787.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P5737014196632518579

`A157657(n+1)-A000007(n)`
-/

namespace A157658.P5737014196632518579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157657 (n + 1) - A000007 n

end

end A157658.P5737014196632518579

namespace A157658

/-- `A157657(n+1)-A000007(n)` -/
def P5737014196632518579.Spec : Prop :=
  ∀ n, P5737014196632518579.a n = A157658 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5737014196632518579.correct : P5737014196632518579.Spec := by
  intro n
  simp only [A157658, Nat.add_sub_cancel, A157658.P5737014196632518579.a, A157658.P9261385800012601708.f1, A157658.P9261385800012601708.a, A000007, A000007.P6599383543502402472.a, A157657, A157657.P1538413047181948395.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157658

/-! ## A157658.P15770407207756940424

`A129979(n+1)-A040000(n)`
-/

namespace A157658.P15770407207756940424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129979 (n + 1) - A040000 n

end

end A157658.P15770407207756940424

namespace A157658

/-- `A129979(n+1)-A040000(n)` -/
def P15770407207756940424.Spec : Prop :=
  ∀ n, P15770407207756940424.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P10221822417620269804

`A008683(n+1)*A057428(n)`
-/

namespace A157658.P10221822417620269804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * A057428 n

end

end A157658.P10221822417620269804

namespace A157658

/-- `A008683(n+1)*A057428(n)` -/
def P10221822417620269804.Spec : Prop :=
  ∀ n, P10221822417620269804.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P4975253571625683802

`A157657(n+1)%A000689(n)`
-/

namespace A157658.P4975253571625683802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157657 (n + 1)) (A000689 n)

end

end A157658.P4975253571625683802

namespace A157658

/-- `A157657(n+1)%A000689(n)` -/
def P4975253571625683802.Spec : Prop :=
  ∀ n, P4975253571625683802.a n = A157658 (n + 1)

end A157658

/-! ## A157658.P15803521574351176797

`and(A057428(n), A157657(n+1))`
-/

namespace A157658.P15803521574351176797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057428 n) (A157657 (n + 1))

end

end A157658.P15803521574351176797

namespace A157658

/-- `and(A057428(n), A157657(n+1))` -/
def P15803521574351176797.Spec : Prop :=
  ∀ n, P15803521574351176797.a n = A157658 (n + 1)

end A157658

/-!
# A157659: a(n) = 100*n^2 - n.

The programs for A157659, the canonical program `A157659.P9951143036320821416` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157659 has offset 1).

The definition of A157659 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `100*(n+1)²-(n+1)` (program `A157659.P9951143036320821416`, by `A157659.P9951143036320821416.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157659.P15246452400550585964

`ogf((99+101x)/(1-3x+3x^2-x^3))`
-/

namespace A157659.P15246452400550585964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [99, 101] [1, -3, 3, -1] n

end

end A157659.P15246452400550585964

namespace A157659

/-- `ogf((99+101x)/(1-3x+3x^2-x^3))` -/
def P15246452400550585964.Spec : Prop :=
  ∀ n, P15246452400550585964.a n = A157659 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15246452400550585964.correct : P15246452400550585964.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157659, Nat.add_sub_cancel, A157659.P15246452400550585964.a, A157659.P9951143036320821416.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157659

/-! ## A157659.P9951143036320821416

`100*(n+1)²-(n+1)`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157659

/-- `100*(n+1)²-(n+1)` -/
def P9951143036320821416.Spec : Prop :=
  ∀ n, P9951143036320821416.a n = A157659 (n + 1)

theorem P9951143036320821416.correct : P9951143036320821416.Spec := by
  intro n
  simp only [A157659, Nat.add_sub_cancel]

end A157659

/-! ## A157659.P15276854386277574434

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=99, a(1)=398, a(2)=897`
-/

namespace A157659.P15276854386277574434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [99, 398, 897] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A157659.P15276854386277574434

namespace A157659

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P15276854386277574434.Spec : Prop :=
  ∀ n, P15276854386277574434.a n = A157659 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P15276854386277574434.correct : P15276854386277574434.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A157659, Nat.add_sub_cancel, A157659.P15276854386277574434.a, A157659.P9951143036320821416.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A157659, Nat.add_sub_cancel, A157659.P15276854386277574434.a, A157659.P9951143036320821416.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A157659

/-! ## A157659.P12083306552192249768

`∑[Δ[A017270(n)]-1]`
-/

namespace A157659.P12083306552192249768
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017270 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157659.P12083306552192249768

namespace A157659

/-- `∑[Δ[A017270(n)]-1]` -/
def P12083306552192249768.Spec : Prop :=
  ∀ n, P12083306552192249768.a n = A157659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12083306552192249768.correct : P12083306552192249768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157659] [A157659.P12083306552192249768.f2, A157659.P12083306552192249768.f1, A157659.P12083306552192249768.a, A157659.P9951143036320821416.a] [A017270, A017270.P17011890906423583366.a]

end A157659

/-! ## A157659.P12165139743151289245

`∑[4*A053742(n)-1]`
-/

namespace A157659.P12165139743151289245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A053742 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157659.P12165139743151289245

namespace A157659

/-- `∑[4*A053742(n)-1]` -/
def P12165139743151289245.Spec : Prop :=
  ∀ n, P12165139743151289245.a n = A157659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12165139743151289245.correct : P12165139743151289245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157659] [A157659.P12165139743151289245.f1, A157659.P12165139743151289245.a, A157659.P9951143036320821416.a] [A053742, A053742.P14573697314274550349.a]

end A157659

/-! ## A157659.P2282072159286098956

`∑[4+5*A250024(n+1)]`
-/

namespace A157659.P2282072159286098956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 + 5 * A250024 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157659.P2282072159286098956

namespace A157659

/-- `∑[4+5*A250024(n+1)]` -/
def P2282072159286098956.Spec : Prop :=
  ∀ n, P2282072159286098956.a n = A157659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2282072159286098956.correct : P2282072159286098956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157659] [A157659.P2282072159286098956.f1, A157659.P2282072159286098956.a, A157659.P9951143036320821416.a] [A250024, A250024.P14787160451531393700.a]

end A157659

/-! ## A157659.P7679851403796774970

`(n+1)*(A158128(n+1)-2)`
-/

namespace A157659.P7679851403796774970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A158128 (n + 1) - 2)

end

end A157659.P7679851403796774970

namespace A157659

/-- `(n+1)*(A158128(n+1)-2)` -/
def P7679851403796774970.Spec : Prop :=
  ∀ n, P7679851403796774970.a n = A157659 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7679851403796774970.correct : P7679851403796774970.Spec := by
  intro n
  simp only [A157659, Nat.add_sub_cancel, A157659.P7679851403796774970.a, A157659.P9951143036320821416.a, A158128, A158128.P10427486004682123714.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157659

/-! ## A157659.P12138202585450318294

`A158312(n+1)%A055438(n+1)`
-/

namespace A157659.P12138202585450318294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158312 (n + 1)) (A055438 (n + 1))

end

end A157659.P12138202585450318294

namespace A157659

/-- `A158312(n+1)%A055438(n+1)` -/
def P12138202585450318294.Spec : Prop :=
  ∀ n, P12138202585450318294.a n = A157659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12138202585450318294.correct : P12138202585450318294.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157659] [A157659.P12138202585450318294.a, A157659.P9951143036320821416.a] [A055438, A055438.P9723371937741257450.a, A158312, A158312.P11246815781174736915.a]

end A157659

/-! ## A157659.P11465277298918862380

`∑[Δ[A008592(n)²]-1]`
-/

namespace A157659.P11465277298918862380
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008592 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157659.P11465277298918862380

namespace A157659

/-- `∑[Δ[A008592(n)²]-1]` -/
def P11465277298918862380.Spec : Prop :=
  ∀ n, P11465277298918862380.a n = A157659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11465277298918862380.correct : P11465277298918862380.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157659] [A157659.P11465277298918862380.f2, A157659.P11465277298918862380.f1, A157659.P11465277298918862380.a, A157659.P9951143036320821416.a] [A008592, A008592.P4981059802862696142.a]

end A157659

/-! ## A157659.P1916911723975250191

`(n+1)*(A172178(n+1)+n-1)`
-/

namespace A157659.P1916911723975250191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A172178 (n + 1) + ((n : ℤ) - 1))

end

end A157659.P1916911723975250191

namespace A157659

/-- `(n+1)*(A172178(n+1)+n-1)` -/
def P1916911723975250191.Spec : Prop :=
  ∀ n, P1916911723975250191.a n = A157659 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1916911723975250191.correct : P1916911723975250191.Spec := by
  intro n
  simp only [A157659, Nat.add_sub_cancel, A157659.P1916911723975250191.a, A157659.P9951143036320821416.a, A172178, A172178.P7308245242728204060.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157659

/-! ## A157659.P9772614954237123165

`∑[A158128(2*n+1)-2]`
-/

namespace A157659.P9772614954237123165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158128 (2 * n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157659.P9772614954237123165

namespace A157659

/-- `∑[A158128(2*n+1)-2]` -/
def P9772614954237123165.Spec : Prop :=
  ∀ n, P9772614954237123165.a n = A157659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9772614954237123165.correct : P9772614954237123165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157659] [A157659.P9772614954237123165.f1, A157659.P9772614954237123165.a, A157659.P9951143036320821416.a] [A158128, A158128.P10427486004682123714.a]

end A157659

/-! ## A157659.P1178019261668175557

`(n+1)*A017377(A017377(n))`
-/

namespace A157659.P1178019261668175557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A017377 (A017377 n).toNat

end

end A157659.P1178019261668175557

namespace A157659

/-- `(n+1)*A017377(A017377(n))` -/
def P1178019261668175557.Spec : Prop :=
  ∀ n, P1178019261668175557.a n = A157659 (n + 1)

end A157659

/-! ## A157659.P13959012682599884445

`∑[A017377(A017377(2*n))]`
-/

namespace A157659.P13959012682599884445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 (A017377 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157659.P13959012682599884445

namespace A157659

/-- `∑[A017377(A017377(2*n))]` -/
def P13959012682599884445.Spec : Prop :=
  ∀ n, P13959012682599884445.a n = A157659 (n + 1)

end A157659

/-! ## A157659.P16034881315374767887

`(n+1)*A016897(A016897(A004767(n)))`
-/

namespace A157659.P16034881315374767887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A016897 (A016897 (A004767 n).toNat).toNat

end

end A157659.P16034881315374767887

namespace A157659

/-- `(n+1)*A016897(A016897(A004767(n)))` -/
def P16034881315374767887.Spec : Prop :=
  ∀ n, P16034881315374767887.a n = A157659 (n + 1)

end A157659

/-! ## A157659.P14133825902577543444

`∑[A016825(25+50*n)-3]`
-/

namespace A157659.P14133825902577543444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 (25 + 50 * n) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157659.P14133825902577543444

namespace A157659

/-- `∑[A016825(25+50*n)-3]` -/
def P14133825902577543444.Spec : Prop :=
  ∀ n, P14133825902577543444.a n = A157659 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14133825902577543444.correct : P14133825902577543444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157659] [A157659.P14133825902577543444.f1, A157659.P14133825902577543444.a, A157659.P9951143036320821416.a] [A016825, A016825.P4712696052905976233.a]

end A157659

/-!
# A157660: a(n) = 8000*n - 40.

The programs for A157660, the canonical program `A157660.P16288597195149285976` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157660 has offset 1).

The definition of A157660 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157660.P16288597195149285976

`40*(200*(n+1)-1)`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157660

/-- `40*(200*(n+1)-1)` -/
def P16288597195149285976.Spec : Prop :=
  ∀ n, P16288597195149285976.a n = A157660 (n + 1)

theorem P16288597195149285976.correct : P16288597195149285976.Spec := by
  intro n
  simp only [A157660, Nat.add_sub_cancel]

end A157660

/-!
# A157661: a(n) = 80000*n^2 - 800*n + 1.

The programs for A157661, the canonical program `A157661.P7300076957071108765` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157661 has offset 1).

The definition of A157661 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157661.P7300076957071108765

`2*A157955(1+n)²-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157661

/-- `2*A157955(1+n)²-1` -/
def P7300076957071108765.Spec : Prop :=
  ∀ n, P7300076957071108765.a n = A157661 (n + 1)

theorem P7300076957071108765.correct : P7300076957071108765.Spec := by
  intro n
  simp only [A157661, Nat.add_sub_cancel]

end A157661

/-! ## A157661.P5895041529810479433

`A157516(4*(1+n))`
-/

namespace A157661.P5895041529810479433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157516 (4 * (1 + n))

end

end A157661.P5895041529810479433

namespace A157661

/-- `A157516(4*(1+n))` -/
def P5895041529810479433.Spec : Prop :=
  ∀ n, P5895041529810479433.a n = A157661 (n + 1)

end A157661

/-! ## A157661.P248610183652047401

`A275543(A157956(1+n)-2)`
-/

namespace A157661.P248610183652047401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275543 (A157956 (1 + n) - 2).toNat

end

end A157661.P248610183652047401

namespace A157661

/-- `A275543(A157956(1+n)-2)` -/
def P248610183652047401.Spec : Prop :=
  ∀ n, P248610183652047401.a n = A157661 (n + 1)

end A157661

/-! ## A157661.P14052342788091831189

`A154374(8*(n+1))`
-/

namespace A157661.P14052342788091831189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154374 (8 * (n + 1))

end

end A157661.P14052342788091831189

namespace A157661

/-- `A154374(8*(n+1))` -/
def P14052342788091831189.Spec : Prop :=
  ∀ n, P14052342788091831189.a n = A157661 (n + 1)

end A157661

/-! ## A157661.P11954373612907471805

`A157331(5*5*(n+1))`
-/

namespace A157661.P11954373612907471805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157331 (5 * (5 * (n + 1)))

end

end A157661.P11954373612907471805

namespace A157661

/-- `A157331(5*5*(n+1))` -/
def P11954373612907471805.Spec : Prop :=
  ∀ n, P11954373612907471805.a n = A157661 (n + 1)

end A157661

/-! ## A157661.P15112159430007918757

`∩[A154374(n+1), A157331(n+1)]`
-/

namespace A157661.P15112159430007918757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154374 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157331 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157661.P15112159430007918757

namespace A157661

/-- `∩[A154374(n+1), A157331(n+1)]` -/
def P15112159430007918757.Spec : Prop :=
  ∀ n, (P15112159430007918757.a n : ℤ) = A157661 (n + 1)

end A157661

/-! ## A157661.P2410584360487018981

`∩[A154374(n+1), A157436(n+1)]`
-/

namespace A157661.P2410584360487018981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154374 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157436 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157661.P2410584360487018981

namespace A157661

/-- `∩[A154374(n+1), A157436(n+1)]` -/
def P2410584360487018981.Spec : Prop :=
  ∀ n, (P2410584360487018981.a n : ℤ) = A157661 (n + 1)

end A157661

/-! ## A157661.P3916032425240435564

`∩[A157331(n+1), A157516(n+1)]`
-/

namespace A157661.P3916032425240435564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157331 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157516 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157661.P3916032425240435564

namespace A157661

/-- `∩[A157331(n+1), A157516(n+1)]` -/
def P3916032425240435564.Spec : Prop :=
  ∀ n, (P3916032425240435564.a n : ℤ) = A157661 (n + 1)

end A157661

/-! ## A157661.P499873811800438413

`∩[A157436(n+1), A157516(n+1)]`
-/

namespace A157661.P499873811800438413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157516 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157661.P499873811800438413

namespace A157661

/-- `∩[A157436(n+1), A157516(n+1)]` -/
def P499873811800438413.Spec : Prop :=
  ∀ n, (P499873811800438413.a n : ℤ) = A157661 (n + 1)

end A157661

/-! ## A157661.P12901638087617270986

`A069129(A044332(n+1))`
-/

namespace A157661.P12901638087617270986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069129 (A044332 (n + 1)).toNat

end

end A157661.P12901638087617270986

namespace A157661

/-- `A069129(A044332(n+1))` -/
def P12901638087617270986.Spec : Prop :=
  ∀ n, P12901638087617270986.a n = A157661 (n + 1)

end A157661

/-!
# A157662: Composite numbers such that the last digit is equal to the sum of all the previous digits.

The programs for A157662, there is no canonical definition to state claims against.
-/

/-! ## A157662.P2602546278543894208

`∩[A214527(n+1), A218852(n+1)]`
-/

namespace A157662.P2602546278543894208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214527 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218852 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157662.P2602546278543894208

/-! ## A157662.P17850052290658928478

`∩[A218852(n+1), A352439(n+1)]`
-/

namespace A157662.P17850052290658928478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218852 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352439 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157662.P17850052290658928478

/-! ## A157662.P456637712692512290

`∩[A157496(n+1), A214527(n+1)]`
-/

namespace A157662.P456637712692512290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157496 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214527 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157662.P456637712692512290

/-! ## A157662.P16648043100679946015

`∩[A157496(n+1), A352439(n+1)]`
-/

namespace A157662.P16648043100679946015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157496 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352439 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157662.P16648043100679946015

/-! ## A157662.P624779298897677763

`∩[A157496(n+1), A398649(n+1)]`
-/

namespace A157662.P624779298897677763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157496 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398649 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157662.P624779298897677763

/-!
# A157663: a(n) = 8000*n + 40.

The programs for A157663, the canonical program `A157663.P10223439483150564571` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157663 has offset 1).

The definition of A157663 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157663.P10223439483150564571

`40*(200*(n+1)+1)`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157663

/-- `40*(200*(n+1)+1)` -/
def P10223439483150564571.Spec : Prop :=
  ∀ n, (P10223439483150564571.a n : ℤ) = A157663 (n + 1)

theorem P10223439483150564571.correct : P10223439483150564571.Spec := by
  intro n
  simp only [A157663, Nat.add_sub_cancel]

end A157663

/-!
# A157664: a(n) = 80000*n^2 + 800*n + 1.

The programs for A157664, the canonical program `A157664.P2362905874633830235` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157664 has offset 1).

The definition of A157664 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157664.P2362905874633830235

`2*A157956(1+n)²-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157664

/-- `2*A157956(1+n)²-1` -/
def P2362905874633830235.Spec : Prop :=
  ∀ n, P2362905874633830235.a n = A157664 (n + 1)

theorem P2362905874633830235.correct : P2362905874633830235.Spec := by
  intro n
  simp only [A157664, Nat.add_sub_cancel]

end A157664

/-! ## A157664.P6947661532340837669

`A157511(4*(n+1))`
-/

namespace A157664.P6947661532340837669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157511 (4 * (n + 1))

end

end A157664.P6947661532340837669

namespace A157664

/-- `A157511(4*(n+1))` -/
def P6947661532340837669.Spec : Prop :=
  ∀ n, P6947661532340837669.a n = A157664 (n + 1)

end A157664

/-! ## A157664.P10736705360874232156

`A275543(A157956(n+1))`
-/

namespace A157664.P10736705360874232156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275543 (A157956 (n + 1)).toNat

end

end A157664.P10736705360874232156

namespace A157664

/-- `A275543(A157956(n+1))` -/
def P10736705360874232156.Spec : Prop :=
  ∀ n, P10736705360874232156.a n = A157664 (n + 1)

end A157664

/-! ## A157664.P5158187502625744866

`A154375(8*(n+1))`
-/

namespace A157664.P5158187502625744866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154375 (8 * (n + 1))

end

end A157664.P5158187502625744866

namespace A157664

/-- `A154375(8*(n+1))` -/
def P5158187502625744866.Spec : Prop :=
  ∀ n, P5158187502625744866.a n = A157664 (n + 1)

end A157664

/-! ## A157664.P17053000479381264367

`A157337(5*5*(n+1))`
-/

namespace A157664.P17053000479381264367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157337 (5 * (5 * (n + 1)))

end

end A157664.P17053000479381264367

namespace A157664

/-- `A157337(5*5*(n+1))` -/
def P17053000479381264367.Spec : Prop :=
  ∀ n, P17053000479381264367.a n = A157664 (n + 1)

end A157664

/-! ## A157664.P7683691001873600273

`∩[A154375(n+1), A157337(n+1)]`
-/

namespace A157664.P7683691001873600273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157337 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157664.P7683691001873600273

namespace A157664

/-- `∩[A154375(n+1), A157337(n+1)]` -/
def P7683691001873600273.Spec : Prop :=
  ∀ n, (P7683691001873600273.a n : ℤ) = A157664 (n + 1)

end A157664

/-! ## A157664.P9168439237595659667

`∩[A154375(n+1), A157433(n+1)]`
-/

namespace A157664.P9168439237595659667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157433 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157664.P9168439237595659667

namespace A157664

/-- `∩[A154375(n+1), A157433(n+1)]` -/
def P9168439237595659667.Spec : Prop :=
  ∀ n, (P9168439237595659667.a n : ℤ) = A157664 (n + 1)

end A157664

/-! ## A157664.P10952964928163430821

`∩[A157337(n+1), A157511(n+1)]`
-/

namespace A157664.P10952964928163430821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157337 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157664.P10952964928163430821

namespace A157664

/-- `∩[A157337(n+1), A157511(n+1)]` -/
def P10952964928163430821.Spec : Prop :=
  ∀ n, (P10952964928163430821.a n : ℤ) = A157664 (n + 1)

end A157664

/-! ## A157664.P12706569861135660920

`∩[A157433(n+1), A157511(n+1)]`
-/

namespace A157664.P12706569861135660920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157433 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157664.P12706569861135660920

namespace A157664

/-- `∩[A157433(n+1), A157511(n+1)]` -/
def P12706569861135660920.Spec : Prop :=
  ∀ n, (P12706569861135660920.a n : ℤ) = A157664 (n + 1)

end A157664

/-! ## A157664.P955343412569261996

`A069129(A158128(n+1))`
-/

namespace A157664.P955343412569261996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069129 (A158128 (n + 1)).toNat

end

end A157664.P955343412569261996

namespace A157664

/-- `A069129(A158128(n+1))` -/
def P955343412569261996.Spec : Prop :=
  ∀ n, P955343412569261996.a n = A157664 (n + 1)

end A157664

/-!
# A157665: a(n) = 729*n^2 - 1016*n + 354.

The programs for A157665, there is no canonical definition to state claims against.
-/

/-! ## A157665.P2071932912916157665

`round((A157667(n+1)/A157666(n+1))²)`
-/

namespace A157665.P2071932912916157665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((A157667 (n + 1) : ℚ) / (A157666 (n + 1) : ℚ)) ^ 2)

end

end A157665.P2071932912916157665

/-! ## A157665.P17715039974346054909

`A017305(n)+A017258(A008585(n))`
-/

namespace A157665.P17715039974346054909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017305 n + A017258 (A008585 n).toNat

end

end A157665.P17715039974346054909

/-! ## A157665.P12263452465221257329

`A156676(A017197(n))/9`
-/

namespace A157665.P12263452465221257329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156676 (A017197 n).toNat : ℚ) / 9

end

end A157665.P12263452465221257329

/-! ## A157665.P8313908443792229438

`A156676(sqrt(A017198(n)))/9`
-/

namespace A157665.P8313908443792229438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156676 (SequenceMachineLib.roundAway (Real.sqrt (A017198 n : ℝ))).toNat : ℚ) / 9

end

end A157665.P8313908443792229438

/-! ## A157665.P805304749637018810

`A017305(n)+A016789(A017185(n))²`
-/

namespace A157665.P805304749637018810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017305 n + A016789 (A017185 n).toNat ^ 2

end

end A157665.P805304749637018810

/-! ## A157665.P14646206517480270721

`A152751(A017197(n))+A016897(2*n)`
-/

namespace A157665.P14646206517480270721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152751 (A017197 n).toNat + A016897 (2 * n)

end

end A157665.P14646206517480270721

/-! ## A157665.P1360185379846557094

`A016885(2*n)+A016789(A016789(3*n))²`
-/

namespace A157665.P1360185379846557094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 (2 * n) + A016789 (A016789 (3 * n)).toNat ^ 2

end

end A157665.P1360185379846557094

/-! ## A157665.P5267711750563674139

`A017089(A017089(n))+A016778(A017185(n))`
-/

namespace A157665.P5267711750563674139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017089 (A017089 n).toNat + A016778 (A017185 n).toNat

end

end A157665.P5267711750563674139

/-!
# A157666: a(n) = 19683*n - 13716.

The programs for A157666, there is no canonical definition to state claims against.
-/

/-! ## A157666.P15956423461249561724

`floor(A157667(n+1)/sqrt(A157665(n+1)))`
-/

namespace A157666.P15956423461249561724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A157667 (n + 1) : ℝ) / Real.sqrt (A157665 (n + 1) : ℝ)⌋

end

end A157666.P15956423461249561724

/-!
# A157667: a(n) = 531441*n^2 - 740664*n + 258065.

The programs for A157667, there is no canonical definition to state claims against.
-/

/-! ## A157667.P3968831913064040397

`round(sqrt(A157665(n+1))*A157666(n+1))`
-/

namespace A157667.P3968831913064040397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A157665 (n + 1) : ℝ) * (A157666 (n + 1) : ℝ))

end

end A157667.P3968831913064040397

/-! ## A157667.P5878690810226423304

`A156774(9*n+3)`
-/

namespace A157667.P5878690810226423304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156774 (9 * n + 3)

end

end A157667.P5878690810226423304

/-! ## A157667.P4718991105290785824

`A154277(A350515(A017221(A017221(2*n))))`
-/

namespace A157667.P4718991105290785824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154277 (A350515 (A017221 (A017221 (2 * n)).toNat).toNat).toNat

end

end A157667.P4718991105290785824

/-!
# A157668: a(n) = 729*n^2 - 442*n + 67.

The programs for A157668, the canonical program `A157668.P15692499032143167818` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157668 has offset 1).

The definition of A157668 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `729*(n+1)²-442*(n+1)+67` (program `A157668.P15692499032143167818`, by `A157668.P15692499032143167818.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157668.P15692499032143167818

`729*(n+1)²-442*(n+1)+67`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157668

/-- `729*(n+1)²-442*(n+1)+67` -/
def P15692499032143167818.Spec : Prop :=
  ∀ n, P15692499032143167818.a n = A157668 (n + 1)

theorem P15692499032143167818.correct : P15692499032143167818.Spec := by
  intro n
  simp only [A157668, Nat.add_sub_cancel]

end A157668

/-! ## A157668.P15102535562245148051

`ceil(A157670(n+1)/729)`
-/

namespace A157668.P15102535562245148051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157670 (n + 1) : ℚ) / 729⌉

end

end A157668.P15102535562245148051

namespace A157668

/-- `ceil(A157670(n+1)/729)` -/
def P15102535562245148051.Spec : Prop :=
  ∀ n, P15102535562245148051.a n = A157668 (n + 1)

end A157668

/-! ## A157668.P2940014877555189623

`round(A157670(1+n)/729)`
-/

namespace A157668.P2940014877555189623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A157670 (1 + n) : ℚ) / 729)

end

end A157668.P2940014877555189623

namespace A157668

/-- `round(A157670(1+n)/729)` -/
def P2940014877555189623.Spec : Prop :=
  ∀ n, P2940014877555189623.a n = A157668 (n + 1)

end A157668

/-! ## A157668.P11883696809218260327

`round(A156773(9*n+7)/729)`
-/

namespace A157668.P11883696809218260327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A156773 (9 * n + 7) : ℚ) / 729)

end

end A157668.P11883696809218260327

namespace A157668

/-- `round(A156773(9*n+7)/729)` -/
def P11883696809218260327.Spec : Prop :=
  ∀ n, P11883696809218260327.a n = A157668 (n + 1)

end A157668

/-! ## A157668.P1395727091188484923

`round(A154295(3*A017173(3*n+2))/729)`
-/

namespace A157668.P1395727091188484923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A154295 (3 * A017173 (3 * n + 2)).toNat : ℚ) / 729)

end

end A157668.P1395727091188484923

namespace A157668

/-- `round(A154295(3*A017173(3*n+2))/729)` -/
def P1395727091188484923.Spec : Prop :=
  ∀ n, P1395727091188484923.a n = A157668 (n + 1)

end A157668

/-! ## A157668.P17494978716166198353

`round(A154295(A154266(3*n+2)-9)/729)`
-/

namespace A157668.P17494978716166198353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A154295 (A154266 (3 * n + 2) - 9).toNat : ℚ) / 729)

end

end A157668.P17494978716166198353

namespace A157668

/-- `round(A154295(A154266(3*n+2)-9)/729)` -/
def P17494978716166198353.Spec : Prop :=
  ∀ n, P17494978716166198353.a n = A157668 (n + 1)

end A157668

/-!
# A157669: a(n) = 19683*n - 5967.

The programs for A157669, there is no canonical definition to state claims against.
-/

/-! ## A157669.P375057628325831291

`floor(A157670(n+1)/sqrt(A157668(n+1)))`
-/

namespace A157669.P375057628325831291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A157670 (n + 1) : ℝ) / Real.sqrt (A157668 (n + 1) : ℝ)⌋

end

end A157669.P375057628325831291

/-!
# A157670: a(n) = 531441*n^2 - 322218*n + 48842.

The programs for A157670, there is no canonical definition to state claims against.
-/

/-! ## A157670.P16347386420896779486

`round(sqrt(A157668(n+1))*A157669(n+1))`
-/

namespace A157670.P16347386420896779486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A157668 (n + 1) : ℝ) * (A157669 (n + 1) : ℝ))

end

end A157670.P16347386420896779486

/-! ## A157670.P1564950712280258042

`A156773(9*n+7)`
-/

namespace A157670.P1564950712280258042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156773 (9 * n + 7)

end

end A157670.P1564950712280258042

/-! ## A157670.P12000180565171255280

`A154295(A156796(1+n)-2)`
-/

namespace A157670.P12000180565171255280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154295 (A156796 (1 + n) - 2).toNat

end

end A157670.P12000180565171255280

/-!
# A157671: Numbers whose ternary representation begins with 2.

The programs for A157671, the canonical program `A157671.P16167228879042950369` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157671 has offset 1).

The definition of A157671 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157671.P14385813372008228835

`eq[1, a(floor(n/3))²]` with `a(0)=-1, a(1)=0`
-/

namespace A157671.P14385813372008228835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0] fun n f2 =>
  f2 ⌊(n : ℚ) / 3⌋.toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157671.P14385813372008228835

namespace A157671

/-- `eq[1, a(floor(n/3))²]` -/
def P14385813372008228835.Spec : Prop :=
  ∀ n, (P14385813372008228835.a n : ℤ) = A157671 (n + 1)

end A157671

/-! ## A157671.P1063342566116688806

`eq[2, abs(a(floor(n/3)))]` with `a(0)=-2, a(1)=0`
-/

namespace A157671.P1063342566116688806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-2, 0] fun n f2 =>
  |f2 ⌊(n : ℚ) / 3⌋.toNat|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157671.P1063342566116688806

namespace A157671

/-- `eq[2, abs(a(floor(n/3)))]` -/
def P1063342566116688806.Spec : Prop :=
  ∀ n, (P1063342566116688806.a n : ℤ) = A157671 (n + 1)

end A157671

/-! ## A157671.P16701117348164584859

`lt[2, dr(a(floor(n/3)))]` with `a(0)=-4, a(1)=0`
-/

namespace A157671.P16701117348164584859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-4, 0] fun n f2 =>
  (SequenceMachineLib.digitalRoot (f2 ⌊(n : ℚ) / 3⌋.toNat) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A157671.P16701117348164584859

namespace A157671

/-- `lt[2, dr(a(floor(n/3)))]` -/
def P16701117348164584859.Spec : Prop :=
  ∀ n, (P16701117348164584859.a n : ℤ) = A157671 (n + 1)

end A157671

/-! ## A157671.P13050901323946924353

`lt[1, sqrt(a(floor(n/3)))]` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A157671.P13050901323946924353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℝ := SequenceMachineLib.rec [0, 1, 5] fun n f2 =>
  Real.sqrt (f2 ⌊(n : ℚ) / 3⌋.toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A157671.P13050901323946924353

namespace A157671

/-- `lt[1, sqrt(a(floor(n/3)))]` -/
def P13050901323946924353.Spec : Prop :=
  ∀ n, (P13050901323946924353.a n : ℤ) = A157671 (n + 1)

end A157671

/-! ## A157671.P1066601448679436230

`eq[0, a(floor(n/3))%2]` with `a(0)=2, a(1)=1`
-/

namespace A157671.P1066601448679436230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f2 =>
  f2 ⌊(n : ℚ) / 3⌋.toNat % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A157671.P1066601448679436230

namespace A157671

/-- `eq[0, a(floor(n/3))%2]` -/
def P1066601448679436230.Spec : Prop :=
  ∀ n, (P1066601448679436230.a n : ℤ) = A157671 (n + 1)

end A157671

/-! ## A157671.P7088770248847811307

`eq[1, floor(a(floor(n/3)))]` with `a(0)=0, a(1)=0, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A157671.P7088770248847811307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f2 =>
  f2 ⌊(n : ℚ) / 3⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A157671.P7088770248847811307

namespace A157671

/-- `eq[1, floor(a(floor(n/3)))]` -/
def P7088770248847811307.Spec : Prop :=
  ∀ n, (P7088770248847811307.a n : ℤ) = A157671 (n + 1)

end A157671

/-! ## A157671.P16167228879042950369

`lt[1, floor(a(floor(n/3)))]` with `a(0)=0, a(1)=0, a(2)=2`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157671

/-- `lt[1, floor(a(floor(n/3)))]` -/
def P16167228879042950369.Spec : Prop :=
  ∀ n, (P16167228879042950369.a n : ℤ) = A157671 (n + 1)

theorem P16167228879042950369.correct : P16167228879042950369.Spec := by
  intro n
  simp only [A157671, Nat.add_sub_cancel]

end A157671

/-! ## A157671.P17346490965561066916

`(a(n-1)+1)*floor(4*n/a(n-1))` with `a(0)=2`
-/

namespace A157671.P17346490965561066916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (a (n - 1) + 1) * ⌊4 * ((n : ℚ) / (a (n - 1) : ℚ))⌋

end

end A157671.P17346490965561066916

namespace A157671

/-- `(a(n-1)+1)*floor(4*n/a(n-1))` -/
def P17346490965561066916.Spec : Prop :=
  ∀ n, P17346490965561066916.a n = A157671 (n + 1)

end A157671

/-! ## A157671.P13301417443696373128

`lt[n, (2*n+a(n-1)-1)%(2*n)]` with `a(0)=-1`
-/

namespace A157671.P13301417443696373128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f2 =>
  Int.tmod ((2 * n : ℤ) + (f2 (n - 1) - 1)) (2 * n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A157671.P13301417443696373128

namespace A157671

/-- `lt[n, (2*n+a(n-1)-1)%(2*n)]` -/
def P13301417443696373128.Spec : Prop :=
  ∀ n, (P13301417443696373128.a n : ℤ) = A157671 (n + 1)

end A157671

/-! ## A157671.P14545267299222208442

`lt[A117966(n), 0]`
-/

namespace A157671.P14545267299222208442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A157671.P14545267299222208442

namespace A157671

/-- `lt[A117966(n), 0]` -/
def P14545267299222208442.Spec : Prop :=
  ∀ n, (P14545267299222208442.a n : ℤ) = A157671 (n + 1)

end A157671

/-! ## A157671.P15715276695774865364

`lt[A004488(n), n]`
-/

namespace A157671.P15715276695774865364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004488 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A157671.P15715276695774865364

namespace A157671

/-- `lt[A004488(n), n]` -/
def P15715276695774865364.Spec : Prop :=
  ∀ n, (P15715276695774865364.a n : ℤ) = A157671 (n + 1)

end A157671

/-! ## A157671.P14905142469879154885

`A179526(n)+1+n`
-/

namespace A157671.P14905142469879154885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179526 n + 1 + (n : ℤ)

end

end A157671.P14905142469879154885

namespace A157671

/-- `A179526(n)+1+n` -/
def P14905142469879154885.Spec : Prop :=
  ∀ n, P14905142469879154885.a n = A157671 (n + 1)

end A157671

/-! ## A157671.P9277711532568442020

`lt[n, 2*A300222(n)]`
-/

namespace A157671.P9277711532568442020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A300222 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A157671.P9277711532568442020

namespace A157671

/-- `lt[n, 2*A300222(n)]` -/
def P9277711532568442020.Spec : Prop :=
  ∀ n, (P9277711532568442020.a n : ℤ) = A157671 (n + 1)

end A157671

/-! ## A157671.P13763208335446851816

`A297251(n+1)-(2*n+3)`
-/

namespace A157671.P13763208335446851816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297251 (n + 1) - (2 * n + 3 : ℤ)

end

end A157671.P13763208335446851816

namespace A157671

/-- `A297251(n+1)-(2*n+3)` -/
def P13763208335446851816.Spec : Prop :=
  ∀ n, P13763208335446851816.a n = A157671 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13763208335446851816.correct : P13763208335446851816.Spec := by
  intro n
  simp only [A157671, Nat.add_sub_cancel, A157671.P13763208335446851816.a, A157671.P16167228879042950369.f1, A157671.P16167228879042950369.f2, A157671.P16167228879042950369.a, A297251, A297251.P6344271933404297145.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157671

/-! ## A157671.P11247100159397514377

`A014682(A132171(n))+n`
-/

namespace A157671.P11247100159397514377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A132171 n).toNat + (n : ℤ)

end

end A157671.P11247100159397514377

namespace A157671

/-- `A014682(A132171(n))+n` -/
def P11247100159397514377.Spec : Prop :=
  ∀ n, P11247100159397514377.a n = A157671 (n + 1)

end A157671

/-! ## A157671.P10539389801583659984

`A132171(n)+A132141(n+1)`
-/

namespace A157671.P10539389801583659984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132171 n + A132141 (n + 1)

end

end A157671.P10539389801583659984

namespace A157671

/-- `A132171(n)+A132141(n+1)` -/
def P10539389801583659984.Spec : Prop :=
  ∀ n, P10539389801583659984.a n = A157671 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10539389801583659984.correct : P10539389801583659984.Spec := by
  intro n
  simp only [A157671, Nat.add_sub_cancel, A157671.P10539389801583659984.a, A157671.P16167228879042950369.f1, A157671.P16167228879042950369.f2, A157671.P16167228879042950369.a, A132141, A132141.P14786770210645261491.a, A132171, A132171.P11899531183203491323.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157671

/-! ## A157671.P10829329870112799733

`A000203(∏[gcd(3, A006530(2*n+1))])+1+n`
-/

namespace A157671.P10829329870112799733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A006530 (2 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (∏ j ∈ Finset.range (n + 1), f1 j) + 1 + (n : ℤ)

end

end A157671.P10829329870112799733

namespace A157671

/-- `A000203(∏[gcd(3, A006530(2*n+1))])+1+n` -/
def P10829329870112799733.Spec : Prop :=
  ∀ n, P10829329870112799733.a n = A157671 (n + 1)

end A157671

/-! ## A157671.P7750279056514464601

`A132141(n+1)+A132141(A132141(n+1)-n)`
-/

namespace A157671.P7750279056514464601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132141 (n + 1) + A132141 (A132141 (n + 1) - (n : ℤ)).toNat

end

end A157671.P7750279056514464601

namespace A157671

/-- `A132141(n+1)+A132141(A132141(n+1)-n)` -/
def P7750279056514464601.Spec : Prop :=
  ∀ n, P7750279056514464601.a n = A157671 (n + 1)

end A157671

/-!
# A157672: Number of unordered factorizations of n! into two distinct proper factors.

The programs for A157672, the canonical program `A157672.P13298075479636358401` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157672 has offset 2).

The definition of A157672 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157672.P13298075479636358401

`A027423(n+2)/2-1`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A157672

/-- `A027423(n+2)/2-1` -/
def P13298075479636358401.Spec : Prop :=
  ∀ n, P13298075479636358401.a n = (A157672 (n + 2) : ℚ)

end A157672

/-! ## A157672.P4152164647440706133

`A344687(2+n)-1`
-/

namespace A157672.P4152164647440706133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344687 (2 + n) - 1

end

end A157672.P4152164647440706133

namespace A157672

/-- `A344687(2+n)-1` -/
def P4152164647440706133.Spec : Prop :=
  ∀ n, P4152164647440706133.a n = A157672 (n + 2)

end A157672

/-! ## A157672.P6748055934701396520

`∑[floor(A038024(2+n)/2)]`
-/

namespace A157672.P6748055934701396520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A038024 (2 + n) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157672.P6748055934701396520

namespace A157672

/-- `∑[floor(A038024(2+n)/2)]` -/
def P6748055934701396520.Spec : Prop :=
  ∀ n, P6748055934701396520.a n = A157672 (n + 2)

end A157672

/-! ## A157672.P7851936305973785251

`A337106(n+2)/2`
-/

namespace A157672.P7851936305973785251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A337106 (n + 2) : ℚ) / 2

end

end A157672.P7851936305973785251

namespace A157672

/-- `A337106(n+2)/2` -/
def P7851936305973785251.Spec : Prop :=
  ∀ n, P7851936305973785251.a n = (A157672 (n + 2) : ℚ)

end A157672

/-! ## A157672.P9739599833388574350

`floor(A153823(n+2)/2)`
-/

namespace A157672.P9739599833388574350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A153823 (n + 2) : ℚ) / 2⌋

end

end A157672.P9739599833388574350

namespace A157672

/-- `floor(A153823(n+2)/2)` -/
def P9739599833388574350.Spec : Prop :=
  ∀ n, P9739599833388574350.a n = A157672 (n + 2)

end A157672

/-!
# A157673: First differences of A157107.

The programs for A157673, there is no canonical definition to state claims against.
-/

/-! ## A157673.P5463739720577726722

`Δ[A157107(1+n)]`
-/

namespace A157673.P5463739720577726722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157107 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157673.P5463739720577726722

/-! ## A157673.P67920146998419962

`A157107(n+2)-A157107(n+1)`
-/

namespace A157673.P67920146998419962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157107 (n + 2) - A157107 (n + 1)

end

end A157673.P67920146998419962

/-!
# A157675: G.f.: A(x) = exp( Sum_{n>=1} A(2^n*x)^n * x^n/n ).

The programs for A157675, there is no canonical definition to state claims against.
-/

/-! ## A157675.P3854612081939082989

`A032846(A203006(n+1))-n`
-/

namespace A157675.P3854612081939082989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032846 (A203006 (n + 1)).toNat - (n : ℤ)

end

end A157675.P3854612081939082989

/-! ## A157675.P5497082919548593454

`A076313(n)+A032846(A203006(n+1))`
-/

namespace A157675.P5497082919548593454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076313 n + A032846 (A203006 (n + 1)).toNat

end

end A157675.P5497082919548593454

/-!
# A157676: Numbers n such that n + (product of digits of n) is prime.

The programs for A157676, the canonical program `A157676.P11432069983648412574` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157676 has offset 1).

The definition of A157676 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 874 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157676.P2853316923196617169

`eq[1, A107286(A007954(n)+n)]`
-/

namespace A157676.P2853316923196617169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107286 (A007954 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157676.P2853316923196617169

namespace A157676

/-- `eq[1, A107286(A007954(n)+n)]` -/
def P2853316923196617169.Spec : Prop :=
  ∀ n, (P2853316923196617169.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P11432069983648412574

`eq[1, A309892(A007954(n)+n)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A157676

/-- `eq[1, A309892(A007954(n)+n)]` -/
def P11432069983648412574.Spec : Prop :=
  ∀ n, (P11432069983648412574.a n : ℤ) = A157676 (n + 1)

theorem P11432069983648412574.correct : P11432069983648412574.Spec := by
  intro n
  simp only [A157676, Nat.add_sub_cancel]

end A157676

/-! ## A157676.P14620894702623235697

`eq[2, A000005(A028310(n)+A007954(n))]`
-/

namespace A157676.P14620894702623235697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A028310 n + A007954 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157676.P14620894702623235697

namespace A157676

/-- `eq[2, A000005(A028310(n)+A007954(n))]` -/
def P14620894702623235697.Spec : Prop :=
  ∀ n, (P14620894702623235697.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P12981482336390491504

`eq[A160094(n+2), A328847(A230099(n))]`
-/

namespace A157676.P12981482336390491504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160094 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328847 (A230099 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A157676.P12981482336390491504

namespace A157676

/-- `eq[A160094(n+2), A328847(A230099(n))]` -/
def P12981482336390491504.Spec : Prop :=
  ∀ n, (P12981482336390491504.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P3319845408577888332

`eq[0, A007920(A230099(n))]`
-/

namespace A157676.P3319845408577888332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A230099 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157676.P3319845408577888332

namespace A157676

/-- `eq[0, A007920(A230099(n))]` -/
def P3319845408577888332.Spec : Prop :=
  ∀ n, (P3319845408577888332.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P14124964943027636613

`eq[1, A003415(A007954(n)+n)]`
-/

namespace A157676.P14124964943027636613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A007954 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157676.P14124964943027636613

namespace A157676

/-- `eq[1, A003415(A007954(n)+n)]` -/
def P14124964943027636613.Spec : Prop :=
  ∀ n, (P14124964943027636613.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P2126352634500899684

`eq[1, A032741(A007954(n)+n)]`
-/

namespace A157676.P2126352634500899684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A007954 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157676.P2126352634500899684

namespace A157676

/-- `eq[1, A032741(A007954(n)+n)]` -/
def P2126352634500899684.Spec : Prop :=
  ∀ n, (P2126352634500899684.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P8525785263858137098

`eq[1, A078898(A007954(n)+n)]`
-/

namespace A157676.P8525785263858137098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A007954 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157676.P8525785263858137098

namespace A157676

/-- `eq[1, A078898(A007954(n)+n)]` -/
def P8525785263858137098.Spec : Prop :=
  ∀ n, (P8525785263858137098.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P6550712179141546301

`eq[1, A104725(A007954(n)+n)]`
-/

namespace A157676.P6550712179141546301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104725 (A007954 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157676.P6550712179141546301

namespace A157676

/-- `eq[1, A104725(A007954(n)+n)]` -/
def P6550712179141546301.Spec : Prop :=
  ∀ n, (P6550712179141546301.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P10667240005273783143

`eq[1, A105700(A007954(n)+n)]`
-/

namespace A157676.P10667240005273783143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 (A007954 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157676.P10667240005273783143

namespace A157676

/-- `eq[1, A105700(A007954(n)+n)]` -/
def P10667240005273783143.Spec : Prop :=
  ∀ n, (P10667240005273783143.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P11070677705642675851

`eq[2, A073855(A007954(n)+n)]`
-/

namespace A157676.P11070677705642675851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073855 (A007954 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157676.P11070677705642675851

namespace A157676

/-- `eq[2, A073855(A007954(n)+n)]` -/
def P11070677705642675851.Spec : Prop :=
  ∀ n, (P11070677705642675851.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P3282720159516847142

`eq[A000034(n), A073855(A230099(n))]`
-/

namespace A157676.P3282720159516847142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073855 (A230099 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A157676.P3282720159516847142

namespace A157676

/-- `eq[A000034(n), A073855(A230099(n))]` -/
def P3282720159516847142.Spec : Prop :=
  ∀ n, (P3282720159516847142.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P6391426315765548435

`eq[A040000(n), A073855(A230099(n))]`
-/

namespace A157676.P6391426315765548435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073855 (A230099 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A157676.P6391426315765548435

namespace A157676

/-- `eq[A040000(n), A073855(A230099(n))]` -/
def P6391426315765548435.Spec : Prop :=
  ∀ n, (P6391426315765548435.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P17536866225657676804

`eq[A032741(A230099(n)), A254651(n)]`
-/

namespace A157676.P17536866225657676804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A230099 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254651 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A157676.P17536866225657676804

namespace A157676

/-- `eq[A032741(A230099(n)), A254651(n)]` -/
def P17536866225657676804.Spec : Prop :=
  ∀ n, (P17536866225657676804.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P5398990695697134303

`eq[A000007(n), A325142(A230099(n))]`
-/

namespace A157676.P5398990695697134303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325142 (A230099 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A157676.P5398990695697134303

namespace A157676

/-- `eq[A000007(n), A325142(A230099(n))]` -/
def P5398990695697134303.Spec : Prop :=
  ∀ n, (P5398990695697134303.a n : ℤ) = A157676 (n + 1)

end A157676

/-! ## A157676.P6735193457829330115

`eq[2, A000005(A028310(A007954(n)+n))]`
-/

namespace A157676.P6735193457829330115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A028310 (A007954 n + (n : ℤ)).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157676.P6735193457829330115

namespace A157676

/-- `eq[2, A000005(A028310(A007954(n)+n))]` -/
def P6735193457829330115.Spec : Prop :=
  ∀ n, (P6735193457829330115.a n : ℤ) = A157676 (n + 1)

end A157676

/-!
# A157677: Primes p such that p + (product of digits of p) is also prime.

The programs for A157677, the canonical program `A157677.P12491241583980738230` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157677 has offset 1).

The definition of A157677 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5908 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157677.P12491241583980738230

`p?[A157676(n+1)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A157677

/-- `p?[A157676(n+1)]` -/
def P12491241583980738230.Spec : Prop :=
  ∀ n, P12491241583980738230.a n = A157677 (n + 1)

theorem P12491241583980738230.correct : P12491241583980738230.Spec := by
  intro n
  simp only [A157677, Nat.add_sub_cancel]

end A157677

/-! ## A157677.P16611965729084722469

`∩[A071621(n+1), A157676(n+1)]`
-/

namespace A157677.P16611965729084722469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P16611965729084722469

namespace A157677

/-- `∩[A071621(n+1), A157676(n+1)]` -/
def P16611965729084722469.Spec : Prop :=
  ∀ n, (P16611965729084722469.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P15666461770190790538

`∩[A157676(n+1), A157996(n+1)]`
-/

namespace A157677.P15666461770190790538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P15666461770190790538

namespace A157677

/-- `∩[A157676(n+1), A157996(n+1)]` -/
def P15666461770190790538.Spec : Prop :=
  ∀ n, (P15666461770190790538.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P8044122596034585482

`∩[A108719(n+1), A157676(n+1)]`
-/

namespace A157677.P8044122596034585482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P8044122596034585482

namespace A157677

/-- `∩[A108719(n+1), A157676(n+1)]` -/
def P8044122596034585482.Spec : Prop :=
  ∀ n, (P8044122596034585482.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P9290956487142029245

`∩[A004139(n+1), A157676(n+1)]`
-/

namespace A157677.P9290956487142029245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P9290956487142029245

namespace A157677

/-- `∩[A004139(n+1), A157676(n+1)]` -/
def P9290956487142029245.Spec : Prop :=
  ∀ n, (P9290956487142029245.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P14195950307993726170

`∩[A045319(n+1), A157676(n+1)]`
-/

namespace A157677.P14195950307993726170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P14195950307993726170

namespace A157677

/-- `∩[A045319(n+1), A157676(n+1)]` -/
def P14195950307993726170.Spec : Prop :=
  ∀ n, (P14195950307993726170.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P7331511717937189645

`∩[A045344(n+1), A157676(n+1)]`
-/

namespace A157677.P7331511717937189645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P7331511717937189645

namespace A157677

/-- `∩[A045344(n+1), A157676(n+1)]` -/
def P7331511717937189645.Spec : Prop :=
  ∀ n, (P7331511717937189645.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P17410077326755854416

`∩[A065091(n+1), A157676(n+1)]`
-/

namespace A157677.P17410077326755854416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P17410077326755854416

namespace A157677

/-- `∩[A065091(n+1), A157676(n+1)]` -/
def P17410077326755854416.Spec : Prop :=
  ∀ n, (P17410077326755854416.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P15029178145045519621

`∩[A000040(n+1), A157676(n+1)]`
-/

namespace A157677.P15029178145045519621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P15029178145045519621

namespace A157677

/-- `∩[A000040(n+1), A157676(n+1)]` -/
def P15029178145045519621.Spec : Prop :=
  ∀ n, (P15029178145045519621.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P2080804101778661341

`∩[A083249(n+1), A157676(n+1)]`
-/

namespace A157677.P2080804101778661341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P2080804101778661341

namespace A157677

/-- `∩[A083249(n+1), A157676(n+1)]` -/
def P2080804101778661341.Spec : Prop :=
  ∀ n, (P2080804101778661341.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P10296912101501766339

`∩[A093515(n+1), A157676(n+1)]`
-/

namespace A157677.P10296912101501766339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P10296912101501766339

namespace A157677

/-- `∩[A093515(n+1), A157676(n+1)]` -/
def P10296912101501766339.Spec : Prop :=
  ∀ n, (P10296912101501766339.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P7622372901508345138

`∩[A116974(n+1), A157676(n+1)]`
-/

namespace A157677.P7622372901508345138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P7622372901508345138

namespace A157677

/-- `∩[A116974(n+1), A157676(n+1)]` -/
def P7622372901508345138.Spec : Prop :=
  ∀ n, (P7622372901508345138.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P9785316458056275850

`∩[A157676(n+1), A161346(n+1)]`
-/

namespace A157677.P9785316458056275850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161346 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P9785316458056275850

namespace A157677

/-- `∩[A157676(n+1), A161346(n+1)]` -/
def P9785316458056275850.Spec : Prop :=
  ∀ n, (P9785316458056275850.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P5535854422242628655

`∩[A157676(n+1), A162788(n+1)]`
-/

namespace A157677.P5535854422242628655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162788 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P5535854422242628655

namespace A157677

/-- `∩[A157676(n+1), A162788(n+1)]` -/
def P5535854422242628655.Spec : Prop :=
  ∀ n, (P5535854422242628655.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P5133752558890335224

`∩[A051948(n+1), A157676(n+1)]`
-/

namespace A157677.P5133752558890335224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P5133752558890335224

namespace A157677

/-- `∩[A051948(n+1), A157676(n+1)]` -/
def P5133752558890335224.Spec : Prop :=
  ∀ n, (P5133752558890335224.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P16541280908260796172

`∩[A053813(n+1), A157676(n+1)]`
-/

namespace A157677.P16541280908260796172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P16541280908260796172

namespace A157677

/-- `∩[A053813(n+1), A157676(n+1)]` -/
def P16541280908260796172.Spec : Prop :=
  ∀ n, (P16541280908260796172.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P2779037164216686638

`∩[A140826(n+1), A157676(n+1)]`
-/

namespace A157677.P2779037164216686638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140826 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P2779037164216686638

namespace A157677

/-- `∩[A140826(n+1), A157676(n+1)]` -/
def P2779037164216686638.Spec : Prop :=
  ∀ n, (P2779037164216686638.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P2525213217497138612

`∩[A064728(n+1), A157676(n+1)]`
-/

namespace A157677.P2525213217497138612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064728 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P2525213217497138612

namespace A157677

/-- `∩[A064728(n+1), A157676(n+1)]` -/
def P2525213217497138612.Spec : Prop :=
  ∀ n, (P2525213217497138612.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P8160417445797856705

`∩[A066542(n+1), A157676(n+1)]`
-/

namespace A157677.P8160417445797856705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P8160417445797856705

namespace A157677

/-- `∩[A066542(n+1), A157676(n+1)]` -/
def P8160417445797856705.Spec : Prop :=
  ∀ n, (P8160417445797856705.a n : ℤ) = A157677 (n + 1)

end A157677

/-! ## A157677.P7550981654816629185

`∩[A053577(n+1), A157676(n+1)]`
-/

namespace A157677.P7550981654816629185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157676 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157677.P7550981654816629185

namespace A157677

/-- `∩[A053577(n+1), A157676(n+1)]` -/
def P7550981654816629185.Spec : Prop :=
  ∀ n, (P7550981654816629185.a n : ℤ) = A157677 (n + 1)

end A157677

/-!
# A157679: Number of subtrees of a complete binary tree.

The programs for A157679, the canonical program `A157679.P6979376721733342763` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157679 has offset 0).

The definition of A157679 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157679.P6979376721733342763

`(1+a(floor((n-1)/2)))*(1+a(ceil((n-1)/2)))` with `a(0)=0`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157679

/-- `(1+a(floor((n-1)/2)))*(1+a(ceil((n-1)/2)))` -/
def P6979376721733342763.Spec : Prop :=
  ∀ n, (P6979376721733342763.a n : ℤ) = A157679 n

theorem P6979376721733342763.correct : P6979376721733342763.Spec := by
  intro n
  simp only [A157679]

end A157679

/-! ## A157679.P2401360751738314173

`A005468(1+n)-1`
-/

namespace A157679.P2401360751738314173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005468 (1 + n) - 1

end

end A157679.P2401360751738314173

namespace A157679

/-- `A005468(1+n)-1` -/
def P2401360751738314173.Spec : Prop :=
  ∀ n, P2401360751738314173.a n = A157679 n

end A157679

/-! ## A157679.P8419342419878050751

`record[A005468(A328399(n))-1]`
-/

namespace A157679.P8419342419878050751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005468 (A328399 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157679.P8419342419878050751

namespace A157679

/-- `record[A005468(A328399(n))-1]` -/
def P8419342419878050751.Spec : Prop :=
  ∀ n, P8419342419878050751.a n = A157679 n

end A157679

/-! ## A157679.P16037283831345939202

`A023443(A005468(n+1))`
-/

namespace A157679.P16037283831345939202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A005468 (n + 1)).toNat

end

end A157679.P16037283831345939202

namespace A157679

/-- `A023443(A005468(n+1))` -/
def P16037283831345939202.Spec : Prop :=
  ∀ n, P16037283831345939202.a n = A157679 n

end A157679

/-!
# A157680: Least significant decimal digit of A157644(n).

The programs for A157680, there is no canonical definition to state claims against.
-/

/-! ## A157680.P13646327030645585406

`A157644(n+1)%10`
-/

namespace A157680.P13646327030645585406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157644 (n + 1)) 10

end

end A157680.P13646327030645585406

/-! ## A157680.P13724069520461152215

`(A157763(n)+a(n-1))%10` with `a(0)=9`
-/

namespace A157680.P13724069520461152215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  Int.tmod (A157763 n + a (n - 1)) 10

end

end A157680.P13724069520461152215

/-! ## A157680.P10888941091014286347

`A010879(A157644(n+1))`
-/

namespace A157680.P10888941091014286347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (A157644 (n + 1)).toNat

end

end A157680.P10888941091014286347

/-! ## A157680.P16189024176757898464

`∑[A157763(A028310(n))]%10`
-/

namespace A157680.P16189024176757898464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 10

end

end A157680.P16189024176757898464

/-! ## A157680.P6090493375254038004

`record[A157644(A134478(n))]%10`
-/

namespace A157680.P6090493375254038004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157644 (A134478 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 10

end

end A157680.P6090493375254038004

/-! ## A157680.P15436645197568190434

`∑[A157763(A134478(∑[n]))]%10`
-/

namespace A157680.P15436645197568190434
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A134478 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 10

end

end A157680.P15436645197568190434

/-! ## A157680.P10000407837763518396

`∑[A157763(A193739(∑[n]))]%10`
-/

namespace A157680.P10000407837763518396
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A193739 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 10

end

end A157680.P10000407837763518396

/-! ## A157680.P2064849574706972411

`∑[A157763(A123108(2*n))]%10`
-/

namespace A157680.P2064849574706972411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A123108 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 10

end

end A157680.P2064849574706972411

/-! ## A157680.P10183582657133975496

`∑[A157763(A000007(n)+n)]%10`
-/

namespace A157680.P10183582657133975496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 10

end

end A157680.P10183582657133975496

/-! ## A157680.P8334873208217680559

`∑[A157763(A101279(2*n+1))]%10`
-/

namespace A157680.P8334873208217680559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A101279 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 10

end

end A157680.P8334873208217680559

/-! ## A157680.P8575741863963112712

`∑[A157763(A008458(n)-5*n)]%10`
-/

namespace A157680.P8575741863963112712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A008458 n - (5 * n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 10

end

end A157680.P8575741863963112712

/-! ## A157680.P2295633911756243799

`∑[A157763(A137734(n²))]%10`
-/

namespace A157680.P2295633911756243799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157763 (A137734 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 10

end

end A157680.P2295633911756243799

/-!
# A157681: Fibonacci sequence beginning 29, 31.

The programs for A157681, the canonical program `A157681.P3532926400889605144` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157681 has offset 1).

The definition of A157681 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A157681.anchor : A157681 1 = 29 ∧ A157681 2 = 31 ∧ ∀ n, 1 ≤ n → A157681 (n + 2) = A157681 (n + 1) + A157681 n` in `Proof.A157.A157681`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157681.P10187704694152245374

`ogf((29+2x)/(1-x-x^2))`
-/

namespace A157681.P10187704694152245374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [29, 2] [1, -1, -1] n

end

end A157681.P10187704694152245374

namespace A157681

/-- `ogf((29+2x)/(1-x-x^2))` -/
def P10187704694152245374.Spec : Prop :=
  ∀ n, P10187704694152245374.a n = A157681 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10187704694152245374.correct : P10187704694152245374.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157681, Nat.add_sub_cancel, A157681.P10187704694152245374.a, A157681.P3532926400889605144.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157681

/-! ## A157681.P3532926400889605144

`a(n-1)+a(n-2)` with `a(0)=29, a(1)=31`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157681

/-- `a(n-1)+a(n-2)` -/
def P3532926400889605144.Spec : Prop :=
  ∀ n, (P3532926400889605144.a n : ℤ) = A157681 (n + 1)

theorem P3532926400889605144.correct : P3532926400889605144.Spec := by
  intro n
  simp only [A157681, Nat.add_sub_cancel]

end A157681

/-! ## A157681.P15018953528508185928

`27*A000045(n+1)+2*A000045(n+2)`
-/

namespace A157681.P15018953528508185928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  27 * A000045 (n + 1) + 2 * A000045 (n + 2)

end

end A157681.P15018953528508185928

namespace A157681

/-- `27*A000045(n+1)+2*A000045(n+2)` -/
def P15018953528508185928.Spec : Prop :=
  ∀ n, P15018953528508185928.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15018953528508185928.correct : P15018953528508185928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P15018953528508185928.a, A157681.P3532926400889605144.a] [A000045, A000045.P11838749114346432762.a]

end A157681

/-! ## A157681.P2963235038662687496

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=27, a(1)=-2`
-/

namespace A157681.P2963235038662687496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [27, -2] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A157681.P2963235038662687496

namespace A157681

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P2963235038662687496.Spec : Prop :=
  ∀ n, P2963235038662687496.a n = A157681 (n + 1)

end A157681

/-! ## A157681.P17996860663619503785

`A190994(n+2)`
-/

namespace A157681.P17996860663619503785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190994 (n + 2)

end

end A157681.P17996860663619503785

namespace A157681

/-- `A190994(n+2)` -/
def P17996860663619503785.Spec : Prop :=
  ∀ n, P17996860663619503785.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17996860663619503785.correct : P17996860663619503785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P17996860663619503785.a, A157681.P3532926400889605144.a] [A190994, A190994.P9575713649519499419.a]

end A157681

/-! ## A157681.P16111708172321656245

`record[A190994(abs(2-n))]`
-/

namespace A157681.P16111708172321656245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190994 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157681.P16111708172321656245

namespace A157681

/-- `record[A190994(abs(2-n))]` -/
def P16111708172321656245.Spec : Prop :=
  ∀ n, P16111708172321656245.a n = A157681 (n + 1)

end A157681

/-! ## A157681.P15588282440127619921

`A393414(n)+A022093(n)`
-/

namespace A157681.P15588282440127619921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393414 n + A022093 n

end

end A157681.P15588282440127619921

namespace A157681

/-- `A393414(n)+A022093(n)` -/
def P15588282440127619921.Spec : Prop :=
  ∀ n, P15588282440127619921.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15588282440127619921.correct : P15588282440127619921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P15588282440127619921.a, A157681.P3532926400889605144.a] [A022093, A022093.P316154037428549231.a, A393414, A393414.P10739002018828388705.a, A000045, A000045.P11838749114346432762.a]

end A157681

/-! ## A157681.P3271193170867254624

`A022399(n+1)+A000045(n)`
-/

namespace A157681.P3271193170867254624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022399 (n + 1) + A000045 n

end

end A157681.P3271193170867254624

namespace A157681

/-- `A022399(n+1)+A000045(n)` -/
def P3271193170867254624.Spec : Prop :=
  ∀ n, P3271193170867254624.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3271193170867254624.correct : P3271193170867254624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P3271193170867254624.a, A157681.P3532926400889605144.a] [A000045, A000045.P11838749114346432762.a, A022399, A022399.P4935257256329762216.a]

end A157681

/-! ## A157681.P8289133535192746566

`A022362(n+1)+A000032(n+1)`
-/

namespace A157681.P8289133535192746566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022362 (n + 1) + A000032 (n + 1)

end

end A157681.P8289133535192746566

namespace A157681

/-- `A022362(n+1)+A000032(n+1)` -/
def P8289133535192746566.Spec : Prop :=
  ∀ n, P8289133535192746566.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8289133535192746566.correct : P8289133535192746566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P8289133535192746566.a, A157681.P3532926400889605144.a] [A000032, A000032.P8352177345629330861.a, A022362, A022362.P11876149498119894087.a, A000045, A000045.P11838749114346432762.a]

end A157681

/-! ## A157681.P9293652551344103761

`A022376(n+1)+A000045(n+1)`
-/

namespace A157681.P9293652551344103761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022376 (n + 1) + A000045 (n + 1)

end

end A157681.P9293652551344103761

namespace A157681

/-- `A022376(n+1)+A000045(n+1)` -/
def P9293652551344103761.Spec : Prop :=
  ∀ n, P9293652551344103761.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9293652551344103761.correct : P9293652551344103761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P9293652551344103761.a, A157681.P3532926400889605144.a] [A000045, A000045.P11838749114346432762.a, A022376, A022376.P18117227960282036275.a, A022104, A022104.P4204111084182463687.a]

end A157681

/-! ## A157681.P5759894321275275188

`A022362(n+1)+A000204(n+1)`
-/

namespace A157681.P5759894321275275188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022362 (n + 1) + A000204 (n + 1)

end

end A157681.P5759894321275275188

namespace A157681

/-- `A022362(n+1)+A000204(n+1)` -/
def P5759894321275275188.Spec : Prop :=
  ∀ n, P5759894321275275188.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5759894321275275188.correct : P5759894321275275188.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P5759894321275275188.a, A157681.P3532926400889605144.a] [A000204, A000204.P16665566879852712575.a, A022362, A022362.P11876149498119894087.a, A000045, A000045.P11838749114346432762.a]

end A157681

/-! ## A157681.P546058273491883282

`A022395(n+1)+A000285(n+1)`
-/

namespace A157681.P546058273491883282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022395 (n + 1) + A000285 (n + 1)

end

end A157681.P546058273491883282

namespace A157681

/-- `A022395(n+1)+A000285(n+1)` -/
def P546058273491883282.Spec : Prop :=
  ∀ n, P546058273491883282.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P546058273491883282.correct : P546058273491883282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P546058273491883282.a, A157681.P3532926400889605144.a] [A000285, A000285.P4375140302630972773.a, A022395, A022395.P4004029521583966980.a, A000045, A000045.P11838749114346432762.a]

end A157681

/-! ## A157681.P1569825224520930435

`A022105(n+1)+A022104(n+1)`
-/

namespace A157681.P1569825224520930435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022105 (n + 1) + A022104 (n + 1)

end

end A157681.P1569825224520930435

namespace A157681

/-- `A022105(n+1)+A022104(n+1)` -/
def P1569825224520930435.Spec : Prop :=
  ∀ n, P1569825224520930435.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1569825224520930435.correct : P1569825224520930435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P1569825224520930435.a, A157681.P3532926400889605144.a] [A022104, A022104.P4204111084182463687.a, A022105, A022105.P6847273964616847296.a]

end A157681

/-! ## A157681.P16071768279378965451

`A022106(n+1)+A022103(n+1)`
-/

namespace A157681.P16071768279378965451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022106 (n + 1) + A022103 (n + 1)

end

end A157681.P16071768279378965451

namespace A157681

/-- `A022106(n+1)+A022103(n+1)` -/
def P16071768279378965451.Spec : Prop :=
  ∀ n, P16071768279378965451.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16071768279378965451.correct : P16071768279378965451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P16071768279378965451.a, A157681.P3532926400889605144.a] [A022103, A022103.P11139306393898818098.a, A022106, A022106.P14518379427665981254.a]

end A157681

/-! ## A157681.P18128774349715628385

`A022108(n+1)+A022101(n+1)`
-/

namespace A157681.P18128774349715628385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022108 (n + 1) + A022101 (n + 1)

end

end A157681.P18128774349715628385

namespace A157681

/-- `A022108(n+1)+A022101(n+1)` -/
def P18128774349715628385.Spec : Prop :=
  ∀ n, P18128774349715628385.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18128774349715628385.correct : P18128774349715628385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P18128774349715628385.a, A157681.P3532926400889605144.a] [A022101, A022101.P15823990390624724794.a, A022108, A022108.P5371419221732561044.a]

end A157681

/-! ## A157681.P7389089641506818299

`A022109(n+1)+A022100(n+1)`
-/

namespace A157681.P7389089641506818299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022109 (n + 1) + A022100 (n + 1)

end

end A157681.P7389089641506818299

namespace A157681

/-- `A022109(n+1)+A022100(n+1)` -/
def P7389089641506818299.Spec : Prop :=
  ∀ n, P7389089641506818299.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7389089641506818299.correct : P7389089641506818299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P7389089641506818299.a, A157681.P3532926400889605144.a] [A022100, A022100.P15671973216480644968.a, A022109, A022109.P11700321204358946792.a]

end A157681

/-! ## A157681.P1085715736124220552

`A022110(n+1)+A022099(n+1)`
-/

namespace A157681.P1085715736124220552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022110 (n + 1) + A022099 (n + 1)

end

end A157681.P1085715736124220552

namespace A157681

/-- `A022110(n+1)+A022099(n+1)` -/
def P1085715736124220552.Spec : Prop :=
  ∀ n, P1085715736124220552.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1085715736124220552.correct : P1085715736124220552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P1085715736124220552.a, A157681.P3532926400889605144.a] [A022099, A022099.P12234569651380880048.a, A022110, A022110.P154848386883198209.a]

end A157681

/-! ## A157681.P17418186967006706209

`A022348(n+1)+A022117(n+1)`
-/

namespace A157681.P17418186967006706209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022348 (n + 1) + A022117 (n + 1)

end

end A157681.P17418186967006706209

namespace A157681

/-- `A022348(n+1)+A022117(n+1)` -/
def P17418186967006706209.Spec : Prop :=
  ∀ n, P17418186967006706209.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17418186967006706209.correct : P17418186967006706209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P17418186967006706209.a, A157681.P3532926400889605144.a] [A022117, A022117.P18148123015461175005.a, A022348, A022348.P5230939691613285964.a, A000045, A000045.P11838749114346432762.a]

end A157681

/-! ## A157681.P17252995496916749371

`A022354(n+1)+A022114(n+1)`
-/

namespace A157681.P17252995496916749371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022354 (n + 1) + A022114 (n + 1)

end

end A157681.P17252995496916749371

namespace A157681

/-- `A022354(n+1)+A022114(n+1)` -/
def P17252995496916749371.Spec : Prop :=
  ∀ n, P17252995496916749371.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17252995496916749371.correct : P17252995496916749371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P17252995496916749371.a, A157681.P3532926400889605144.a] [A022114, A022114.P15720088611097492502.a, A022354, A022354.P2497390260056676203.a, A000045, A000045.P11838749114346432762.a]

end A157681

/-! ## A157681.P18301258320418304222

`A152163(n+1)+A022400(n+1)`
-/

namespace A157681.P18301258320418304222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 (n + 1) + A022400 (n + 1)

end

end A157681.P18301258320418304222

namespace A157681

/-- `A152163(n+1)+A022400(n+1)` -/
def P18301258320418304222.Spec : Prop :=
  ∀ n, P18301258320418304222.a n = A157681 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18301258320418304222.correct : P18301258320418304222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157681] [A157681.P18301258320418304222.a, A157681.P3532926400889605144.a] [A022400, A022400.P11786219680503181345.a, A152163, A152163.P15912959983015136417.a, A000045, A000045.P11838749114346432762.a]

end A157681

/-!
# A157684: a(n)=#{1<=k<=n : [K(k),K(k+1)]=[1,2]} where K=A000002.

The programs for A157684, there is no canonical definition to state claims against.
-/

/-! ## A157684.P10433112968800522252

`floor(A156253(2+n)/2)`
-/

namespace A157684.P10433112968800522252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A156253 (2 + n) : ℚ) / 2⌋

end

end A157684.P10433112968800522252

/-! ## A157684.P7932020820921741068

`ceil(A156351(1+n)/2)`
-/

namespace A157684.P7932020820921741068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A156351 (1 + n) : ℚ) / 2⌉

end

end A157684.P7932020820921741068

/-! ## A157684.P5464663024809371939

`round(A156351(n+1)/2)`
-/

namespace A157684.P5464663024809371939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A156351 (n + 1) : ℚ) / 2)

end

end A157684.P5464663024809371939

/-! ## A157684.P2568118860598083394

`∑[7%A100808(n+2)]`
-/

namespace A157684.P2568118860598083394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 7 (A100808 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157684.P2568118860598083394

/-! ## A157684.P11349266711017637544

`fp[A156243(n+1)-1]`
-/

namespace A157684.P11349266711017637544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156243 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A157684.P11349266711017637544

/-! ## A157684.P14492254170389646968

`∑[ceil(sin(A054354(n+1)))]`
-/

namespace A157684.P14492254170389646968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin (A054354 (n + 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157684.P14492254170389646968

/-! ## A157684.P14834555006121182577

`ceil(∑[A156728(n+1)/2])`
-/

namespace A157684.P14834555006121182577
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156728 (n + 1) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A157684.P14834555006121182577

/-! ## A157684.P17669041740239460909

`∑[char[A054353(or(1, n))-1]]`
-/

namespace A157684.P17669041740239460909
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054353 (Nat.lor 1 n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157684.P17669041740239460909

/-! ## A157684.P7794457860521939308

`round((A078880(n+1)+n)/3)`
-/

namespace A157684.P7794457860521939308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A078880 (n + 1) + (n : ℤ) : ℚ) / 3)

end

end A157684.P7794457860521939308

/-! ## A157684.P15467953295126062970

`∑[ceil(Δ[A000002(n+1)/2])]`
-/

namespace A157684.P15467953295126062970
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000002 (n + 1) : ℚ) / 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f2 (n + 1) - f2 n⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157684.P15467953295126062970

/-!
# A157685: a(n)=#{1<=k<=n : [K(k),K(k+1)]=[2,1]} where K=A000002.

The programs for A157685, there is no canonical definition to state claims against.
-/

/-! ## A157685.P13942661690313872993

`floor(A156351(1+n)/2)`
-/

namespace A157685.P13942661690313872993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A156351 (1 + n) : ℚ) / 2⌋

end

end A157685.P13942661690313872993

/-! ## A157685.P4696787965725157900

`fp[A156242(n+1)-1]`
-/

namespace A157685.P4696787965725157900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156242 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A157685.P4696787965725157900

/-! ## A157685.P7158643939270374181

`floor(sinh(log(A156253(n+2))))`
-/

namespace A157685.P7158643939270374181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh (Real.log (A156253 (n + 2) : ℝ))⌋

end

end A157685.P7158643939270374181

/-! ## A157685.P3662179265614891815

`∑[floor(atan(A249094(n+2)))]`
-/

namespace A157685.P3662179265614891815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (A249094 (n + 2) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157685.P3662179265614891815

/-! ## A157685.P14437017328789305914

`floor(∑[A156728(n+1)/2])`
-/

namespace A157685.P14437017328789305914
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156728 (n + 1) : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A157685.P14437017328789305914

/-! ## A157685.P9158401430687920262

`∑[dr(and(10, A054354(n+1)))]`
-/

namespace A157685.P9158401430687920262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Int.land 10 (A054354 (n + 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157685.P9158401430687920262

/-! ## A157685.P16849422501614223397

`∑[ceil(Δ[1/A000002(n+1)])]`
-/

namespace A157685.P16849422501614223397
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A000002 (n + 1) : ℚ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f2 (n + 1) - f2 n⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157685.P16849422501614223397

/-! ## A157685.P17683303425942536312

`floor(∑[7%A078929(n+1)]/2)`
-/

namespace A157685.P17683303425942536312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 7 (A078929 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2⌋

end

end A157685.P17683303425942536312

/-! ## A157685.P3460806714085380816

`A004526(A156351(n+1))`
-/

namespace A157685.P3460806714085380816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A156351 (n + 1)).toNat

end

end A157685.P3460806714085380816

/-! ## A157685.P1885964525213811907

`A156351(n+1)-A157684(n+1)`
-/

namespace A157685.P1885964525213811907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156351 (n + 1) - A157684 (n + 1)

end

end A157685.P1885964525213811907

/-!
# A157686: a(n) = A157684(n) - A157685(n).

The programs for A157686, the canonical program `A157686.P7495774716437211567` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157686 has offset 1).

The definition of A157686 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157686.P5676401754997310983

`A157684(n+1)-A157685(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A157686.P5676401754997310983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157684 (n + 1) - A157685 (n + 1)

end

end A157686.P5676401754997310983

namespace A157686

/-- `A157684(n+1)-A157685(n+1)` -/
def P5676401754997310983.Spec : Prop :=
  ∀ n, P5676401754997310983.a n = A157686 (n + 1)

end A157686

/-! ## A157686.P10550853290668117169

`log2(runs[a(n-2)+gcd(2, a(a(n-1)-1))])` with `a(0)=1, a(1)=1`
-/

namespace A157686.P10550853290668117169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) + Nat.gcd 2 (f1 (f1 (n - 1) - 1))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℝ)

end

end A157686.P10550853290668117169

namespace A157686

/-- `log2(runs[a(n-2)+gcd(2, a(a(n-1)-1))])` -/
def P10550853290668117169.Spec : Prop :=
  ∀ n, P10550853290668117169.a n = (A157686 (n + 1) : ℝ)

end A157686

/-! ## A157686.P9607728184860918394

`runs[a(n-(a(a(n-2))%2+1))+1]-1` with `a(0)=1, a(1)=1`
-/

namespace A157686.P9607728184860918394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - (f1 (f1 (n - 2)) % 2 + 1)) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) - 1

end

end A157686.P9607728184860918394

namespace A157686

/-- `runs[a(n-(a(a(n-2))%2+1))+1]-1` -/
def P9607728184860918394.Spec : Prop :=
  ∀ n, P9607728184860918394.a n = A157686 (n + 1)

end A157686

/-! ## A157686.P6704380573496028379

`(1-runs[a(n-2)-(a(a(n-1)-1)%2-2)])²` with `a(0)=1, a(1)=1`
-/

namespace A157686.P6704380573496028379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - (Int.tmod (f1 (f1 (n - 1) - 1).toNat) 2 - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ)) ^ 2

end

end A157686.P6704380573496028379

namespace A157686

/-- `(1-runs[a(n-2)-(a(a(n-1)-1)%2-2)])²` -/
def P6704380573496028379.Spec : Prop :=
  ∀ n, P6704380573496028379.a n = A157686 (n + 1)

end A157686

/-! ## A157686.P5323664277282502727

`log2(A078880(n+1))`
-/

namespace A157686.P5323664277282502727
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A078880 (n + 1) : ℝ)

end

end A157686.P5323664277282502727

namespace A157686

/-- `log2(A078880(n+1))` -/
def P5323664277282502727.Spec : Prop :=
  ∀ n, P5323664277282502727.a n = (A157686 (n + 1) : ℝ)

end A157686

/-! ## A157686.P8126362082487996386

`log2(A000002(n+2))`
-/

namespace A157686.P8126362082487996386
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A000002 (n + 2) : ℝ)

end

end A157686.P8126362082487996386

namespace A157686

/-- `log2(A000002(n+2))` -/
def P8126362082487996386.Spec : Prop :=
  ∀ n, P8126362082487996386.a n = (A157686 (n + 1) : ℝ)

end A157686

/-! ## A157686.P3460109161892210895

`∑[A054354(n+1)]`
-/

namespace A157686.P3460109161892210895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054354 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157686.P3460109161892210895

namespace A157686

/-- `∑[A054354(n+1)]` -/
def P3460109161892210895.Spec : Prop :=
  ∀ n, P3460109161892210895.a n = A157686 (n + 1)

end A157686

/-! ## A157686.P16533901922339688603

`2-A088569(n+1)`
-/

namespace A157686.P16533901922339688603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A088569 (n + 1)

end

end A157686.P16533901922339688603

namespace A157686

/-- `2-A088569(n+1)` -/
def P16533901922339688603.Spec : Prop :=
  ∀ n, P16533901922339688603.a n = A157686 (n + 1)

end A157686

/-! ## A157686.P7495774716437211567

`A156351(n+1)%2`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157686

/-- `A156351(n+1)%2` -/
def P7495774716437211567.Spec : Prop :=
  ∀ n, P7495774716437211567.a n = A157686 (n + 1)

theorem P7495774716437211567.correct : P7495774716437211567.Spec := by
  intro n
  simp only [A157686, Nat.add_sub_cancel]

end A157686

/-! ## A157686.P9534567656543031861

`floor(acot(A249093(n+2)))`
-/

namespace A157686.P9534567656543031861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A249093 (n + 2) : ℝ)⌋

end

end A157686.P9534567656543031861

namespace A157686

/-- `floor(acot(A249093(n+2)))` -/
def P9534567656543031861.Spec : Prop :=
  ∀ n, P9534567656543031861.a n = A157686 (n + 1)

end A157686

/-! ## A157686.P8824905194478382090

`char[A013948(n+1)-2]`
-/

namespace A157686.P8824905194478382090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013948 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A157686.P8824905194478382090

namespace A157686

/-- `char[A013948(n+1)-2]` -/
def P8824905194478382090.Spec : Prop :=
  ∀ n, (P8824905194478382090.a n : ℤ) = A157686 (n + 1)

end A157686

/-! ## A157686.P12896621673578577367

`C(2, A249094(n+2)+2)`
-/

namespace A157686.P12896621673578577367
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A249094 (n + 2) + 2).toNat

end

end A157686.P12896621673578577367

namespace A157686

/-- `C(2, A249094(n+2)+2)` -/
def P12896621673578577367.Spec : Prop :=
  ∀ n, (P12896621673578577367.a n : ℤ) = A157686 (n + 1)

end A157686

/-! ## A157686.P6309471521296475237

`(A006928(n+1)-1)^n`
-/

namespace A157686.P6309471521296475237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006928 (n + 1) - 1) ^ n

end

end A157686.P6309471521296475237

namespace A157686

/-- `(A006928(n+1)-1)^n` -/
def P6309471521296475237.Spec : Prop :=
  ∀ n, P6309471521296475237.a n = A157686 (n + 1)

end A157686

/-! ## A157686.P17325116092749293061

`(2-A049710(n+1))^n`
-/

namespace A157686.P17325116092749293061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A049710 (n + 1)) ^ n

end

end A157686.P17325116092749293061

namespace A157686

/-- `(2-A049710(n+1))^n` -/
def P17325116092749293061.Spec : Prop :=
  ∀ n, P17325116092749293061.a n = A157686 (n + 1)

end A157686

/-! ## A157686.P6582925969110246213

`∑[Δ[A000002(n+1)]^3]`
-/

namespace A157686.P6582925969110246213
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157686.P6582925969110246213

namespace A157686

/-- `∑[Δ[A000002(n+1)]^3]` -/
def P6582925969110246213.Spec : Prop :=
  ∀ n, P6582925969110246213.a n = A157686 (n + 1)

end A157686

/-! ## A157686.P670601445011864994

`char[comp[A013947(n+1)-2]]`
-/

namespace A157686.P670601445011864994
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013947 (n + 1) - 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A157686.P670601445011864994

namespace A157686

/-- `char[comp[A013947(n+1)-2]]` -/
def P670601445011864994.Spec : Prop :=
  ∀ n, (P670601445011864994.a n : ℤ) = A157686 (n + 1)

end A157686

/-! ## A157686.P4145653059780638339

`char[comp[A022297(n+2)-1]]`
-/

namespace A157686.P4145653059780638339
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022297 (n + 2) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A157686.P4145653059780638339

namespace A157686

/-- `char[comp[A022297(n+2)-1]]` -/
def P4145653059780638339.Spec : Prop :=
  ∀ n, (P4145653059780638339.a n : ℤ) = A157686 (n + 1)

end A157686

/-! ## A157686.P8848126404555457373

`(A156728(n+1)-a(n-1))²` with `a(0)=1`
-/

namespace A157686.P8848126404555457373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A156728 (n + 1) - a (n - 1)) ^ 2

end

end A157686.P8848126404555457373

namespace A157686

/-- `(A156728(n+1)-a(n-1))²` -/
def P8848126404555457373.Spec : Prop :=
  ∀ n, P8848126404555457373.a n = A157686 (n + 1)

end A157686

/-! ## A157686.P5391760267644438344

`A000035(A156351(n+1))`
-/

namespace A157686.P5391760267644438344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A156351 (n + 1)).toNat

end

end A157686.P5391760267644438344

namespace A157686

/-- `A000035(A156351(n+1))` -/
def P5391760267644438344.Spec : Prop :=
  ∀ n, P5391760267644438344.a n = A157686 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5391760267644438344.correct : P5391760267644438344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157686] [A157686.P5391760267644438344.a, A157686.P7495774716437211567.a] [A000035, A000035.P2023072528413494694.a, A156351, A156351.P4769682517750907321.a]

end A157686

/-! ## A157686.P4554935310183909968

`A000007(A249093(n+2))`
-/

namespace A157686.P4554935310183909968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A249093 (n + 2)).toNat

end

end A157686.P4554935310183909968

namespace A157686

/-- `A000007(A249093(n+2))` -/
def P4554935310183909968.Spec : Prop :=
  ∀ n, P4554935310183909968.a n = A157686 (n + 1)

end A157686

/-!
# A157687: a(n) = n - A054353(A156351(n)).

The programs for A157687, the canonical program `A157687.P3194273760277078501` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157687 has offset 1).

The definition of A157687 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157687.P3194273760277078501

`1-A156728(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A157687

/-- `1-A156728(n+1)` -/
def P3194273760277078501.Spec : Prop :=
  ∀ n, P3194273760277078501.a n = A157687 (n + 1)

theorem P3194273760277078501.correct : P3194273760277078501.Spec := by
  intro n
  simp only [A157687, Nat.add_sub_cancel]

end A157687

/-! ## A157687.P6862990534218809489

`n+1-A054353(A156351(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A157687.P6862990534218809489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A054353 (A156351 (n + 1)).toNat

end

end A157687.P6862990534218809489

namespace A157687

/-- `n+1-A054353(A156351(n+1))` -/
def P6862990534218809489.Spec : Prop :=
  ∀ n, P6862990534218809489.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P332080923309517075

`n+1-A054353(A157684(n+1)+A157685(n+1))`
-/

namespace A157687.P332080923309517075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A054353 (A157684 (n + 1) + A157685 (n + 1)).toNat

end

end A157687.P332080923309517075

namespace A157687

/-- `n+1-A054353(A157684(n+1)+A157685(n+1))` -/
def P332080923309517075.Spec : Prop :=
  ∀ n, P332080923309517075.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P5129977736890619443

`1-Δ[a(n-2)+gcd(2, a(a(n-1)))]` with `a(0)=0, a(1)=1`
-/

namespace A157687.P5129977736890619443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 2) + Nat.gcd 2 (f1 (f1 (n - 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A157687.P5129977736890619443

namespace A157687

/-- `1-Δ[a(n-2)+gcd(2, a(a(n-1)))]` -/
def P5129977736890619443.Spec : Prop :=
  ∀ n, P5129977736890619443.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P18055011137298583097

`col(A333229(n+1))`
-/

namespace A157687.P18055011137298583097
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A333229 (n + 1)).toNat

end

end A157687.P18055011137298583097

namespace A157687

/-- `col(A333229(n+1))` -/
def P18055011137298583097.Spec : Prop :=
  ∀ n, (P18055011137298583097.a n : ℤ) = A157687 (n + 1)

end A157687

/-! ## A157687.P2481087906489165128

`floor(cos(A054354(n+1)))`
-/

namespace A157687.P2481087906489165128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (A054354 (n + 1) : ℝ)⌋

end

end A157687.P2481087906489165128

namespace A157687

/-- `floor(cos(A054354(n+1)))` -/
def P2481087906489165128.Spec : Prop :=
  ∀ n, P2481087906489165128.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P15198338123451525709

`Δ[fp[A078649(n+1)]]`
-/

namespace A157687.P15198338123451525709
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078649 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A157687.P15198338123451525709

namespace A157687

/-- `Δ[fp[A078649(n+1)]]` -/
def P15198338123451525709.Spec : Prop :=
  ∀ n, P15198338123451525709.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P8307197006628014009

`floor(cos(Δ[A000002(n+1)]))`
-/

namespace A157687.P8307197006628014009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (f1 (n + 1) - f1 n : ℝ)⌋

end

end A157687.P8307197006628014009

namespace A157687

/-- `floor(cos(Δ[A000002(n+1)]))` -/
def P8307197006628014009.Spec : Prop :=
  ∀ n, P8307197006628014009.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P1654786058645585340

`char[comp[A054353(n+1)-1]]`
-/

namespace A157687.P1654786058645585340
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054353 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A157687.P1654786058645585340

namespace A157687

/-- `char[comp[A054353(n+1)-1]]` -/
def P1654786058645585340.Spec : Prop :=
  ∀ n, (P1654786058645585340.a n : ℤ) = A157687 (n + 1)

end A157687

/-! ## A157687.P13945214139865736326

`char[comp[A216345(n+1)-2]]`
-/

namespace A157687.P13945214139865736326
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1) - 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A157687.P13945214139865736326

namespace A157687

/-- `char[comp[A216345(n+1)-2]]` -/
def P13945214139865736326.Spec : Prop :=
  ∀ n, (P13945214139865736326.a n : ℤ) = A157687 (n + 1)

end A157687

/-! ## A157687.P16845200007746503608

`char[A013948(n+1)-1+n]`
-/

namespace A157687.P16845200007746503608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013948 (n + 1) - 1 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A157687.P16845200007746503608

namespace A157687

/-- `char[A013948(n+1)-1+n]` -/
def P16845200007746503608.Spec : Prop :=
  ∀ n, (P16845200007746503608.a n : ℤ) = A157687 (n + 1)

end A157687

/-! ## A157687.P2281398249591958977

`1-char[A074286(n+1)+n]`
-/

namespace A157687.P2281398249591958977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A157687.P2281398249591958977

namespace A157687

/-- `1-char[A074286(n+1)+n]` -/
def P2281398249591958977.Spec : Prop :=
  ∀ n, P2281398249591958977.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P16424160411428171770

`A001546(n)%A333229(n+1)`
-/

namespace A157687.P16424160411428171770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001546 n) (A333229 (n + 1))

end

end A157687.P16424160411428171770

namespace A157687

/-- `A001546(n)%A333229(n+1)` -/
def P16424160411428171770.Spec : Prop :=
  ∀ n, P16424160411428171770.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P1176529972992453605

`A016946(n)%A333229(n+1)`
-/

namespace A157687.P1176529972992453605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016946 n) (A333229 (n + 1))

end

end A157687.P1176529972992453605

namespace A157687

/-- `A016946(n)%A333229(n+1)` -/
def P1176529972992453605.Spec : Prop :=
  ∀ n, P1176529972992453605.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P7029537521142039859

`A016948(n)%A333229(n+1)`
-/

namespace A157687.P7029537521142039859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016948 n) (A333229 (n + 1))

end

end A157687.P7029537521142039859

namespace A157687

/-- `A016948(n)%A333229(n+1)` -/
def P7029537521142039859.Spec : Prop :=
  ∀ n, P7029537521142039859.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P6863392586959054879

`A016950(n)%A333229(n+1)`
-/

namespace A157687.P6863392586959054879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016950 n) (A333229 (n + 1))

end

end A157687.P6863392586959054879

namespace A157687

/-- `A016950(n)%A333229(n+1)` -/
def P6863392586959054879.Spec : Prop :=
  ∀ n, P6863392586959054879.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P17609277233085575489

`A017558(n)%A333229(n+1)`
-/

namespace A157687.P17609277233085575489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017558 n) (A333229 (n + 1))

end

end A157687.P17609277233085575489

namespace A157687

/-- `A017558(n)%A333229(n+1)` -/
def P17609277233085575489.Spec : Prop :=
  ∀ n, P17609277233085575489.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P15164600442113137567

`A017560(n)%A333229(n+1)`
-/

namespace A157687.P15164600442113137567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017560 n) (A333229 (n + 1))

end

end A157687.P15164600442113137567

namespace A157687

/-- `A017560(n)%A333229(n+1)` -/
def P15164600442113137567.Spec : Prop :=
  ∀ n, P15164600442113137567.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P15348948644411627979

`A017562(n)%A333229(n+1)`
-/

namespace A157687.P15348948644411627979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017562 n) (A333229 (n + 1))

end

end A157687.P15348948644411627979

namespace A157687

/-- `A017562(n)%A333229(n+1)` -/
def P15348948644411627979.Spec : Prop :=
  ∀ n, P15348948644411627979.a n = A157687 (n + 1)

end A157687

/-! ## A157687.P4951303454682633198

`A017629(n)%A333229(n+1)`
-/

namespace A157687.P4951303454682633198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017629 n) (A333229 (n + 1))

end

end A157687.P4951303454682633198

namespace A157687

/-- `A017629(n)%A333229(n+1)` -/
def P4951303454682633198.Spec : Prop :=
  ∀ n, P4951303454682633198.a n = A157687 (n + 1)

end A157687

/-!
# A157694: Triangle read by rows: the Pascal triangle A007318 with all elements replaced by 1 which do not equal the central binomial coefficients.

The programs for A157694, the canonical program `A157694.P9738583196815750906` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157694 has offset 0).

The definition of A157694 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157694.P9738583196815750906

`A007318(lcm(n, C(2, A068527(2*n))))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157694

/-- `A007318(lcm(n, C(2, A068527(2*n))))` -/
def P9738583196815750906.Spec : Prop :=
  ∀ n, P9738583196815750906.a n = A157694 n

theorem P9738583196815750906.correct : P9738583196815750906.Spec := by
  intro n
  simp only [A157694]

end A157694

/-! ## A157694.P1219440172441328359

`gcd(A007318(n), A073490(A098350(n+1)))`
-/

namespace A157694.P1219440172441328359
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007318 n) (A073490 (A098350 (n + 1)).toNat)

end

end A157694.P1219440172441328359

namespace A157694

/-- `gcd(A007318(n), A073490(A098350(n+1)))` -/
def P1219440172441328359.Spec : Prop :=
  ∀ n, (P1219440172441328359.a n : ℤ) = A157694 n

end A157694

/-! ## A157694.P2606810902359553506

`A007318(n)^A000120(A216218(n))`
-/

namespace A157694.P2606810902359553506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℚ) ^ (A000120 (A216218 n).toNat : ℤ)

end

end A157694.P2606810902359553506

namespace A157694

/-- `A007318(n)^A000120(A216218(n))` -/
def P2606810902359553506.Spec : Prop :=
  ∀ n, P2606810902359553506.a n = (A157694 n : ℚ)

end A157694

/-! ## A157694.P14244691632509049420

`abs(A108086(n))^A000120(A216218(n))`
-/

namespace A157694.P14244691632509049420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|A108086 n| : ℚ) ^ (A000120 (A216218 n).toNat : ℤ)

end

end A157694.P14244691632509049420

namespace A157694

/-- `abs(A108086(n))^A000120(A216218(n))` -/
def P14244691632509049420.Spec : Prop :=
  ∀ n, P14244691632509049420.a n = (A157694 n : ℚ)

end A157694

/-! ## A157694.P2257806466194231453

`abs(A117440(n))^A000120(A216218(n))`
-/

namespace A157694.P2257806466194231453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|A117440 n| : ℚ) ^ (A000120 (A216218 n).toNat : ℤ)

end

end A157694.P2257806466194231453

namespace A157694

/-- `abs(A117440(n))^A000120(A216218(n))` -/
def P2257806466194231453.Spec : Prop :=
  ∀ n, P2257806466194231453.a n = (A157694 n : ℚ)

end A157694

/-! ## A157694.P5464167128478465667

`abs(A130595(n))^A000120(A216218(n))`
-/

namespace A157694.P5464167128478465667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|A130595 n| : ℚ) ^ (A000120 (A216218 n).toNat : ℤ)

end

end A157694.P5464167128478465667

namespace A157694

/-- `abs(A130595(n))^A000120(A216218(n))` -/
def P5464167128478465667.Spec : Prop :=
  ∀ n, P5464167128478465667.a n = (A157694 n : ℚ)

end A157694

/-! ## A157694.P3562377363920769920

`round(root(A007318(n), A181878(n)))`
-/

namespace A157694.P3562377363920769920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A007318 n : ℝ) ^ (1 / (A181878 n : ℝ)))

end

end A157694.P3562377363920769920

namespace A157694

/-- `round(root(A007318(n), A181878(n)))` -/
def P3562377363920769920.Spec : Prop :=
  ∀ n, P3562377363920769920.a n = A157694 n

end A157694

/-!
# A157695: Composite numbers that are not multiples of 3.

The programs for A157695, there is no canonical definition to state claims against.
-/

/-! ## A157695.P6631796934910628525

`A171993(2+n)`
-/

namespace A157695.P6631796934910628525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171993 (2 + n)

end

end A157695.P6631796934910628525

/-! ## A157695.P1077198638642766439

`∑{digits}[A111380(n+1), #]`
-/

namespace A157695.P1077198638642766439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111380 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A157695.P1077198638642766439

/-! ## A157695.P2232945211543958444

`lt[gcd(3, n), A107286(n)]`
-/

namespace A157695.P2232945211543958444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107286 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A157695.P2232945211543958444

/-! ## A157695.P5942523555461569603

`lt[2, n%3*A003415(n)]`
-/

namespace A157695.P5942523555461569603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 3 : ℕ) : ℤ) * A003415 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A157695.P5942523555461569603

/-! ## A157695.P63411548504342994

`lt[13*n+15, A008653(n)]`
-/

namespace A157695.P63411548504342994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13 * n + 15

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008653 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A157695.P63411548504342994

/-! ## A157695.P4614625234382766140

`comp[∪[3*n, A008578(n+1)]]`
-/

namespace A157695.P4614625234382766140
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A157695.P4614625234382766140

/-! ## A157695.P2154622119523677159

`∩[ceil(3/(2*acot(n))), A002808(n+1)]`
-/

namespace A157695.P2154622119523677159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 / (2 * SequenceMachineLib.acot (n : ℝ))⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157695.P2154622119523677159

/-! ## A157695.P18205994472582512058

`∩[A018252(n+2), a(n-2)+3]` with `a(0)=1, a(1)=2`
-/

namespace A157695.P18205994472582512058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f2 =>
  f2 (n - 2) + 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A157695.P18205994472582512058

/-! ## A157695.P8453566188941121736

`∩[A018252(n+1), ceil(n/2)+2+n]`
-/

namespace A157695.P8453566188941121736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉ + 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157695.P8453566188941121736

/-! ## A157695.P7229299969087207094

`eq[A010126(n), A107393(n)]`
-/

namespace A157695.P7229299969087207094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010126 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A157695.P7229299969087207094

/-!
# A157696: Define k(n) to be the sequence of integers such that k(n)F(n)=F(2n)(Fibonacci sequence) (A000204); in turn define g(n) to be the sequence of integers such that g(n)k(n)=k(3n)(A110391); finally a(n) is the sequence of integers such that a(n)g(n)=g(5n).

The programs for A157696, the canonical program `A157696.P910149474973142663` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157696 has offset 1).

The definition of A157696 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157696.P910149474973142663

`A110391(5*(n+1))/A110391(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157696

/-- `A110391(5*(n+1))/A110391(n+1)` -/
def P910149474973142663.Spec : Prop :=
  ∀ n, P910149474973142663.a n = (A157696 (n + 1) : ℚ)

end A157696

/-! ## A157696.P11516359761676784408

`A159583(n+1)`
-/

namespace A157696.P11516359761676784408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159583 (n + 1)

end

end A157696.P11516359761676784408

namespace A157696

/-- `A159583(n+1)` -/
def P11516359761676784408.Spec : Prop :=
  ∀ n, P11516359761676784408.a n = A157696 (n + 1)

end A157696

/-! ## A157696.P16712787886987020387

`record[A159583(A025918(n))]`
-/

namespace A157696.P16712787886987020387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159583 (A025918 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157696.P16712787886987020387

namespace A157696

/-- `record[A159583(A025918(n))]` -/
def P16712787886987020387.Spec : Prop :=
  ∀ n, P16712787886987020387.a n = A157696 (n + 1)

end A157696

/-! ## A157696.P14087966125245437558

`record[A159583(A137735(n))]`
-/

namespace A157696.P14087966125245437558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159583 (A137735 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157696.P14087966125245437558

namespace A157696

/-- `record[A159583(A137735(n))]` -/
def P14087966125245437558.Spec : Prop :=
  ∀ n, P14087966125245437558.a n = A157696 (n + 1)

end A157696

/-! ## A157696.P8963006786365987793

`record[A159583(A219485(n))]`
-/

namespace A157696.P8963006786365987793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159583 (A219485 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157696.P8963006786365987793

namespace A157696

/-- `record[A159583(A219485(n))]` -/
def P8963006786365987793.Spec : Prop :=
  ∀ n, P8963006786365987793.a n = A157696 (n + 1)

end A157696

