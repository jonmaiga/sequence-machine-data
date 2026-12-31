import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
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
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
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
import Tactics.Generated.bitwise_constants_references
import Tactics.Generated.keepers_merged
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.generating_function
import Tactics.recursion_induction
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A350303: a(n) is the number of ways to partition the set of vertices of a convex (n+14)-gon into 5 nonintersecting polygons.

The programs for A350303, the canonical program `A350303.P17817355043704412362` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350303 has offset 0).

The definition of A350303 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A350303.P17817355043704412362

`ogf((273x-637x^2+588x^3-252x^4+42x^5)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A350303

/-- `ogf((273x-637x^2+588x^3-252x^4+42x^5)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P17817355043704412362.Spec : Prop :=
  ∀ n, P17817355043704412362.a n = A350303 n

theorem P17817355043704412362.correct : P17817355043704412362.Spec := by
  intro n
  simp only [A350303]

end A350303

/-!
# A350304: Maximum number of 1's in an n X n binary matrix without an all-ones 3 X 3 submatrix.

The programs for A350304, there is no canonical definition to state claims against.
-/

/-! ## A350304.P12562121089875848857

`(n+1)²-A350237(n+1)`
-/

namespace A350304.P12562121089875848857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A350237 (n + 1)

end

end A350304.P12562121089875848857

/-! ## A350304.P1302521628099494488

`A005563(n)+1-A350237(n+1)`
-/

namespace A350304.P1302521628099494488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n + (1 - A350237 (n + 1))

end

end A350304.P1302521628099494488

/-! ## A350304.P16667482292518735754

`abs(A350237(n+1)-Δ[A000330(n)])`
-/

namespace A350304.P16667482292518735754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A350237 (n + 1) - (f1 (n + 1) - f1 n)|

end

end A350304.P16667482292518735754

/-! ## A350304.P17676608860970614830

`A002378(n)+n+1-A350237(n+1)`
-/

namespace A350304.P17676608860970614830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n + ((n + 1 : ℤ) - A350237 (n + 1))

end

end A350304.P17676608860970614830

/-!
# A350306: a(n) is the constant term in the expansion of Product_{k=1..n} (x^k + 1 + 1/x^k)^k.

The programs for A350306, there is no canonical definition to state claims against.
-/

/-! ## A350306.P13009954416161153781

`A332547(A036378(n²))`
-/

namespace A350306.P13009954416161153781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332547 (A036378 (n ^ 2)).toNat

end

end A350306.P13009954416161153781

/-!
# A350309: a(n) = (n+2)*a(n-1) + (n+1)*(A003422(n) - 4)/6 for n > 0 with a(0) = 1.

The programs for A350309, the canonical program `A350309.P511503102631748073` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350309 has offset 0).

The definition of A350309 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A350309.P511503102631748073

`(n+2)*a(n-1)+(n+1)*(A003422(n)-4)/6` with `a(0)=1`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A350309

/-- `(n+2)*a(n-1)+(n+1)*(A003422(n)-4)/6` -/
def P511503102631748073.Spec : Prop :=
  ∀ n, P511503102631748073.a n = (A350309 n : ℚ)

end A350309

/-! ## A350309.P8195268115786495291

`∑[(n-1)*a(n-1)-Δ[-n!]]` with `a(0)=1`
-/

namespace A350309.P8195268115786495291
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Nat.factorial n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ((n : ℤ) - 1) * f1 (n - 1) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350309.P8195268115786495291

namespace A350309

/-- `∑[(n-1)*a(n-1)-Δ[-n!]]` -/
def P8195268115786495291.Spec : Prop :=
  ∀ n, P8195268115786495291.a n = A350309 n

end A350309

/-! ## A350309.P1149712560439211031

`A006157(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A350309.P1149712560439211031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006157 (n + 1) + a (n - 1)

end

end A350309.P1149712560439211031

namespace A350309

/-- `A006157(n+1)+a(n-1)` -/
def P1149712560439211031.Spec : Prop :=
  ∀ n, P1149712560439211031.a n = A350309 n

end A350309

/-! ## A350309.P12983352128287101598

`∑[∑[n²]*A084938(∑[n]+1)]+1`
-/

namespace A350309.P12983352128287101598
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A084938 (∑ j ∈ Finset.range (n + 1), f3 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A350309.P12983352128287101598

namespace A350309

/-- `∑[∑[n²]*A084938(∑[n]+1)]+1` -/
def P12983352128287101598.Spec : Prop :=
  ∀ n, P12983352128287101598.a n = A350309 n

end A350309

/-! ## A350309.P14194689849851081888

`∑[A006157(A233583(n+2))]`
-/

namespace A350309.P14194689849851081888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006157 (A233583 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350309.P14194689849851081888

namespace A350309

/-- `∑[A006157(A233583(n+2))]` -/
def P14194689849851081888.Spec : Prop :=
  ∀ n, P14194689849851081888.a n = A350309 n

end A350309

/-! ## A350309.P12463378573616229129

`A014288(n+1)+A056199(n+2)-A007489(n+1)`
-/

namespace A350309.P12463378573616229129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014288 (n + 1) + (A056199 (n + 2) - A007489 (n + 1))

end

end A350309.P12463378573616229129

namespace A350309

/-- `A014288(n+1)+A056199(n+2)-A007489(n+1)` -/
def P12463378573616229129.Spec : Prop :=
  ∀ n, P12463378573616229129.a n = A350309 n

end A350309

/-! ## A350309.P17712297186918689942

`∑[A104035(A055998(n))]`
-/

namespace A350309.P17712297186918689942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104035 (A055998 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350309.P17712297186918689942

namespace A350309

/-- `∑[A104035(A055998(n))]` -/
def P17712297186918689942.Spec : Prop :=
  ∀ n, P17712297186918689942.a n = A350309 n

end A350309

/-! ## A350309.P16338328562258525732

`∑[A104035(A000096(n)+n)]`
-/

namespace A350309.P16338328562258525732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104035 (A000096 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350309.P16338328562258525732

namespace A350309

/-- `∑[A104035(A000096(n)+n)]` -/
def P16338328562258525732.Spec : Prop :=
  ∀ n, P16338328562258525732.a n = A350309 n

end A350309

/-! ## A350309.P9808273867355990584

`∑[A104035(A034856(n+1)-1)]`
-/

namespace A350309.P9808273867355990584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104035 (A034856 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350309.P9808273867355990584

namespace A350309

/-- `∑[A104035(A034856(n+1)-1)]` -/
def P9808273867355990584.Spec : Prop :=
  ∀ n, P9808273867355990584.a n = A350309 n

end A350309

/-!
# A350310: Alternating row sums of A066448.

The programs for A350310, there is no canonical definition to state claims against.
-/

/-! ## A350310.P16600490253760702484

`∑{#}[n, (-1)^#*A066448(C(n+1, 2)+#)]`
-/

namespace A350310.P16600490253760702484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * A066448 (Nat.choose (n + 1) 2 + k)

end

end A350310.P16600490253760702484

/-!
# A350311: Replace 2^k in the binary expansion of n with A000930(k+2), Narayana's cows sequence.

The programs for A350311, there is no canonical definition to state claims against.
-/

/-! ## A350311.P11253572964894073565

`A299757(A344535(n))`
-/

namespace A350311.P11253572964894073565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299757 (A344535 n).toNat

end

end A350311.P11253572964894073565

/-! ## A350311.P1422597852427119626

`A324966(A290686(n))+A029931(n)`
-/

namespace A350311.P1422597852427119626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324966 (A290686 n).toNat + A029931 n

end

end A350311.P1422597852427119626

/-! ## A350311.P13101349065531206105

`A071625(A260897(2*n+3))+A029931(n)`
-/

namespace A350311.P13101349065531206105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071625 (A260897 (2 * n + 3)).toNat + A029931 n

end

end A350311.P13101349065531206105

/-! ## A350311.P16058686268285215489

`∑{e}[A362227(n), A246352(#)]`
-/

namespace A350311.P16058686268285215489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362227 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A246352 (Nat.factorization (f1 n).natAbs p)

end

end A350311.P16058686268285215489

/-!
# A350312: Narayana weighted representation of n (the bottom version). Also binary representation of numbers not containing 00 or 010 as a substring.

The programs for A350312, there is no canonical definition to state claims against.
-/

/-! ## A350312.P8127791721287107783

`A007088(eq[0, A342700(2*n+1)])`
-/

namespace A350312.P8127791721287107783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342700 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350312.P8127791721287107783

/-! ## A350312.P14854796524073762706

`∩[A007088(n), A178713(n+1)]`
-/

namespace A350312.P14854796524073762706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350312.P14854796524073762706

/-! ## A350312.P2140415103808741922

`∩[A046031(n), A178713(n+1)]`
-/

namespace A350312.P2140415103808741922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046031 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350312.P2140415103808741922

/-! ## A350312.P16820801711620288623

`∩[A089591(n), A137386(n+1)]`
-/

namespace A350312.P16820801711620288623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089591 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137386 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350312.P16820801711620288623

/-! ## A350312.P16488073628078577342

`∩[A054047(n), A178713(n+1)]`
-/

namespace A350312.P16488073628078577342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054047 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350312.P16488073628078577342

/-!
# A350314: The catch-up points of the Redstone permutation A350313.

The programs for A350314, there is no canonical definition to state claims against.
-/

/-! ## A350314.P15488491655514433079

`∑[A350315(1+n)]`
-/

namespace A350314.P15488491655514433079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350315 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350314.P15488491655514433079

/-! ## A350314.P7807160210151454468

`A079578(1+a(n-1))` with `a(0)=2`
-/

namespace A350314.P7807160210151454468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A079578 (1 + a (n - 1)).toNat

end

end A350314.P7807160210151454468

/-! ## A350314.P9017798089468253967

`∑[A350315(Δ[n²]-n)%13]`
-/

namespace A350314.P9017798089468253967
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A350315 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - (n : ℤ)).toNat) 13

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350314.P9017798089468253967

/-! ## A350314.P12729221447727638616

`a(n-1)+A071222(a(n-1))+2` with `a(0)=2`
-/

namespace A350314.P12729221447727638616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + (A071222 (a (n - 1)).toNat + 2)

end

end A350314.P12729221447727638616

/-! ## A350314.P5785204769184732777

`record[A123882(floor((n+1)/(val(n+1, 3)+1))+n+1)]`
-/

namespace A350314.P5785204769184732777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123882 (⌊(n + 1 : ℚ) / (SequenceMachineLib.valuation (n + 1) 3 + 1 : ℚ)⌋ + (n : ℤ) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350314.P5785204769184732777

/-! ## A350314.P2113891093317420733

`A353187(A008486(n)+1)`
-/

namespace A350314.P2113891093317420733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353187 (A008486 n + 1).toNat

end

end A350314.P2113891093317420733

/-! ## A350314.P13095698877922126776

`filter[A353187(n+1), A266611(#)]`
-/

namespace A350314.P13095698877922126776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353187 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266611 (f1 j).toNat = 1) n)

end

end A350314.P13095698877922126776

/-! ## A350314.P15670794240046665111

`filter[A353187(n+1), A266719(#)]`
-/

namespace A350314.P15670794240046665111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353187 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A350314.P15670794240046665111

/-! ## A350314.P3539579919660023576

`filter[A353187(n+1), A296066(#)]`
-/

namespace A350314.P3539579919660023576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353187 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A296066 (f1 j).toNat = 1) n)

end

end A350314.P3539579919660023576

/-! ## A350314.P13364797953255583581

`∩[A130773(n), A353187(n+1)]`
-/

namespace A350314.P13364797953255583581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130773 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353187 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350314.P13364797953255583581

/-!
# A350315: Length of the rows of the Redstone permutation A350313.

The programs for A350315, there is no canonical definition to state claims against.
-/

/-! ## A350315.P4930622248288275112

`Δ[A079578(1+a(n-1))]` with `a(0)=0, a(1)=2`
-/

namespace A350315.P4930622248288275112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  A079578 (1 + f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A350315.P4930622248288275112

/-! ## A350315.P1182412619919948621

`Δ[A079578(A020725(a(n-1)))]` with `a(0)=0, a(1)=2`
-/

namespace A350315.P1182412619919948621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  A079578 (A020725 (f1 (n - 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A350315.P1182412619919948621

/-! ## A350315.P11714683541427881901

`Δ[A079578(A326178(a(n-1)))]` with `a(0)=0, a(1)=2`
-/

namespace A350315.P11714683541427881901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  A079578 (A326178 (f1 (n - 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A350315.P11714683541427881901

/-!
# A350316: Totient numbers k such that 3*k is a nontotient.

The programs for A350316, there is no canonical definition to state claims against.
-/

/-! ## A350316.P14821775278796111044

`eq[3, A316665(n+1)]+1`
-/

namespace A350316.P14821775278796111044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316665 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A350316.P14821775278796111044

/-! ## A350316.P8547894707569201587

`A015906(eq[3, A316665(n+1)])`
-/

namespace A350316.P8547894707569201587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316665 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015906 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350316.P8547894707569201587

/-! ## A350316.P14749479479647288701

`A106247(eq[3, A316665(n+1)])`
-/

namespace A350316.P14749479479647288701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316665 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106247 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350316.P14749479479647288701

/-! ## A350316.P17945586446056230790

`eq[3, A316665(A000038(n)+n)]`
-/

namespace A350316.P17945586446056230790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316665 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350316.P17945586446056230790

/-! ## A350316.P13825194633761085873

`A164020(eq[3, A316665(n+1)])`
-/

namespace A350316.P13825194633761085873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316665 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164020 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350316.P13825194633761085873

/-!
# A350319: Totient numbers k such that 9*k is a nontotient.

The programs for A350319, there is no canonical definition to state claims against.
-/

/-! ## A350319.P9671958812809607146

`record[∏{p}[A105041(n+1)^A001222(n+1), #]]`
-/

namespace A350319.P9671958812809607146
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105041 (n + 1) : ℚ) ^ (A001222 (n + 1) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f2 n)).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350319.P9671958812809607146

/-! ## A350319.P9763351197824368120

`A179875(2*n+1)+A059448(A001423(n))`
-/

namespace A350319.P9763351197824368120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179875 (2 * n + 1) + A059448 (A001423 n).toNat

end

end A350319.P9763351197824368120

/-!
# A350321: Totient numbers k such that 14*k is a nontotient.

The programs for A350321, there is no canonical definition to state claims against.
-/

/-! ## A350321.P15817040692975309717

`∩[floor(A350318(n+1)/2), A350318(n+1)]`
-/

namespace A350321.P15817040692975309717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A350318 (n + 1) : ℚ) / 2⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350318 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350321.P15817040692975309717

/-! ## A350321.P13820947590759759650

`∩[A350318(n+1), A014682(A350318(n+2))]`
-/

namespace A350321.P13820947590759759650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350318 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A350318 (n + 2)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350321.P13820947590759759650

/-!
# A350322: Abelian orders m for which there exist exactly 2 groups of order m.

The programs for A350322, there is no canonical definition to state claims against.
-/

/-! ## A350322.P9958369787832542200

`∩[A054395(n+1), A350152(n+1)]`
-/

namespace A350322.P9958369787832542200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350152 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350322.P9958369787832542200

/-! ## A350322.P7390902836987532156

`∩[A013929(n+1), A054395(n+1)]`
-/

namespace A350322.P7390902836987532156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350322.P7390902836987532156

/-! ## A350322.P4785882610682902574

`filter[A054395(1+n), A359429(#)]`
-/

namespace A350322.P4785882610682902574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359429 (f1 j).toNat = 1) n)

end

end A350322.P4785882610682902574

/-! ## A350322.P10780453109441302889

`filter[A054395(n+1), A359466(#)]`
-/

namespace A350322.P10780453109441302889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A350322.P10780453109441302889

/-! ## A350322.P12230428447962879390

`filter[A054395(n+1), A359467(#)]`
-/

namespace A350322.P12230428447962879390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j).toNat = 1) n)

end

end A350322.P12230428447962879390

/-! ## A350322.P2550150819477419083

`filter[A054395(n+1), A359469(#)]`
-/

namespace A350322.P2550150819477419083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359469 (f1 j).toNat = 1) n)

end

end A350322.P2550150819477419083

/-! ## A350322.P285044597260495354

`filter[A054395(n+1), A359474(#)]`
-/

namespace A350322.P285044597260495354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A350322.P285044597260495354

/-! ## A350322.P3614019405850481193

`filter[A350152(n+1), A359466(#)]`
-/

namespace A350322.P3614019405850481193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A350322.P3614019405850481193

/-! ## A350322.P13493617848046516256

`filter[A350152(n+1), A359471(#)]`
-/

namespace A350322.P13493617848046516256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359471 (f1 j).toNat = 1) n)

end

end A350322.P13493617848046516256

/-! ## A350322.P6728192610829495532

`filter[A350152(n+1), A359474(#)]`
-/

namespace A350322.P6728192610829495532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359474 (f1 j).toNat = 1) n)

end

end A350322.P6728192610829495532

/-! ## A350322.P9767119255963849750

`record[A105570(A054395(n+1))]`
-/

namespace A350322.P9767119255963849750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (A054395 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350322.P9767119255963849750

/-! ## A350322.P17684474927526290712

`filter[A054395(n+1), A087049(#)]`
-/

namespace A350322.P17684474927526290712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A350322.P17684474927526290712

/-! ## A350322.P11762079658052798997

`filter[A054395(n+1), A353470(#)]`
-/

namespace A350322.P11762079658052798997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353470 (f1 j).toNat = 1) n)

end

end A350322.P11762079658052798997

/-! ## A350322.P17980065467263000096

`filter[A054395(n+1), A401791(#)]`
-/

namespace A350322.P17980065467263000096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401791 (f1 j).toNat = 1) n)

end

end A350322.P17980065467263000096

/-! ## A350322.P13754886983542949783

`∩[A054395(n+1), A401914(n+1)]`
-/

namespace A350322.P13754886983542949783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401914 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350322.P13754886983542949783

/-! ## A350322.P2000248562617181908

`∩[A054395(n+1), A087244(n+1)]`
-/

namespace A350322.P2000248562617181908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087244 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350322.P2000248562617181908

/-! ## A350322.P3683436197039730336

`∩[A054395(n+1), A060687(n+1)]`
-/

namespace A350322.P3683436197039730336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350322.P3683436197039730336

/-! ## A350322.P4692429510566107925

`∩[A060687(n+1), A350152(n+1)]`
-/

namespace A350322.P4692429510566107925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060687 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350152 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350322.P4692429510566107925

/-! ## A350322.P12248875286022985125

`∩[A054395(n+1), A067259(n+1)]`
-/

namespace A350322.P12248875286022985125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350322.P12248875286022985125

/-! ## A350322.P10213331555717228966

`∩[A054395(n+1), A386796(n+1)]`
-/

namespace A350322.P10213331555717228966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350322.P10213331555717228966

/-!
# A350323: Abelian orders m for which there exist at least 4 groups of order m.

The programs for A350323, there is no canonical definition to state claims against.
-/

/-! ## A350323.P4697684292974106855

`filter[A350152(n+3), A380454(#)]`
-/

namespace A350323.P4697684292974106855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350152 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380454 (f1 j).toNat = 1) n)

end

end A350323.P4697684292974106855

/-! ## A350323.P6539041007309367709

`filter[A350152(n+3), A181183(#)]`
-/

namespace A350323.P6539041007309367709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350152 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A181183 (f1 j).toNat = 1) n)

end

end A350323.P6539041007309367709

/-! ## A350323.P5166939017900683781

`filter[A350152(n+3), A353625(#)]`
-/

namespace A350323.P5166939017900683781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350152 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353625 (f1 j).toNat = 1) n)

end

end A350323.P5166939017900683781

/-!
# A350324: Missing even distances in full prime rulers, i.e., even numbers k, 0 < k < p-3 for some prime p, such that k is not the difference of two primes less than or equal to p.

The programs for A350324, there is no canonical definition to state claims against.
-/

/-! ## A350324.P12688726668729891553

`eq[2, A097109(A071960(n+1))]`
-/

namespace A350324.P12688726668729891553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097109 (A071960 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350324.P12688726668729891553

/-! ## A350324.P16956344850750695164

`lt[2, A007920(A013632(n+1))]`
-/

namespace A350324.P16956344850750695164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A013632 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A350324.P16956344850750695164

/-! ## A350324.P331278689558327270

`lt[2, A007920(A013632(n))]-1`
-/

namespace A350324.P331278689558327270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A013632 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A350324.P331278689558327270

/-! ## A350324.P11356046422834972751

`lt[3, A013632(A013632(n+2))]`
-/

namespace A350324.P11356046422834972751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 (A013632 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A350324.P11356046422834972751

/-! ## A350324.P17801875779369869915

`eq[2, A071960(A071960(n+1)+1)]`
-/

namespace A350324.P17801875779369869915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071960 (A071960 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350324.P17801875779369869915

/-! ## A350324.P4134519610781120105

`A004277(lt[A020484(n+1), A020484(n)])`
-/

namespace A350324.P4134519610781120105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020484 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020484 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A350324.P4134519610781120105

/-!
# A350325: Binomial transform of A339399(n).

The programs for A350325, there is no canonical definition to state claims against.
-/

/-! ## A350325.P10718928556207212583

`∑{#}[n, C(n, #)*A339399(n-#+1)]`
-/

namespace A350325.P10718928556207212583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A339399 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A350325.P10718928556207212583

/-! ## A350325.P6689821721528164301

`A008676(8*A336724(n))`
-/

namespace A350325.P6689821721528164301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (8 * A336724 n).toNat

end

end A350325.P6689821721528164301

/-! ## A350325.P17463941623227049200

`A324092(A062504(n))+A035530(n)`
-/

namespace A350325.P17463941623227049200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324092 (A062504 n).toNat + A035530 n

end

end A350325.P17463941623227049200

/-! ## A350325.P12494670683873179264

`A008998(n)-A210716(A053637(n+1))`
-/

namespace A350325.P12494670683873179264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008998 n - A210716 (A053637 (n + 1)).toNat

end

end A350325.P12494670683873179264

/-!
# A350326: Binomial transform of A339443(n).

The programs for A350326, there is no canonical definition to state claims against.
-/

/-! ## A350326.P17285181508331089599

`∑{#}[n, C(n, #)*A339443(n-#+1)]`
-/

namespace A350326.P17285181508331089599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A339443 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A350326.P17285181508331089599

/-! ## A350326.P5808221585921468279

`A039708(A156616(n))`
-/

namespace A350326.P5808221585921468279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039708 (A156616 n).toNat

end

end A350326.P5808221585921468279

/-! ## A350326.P9360216501517081063

`∑[A005041(Δ[A007454(n+1)])]`
-/

namespace A350326.P9360216501517081063
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007454 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350326.P9360216501517081063

/-! ## A350326.P11869725728906689934

`∑[A055086(A149587(n))]`
-/

namespace A350326.P11869725728906689934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A149587 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350326.P11869725728906689934

/-!
# A350327: Maximum domination number of connected graphs with n vertices and minimum degree 2.

The programs for A350327, the canonical program `A350327.P938493679647267681` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350327 has offset 3).

The definition of A350327 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A350327.P938493679647267681

`ogf((1+x+x^4-x^5-x^6+x^7-x^9+x^10)/(1-x-x^5+x^6))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A350327

/-- `ogf((1+x+x^4-x^5-x^6+x^7-x^9+x^10)/(1-x-x^5+x^6))` -/
def P938493679647267681.Spec : Prop :=
  ∀ n, P938493679647267681.a n = A350327 (n + 3)

theorem P938493679647267681.correct : P938493679647267681.Spec := by
  intro n
  simp only [A350327, Nat.add_sub_cancel]

end A350327

/-! ## A350327.P15919330937213743848

`∑[(ceil(16/acot(n))%5)%2]`
-/

namespace A350327.P15919330937213743848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod ⌈16 / SequenceMachineLib.acot (n : ℝ)⌉ 5) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350327.P15919330937213743848

namespace A350327

/-- `∑[(ceil(16/acot(n))%5)%2]` -/
def P15919330937213743848.Spec : Prop :=
  ∀ n, P15919330937213743848.a n = A350327 (n + 3)

end A350327

/-! ## A350327.P1742726933891545651

`ceil(comp[6*(n+2)]/3)+1`
-/

namespace A350327.P1742726933891545651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℚ) / 3⌉ + 1

end

end A350327.P1742726933891545651

namespace A350327

/-- `ceil(comp[6*(n+2)]/3)+1` -/
def P1742726933891545651.Spec : Prop :=
  ∀ n, P1742726933891545651.a n = A350327 (n + 3)

end A350327

/-! ## A350327.P15084402375802386538

`round(sqrt(((or(3, 12*n)+19)/30)²+1))`
-/

namespace A350327.P15084402375802386538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (((Nat.lor 3 (12 * n) + 19 : ℚ) / 30) ^ 2 + 1 : ℝ))

end

end A350327.P15084402375802386538

namespace A350327

/-- `round(sqrt(((or(3, 12*n)+19)/30)²+1))` -/
def P15084402375802386538.Spec : Prop :=
  ∀ n, P15084402375802386538.a n = A350327 (n + 3)

end A350327

/-! ## A350327.P15746075285235179687

`ceil(A299264(n)/A001844(n))`
-/

namespace A350327.P15746075285235179687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A299264 n : ℚ) / (A001844 n : ℚ)⌉

end

end A350327.P15746075285235179687

namespace A350327

/-- `ceil(A299264(n)/A001844(n))` -/
def P15746075285235179687.Spec : Prop :=
  ∀ n, P15746075285235179687.a n = A350327 (n + 3)

end A350327

/-! ## A350327.P14280018227881334889

`floor((A184629(n+1)+n)/A005893(n))`
-/

namespace A350327.P14280018227881334889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A184629 (n + 1) + (n : ℤ) : ℚ) / (A005893 n : ℚ)⌋

end

end A350327.P14280018227881334889

namespace A350327

/-- `floor((A184629(n+1)+n)/A005893(n))` -/
def P14280018227881334889.Spec : Prop :=
  ∀ n, P14280018227881334889.a n = A350327 (n + 3)

end A350327

/-! ## A350327.P13453364917884535992

`round(log2(A018125(n+2)))`
-/

namespace A350327.P13453364917884535992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (A018125 (n + 2) : ℝ))

end

end A350327.P13453364917884535992

namespace A350327

/-- `round(log2(A018125(n+2)))` -/
def P13453364917884535992.Spec : Prop :=
  ∀ n, P13453364917884535992.a n = A350327 (n + 3)

end A350327

/-!
# A350328: Numbers k such that pi(k) = Sum_{i=1..k} pi(k*(i-1)+i) - pi(k*(i-1)+i-1).

The programs for A350328, there is no canonical definition to state claims against.
-/

/-! ## A350328.P16669882227756946412

`eq[A000720(n+1), A221490(n+1)]+1`
-/

namespace A350328.P16669882227756946412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221490 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A350328.P16669882227756946412

/-!
# A350330: Lexicographically earliest sequence of positive integers such that the Hankel matrix of any odd number of consecutive terms is invertible.

The programs for A350330, there is no canonical definition to state claims against.
-/

/-! ## A350330.P11608753179193576831

`A371074(A063213(n+2))`
-/

namespace A350330.P11608753179193576831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371074 (A063213 (n + 2)).toNat

end

end A350330.P11608753179193576831

/-!
# A350331: Number of divisors of n that are prime or the product of 2 (not necessarily distinct) primes.

The programs for A350331, the canonical program `A350331.P13927814064560633855` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350331 has offset 1).

The definition of A350331 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A350331.P13927814064560633855

`A001221(n+1)+A086971(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A350331

/-- `A001221(n+1)+A086971(n+1)` -/
def P13927814064560633855.Spec : Prop :=
  ∀ n, P13927814064560633855.a n = A350331 (n + 1)

theorem P13927814064560633855.correct : P13927814064560633855.Spec := by
  intro n
  simp only [A350331, Nat.add_sub_cancel]

end A350331

/-! ## A350331.P5348896749564424428

`∑{d}[1+n, A101040(#)]`
-/

namespace A350331.P5348896749564424428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A101040 d

end

end A350331.P5348896749564424428

namespace A350331

/-- `∑{d}[1+n, A101040(#)]` -/
def P5348896749564424428.Spec : Prop :=
  ∀ n, P5348896749564424428.a n = A350331 (n + 1)

end A350331

/-! ## A350331.P14935612319767562250

`A086971(n+1)+∑{p}[n+1, gcd(n, #)]`
-/

namespace A350331.P14935612319767562250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1) + ((∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p : ℕ) : ℤ)

end

end A350331.P14935612319767562250

namespace A350331

/-- `A086971(n+1)+∑{p}[n+1, gcd(n, #)]` -/
def P14935612319767562250.Spec : Prop :=
  ∀ n, P14935612319767562250.a n = A350331 (n + 1)

end A350331

/-! ## A350331.P8061639927210185649

`A266475(A073184(n+1))`
-/

namespace A350331.P8061639927210185649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266475 (A073184 (n + 1)).toNat

end

end A350331.P8061639927210185649

namespace A350331

/-- `A266475(A073184(n+1))` -/
def P8061639927210185649.Spec : Prop :=
  ∀ n, P8061639927210185649.a n = A350331 (n + 1)

end A350331

/-! ## A350331.P12528034357576082601

`A198332(2*A073184(n+1))/2`
-/

namespace A350331.P12528034357576082601
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198332 (2 * A073184 (n + 1)).toNat : ℚ) / 2

end

end A350331.P12528034357576082601

namespace A350331

/-- `A198332(2*A073184(n+1))/2` -/
def P12528034357576082601.Spec : Prop :=
  ∀ n, P12528034357576082601.a n = (A350331 (n + 1) : ℚ)

end A350331

/-! ## A350331.P9710730570825948855

`A238949(n+1)+A079275(n+1)`
-/

namespace A350331.P9710730570825948855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238949 (n + 1) + A079275 (n + 1)

end

end A350331.P9710730570825948855

namespace A350331

/-- `A238949(n+1)+A079275(n+1)` -/
def P9710730570825948855.Spec : Prop :=
  ∀ n, P9710730570825948855.a n = A350331 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9710730570825948855.correct : P9710730570825948855.Spec := by
  sequence_tactic Tactics.unfold_references [A350331] [A350331.P9710730570825948855.a, A350331.P13927814064560633855.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A079275, A079275.P13384608062085188173.a, A086971, A086971.P8267424955413097261.a, A238949, A238949.P10522096884235985667.a, A056170, A056170.P910878729848546389.a, A056169, A056169.P17430176249366647977.a, A055231, A055231.P8962300905713718501.a] {features := ["choose"]}

end A350331

/-! ## A350331.P4638408184670135964

`A163523(n+1)-A262095(n+1)`
-/

namespace A350331.P4638408184670135964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163523 (n + 1) - A262095 (n + 1)

end

end A350331.P4638408184670135964

namespace A350331

/-- `A163523(n+1)-A262095(n+1)` -/
def P4638408184670135964.Spec : Prop :=
  ∀ n, P4638408184670135964.a n = A350331 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4638408184670135964.correct : P4638408184670135964.Spec := by
  sequence_tactic Tactics.unfold_references [A350331] [A350331.P4638408184670135964.a, A350331.P13927814064560633855.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A086971, A086971.P8267424955413097261.a, A163523, A163523.P17500706477665394313.a, A262095, A262095.P10827467733905052003.a, A000005, A000005.P16091521709108585461.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A056169, A056169.P17430176249366647977.a, A051731, A051731.P11318043630102858095.a, A055231, A055231.P8962300905713718501.a] {features := ["choose"]}

end A350331

/-! ## A350331.P16234183217432345418

`A350338(n+1)-A101606(n+1)`
-/

namespace A350331.P16234183217432345418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350338 (n + 1) - A101606 (n + 1)

end

end A350331.P16234183217432345418

namespace A350331

/-- `A350338(n+1)-A101606(n+1)` -/
def P16234183217432345418.Spec : Prop :=
  ∀ n, P16234183217432345418.a n = A350331 (n + 1)

end A350331

/-! ## A350331.P15766383430090214307

`A086971(n+1)+A001222(∏{p}[n+1, #])`
-/

namespace A350331.P15766383430090214307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1) + A001222 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A350331.P15766383430090214307

namespace A350331

/-- `A086971(n+1)+A001222(∏{p}[n+1, #])` -/
def P15766383430090214307.Spec : Prop :=
  ∀ n, P15766383430090214307.a n = A350331 (n + 1)

end A350331

/-! ## A350331.P3051848245931937773

`A001221(n+1)+A106405(n+1)+A106404(n+1)`
-/

namespace A350331.P3051848245931937773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) + (A106405 (n + 1) + A106404 (n + 1))

end

end A350331.P3051848245931937773

namespace A350331

/-- `A001221(n+1)+A106405(n+1)+A106404(n+1)` -/
def P3051848245931937773.Spec : Prop :=
  ∀ n, P3051848245931937773.a n = A350331 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3051848245931937773.correct : P3051848245931937773.Spec := by
  sequence_tactic Tactics.unfold_references [A350331] [A350331.P3051848245931937773.a, A350331.P13927814064560633855.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A086971, A086971.P8267424955413097261.a, A106404, A106404.P11986901570279237370.f1, A106404.P11986901570279237370.a, A106405, A106405.P14402904271098237239.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A056169, A056169.P17430176249366647977.a, A055231, A055231.P8962300905713718501.a] {features := ["choose"]}

end A350331

/-! ## A350331.P14501579536066211355

`A086971(n+1)+A249767(n+1)-A008683(n+1)`
-/

namespace A350331.P14501579536066211355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1) + (A249767 (n + 1) - A008683 (n + 1))

end

end A350331.P14501579536066211355

namespace A350331

/-- `A086971(n+1)+A249767(n+1)-A008683(n+1)` -/
def P14501579536066211355.Spec : Prop :=
  ∀ n, P14501579536066211355.a n = A350331 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14501579536066211355.correct : P14501579536066211355.Spec := by
  sequence_tactic Tactics.unfold_references [A350331] [A350331.P14501579536066211355.a, A350331.P13927814064560633855.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A086971, A086971.P8267424955413097261.a, A249767, A249767.P12062249745912461612.a, A056170, A056170.P910878729848546389.a, A079275, A079275.P13384608062085188173.a, A056169, A056169.P17430176249366647977.a, A055231, A055231.P8962300905713718501.a] {features := ["choose"]}

end A350331

/-! ## A350331.P11522127194718039521

`A106404(2*(n+1))+A086971(n+1)`
-/

namespace A350331.P11522127194718039521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106404 (2 * (n + 1)) + A086971 (n + 1)

end

end A350331.P11522127194718039521

namespace A350331

/-- `A106404(2*(n+1))+A086971(n+1)` -/
def P11522127194718039521.Spec : Prop :=
  ∀ n, P11522127194718039521.a n = A350331 (n + 1)

end A350331

/-! ## A350331.P4708461686266778021

`A086971(A087560(n+1))`
-/

namespace A350331.P4708461686266778021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (A087560 (n + 1)).toNat

end

end A350331.P4708461686266778021

namespace A350331

/-- `A086971(A087560(n+1))` -/
def P4708461686266778021.Spec : Prop :=
  ∀ n, P4708461686266778021.a n = A350331 (n + 1)

end A350331

/-!
# A350332: Numbers p^2*q, p < q odd primes such that p does not divide q-1.

The programs for A350332, there is no canonical definition to state claims against.
-/

/-! ## A350332.P7936654981003475445

`filter[A051532(n+1), A353474(#)]`
-/

namespace A350332.P7936654981003475445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051532 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353474 (f1 j).toNat = 1) n)

end

end A350332.P7936654981003475445

/-! ## A350332.P215461366802631379

`filter[A054395(n+1), A353474(#)]`
-/

namespace A350332.P215461366802631379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353474 (f1 j).toNat = 1) n)

end

end A350332.P215461366802631379

/-! ## A350332.P4575372852828610309

`filter[A056867(n+1), A353474(#)]`
-/

namespace A350332.P4575372852828610309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056867 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353474 (f1 j).toNat = 1) n)

end

end A350332.P4575372852828610309

/-! ## A350332.P16473512632054956197

`filter[A280862(n+1), A353474(#)]`
-/

namespace A350332.P16473512632054956197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280862 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353474 (f1 j).toNat = 1) n)

end

end A350332.P16473512632054956197

/-! ## A350332.P4658941413262948602

`filter[A350152(n+1), A353474(#)]`
-/

namespace A350332.P4658941413262948602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353474 (f1 j).toNat = 1) n)

end

end A350332.P4658941413262948602

/-!
# A350333: Irregular triangle read by rows in which row n lists all elements of the arrangement of the correspondence divisor/part related to the partitions of n in the following order: row n lists the n-th row of A026792 followed by the n-th row of A338156.

The programs for A350333, there is no canonical definition to state claims against.
-/

/-! ## A350333.P10966220899863555622

`A246028(and(7*n², A096185(n+4)))`
-/

namespace A350333.P10966220899863555622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246028 (Int.land (7 * n ^ 2 : ℤ) (A096185 (n + 4))).toNat

end

end A350333.P10966220899863555622

/-! ## A350333.P6852125385169960736

`gcd(A008347(A000285(n)), A049237(n+1))`
-/

namespace A350333.P6852125385169960736
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008347 (A000285 n).toNat) (A049237 (n + 1))

end

end A350333.P6852125385169960736

/-! ## A350333.P3690491448407943818

`A277873(A296119(3*n+4)+A218289(n))`
-/

namespace A350333.P3690491448407943818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277873 (A296119 (3 * n + 4) + A218289 n).toNat

end

end A350333.P3690491448407943818

/-! ## A350333.P4313181250935093040

`gcd(A160929(n+1), A163100(A160950(n+1)))`
-/

namespace A350333.P4313181250935093040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A160929 (n + 1)) (A163100 (A160950 (n + 1)).toNat)

end

end A350333.P4313181250935093040

/-! ## A350333.P5034264942774924421

`A066099(A187238(n+4)-A244122(n))`
-/

namespace A350333.P5034264942774924421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (A187238 (n + 4) - A244122 n).toNat

end

end A350333.P5034264942774924421

/-!
# A350337: Sum of the divisors of n that are prime or the product of 2 (not necessarily distinct) primes.

The programs for A350337, the canonical program `A350337.P9833079415363379822` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350337 has offset 1).

The definition of A350337 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A076290, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A350337.P9833079415363379822

`A008472(n+1)+A076290(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A350337

/-- `A008472(n+1)+A076290(n+1)` -/
def P9833079415363379822.Spec : Prop :=
  ∀ n, P9833079415363379822.a n = A350337 (n + 1)

theorem P9833079415363379822.correct : P9833079415363379822.Spec := by
  intro n
  simp only [A350337, Nat.add_sub_cancel]

end A350337

/-! ## A350337.P9293771005318296457

`∑{d}[1+n, #*A101040(#)]`
-/

namespace A350337.P9293771005318296457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A101040 d

end

end A350337.P9293771005318296457

namespace A350337

/-- `∑{d}[1+n, #*A101040(#)]` -/
def P9293771005318296457.Spec : Prop :=
  ∀ n, P9293771005318296457.a n = A350337 (n + 1)

end A350337

/-! ## A350337.P14839455156430225846

`∑{p}[n+1, #]+∑{d}[n+1, #*A064911(#)]`
-/

namespace A350337.P14839455156430225846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) + ∑ d ∈ Nat.divisors (f2 n), (d : ℤ) * A064911 d

end

end A350337.P14839455156430225846

namespace A350337

/-- `∑{p}[n+1, #]+∑{d}[n+1, #*A064911(#)]` -/
def P14839455156430225846.Spec : Prop :=
  ∀ n, P14839455156430225846.a n = A350337 (n + 1)

end A350337

/-! ## A350337.P7969060704531704536

`A076290(n+1)+Δ[A024924(n)]`
-/

namespace A350337.P7969060704531704536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024924 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076290 (n + 1) + (f1 (n + 1) - f1 n)

end

end A350337.P7969060704531704536

namespace A350337

/-- `A076290(n+1)+Δ[A024924(n)]` -/
def P7969060704531704536.Spec : Prop :=
  ∀ n, P7969060704531704536.a n = A350337 (n + 1)

end A350337

/-! ## A350337.P7726491076312031615

`A076290(n+1)+sqrt(A235323(n+1))`
-/

namespace A350337.P7726491076312031615
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A076290 (n + 1) : ℝ) + Real.sqrt (A235323 (n + 1) : ℝ)

end

end A350337.P7726491076312031615

namespace A350337

/-- `A076290(n+1)+sqrt(A235323(n+1))` -/
def P7726491076312031615.Spec : Prop :=
  ∀ n, P7726491076312031615.a n = (A350337 (n + 1) : ℝ)

end A350337

/-! ## A350337.P4497147781767695331

`A076290(n+1)+A001414(A007947(n+1))`
-/

namespace A350337.P4497147781767695331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076290 (n + 1) + A001414 (A007947 (n + 1)).toNat

end

end A350337.P4497147781767695331

namespace A350337

/-- `A076290(n+1)+A001414(A007947(n+1))` -/
def P4497147781767695331.Spec : Prop :=
  ∀ n, P4497147781767695331.a n = A350337 (n + 1)

end A350337

/-! ## A350337.P10017257302782929861

`∑{p}[n+1, #]+∑{d}[n+1, #*A101605(2*#)]`
-/

namespace A350337.P10017257302782929861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) + ∑ d ∈ Nat.divisors (f2 n), (d : ℤ) * A101605 (2 * d)

end

end A350337.P10017257302782929861

namespace A350337

/-- `∑{p}[n+1, #]+∑{d}[n+1, #*A101605(2*#)]` -/
def P10017257302782929861.Spec : Prop :=
  ∀ n, P10017257302782929861.a n = A350337 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10017257302782929861.correct : P10017257302782929861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A350337] [A350337.P10017257302782929861.f1, A350337.P10017257302782929861.f2, A350337.P10017257302782929861.a, A350337.P9833079415363379822.a] [A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A076290, A076290.P10407532045046765191.f1, A076290.P10407532045046765191.a, A101605, A101605.P6889417430511911463.f1, A101605.P6889417430511911463.a]

end A350337

/-! ## A350337.P7805397371811988226

`∑{p}[n+1, #]+∑{d}[n+1, #*A101637(#*#)]`
-/

namespace A350337.P7805397371811988226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) + ∑ d ∈ Nat.divisors (f2 n), (d : ℤ) * A101637 (d * d)

end

end A350337.P7805397371811988226

namespace A350337

/-- `∑{p}[n+1, #]+∑{d}[n+1, #*A101637(#*#)]` -/
def P7805397371811988226.Spec : Prop :=
  ∀ n, P7805397371811988226.a n = A350337 (n + 1)

end A350337

/-!
# A350338: Number of nontrivial divisors of n that are the product of up to 3 (not necessarily distinct) primes.

The programs for A350338, the canonical program `A350338.P10016446351080023366` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350338 has offset 1).

The definition of A350338 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350338.P10016446351080023366

`∑{d}[n+1, A340369(#)]-1`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A350338

/-- `∑{d}[n+1, A340369(#)]-1` -/
def P10016446351080023366.Spec : Prop :=
  ∀ n, P10016446351080023366.a n = A350338 (n + 1)

theorem P10016446351080023366.correct : P10016446351080023366.Spec := by
  intro n
  simp only [A350338, Nat.add_sub_cancel]

end A350338

/-! ## A350338.P870025491850385900

`A350331(1+n)+A101606(n+1)`
-/

namespace A350338.P870025491850385900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350331 (1 + n) + A101606 (n + 1)

end

end A350338.P870025491850385900

namespace A350338

/-- `A350331(1+n)+A101606(n+1)` -/
def P870025491850385900.Spec : Prop :=
  ∀ n, P870025491850385900.a n = A350338 (n + 1)

end A350338

/-! ## A350338.P13718954634891177443

`A350331(n+1)+∑{d}[n+1, A101605(#)]`
-/

namespace A350338.P13718954634891177443
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350331 (n + 1) + ∑ d ∈ Nat.divisors (f1 n), A101605 d

end

end A350338.P13718954634891177443

namespace A350338

/-- `A350331(n+1)+∑{d}[n+1, A101605(#)]` -/
def P13718954634891177443.Spec : Prop :=
  ∀ n, P13718954634891177443.a n = A350338 (n + 1)

end A350338

/-! ## A350338.P2213912814166398523

`A350331(n+1)+∑{d}[n+1, A015989(A001222(#)+3)]`
-/

namespace A350338.P2213912814166398523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350331 (n + 1) + ∑ d ∈ Nat.divisors (f1 n), A015989 (A001222 d + 3).toNat

end

end A350338.P2213912814166398523

namespace A350338

/-- `A350331(n+1)+∑{d}[n+1, A015989(A001222(#)+3)]` -/
def P2213912814166398523.Spec : Prop :=
  ∀ n, P2213912814166398523.a n = A350338 (n + 1)

end A350338

/-! ## A350338.P18022639792951441627

`A101606(4*A003961(n+1))`
-/

namespace A350338.P18022639792951441627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101606 (4 * A003961 (n + 1)).toNat

end

end A350338.P18022639792951441627

namespace A350338

/-- `A101606(4*A003961(n+1))` -/
def P18022639792951441627.Spec : Prop :=
  ∀ n, P18022639792951441627.a n = A350338 (n + 1)

end A350338

/-!
# A350339: Sum of the nontrivial divisors of n that are the product of up to 3 (not necessarily distinct) primes.

The programs for A350339, there is no canonical definition to state claims against.
-/

/-! ## A350339.P8633215777157471069

`A074400(n+1)/2-(n+2)^A167688(A090106(n+1))`
-/

namespace A350339.P8633215777157471069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074400 (n + 1) : ℚ) / 2 - (n + 2 : ℚ) ^ (A167688 (A090106 (n + 1)).toNat : ℤ)

end

end A350339.P8633215777157471069

/-! ## A350339.P391293824127038513

`∑{d}[n+1, #]-A361523(A033809(n+1))`
-/

namespace A350339.P391293824127038513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A361523 (A033809 (n + 1)).toNat

end

end A350339.P391293824127038513

/-! ## A350339.P6385047375188884271

`∑{d}[n+1, #]-A361523(A046067(n+1))`
-/

namespace A350339.P6385047375188884271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - A361523 (A046067 (n + 1)).toNat

end

end A350339.P6385047375188884271

/-! ## A350339.P10133622272739786400

`(A074400(n+1)/2-1)%A160421(2*n+3)`
-/

namespace A350339.P10133622272739786400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A074400 (n + 1) : ℚ) / 2 - 1)) (A160421 (2 * n + 3))

end

end A350339.P10133622272739786400

/-! ## A350339.P16249447576168018463

`A039653(A187829(n+1))`
-/

namespace A350339.P16249447576168018463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 (A187829 (n + 1)).toNat

end

end A350339.P16249447576168018463

/-!
# A350340: a(n) is the smallest k such that k^2 is an abelian order with precisely 2^n groups.

The programs for A350340, there is no canonical definition to state claims against.
-/

/-! ## A350340.P2250036012430644852

`sqrt(A350341(n))`
-/

namespace A350340.P2250036012430644852
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A350341 n : ℝ)

end

end A350340.P2250036012430644852

/-! ## A350340.P8194628892283205478

`root(A350341(n), p?[A025463(n)])`
-/

namespace A350340.P8194628892283205478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025463 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A350341 n : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A350340.P8194628892283205478

/-! ## A350340.P3194917413671412529

`root(A350341(n), A036452(n+1))`
-/

namespace A350340.P3194917413671412529
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A350341 n : ℝ) ^ (1 / (A036452 (n + 1) : ℝ))

end

end A350340.P3194917413671412529

/-! ## A350340.P155238674870934612

`root(A350341(n), 2%A001248(n+1))`
-/

namespace A350340.P155238674870934612
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A350341 n : ℝ) ^ (1 / (Int.tmod 2 (A001248 (n + 1)) : ℝ))

end

end A350340.P155238674870934612

/-! ## A350340.P8255718116880769100

`A350341(n)^(A001221(A007519(n+1))/2)`
-/

namespace A350340.P8255718116880769100
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A350341 n : ℝ) ^ ((A001221 (A007519 (n + 1)).toNat : ℚ) / 2 : ℝ)

end

end A350340.P8255718116880769100

/-!
# A350341: a(n) is the smallest abelian order with precisely 2^n groups.

The programs for A350341, there is no canonical definition to state claims against.
-/

/-! ## A350341.P11688404138151129039

`A350340(n)²`
-/

namespace A350341.P11688404138151129039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350340 n ^ 2

end

end A350341.P11688404138151129039

/-! ## A350341.P12901586739230022928

`A350340(n)^(2%A000032(n+2))`
-/

namespace A350341.P12901586739230022928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350340 n : ℚ) ^ (Int.tmod 2 (A000032 (n + 2)) : ℤ)

end

end A350341.P12901586739230022928

/-! ## A350341.P18297197493564376697

`A350340(n)^A020639(A017342(n))`
-/

namespace A350341.P18297197493564376697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350340 n : ℚ) ^ (A020639 (A017342 n).toNat : ℤ)

end

end A350341.P18297197493564376697

/-! ## A350341.P4319353039980165495

`A350340(n)^A020639(A079908(n))`
-/

namespace A350341.P4319353039980165495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350340 n : ℚ) ^ (A020639 (A079908 n).toNat : ℤ)

end

end A350341.P4319353039980165495

/-! ## A350341.P2798843102005409222

`A350340(n)^A020639(A019560(n))`
-/

namespace A350341.P2798843102005409222
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350340 n : ℚ) ^ (A020639 (A019560 n).toNat : ℤ)

end

end A350341.P2798843102005409222

/-!
# A350342: Numbers k such that k^2 is an abelian order.

The programs for A350342, the canonical program `A350342.P14469462587994129721` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350342 has offset 1).

The definition of A350342 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8068 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350342.P5811532414611896497

`sqrt(A350343(n+1))`
-/

namespace A350342.P5811532414611896497
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A350343 (n + 1) : ℝ)

end

end A350342.P5811532414611896497

namespace A350342

/-- `sqrt(A350343(n+1))` -/
def P5811532414611896497.Spec : Prop :=
  ∀ n, P5811532414611896497.a n = (A350342 (n + 1) : ℝ)

end A350342

/-! ## A350342.P6574747279970588381

`eq[1, A300242(n+1)]+1`
-/

namespace A350342.P6574747279970588381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300242 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A350342.P6574747279970588381

namespace A350342

/-- `eq[1, A300242(n+1)]+1` -/
def P6574747279970588381.Spec : Prop :=
  ∀ n, (P6574747279970588381.a n : ℤ) = A350342 (n + 1)

end A350342

/-! ## A350342.P8538423007732762193

`lt[A300242(1+n), 2]+1`
-/

namespace A350342.P8538423007732762193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300242 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A350342.P8538423007732762193

namespace A350342

/-- `lt[A300242(1+n), 2]+1` -/
def P8538423007732762193.Spec : Prop :=
  ∀ n, (P8538423007732762193.a n : ℤ) = A350342 (n + 1)

end A350342

/-! ## A350342.P16084686638202353184

`lt[A326196(1+n), 3]+1`
-/

namespace A350342.P16084686638202353184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326196 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A350342.P16084686638202353184

namespace A350342

/-- `lt[A326196(1+n), 3]+1` -/
def P16084686638202353184.Spec : Prop :=
  ∀ n, (P16084686638202353184.a n : ℤ) = A350342 (n + 1)

end A350342

/-! ## A350342.P12946524730307154197

`lt[row(A326192(n+1)), 2]+1`
-/

namespace A350342.P12946524730307154197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A326192 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A350342.P12946524730307154197

namespace A350342

/-- `lt[row(A326192(n+1)), 2]+1` -/
def P12946524730307154197.Spec : Prop :=
  ∀ n, (P12946524730307154197.a n : ℤ) = A350342 (n + 1)

end A350342

/-! ## A350342.P4697786311840115193

`∪[A008578(n+1), A350344(n+1)]`
-/

namespace A350342.P4697786311840115193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A350342.P4697786311840115193

namespace A350342

/-- `∪[A008578(n+1), A350344(n+1)]` -/
def P4697786311840115193.Spec : Prop :=
  ∀ n, (P4697786311840115193.a n : ℤ) = A350342 (n + 1)

end A350342

/-! ## A350342.P14469462587994129721

`filter[A003277(n+1), A325964(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A350342

/-- `filter[A003277(n+1), A325964(#)]` -/
def P14469462587994129721.Spec : Prop :=
  ∀ n, P14469462587994129721.a n = A350342 (n + 1)

theorem P14469462587994129721.correct : P14469462587994129721.Spec := by
  intro n
  simp only [A350342, Nat.add_sub_cancel]

end A350342

/-! ## A350342.P1668497103223957194

`∩[A003277(n+1), A014567(n+1)]`
-/

namespace A350342.P1668497103223957194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014567 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350342.P1668497103223957194

namespace A350342

/-- `∩[A003277(n+1), A014567(n+1)]` -/
def P1668497103223957194.Spec : Prop :=
  ∀ n, (P1668497103223957194.a n : ℤ) = A350342 (n + 1)

end A350342

/-! ## A350342.P6836171010896353177

`record[A109395(A014567(n+1))]`
-/

namespace A350342.P6836171010896353177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109395 (A014567 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350342.P6836171010896353177

namespace A350342

/-- `record[A109395(A014567(n+1))]` -/
def P6836171010896353177.Spec : Prop :=
  ∀ n, P6836171010896353177.a n = A350342 (n + 1)

end A350342

/-! ## A350342.P13311551617551390651

`record[A109395(n+1)/A306682(n+1)]`
-/

namespace A350342.P13311551617551390651
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109395 (n + 1) : ℚ) / (A306682 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350342.P13311551617551390651

namespace A350342

/-- `record[A109395(n+1)/A306682(n+1)]` -/
def P13311551617551390651.Spec : Prop :=
  ∀ n, P13311551617551390651.a n = (A350342 (n + 1) : ℚ)

end A350342

/-! ## A350342.P3917502507045745602

`∩[A003277(n+1), A306528(n+1)]`
-/

namespace A350342.P3917502507045745602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350342.P3917502507045745602

namespace A350342

/-- `∩[A003277(n+1), A306528(n+1)]` -/
def P3917502507045745602.Spec : Prop :=
  ∀ n, (P3917502507045745602.a n : ℤ) = A350342 (n + 1)

end A350342

/-! ## A350342.P13557104582835805390

`record[sqrt(A386402(n+1))]`
-/

namespace A350342.P13557104582835805390
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A386402 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350342.P13557104582835805390

namespace A350342

/-- `record[sqrt(A386402(n+1))]` -/
def P13557104582835805390.Spec : Prop :=
  ∀ n, P13557104582835805390.a n = (A350342 (n + 1) : ℝ)

end A350342

/-! ## A350342.P15608035783755381524

`eq[1, gcd(A007434(n+1), n+1)]+1`
-/

namespace A350342.P15608035783755381524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007434 (n + 1)) (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A350342.P15608035783755381524

namespace A350342

/-- `eq[1, gcd(A007434(n+1), n+1)]+1` -/
def P15608035783755381524.Spec : Prop :=
  ∀ n, (P15608035783755381524.a n : ℤ) = A350342 (n + 1)

end A350342

/-! ## A350342.P7938401166595002477

`record[A017666(A003277(n+1))]`
-/

namespace A350342.P7938401166595002477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (A003277 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350342.P7938401166595002477

namespace A350342

/-- `record[A017666(A003277(n+1))]` -/
def P7938401166595002477.Spec : Prop :=
  ∀ n, P7938401166595002477.a n = A350342 (n + 1)

end A350342

/-! ## A350342.P9334606188137484740

`record[A109395(A017666(n+1))]`
-/

namespace A350342.P9334606188137484740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109395 (A017666 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350342.P9334606188137484740

namespace A350342

/-- `record[A109395(A017666(n+1))]` -/
def P9334606188137484740.Spec : Prop :=
  ∀ n, P9334606188137484740.a n = A350342 (n + 1)

end A350342

/-! ## A350342.P6626552336029635093

`record[A017666(A195637(n+1))]`
-/

namespace A350342.P6626552336029635093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (A195637 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350342.P6626552336029635093

namespace A350342

/-- `record[A017666(A195637(n+1))]` -/
def P6626552336029635093.Spec : Prop :=
  ∀ n, P6626552336029635093.a n = A350342 (n + 1)

end A350342

/-! ## A350342.P13543035521371387887

`record[A017666(A225680(n+1))]`
-/

namespace A350342.P13543035521371387887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (A225680 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350342.P13543035521371387887

namespace A350342

/-- `record[A017666(A225680(n+1))]` -/
def P13543035521371387887.Spec : Prop :=
  ∀ n, P13543035521371387887.a n = A350342 (n + 1)

end A350342

/-! ## A350342.P11812352574984105122

`filter[A014567(n+1), A297086(#)]`
-/

namespace A350342.P11812352574984105122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014567 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A297086 (f1 j).toNat = 1) n)

end

end A350342.P11812352574984105122

namespace A350342

/-- `filter[A014567(n+1), A297086(#)]` -/
def P11812352574984105122.Spec : Prop :=
  ∀ n, P11812352574984105122.a n = A350342 (n + 1)

end A350342

/-! ## A350342.P18011798358911324669

`filter[A306528(n+1), A297086(#)]`
-/

namespace A350342.P18011798358911324669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306528 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A297086 (f1 j).toNat = 1) n)

end

end A350342.P18011798358911324669

namespace A350342

/-- `filter[A306528(n+1), A297086(#)]` -/
def P18011798358911324669.Spec : Prop :=
  ∀ n, P18011798358911324669.a n = A350342 (n + 1)

end A350342

/-! ## A350342.P15197719479600904246

`record[A017666(n+1)-A331176(n+1)]`
-/

namespace A350342.P15197719479600904246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (n + 1) - A331176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350342.P15197719479600904246

namespace A350342

/-- `record[A017666(n+1)-A331176(n+1)]` -/
def P15197719479600904246.Spec : Prop :=
  ∀ n, P15197719479600904246.a n = A350342 (n + 1)

end A350342

/-!
# A350343: Square numbers k that are abelian orders.

The programs for A350343, the canonical program `A350343.P17281856427666000810` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350343 has offset 1).

The definition of A350343 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A350342, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A350343.P17281856427666000810

`A350342(n+1)²`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A350343

/-- `A350342(n+1)²` -/
def P17281856427666000810.Spec : Prop :=
  ∀ n, P17281856427666000810.a n = A350343 (n + 1)

theorem P17281856427666000810.correct : P17281856427666000810.Spec := by
  intro n
  simp only [A350343, Nat.add_sub_cancel]

end A350343

/-! ## A350343.P13359344691519932987

`(lt[A300242(n+1), 2]+1)²`
-/

namespace A350343.P13359344691519932987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300242 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) ^ 2

end

end A350343.P13359344691519932987

namespace A350343

/-- `(lt[A300242(n+1), 2]+1)²` -/
def P13359344691519932987.Spec : Prop :=
  ∀ n, (P13359344691519932987.a n : ℤ) = A350343 (n + 1)

end A350343

/-! ## A350343.P6904511581854117681

`(1+lt[A326196(n+1), 3])²`
-/

namespace A350343.P6904511581854117681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326196 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n) ^ 2

end

end A350343.P6904511581854117681

namespace A350343

/-- `(1+lt[A326196(n+1), 3])²` -/
def P6904511581854117681.Spec : Prop :=
  ∀ n, (P6904511581854117681.a n : ℤ) = A350343 (n + 1)

end A350343

/-! ## A350343.P4321204139395142974

`∪[A280076(n+1), A350345(n+1)]`
-/

namespace A350343.P4321204139395142974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280076 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350345 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A350343.P4321204139395142974

namespace A350343

/-- `∪[A280076(n+1), A350345(n+1)]` -/
def P4321204139395142974.Spec : Prop :=
  ∀ n, (P4321204139395142974.a n : ℤ) = A350343 (n + 1)

end A350343

/-! ## A350343.P9293998651243184391

`∪[A008578(n+1), A350344(n+1)]²`
-/

namespace A350343.P9293998651243184391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350343.P9293998651243184391

namespace A350343

/-- `∪[A008578(n+1), A350344(n+1)]²` -/
def P9293998651243184391.Spec : Prop :=
  ∀ n, (P9293998651243184391.a n : ℤ) = A350343 (n + 1)

end A350343

/-! ## A350343.P13878766314538959101

`∩[A003277(n+1), A014567(n+1)]²`
-/

namespace A350343.P13878766314538959101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014567 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350343.P13878766314538959101

namespace A350343

/-- `∩[A003277(n+1), A014567(n+1)]²` -/
def P13878766314538959101.Spec : Prop :=
  ∀ n, (P13878766314538959101.a n : ℤ) = A350343 (n + 1)

end A350343

/-! ## A350343.P16329429327040337348

`record[A109395(A014567(n+1))²]`
-/

namespace A350343.P16329429327040337348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109395 (A014567 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P16329429327040337348

namespace A350343

/-- `record[A109395(A014567(n+1))²]` -/
def P16329429327040337348.Spec : Prop :=
  ∀ n, P16329429327040337348.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P15280977342841994129

`record[A386402(1+n)]`
-/

namespace A350343.P15280977342841994129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386402 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P15280977342841994129

namespace A350343

/-- `record[A386402(1+n)]` -/
def P15280977342841994129.Spec : Prop :=
  ∀ n, P15280977342841994129.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P4247000010630366135

`record[A050399(A014567(n+1))]`
-/

namespace A350343.P4247000010630366135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050399 (A014567 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P4247000010630366135

namespace A350343

/-- `record[A050399(A014567(n+1))]` -/
def P4247000010630366135.Spec : Prop :=
  ∀ n, P4247000010630366135.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P896509105461308797

`record[A050399(A017666(n+1))]`
-/

namespace A350343.P896509105461308797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050399 (A017666 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P896509105461308797

namespace A350343

/-- `record[A050399(A017666(n+1))]` -/
def P896509105461308797.Spec : Prop :=
  ∀ n, P896509105461308797.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P5434691618935900055

`record[A050399(A332881(n+1))]`
-/

namespace A350343.P5434691618935900055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050399 (A332881 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P5434691618935900055

namespace A350343

/-- `record[A050399(A332881(n+1))]` -/
def P5434691618935900055.Spec : Prop :=
  ∀ n, P5434691618935900055.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P17583165989291129850

`record[A017666(A003277(n+1))²]`
-/

namespace A350343.P17583165989291129850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (A003277 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P17583165989291129850

namespace A350343

/-- `record[A017666(A003277(n+1))²]` -/
def P17583165989291129850.Spec : Prop :=
  ∀ n, P17583165989291129850.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P16641112959223825633

`record[A017666(A109395(n+1))²]`
-/

namespace A350343.P16641112959223825633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (A109395 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P16641112959223825633

namespace A350343

/-- `record[A017666(A109395(n+1))²]` -/
def P16641112959223825633.Spec : Prop :=
  ∀ n, P16641112959223825633.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P8374981582970913260

`record[A017666(A195637(n+1))²]`
-/

namespace A350343.P8374981582970913260
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (A195637 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P8374981582970913260

namespace A350343

/-- `record[A017666(A195637(n+1))²]` -/
def P8374981582970913260.Spec : Prop :=
  ∀ n, P8374981582970913260.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P8320162743099469606

`record[A017666(A225680(n+1))²]`
-/

namespace A350343.P8320162743099469606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (A225680 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P8320162743099469606

namespace A350343

/-- `record[A017666(A225680(n+1))²]` -/
def P8320162743099469606.Spec : Prop :=
  ∀ n, P8320162743099469606.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P1502958669834671144

`record[A017666(n+1)*A109395(n+1)]`
-/

namespace A350343.P1502958669834671144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (n + 1) * A109395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P1502958669834671144

namespace A350343

/-- `record[A017666(n+1)*A109395(n+1)]` -/
def P1502958669834671144.Spec : Prop :=
  ∀ n, P1502958669834671144.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P960060459285332182

`record[A017666(n+1)*A195637(n+1)]`
-/

namespace A350343.P960060459285332182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (n + 1) * A195637 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P960060459285332182

namespace A350343

/-- `record[A017666(n+1)*A195637(n+1)]` -/
def P960060459285332182.Spec : Prop :=
  ∀ n, P960060459285332182.a n = A350343 (n + 1)

end A350343

/-! ## A350343.P8810791500836731221

`record[A050399(n+1)/A009194(n+1)]`
-/

namespace A350343.P8810791500836731221
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050399 (n + 1) : ℚ) / (A009194 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P8810791500836731221

namespace A350343

/-- `record[A050399(n+1)/A009194(n+1)]` -/
def P8810791500836731221.Spec : Prop :=
  ∀ n, P8810791500836731221.a n = (A350343 (n + 1) : ℚ)

end A350343

/-! ## A350343.P443152936389183073

`record[A050399(n+1)/A082068(n+1)]`
-/

namespace A350343.P443152936389183073
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050399 (n + 1) : ℚ) / (A082068 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P443152936389183073

namespace A350343

/-- `record[A050399(n+1)/A082068(n+1)]` -/
def P443152936389183073.Spec : Prop :=
  ∀ n, P443152936389183073.a n = (A350343 (n + 1) : ℚ)

end A350343

/-! ## A350343.P2469065162320341294

`record[A050399(n+1)/A306682(n+1)]`
-/

namespace A350343.P2469065162320341294
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050399 (n + 1) : ℚ) / (A306682 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350343.P2469065162320341294

namespace A350343

/-- `record[A050399(n+1)/A306682(n+1)]` -/
def P2469065162320341294.Spec : Prop :=
  ∀ n, P2469065162320341294.a n = (A350343 (n + 1) : ℚ)

end A350343

/-!
# A350344: Composite k such that k^2 is an abelian order.

The programs for A350344, the canonical program `A350344.P15973079561338052148` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350344 has offset 1).

The definition of A350344 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7069 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350344.P7746254275811415276

`sqrt(A350345(1+n))`
-/

namespace A350344.P7746254275811415276
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A350345 (1 + n) : ℝ)

end

end A350344.P7746254275811415276

namespace A350344

/-- `sqrt(A350345(1+n))` -/
def P7746254275811415276.Spec : Prop :=
  ∀ n, P7746254275811415276.a n = (A350344 (n + 1) : ℝ)

end A350344

/-! ## A350344.P1879193103596471206

`col(2*A350345(n+1))`
-/

namespace A350344.P1879193103596471206
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (2 * A350345 (n + 1)).toNat

end

end A350344.P1879193103596471206

namespace A350344

/-- `col(2*A350345(n+1))` -/
def P1879193103596471206.Spec : Prop :=
  ∀ n, (P1879193103596471206.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P15973079561338052148

`filter[A050384(1+n), A355816(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A350344

/-- `filter[A050384(1+n), A355816(#)]` -/
def P15973079561338052148.Spec : Prop :=
  ∀ n, P15973079561338052148.a n = A350344 (n + 1)

theorem P15973079561338052148.correct : P15973079561338052148.Spec := by
  intro n
  simp only [A350344, Nat.add_sub_cancel]

end A350344

/-! ## A350344.P5293905042600322822

`filter[A050384(n+2), A325964(#)]`
-/

namespace A350344.P5293905042600322822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050384 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A325964 (f1 j).toNat = 1) n)

end

end A350344.P5293905042600322822

namespace A350344

/-- `filter[A050384(n+2), A325964(#)]` -/
def P5293905042600322822.Spec : Prop :=
  ∀ n, P5293905042600322822.a n = A350344 (n + 1)

end A350344

/-! ## A350344.P12427074033881798415

`∩[A050384(n+1), A248020(n+1)]`
-/

namespace A350344.P12427074033881798415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050384 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P12427074033881798415

namespace A350344

/-- `∩[A050384(n+1), A248020(n+1)]` -/
def P12427074033881798415.Spec : Prop :=
  ∀ n, (P12427074033881798415.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P6167826771485115636

`∩[A050384(n+1), A095738(n+1)]`
-/

namespace A350344.P6167826771485115636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050384 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095738 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P6167826771485115636

namespace A350344

/-- `∩[A050384(n+1), A095738(n+1)]` -/
def P6167826771485115636.Spec : Prop :=
  ∀ n, (P6167826771485115636.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P392910047251567602

`∩[A003624(n+1), A050384(n+1)]`
-/

namespace A350344.P392910047251567602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050384 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P392910047251567602

namespace A350344

/-- `∩[A003624(n+1), A050384(n+1)]` -/
def P392910047251567602.Spec : Prop :=
  ∀ n, (P392910047251567602.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P16752038376429372129

`filter[A350342(n+1), A066247(#)]`
-/

namespace A350344.P16752038376429372129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A350344.P16752038376429372129

namespace A350344

/-- `filter[A350342(n+1), A066247(#)]` -/
def P16752038376429372129.Spec : Prop :=
  ∀ n, P16752038376429372129.a n = A350344 (n + 1)

end A350344

/-! ## A350344.P1281730926474109272

`filter[A350342(n+1), A202238(#)]`
-/

namespace A350344.P1281730926474109272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A350344.P1281730926474109272

namespace A350344

/-- `filter[A350342(n+1), A202238(#)]` -/
def P1281730926474109272.Spec : Prop :=
  ∀ n, P1281730926474109272.a n = A350344 (n + 1)

end A350344

/-! ## A350344.P2591581630060475378

`∩[A003624(n+1), A350342(n+1)]`
-/

namespace A350344.P2591581630060475378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P2591581630060475378

namespace A350344

/-- `∩[A003624(n+1), A350342(n+1)]` -/
def P2591581630060475378.Spec : Prop :=
  ∀ n, (P2591581630060475378.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P2975233568821928536

`∩[A038509(n+1), A350342(n+1)]`
-/

namespace A350344.P2975233568821928536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038509 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P2975233568821928536

namespace A350344

/-- `∩[A038509(n+1), A350342(n+1)]` -/
def P2975233568821928536.Spec : Prop :=
  ∀ n, (P2975233568821928536.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P1178676298736822809

`∩[A024556(n+1), A350342(n+1)]`
-/

namespace A350344.P1178676298736822809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024556 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P1178676298736822809

namespace A350344

/-- `∩[A024556(n+1), A350342(n+1)]` -/
def P1178676298736822809.Spec : Prop :=
  ∀ n, (P1178676298736822809.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P11874215908394579164

`∩[A344585(n+1), A350342(n+1)]`
-/

namespace A350344.P11874215908394579164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344585 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P11874215908394579164

namespace A350344

/-- `∩[A344585(n+1), A350342(n+1)]` -/
def P11874215908394579164.Spec : Prop :=
  ∀ n, (P11874215908394579164.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P6744809108871474629

`∩[A336548(n+1), A350342(n+1)]`
-/

namespace A350344.P6744809108871474629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336548 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P6744809108871474629

namespace A350344

/-- `∩[A336548(n+1), A350342(n+1)]` -/
def P6744809108871474629.Spec : Prop :=
  ∀ n, (P6744809108871474629.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P3090100333866682273

`filter[A003277(n+1), A355816(#)]`
-/

namespace A350344.P3090100333866682273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355816 (f1 j).toNat = 1) n)

end

end A350344.P3090100333866682273

namespace A350344

/-- `filter[A003277(n+1), A355816(#)]` -/
def P3090100333866682273.Spec : Prop :=
  ∀ n, P3090100333866682273.a n = A350344 (n + 1)

end A350344

/-! ## A350344.P14013042749553748767

`∩[A003277(n+1), A003624(n+1)]`
-/

namespace A350344.P14013042749553748767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003624 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P14013042749553748767

namespace A350344

/-- `∩[A003277(n+1), A003624(n+1)]` -/
def P14013042749553748767.Spec : Prop :=
  ∀ n, (P14013042749553748767.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P13032467074816861616

`∩[A003277(n+1), A095738(n+1)]`
-/

namespace A350344.P13032467074816861616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095738 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P13032467074816861616

namespace A350344

/-- `∩[A003277(n+1), A095738(n+1)]` -/
def P13032467074816861616.Spec : Prop :=
  ∀ n, (P13032467074816861616.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P10447619706607476293

`∩[A003277(n+1), A248020(n+1)]`
-/

namespace A350344.P10447619706607476293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P10447619706607476293

namespace A350344

/-- `∩[A003277(n+1), A248020(n+1)]` -/
def P10447619706607476293.Spec : Prop :=
  ∀ n, (P10447619706607476293.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P15921350948647483752

`∩[A003277(n+1), A346400(n+1)]`
-/

namespace A350344.P15921350948647483752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P15921350948647483752

namespace A350344

/-- `∩[A003277(n+1), A346400(n+1)]` -/
def P15921350948647483752.Spec : Prop :=
  ∀ n, (P15921350948647483752.a n : ℤ) = A350344 (n + 1)

end A350344

/-! ## A350344.P7838353979424853199

`∩[A067887(n+1), A350342(n+1)]`
-/

namespace A350344.P7838353979424853199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067887 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350344.P7838353979424853199

namespace A350344

/-- `∩[A067887(n+1), A350342(n+1)]` -/
def P7838353979424853199.Spec : Prop :=
  ∀ n, (P7838353979424853199.a n : ℤ) = A350344 (n + 1)

end A350344

/-!
# A350345: Squares of composite numbers k that are abelian orders.

The programs for A350345, the canonical program `A350345.P6937258205701611125` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350345 has offset 1).

The definition of A350345 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A350344, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A350345.P6937258205701611125

`A350344(n+1)²`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A350345

/-- `A350344(n+1)²` -/
def P6937258205701611125.Spec : Prop :=
  ∀ n, P6937258205701611125.a n = A350345 (n + 1)

theorem P6937258205701611125.correct : P6937258205701611125.Spec := by
  intro n
  simp only [A350345, Nat.add_sub_cancel]

end A350345

/-! ## A350345.P16171487500303834011

`A350344(1+n)*A350344(n+1)`
-/

namespace A350345.P16171487500303834011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350344 (1 + n) * A350344 (n + 1)

end

end A350345.P16171487500303834011

namespace A350345

/-- `A350344(1+n)*A350344(n+1)` -/
def P16171487500303834011.Spec : Prop :=
  ∀ n, P16171487500303834011.a n = A350345 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16171487500303834011.correct : P16171487500303834011.Spec := by
  sequence_tactic Tactics.unfold_ring [A350345] [A350345.P16171487500303834011.a, A350345.P6937258205701611125.a] []

end A350345

/-! ## A350345.P1796033715245430462

`filter[A050384(n+1), A355816(#)]²`
-/

namespace A350345.P1796033715245430462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050384 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355816 (f1 j).toNat = 1) n) ^ 2

end

end A350345.P1796033715245430462

namespace A350345

/-- `filter[A050384(n+1), A355816(#)]²` -/
def P1796033715245430462.Spec : Prop :=
  ∀ n, P1796033715245430462.a n = A350345 (n + 1)

end A350345

/-! ## A350345.P7475427775163140767

`∩[A050384(n+1), A248020(n+1)]²`
-/

namespace A350345.P7475427775163140767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050384 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P7475427775163140767

namespace A350345

/-- `∩[A050384(n+1), A248020(n+1)]²` -/
def P7475427775163140767.Spec : Prop :=
  ∀ n, (P7475427775163140767.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P4783273217005764240

`∩[A050384(n+1), A095738(n+1)]²`
-/

namespace A350345.P4783273217005764240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050384 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095738 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P4783273217005764240

namespace A350345

/-- `∩[A050384(n+1), A095738(n+1)]²` -/
def P4783273217005764240.Spec : Prop :=
  ∀ n, (P4783273217005764240.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P666720346956656026

`∩[A003624(n+1), A050384(n+1)]²`
-/

namespace A350345.P666720346956656026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050384 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P666720346956656026

namespace A350345

/-- `∩[A003624(n+1), A050384(n+1)]²` -/
def P666720346956656026.Spec : Prop :=
  ∀ n, (P666720346956656026.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P2622794265610128630

`∩[A003624(n+1), A350342(n+1)]²`
-/

namespace A350345.P2622794265610128630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P2622794265610128630

namespace A350345

/-- `∩[A003624(n+1), A350342(n+1)]²` -/
def P2622794265610128630.Spec : Prop :=
  ∀ n, (P2622794265610128630.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P18356509341248073495

`∩[A038509(n+1), A350342(n+1)]²`
-/

namespace A350345.P18356509341248073495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038509 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P18356509341248073495

namespace A350345

/-- `∩[A038509(n+1), A350342(n+1)]²` -/
def P18356509341248073495.Spec : Prop :=
  ∀ n, (P18356509341248073495.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P14223126103258379312

`∩[A024556(n+1), A350342(n+1)]²`
-/

namespace A350345.P14223126103258379312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024556 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P14223126103258379312

namespace A350345

/-- `∩[A024556(n+1), A350342(n+1)]²` -/
def P14223126103258379312.Spec : Prop :=
  ∀ n, (P14223126103258379312.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P17183268102813232433

`∩[A003277(n+1), A003624(n+1)]²`
-/

namespace A350345.P17183268102813232433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003624 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P17183268102813232433

namespace A350345

/-- `∩[A003277(n+1), A003624(n+1)]²` -/
def P17183268102813232433.Spec : Prop :=
  ∀ n, (P17183268102813232433.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P7058438960688257414

`∩[A003277(n+1), A095738(n+1)]²`
-/

namespace A350345.P7058438960688257414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095738 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P7058438960688257414

namespace A350345

/-- `∩[A003277(n+1), A095738(n+1)]²` -/
def P7058438960688257414.Spec : Prop :=
  ∀ n, (P7058438960688257414.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P14041580241474991239

`∩[A003277(n+1), A248020(n+1)]²`
-/

namespace A350345.P14041580241474991239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248020 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P14041580241474991239

namespace A350345

/-- `∩[A003277(n+1), A248020(n+1)]²` -/
def P14041580241474991239.Spec : Prop :=
  ∀ n, (P14041580241474991239.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P1882468851355554188

`∩[A003277(n+1), A346400(n+1)]²`
-/

namespace A350345.P1882468851355554188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346400 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P1882468851355554188

namespace A350345

/-- `∩[A003277(n+1), A346400(n+1)]²` -/
def P1882468851355554188.Spec : Prop :=
  ∀ n, (P1882468851355554188.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P184690297031748801

`∩[A067887(n+1), A350342(n+1)]²`
-/

namespace A350345.P184690297031748801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067887 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P184690297031748801

namespace A350345

/-- `∩[A067887(n+1), A350342(n+1)]²` -/
def P184690297031748801.Spec : Prop :=
  ∀ n, (P184690297031748801.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P9698578078703549089

`∩[A333039(n+1), A350342(n+1)]²`
-/

namespace A350345.P9698578078703549089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333039 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P9698578078703549089

namespace A350345

/-- `∩[A333039(n+1), A350342(n+1)]²` -/
def P9698578078703549089.Spec : Prop :=
  ∀ n, (P9698578078703549089.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P15532892692850572604

`∩[A216419(n+1), A350343(n+1)]`
-/

namespace A350345.P15532892692850572604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350343 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350345.P15532892692850572604

namespace A350345

/-- `∩[A216419(n+1), A350343(n+1)]` -/
def P15532892692850572604.Spec : Prop :=
  ∀ n, (P15532892692850572604.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P2880703789643555894

`∩[A003277(n+1), A068502(n+1)]²`
-/

namespace A350345.P2880703789643555894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003277 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068502 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A350345.P2880703789643555894

namespace A350345

/-- `∩[A003277(n+1), A068502(n+1)]²` -/
def P2880703789643555894.Spec : Prop :=
  ∀ n, (P2880703789643555894.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P5052848215581815915

`∩[A177492(n+1), A350343(n+1)]`
-/

namespace A350345.P5052848215581815915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177492 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350343 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350345.P5052848215581815915

namespace A350345

/-- `∩[A177492(n+1), A350343(n+1)]` -/
def P5052848215581815915.Spec : Prop :=
  ∀ n, (P5052848215581815915.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P9173177577545816767

`∩[A350343(n+1), A390126(n+1)]`
-/

namespace A350345.P9173177577545816767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350343 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350345.P9173177577545816767

namespace A350345

/-- `∩[A350343(n+1), A390126(n+1)]` -/
def P9173177577545816767.Spec : Prop :=
  ∀ n, (P9173177577545816767.a n : ℤ) = A350345 (n + 1)

end A350345

/-! ## A350345.P260900344012569214

`∩[A350343(n+1), A365745(n+1)]`
-/

namespace A350345.P260900344012569214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350343 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350345.P260900344012569214

namespace A350345

/-- `∩[A350343(n+1), A365745(n+1)]` -/
def P260900344012569214.Spec : Prop :=
  ∀ n, (P260900344012569214.a n : ℤ) = A350345 (n + 1)

end A350345

/-!
# A350346: Binary numbers such that when read from right to left, the number of 0's never exceeds the number of 1's.

The programs for A350346, there is no canonical definition to state claims against.
-/

/-! ## A350346.P9120265546759375736

`A007088(A036991(n+1))`
-/

namespace A350346.P9120265546759375736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A036991 (n + 1)).toNat

end

end A350346.P9120265546759375736

/-! ## A350346.P3413621383292318404

`A185544(A036994(1+n)-1)`
-/

namespace A350346.P3413621383292318404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (A036994 (1 + n) - 1).toNat

end

end A350346.P3413621383292318404

/-! ## A350346.P6504575048913210142

`A089601(A246521(n+2))`
-/

namespace A350346.P6504575048913210142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089601 (A246521 (n + 2)).toNat

end

end A350346.P6504575048913210142

/-! ## A350346.P15305863970568795044

`filter[A104326(n), A267256(#)]`
-/

namespace A350346.P15305863970568795044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104326 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267256 (f1 j).toNat = 1) n)

end

end A350346.P15305863970568795044

/-!
# A350347: Consider primitive 120-degree integer triangles with sides A < B < C = A002476(n). This sequence gives the values of B.

The programs for A350347, there is no canonical definition to state claims against.
-/

/-! ## A350347.P5637253867878187602

`A088586(eq[A035629(n+1), A055641(n)])`
-/

namespace A350347.P5637253867878187602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088586 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A350347.P5637253867878187602

/-! ## A350347.P11425664818322352797

`A088586(∑[A007737(n+1)!])`
-/

namespace A350347.P11425664818322352797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A007737 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088586 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A350347.P11425664818322352797

/-!
# A350348: Lexicographically earliest sequence of distinct positive integers such that the Hankel matrix of any odd number of consecutive terms is invertible.

The programs for A350348, there is no canonical definition to state claims against.
-/

/-! ## A350348.P11037944312150881892

`Δ[A336835(A118037(n))]+n+1`
-/

namespace A350348.P11037944312150881892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336835 (A118037 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n + 1 : ℤ)

end

end A350348.P11037944312150881892

/-! ## A350348.P7414001216783679945

`A284878(n+1)+A000005(A213173(n))`
-/

namespace A350348.P7414001216783679945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284878 (n + 1) + A000005 (A213173 n).toNat

end

end A350348.P7414001216783679945

/-!
# A350349: Lexicographically earliest increasing sequence of positive integers such that the Hankel matrix of any odd number of consecutive terms is invertible.

The programs for A350349, there is no canonical definition to state claims against.
-/

/-! ## A350349.P749025997298283502

`lt[A000010(A270365(2*n)), A339490(n+1)]`
-/

namespace A350349.P749025997298283502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A270365 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339490 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A350349.P749025997298283502

/-! ## A350349.P11378367871707845241

`eq[1, gcd(A001318(n), A123142(n))]`
-/

namespace A350349.P11378367871707845241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001318 n) (A123142 (n + 64))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350349.P11378367871707845241

/-! ## A350349.P16145956827747082417

`lt[A294408(n), A294411(A294370(2*n+3))]`
-/

namespace A350349.P16145956827747082417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294408 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294411 (A294370 (2 * n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A350349.P16145956827747082417

/-! ## A350349.P3405165182410135201

`lt[A275043(n), A279967(A317099(n+1))]`
-/

namespace A350349.P3405165182410135201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275043 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279967 (A317099 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A350349.P3405165182410135201

/-! ## A350349.P10275859463045789629

`lt[1, A265005(A381501(n+1))]`
-/

namespace A350349.P10275859463045789629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265005 (A381501 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A350349.P10275859463045789629

/-!
# A350350: Lexicographically earliest nondecreasing sequence of positive integers such that the Hankel matrix of any odd number of consecutive terms is invertible.

The programs for A350350, there is no canonical definition to state claims against.
-/

/-! ## A350350.P8145599536253485675

`∑{e}[A117855(n+1), A189796(#)]`
-/

namespace A350350.P8145599536253485675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117855 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A189796 (Nat.factorization (f1 n).natAbs p)

end

end A350350.P8145599536253485675

/-! ## A350350.P16801087172089668785

`A137512(A362059(n+2))`
-/

namespace A350350.P16801087172089668785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137512 (A362059 (n + 2)).toNat

end

end A350350.P16801087172089668785

/-!
# A350352: Products of three or more distinct prime numbers.

The programs for A350352, the canonical program `A350352.P14282477548013248088` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350352 has offset 1).

The definition of A350352 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5184 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350352.P7783396169118266610

`sqrt(A391320(1+n))`
-/

namespace A350352.P7783396169118266610
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A391320 (1 + n) : ℝ)

end

end A350352.P7783396169118266610

namespace A350352

/-- `sqrt(A391320(1+n))` -/
def P7783396169118266610.Spec : Prop :=
  ∀ n, P7783396169118266610.a n = (A350352 (n + 1) : ℝ)

end A350352

/-! ## A350352.P12861033324848416694

`filter[A048945(n+1), A051903(#)]`
-/

namespace A350352.P12861033324848416694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048945 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A051903 (f1 j).toNat = 1) n)

end

end A350352.P12861033324848416694

namespace A350352

/-- `filter[A048945(n+1), A051903(#)]` -/
def P12861033324848416694.Spec : Prop :=
  ∀ n, P12861033324848416694.a n = A350352 (n + 1)

end A350352

/-! ## A350352.P2715318264572858920

`filter[A048945(n+2), A008966(#)]`
-/

namespace A350352.P2715318264572858920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048945 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A350352.P2715318264572858920

namespace A350352

/-- `filter[A048945(n+2), A008966(#)]` -/
def P2715318264572858920.Spec : Prop :=
  ∀ n, P2715318264572858920.a n = A350352 (n + 1)

end A350352

/-! ## A350352.P3812310370119319408

`filter[A048945(n+2), A354819(#)]`
-/

namespace A350352.P3812310370119319408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048945 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A350352.P3812310370119319408

namespace A350352

/-- `filter[A048945(n+2), A354819(#)]` -/
def P3812310370119319408.Spec : Prop :=
  ∀ n, P3812310370119319408.a n = A350352 (n + 1)

end A350352

/-! ## A350352.P14154156053895226763

`∩[A097318(n+1), A365829(n+1)]`
-/

namespace A350352.P14154156053895226763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097318 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365829 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350352.P14154156053895226763

namespace A350352

/-- `∩[A097318(n+1), A365829(n+1)]` -/
def P14154156053895226763.Spec : Prop :=
  ∀ n, (P14154156053895226763.a n : ℤ) = A350352 (n + 1)

end A350352

/-! ## A350352.P11484625796742966399

`record[A007947(A349794(n+1))]`
-/

namespace A350352.P11484625796742966399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A349794 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350352.P11484625796742966399

namespace A350352

/-- `record[A007947(A349794(n+1))]` -/
def P11484625796742966399.Spec : Prop :=
  ∀ n, P11484625796742966399.a n = A350352 (n + 1)

end A350352

/-! ## A350352.P11135755815021398129

`filter[A349794(n+1), A008966(#)]`
-/

namespace A350352.P11135755815021398129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A350352.P11135755815021398129

namespace A350352

/-- `filter[A349794(n+1), A008966(#)]` -/
def P11135755815021398129.Spec : Prop :=
  ∀ n, P11135755815021398129.a n = A350352 (n + 1)

end A350352

/-! ## A350352.P14274613586630877158

`filter[A349794(n+1), A354353(#)]`
-/

namespace A350352.P14274613586630877158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A350352.P14274613586630877158

namespace A350352

/-- `filter[A349794(n+1), A354353(#)]` -/
def P14274613586630877158.Spec : Prop :=
  ∀ n, P14274613586630877158.a n = A350352 (n + 1)

end A350352

/-! ## A350352.P11125252383715846985

`filter[A349794(n+1), A354819(#)]`
-/

namespace A350352.P11125252383715846985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A350352.P11125252383715846985

namespace A350352

/-- `filter[A349794(n+1), A354819(#)]` -/
def P11125252383715846985.Spec : Prop :=
  ∀ n, P11125252383715846985.a n = A350352 (n + 1)

end A350352

/-! ## A350352.P8724500689429672853

`∩[A005117(n+1), A349794(n+1)]`
-/

namespace A350352.P8724500689429672853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349794 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350352.P8724500689429672853

namespace A350352

/-- `∩[A005117(n+1), A349794(n+1)]` -/
def P8724500689429672853.Spec : Prop :=
  ∀ n, (P8724500689429672853.a n : ℤ) = A350352 (n + 1)

end A350352

/-! ## A350352.P14282477548013248088

`filter[A325261(n+1), A008966(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A350352

/-- `filter[A325261(n+1), A008966(#)]` -/
def P14282477548013248088.Spec : Prop :=
  ∀ n, P14282477548013248088.a n = A350352 (n + 1)

theorem P14282477548013248088.correct : P14282477548013248088.Spec := by
  intro n
  simp only [A350352, Nat.add_sub_cancel]

end A350352

/-! ## A350352.P2975470283960555555

`∩[A005117(n+1), A325261(n+1)]`
-/

namespace A350352.P2975470283960555555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325261 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350352.P2975470283960555555

namespace A350352

/-- `∩[A005117(n+1), A325261(n+1)]` -/
def P2975470283960555555.Spec : Prop :=
  ∀ n, (P2975470283960555555.a n : ℤ) = A350352 (n + 1)

end A350352

/-! ## A350352.P10183527619544443678

`∩[A048945(n+1), A120944(n+1)]`
-/

namespace A350352.P10183527619544443678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048945 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350352.P10183527619544443678

namespace A350352

/-- `∩[A048945(n+1), A120944(n+1)]` -/
def P10183527619544443678.Spec : Prop :=
  ∀ n, (P10183527619544443678.a n : ℤ) = A350352 (n + 1)

end A350352

/-! ## A350352.P9235563907980888255

`record[A007913(A000977(n+1))]`
-/

namespace A350352.P9235563907980888255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A000977 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350352.P9235563907980888255

namespace A350352

/-- `record[A007913(A000977(n+1))]` -/
def P9235563907980888255.Spec : Prop :=
  ∀ n, P9235563907980888255.a n = A350352 (n + 1)

end A350352

/-! ## A350352.P16039134023162294256

`filter[A000977(n+1), A008966(#)]`
-/

namespace A350352.P16039134023162294256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000977 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A350352.P16039134023162294256

namespace A350352

/-- `filter[A000977(n+1), A008966(#)]` -/
def P16039134023162294256.Spec : Prop :=
  ∀ n, P16039134023162294256.a n = A350352 (n + 1)

end A350352

/-! ## A350352.P3444692518548524772

`filter[A000977(n+1), A354819(#)]`
-/

namespace A350352.P3444692518548524772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000977 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A350352.P3444692518548524772

namespace A350352

/-- `filter[A000977(n+1), A354819(#)]` -/
def P3444692518548524772.Spec : Prop :=
  ∀ n, P3444692518548524772.a n = A350352 (n + 1)

end A350352

/-! ## A350352.P1144908714545724910

`∩[A000469(n+1), A000977(n+1)]`
-/

namespace A350352.P1144908714545724910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000469 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350352.P1144908714545724910

namespace A350352

/-- `∩[A000469(n+1), A000977(n+1)]` -/
def P1144908714545724910.Spec : Prop :=
  ∀ n, (P1144908714545724910.a n : ℤ) = A350352 (n + 1)

end A350352

/-! ## A350352.P3431656623632855229

`∩[A000977(n+1), A005117(n+1)]`
-/

namespace A350352.P3431656623632855229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350352.P3431656623632855229

namespace A350352

/-- `∩[A000977(n+1), A005117(n+1)]` -/
def P3431656623632855229.Spec : Prop :=
  ∀ n, (P3431656623632855229.a n : ℤ) = A350352 (n + 1)

end A350352

/-! ## A350352.P9032245077229514633

`∩[A000977(n+1), A120944(n+1)]`
-/

namespace A350352.P9032245077229514633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000977 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120944 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350352.P9032245077229514633

namespace A350352

/-- `∩[A000977(n+1), A120944(n+1)]` -/
def P9032245077229514633.Spec : Prop :=
  ∀ n, (P9032245077229514633.a n : ℤ) = A350352 (n + 1)

end A350352

/-! ## A350352.P11739046011931110362

`∩[A365829(n+1), A000977(n+1)]`
-/

namespace A350352.P11739046011931110362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365829 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000977 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350352.P11739046011931110362

namespace A350352

/-- `∩[A365829(n+1), A000977(n+1)]` -/
def P11739046011931110362.Spec : Prop :=
  ∀ n, (P11739046011931110362.a n : ℤ) = A350352 (n + 1)

end A350352

/-!
# A350353: Numbers whose multiset of prime factors has a permutation that is not weakly alternating.

The programs for A350353, there is no canonical definition to state claims against.
-/

/-! ## A350353.P13149783003041533101

`lt[2, A050320(1+n)]+1`
-/

namespace A350353.P13149783003041533101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050320 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A350353.P13149783003041533101

/-! ## A350353.P15269270963358411505

`lt[2, A086971(n+1)]+1`
-/

namespace A350353.P15269270963358411505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A350353.P15269270963358411505

/-! ## A350353.P8644290763553380049

`lt[2, A096825(n+1)]+1`
-/

namespace A350353.P8644290763553380049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096825 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A350353.P8644290763553380049

/-! ## A350353.P11443038892012555215

`lt[2, A343943(n+1)]+1`
-/

namespace A350353.P11443038892012555215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343943 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A350353.P11443038892012555215

/-! ## A350353.P6479532507357702521

`lt[2, A345926(n+1)]+1`
-/

namespace A350353.P6479532507357702521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345926 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A350353.P6479532507357702521

/-! ## A350353.P8990244561437936492

`lt[2, A366739(n+1)]+1`
-/

namespace A350353.P8990244561437936492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366739 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A350353.P8990244561437936492

/-! ## A350353.P14262252314253893435

`lt[2, A381078(n+1)]+1`
-/

namespace A350353.P14262252314253893435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381078 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A350353.P14262252314253893435

/-! ## A350353.P12635105716161493643

`lt[3, A238946(n+1)]+1`
-/

namespace A350353.P12635105716161493643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238946 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A350353.P12635105716161493643

/-! ## A350353.P2991210146881059860

`lt[1, A295281(n+2)]+2`
-/

namespace A350353.P2991210146881059860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295281 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A350353.P2991210146881059860

/-! ## A350353.P2971829600385376359

`lt[4, A304649(n+1)]+1`
-/

namespace A350353.P2971829600385376359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304649 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A350353.P2971829600385376359

/-!
# A350354: Number of up/down (or down/up) patterns of length n.

The programs for A350354, there is no canonical definition to state claims against.
-/

/-! ## A350354.P16389320149002425870

`ceil(A345194(n)/2)`
-/

namespace A350354.P16389320149002425870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A345194 n : ℚ) / 2⌉

end

end A350354.P16389320149002425870

/-! ## A350354.P17912830375789283672

`ceil(A349058(n)/4)`
-/

namespace A350354.P17912830375789283672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A349058 n : ℚ) / 4⌉

end

end A350354.P17912830375789283672

/-! ## A350354.P10886708992968132838

`A345194(A233583(1+n))/2`
-/

namespace A350354.P10886708992968132838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345194 (A233583 (1 + n)).toNat : ℚ) / 2

end

end A350354.P10886708992968132838

/-! ## A350354.P2451542401251197071

`floor((A345194(A028310(n))+1)/2)`
-/

namespace A350354.P2451542401251197071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A345194 (A028310 n).toNat + 1 : ℚ) / 2⌋

end

end A350354.P2451542401251197071

/-! ## A350354.P3561087771916457546

`A345194(n)/A040000(A003415(n))`
-/

namespace A350354.P3561087771916457546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345194 n : ℚ) / (A040000 (A003415 n).toNat : ℚ)

end

end A350354.P3561087771916457546

/-! ## A350354.P6144237143741325205

`A345194(n)/A020639(A002322(n+1))`
-/

namespace A350354.P6144237143741325205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345194 n : ℚ) / (A020639 (A002322 (n + 1)).toNat : ℚ)

end

end A350354.P6144237143741325205

/-! ## A350354.P5177161330217138135

`A345194(n)/A000005(A136548(n+1))`
-/

namespace A350354.P5177161330217138135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A345194 n : ℚ) / (A000005 (A136548 (n + 1)).toNat : ℚ)

end

end A350354.P5177161330217138135

/-!
# A350355: Numbers k such that the k-th composition in standard order is up/down.

The programs for A350355, there is no canonical definition to state claims against.
-/

/-! ## A350355.P10072696943668156948

`record[and(A220523(n), A329793(n))]`
-/

namespace A350355.P10072696943668156948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A220523 n) (A329793 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350355.P10072696943668156948

/-! ## A350355.P4775647286074107923

`record[and(n, A320713(A320714(n+2)))]`
-/

namespace A350355.P4775647286074107923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (A320713 (A320714 (n + 2)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350355.P4775647286074107923

/-!
# A350356: Numbers k such that the k-th composition in standard order is down/up.

The programs for A350356, there is no canonical definition to state claims against.
-/

/-! ## A350356.P18345727710682781482

`lt[A318458(A086141(n+1)), 1]`
-/

namespace A350356.P18345727710682781482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318458 (A086141 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A350356.P18345727710682781482

/-! ## A350356.P18148433008757963053

`eq[A124764(n), A165656(A221530(n+1))]`
-/

namespace A350356.P18148433008757963053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124764 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165656 (A221530 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350356.P18148433008757963053

/-! ## A350356.P15282527731486520188

`eq[A064873(A360098(n+3)), A124764(n)]`
-/

namespace A350356.P15282527731486520188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064873 (A360098 (n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124764 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350356.P15282527731486520188

/-!
# A350357: Irregular triangle read by rows in which row n lists all elements of the arrangement of the correspondence divisor/part related to the last section of the set of partitions of n in the following order: row n lists the n-th row of A138121 followed by the n-th row of A336812.

The programs for A350357, there is no canonical definition to state claims against.
-/

/-! ## A350357.P15142711981305412473

`gcd(A232791(n+1), A232793(A212282(n+3)))`
-/

namespace A350357.P15142711981305412473
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A232791 (n + 1)) (A232793 (A212282 (n + 3)).toNat)

end

end A350357.P15142711981305412473

/-! ## A350357.P4270253409386030996

`A033925(gcd(2-n, A128455(n+1)))`
-/

namespace A350357.P4270253409386030996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033925 (Int.gcd (2 - (n : ℤ)) (A128455 (n + 1)))

end

end A350357.P4270253409386030996

/-! ## A350357.P5456407757496051602

`gcd(A053723(n), A163128(A225757(n+1)))`
-/

namespace A350357.P5456407757496051602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A053723 n) (A163128 (A225757 (n + 1)).toNat)

end

end A350357.P5456407757496051602

/-! ## A350357.P18224129355105839236

`A066099(or(A003963(n+1), A372261(n)))`
-/

namespace A350357.P18224129355105839236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (Int.lor (A003963 (n + 1)) (A372261 n)).toNat

end

end A350357.P18224129355105839236

/-! ## A350357.P12399857343520635571

`gcd(A155892(A260994(2*(n+1))), A347648(n))`
-/

namespace A350357.P12399857343520635571
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A155892 (A260994 (2 * (n + 1))).toNat) (A347648 n)

end

end A350357.P12399857343520635571

/-!
# A350359: Lexicographically earliest infinite sequence of distinct positive integers such that for any four consecutive terms a,b,c,d, d is prime to a and c, but not to b.

The programs for A350359, there is no canonical definition to state claims against.
-/

/-! ## A350359.P130742477449904466

`fo[A352197(n+1)-1]+1`
-/

namespace A350359.P130742477449904466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352197 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A350359.P130742477449904466

/-!
# A350360: Number of unlabeled digraphs with n nodes containing a global sink (or source).

The programs for A350360, there is no canonical definition to state claims against.
-/

/-! ## A350360.P1761566564915175352

`A044975(floor(a(n-1)/2)+1)` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A350360.P1761566564915175352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 5] fun n a =>
  A044975 (⌊(a (n - 1) : ℚ) / 2⌋ + 1).toNat

end

end A350360.P1761566564915175352

/-!
# A350361: 2-tone chromatic number of a tree with maximum degree n.

The programs for A350361, the canonical program `A350361.P13363449972886878140` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350361 has offset 1).

The definition of A350361 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A350361.P13363449972886878140

`ceil((5+sqrt(1+8*(n+1)))/2)`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A350361

/-- `ceil((5+sqrt(1+8*(n+1)))/2)` -/
def P13363449972886878140.Spec : Prop :=
  ∀ n, P13363449972886878140.a n = A350361 (n + 1)

theorem P13363449972886878140.correct : P13363449972886878140.Spec := by
  intro n
  simp only [A350361, Nat.add_sub_cancel]

end A350361

/-! ## A350361.P5995608890459531262

`4+row(n)`
-/

namespace A350361.P5995608890459531262
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 + SequenceMachineLib.triRow n

end

end A350361.P5995608890459531262

namespace A350361

/-- `4+row(n)` -/
def P5995608890459531262.Spec : Prop :=
  ∀ n, (P5995608890459531262.a n : ℤ) = A350361 (n + 1)

end A350361

/-! ## A350361.P6394501760073880463

`fp[∑[n]]+3`
-/

namespace A350361.P6394501760073880463
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + 3

end

end A350361.P6394501760073880463

namespace A350361

/-- `fp[∑[n]]+3` -/
def P6394501760073880463.Spec : Prop :=
  ∀ n, (P6394501760073880463.a n : ℤ) = A350361 (n + 1)

end A350361

/-! ## A350361.P11563357936259576732

`∑[abs(T(n-1,k))]` with `a(0)=4, a(1)=1`
-/

namespace A350361.P11563357936259576732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350361.P11563357936259576732

namespace A350361

/-- `∑[abs(T(n-1,k))]` -/
def P11563357936259576732.Spec : Prop :=
  ∀ n, (P11563357936259576732.a n : ℤ) = A350361 (n + 1)

end A350361

/-! ## A350361.P4371717747633195959

`∑[T(n-1,k)²]` with `a(0)=4, a(1)=1`
-/

namespace A350361.P4371717747633195959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350361.P4371717747633195959

namespace A350361

/-- `∑[T(n-1,k)²]` -/
def P4371717747633195959.Spec : Prop :=
  ∀ n, (P4371717747633195959.a n : ℤ) = A350361 (n + 1)

end A350361

/-! ## A350361.P16102106132250541200

`∑[sqrt(T(n-1,k))]` with `a(0)=4, a(1)=1`
-/

namespace A350361.P16102106132250541200
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [4, 1] fun n f1 =>
  Real.sqrt (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350361.P16102106132250541200

namespace A350361

/-- `∑[sqrt(T(n-1,k))]` -/
def P16102106132250541200.Spec : Prop :=
  ∀ n, P16102106132250541200.a n = (A350361 (n + 1) : ℝ)

end A350361

/-! ## A350361.P3074969229241567482

`∑[floor(T(n-1,k))]` with `a(0)=4, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A350361.P3074969229241567482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350361.P3074969229241567482

namespace A350361

/-- `∑[floor(T(n-1,k))]` -/
def P3074969229241567482.Spec : Prop :=
  ∀ n, (P3074969229241567482.a n : ℤ) = A350361 (n + 1)

end A350361

/-! ## A350361.P9997956804131215375

`row(lt[3, col(n)])`
-/

namespace A350361.P9997956804131215375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A350361.P9997956804131215375

namespace A350361

/-- `row(lt[3, col(n)])` -/
def P9997956804131215375.Spec : Prop :=
  ∀ n, (P9997956804131215375.a n : ℤ) = A350361 (n + 1)

end A350361

/-! ## A350361.P13574949042354693627

`∑[T(n-1,k)^n]` with `a(0)=4, a(1)=1, a(2)=0`
-/

namespace A350361.P13574949042354693627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 1, 0] fun n f1 =>
  SequenceMachineLib.triUp f1 n ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350361.P13574949042354693627

namespace A350361

/-- `∑[T(n-1,k)^n]` -/
def P13574949042354693627.Spec : Prop :=
  ∀ n, (P13574949042354693627.a n : ℤ) = A350361 (n + 1)

end A350361

/-! ## A350361.P13519585759685163810

`comp[C(n, 2)]+2-n`
-/

namespace A350361.P13519585759685163810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) + (2 - (n : ℤ))

end

end A350361.P13519585759685163810

namespace A350361

/-- `comp[C(n, 2)]+2-n` -/
def P13519585759685163810.Spec : Prop :=
  ∀ n, P13519585759685163810.a n = A350361 (n + 1)

end A350361

/-! ## A350361.P16564812359881228621

`2-(n-comp[C(n, 2)])`
-/

namespace A350361.P16564812359881228621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ))

end

end A350361.P16564812359881228621

namespace A350361

/-- `2-(n-comp[C(n, 2)])` -/
def P16564812359881228621.Spec : Prop :=
  ∀ n, P16564812359881228621.a n = A350361 (n + 1)

end A350361

/-! ## A350361.P15518522429882133939

`(comp[∑[n]]+7)%(n+5)`
-/

namespace A350361.P15518522429882133939
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 7) % (n + 5)

end

end A350361.P15518522429882133939

namespace A350361

/-- `(comp[∑[n]]+7)%(n+5)` -/
def P15518522429882133939.Spec : Prop :=
  ∀ n, (P15518522429882133939.a n : ℤ) = A350361 (n + 1)

end A350361

/-! ## A350361.P6567680466321977311

`comp[∑[n]]+xor(n, -1)+3`
-/

namespace A350361.P6567680466321977311
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) + Int.xor (n : ℤ) (-1) + 3

end

end A350361.P6567680466321977311

namespace A350361

/-- `comp[∑[n]]+xor(n, -1)+3` -/
def P6567680466321977311.Spec : Prop :=
  ∀ n, P6567680466321977311.a n = A350361 (n + 1)

end A350361

/-! ## A350361.P12326902420003556494

`a(3-a(n-1)+n)+1` with `a(0)=4`
-/

namespace A350361.P12326902420003556494
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  a (3 - (a (n - 1) : ℤ) + (n : ℤ)).toNat + 1

end

end A350361.P12326902420003556494

namespace A350361

/-- `a(3-a(n-1)+n)+1` -/
def P12326902420003556494.Spec : Prop :=
  ∀ n, (P12326902420003556494.a n : ℤ) = A350361 (n + 1)

end A350361

/-! ## A350361.P14030450317196057441

`A003056(n)+4`
-/

namespace A350361.P14030450317196057441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n + 4

end

end A350361.P14030450317196057441

namespace A350361

/-- `A003056(n)+4` -/
def P14030450317196057441.Spec : Prop :=
  ∀ n, P14030450317196057441.a n = A350361 (n + 1)

end A350361

/-! ## A350361.P2118959489981292616

`∑[A073423(n)²]`
-/

namespace A350361.P2118959489981292616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073423 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350361.P2118959489981292616

namespace A350361

/-- `∑[A073423(n)²]` -/
def P2118959489981292616.Spec : Prop :=
  ∀ n, P2118959489981292616.a n = A350361 (n + 1)

end A350361

/-! ## A350361.P16278375232585446670

`∑[A010054(n)]+3`
-/

namespace A350361.P16278375232585446670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A350361.P16278375232585446670

namespace A350361

/-- `∑[A010054(n)]+3` -/
def P16278375232585446670.Spec : Prop :=
  ∀ n, P16278375232585446670.a n = A350361 (n + 1)

end A350361

/-! ## A350361.P8578808549308091680

`∑[A073424(n)]+4`
-/

namespace A350361.P8578808549308091680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4

end

end A350361.P8578808549308091680

namespace A350361

/-- `∑[A073424(n)]+4` -/
def P8578808549308091680.Spec : Prop :=
  ∀ n, P8578808549308091680.a n = A350361 (n + 1)

end A350361

/-! ## A350361.P6568634230368202601

`Δ[A006463(n)]+4`
-/

namespace A350361.P6568634230368202601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 4

end

end A350361.P6568634230368202601

namespace A350361

/-- `Δ[A006463(n)]+4` -/
def P6568634230368202601.Spec : Prop :=
  ∀ n, P6568634230368202601.a n = A350361 (n + 1)

end A350361

/-! ## A350361.P11962908587060228546

`A133196(n+1)+1`
-/

namespace A350361.P11962908587060228546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133196 (n + 1) + 1

end

end A350361.P11962908587060228546

namespace A350361

/-- `A133196(n+1)+1` -/
def P11962908587060228546.Spec : Prop :=
  ∀ n, P11962908587060228546.a n = A350361 (n + 1)

end A350361

/-!
# A350362: 2-tone chromatic number of an n-cycle.

The programs for A350362, the canonical program `A350362.P8593188455431568828` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350362 has offset 3).

The definition of A350362 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A350362.P8593188455431568828

`ogf((6-x^2+x^4-x^5)/(1-x))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A350362

/-- `ogf((6-x^2+x^4-x^5)/(1-x))` -/
def P8593188455431568828.Spec : Prop :=
  ∀ n, P8593188455431568828.a n = A350362 (n + 3)

theorem P8593188455431568828.correct : P8593188455431568828.Spec := by
  intro n
  simp only [A350362, Nat.add_sub_cancel]

end A350362

/-!
# A350364: Array read by antidiagonals: T(n,k) is the number of sequences of length n with terms in 1..k such that all Hankel matrices of an odd number of consecutive terms are invertible, n, k >= 0.

The programs for A350364, there is no canonical definition to state claims against.
-/

/-! ## A350364.P8517684705937533474

`A210391(n)-A225099(A081277(n))`
-/

namespace A350364.P8517684705937533474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210391 n - A225099 (A081277 n).toNat

end

end A350364.P8517684705937533474

/-! ## A350364.P8328694965693679780

`A353436(A055645(n))`
-/

namespace A350364.P8328694965693679780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353436 (A055645 n).toNat

end

end A350364.P8328694965693679780

/-!
# A350365: Array read by antidiagonals: T(n,k) is the number of sequences of length 2*n+1 with terms in 0..k such that the Hankel matrix of the sequence is singular, but the Hankel matrix of any proper subsequence with an odd number of consecutive terms is invertible, n, k >= 0.

The programs for A350365, there is no canonical definition to state claims against.
-/

/-! ## A350365.P17808753801627406015

`A106452(A396499(n))%A070939(A106452(2*n+3))`
-/

namespace A350365.P17808753801627406015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106452 (A396499 n).toNat) (A070939 (A106452 (2 * n + 3)).toNat)

end

end A350365.P17808753801627406015

/-! ## A350365.P18231606744345738463

`A089840(A208660(n+1))`
-/

namespace A350365.P18231606744345738463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089840 (A208660 (n + 1)).toNat

end

end A350365.P18231606744345738463

/-!
# A350366: a(n) = [x^n] Product_{k=1..n} (1 + k*x)/(1 - k*x).

The programs for A350366, there is no canonical definition to state claims against.
-/

/-! ## A350366.P13901939111092248405

`A383900(∑[4*n])`
-/

namespace A350366.P13901939111092248405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383900 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A350366.P13901939111092248405

/-!
# A350367: Triangular numbers that are the sum of two distinct nonzero triangular numbers in more than one way.

The programs for A350367, there is no canonical definition to state claims against.
-/

/-! ## A350367.P11845679865222234200

`C(lt[5, A160651(n)]+1, 2)`
-/

namespace A350367.P11845679865222234200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160651 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) 2

end

end A350367.P11845679865222234200

/-! ## A350367.P11045265023077503982

`A000217(lt[5, ∑{d}[(2*n+1)²+1, val(#, 2)]])`
-/

namespace A350367.P11045265023077503982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 2 + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), SequenceMachineLib.valuation d 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A350367.P11045265023077503982

/-! ## A350367.P15591412146788557962

`A161680(lt[7, A028949(n+1)])`
-/

namespace A350367.P15591412146788557962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028949 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A350367.P15591412146788557962

/-! ## A350367.P17623300514856040016

`∩[A001971(A299707(n+1)), A000217(n)]`
-/

namespace A350367.P17623300514856040016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001971 (A299707 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350367.P17623300514856040016

/-! ## A350367.P10747572627305241215

`filter[A185979(n+1), A010054(#)]`
-/

namespace A350367.P10747572627305241215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010054 (f1 j).toNat = 1) n)

end

end A350367.P10747572627305241215

/-!
# A350368: Triangular numbers that are the sum of two distinct nonzero triangular numbers in exactly two ways.

The programs for A350368, there is no canonical definition to state claims against.
-/

/-! ## A350368.P17730093550537690268

`A000217(eq[6, A160651(n)])`
-/

namespace A350368.P17730093550537690268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160651 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350368.P17730093550537690268

/-! ## A350368.P7393612366543464500

`A161680(eq[8, A028949(n+1)])`
-/

namespace A350368.P7393612366543464500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028949 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350368.P7393612366543464500

/-! ## A350368.P10062943552584265452

`A133263(eq[6, A160651(n)])-2`
-/

namespace A350368.P10062943552584265452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160651 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) - 2

end

end A350368.P10062943552584265452

/-!
# A350369: a(n) is the length of the longest sequence of consecutive tripling steps in the Collatz (3x+1) sequence beginning at n.

The programs for A350369, there is no canonical definition to state claims against.
-/

/-! ## A350369.P2688965057878159289

`A007814(A048250(n+1)*A189120(n+1))`
-/

namespace A350369.P2688965057878159289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A048250 (n + 1) * A189120 (n + 1)).toNat

end

end A350369.P2688965057878159289

/-!
# A350370: a(n) is the smallest k such that the Collatz sequence for k includes a record number of consecutive tripling steps.

The programs for A350370, there is no canonical definition to state claims against.
-/

/-! ## A350370.P10602706907182114858

`record[A213215(n+1)-char[5]]`
-/

namespace A350370.P10602706907182114858
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213215 (n + 1) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350370.P10602706907182114858

/-! ## A350370.P10134568967680558662

`record[A213215(n-4*floor(n/10)+1)]`
-/

namespace A350370.P10134568967680558662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213215 ((n : ℤ) - 4 * ⌊(n : ℚ) / 10⌋ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350370.P10134568967680558662

/-! ## A350370.P17963153785111583468

`A213215(∑[A214071(2*n+5)])`
-/

namespace A350370.P17963153785111583468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214071 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213215 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A350370.P17963153785111583468

/-! ## A350370.P16749939445544022822

`record[A213215(n+1)%A220088(n+2)]`
-/

namespace A350370.P16749939445544022822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A213215 (n + 1)) (A220088 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350370.P16749939445544022822

/-! ## A350370.P13730026917266751179

`A213215(∑[runs[A213215(n+1)]])`
-/

namespace A350370.P13730026917266751179
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213215 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213215 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A350370.P13730026917266751179

/-!
# A350371: Numbers with exactly 4 semiprime divisors.

The programs for A350371, the canonical program `A350371.P8948380387437329593` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350371 has offset 1).

The definition of A350371 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4128 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350371.P11580506941576967853

`filter[A178212(n+1), A359466(#)]`
-/

namespace A350371.P11580506941576967853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178212 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A350371.P11580506941576967853

namespace A350371

/-- `filter[A178212(n+1), A359466(#)]` -/
def P11580506941576967853.Spec : Prop :=
  ∀ n, P11580506941576967853.a n = A350371 (n + 1)

end A350371

/-! ## A350371.P2732636521820126948

`∩[A178212(n+1), A190641(n+1)]`
-/

namespace A350371.P2732636521820126948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350371.P2732636521820126948

namespace A350371

/-- `∩[A178212(n+1), A190641(n+1)]` -/
def P2732636521820126948.Spec : Prop :=
  ∀ n, (P2732636521820126948.a n : ℤ) = A350371 (n + 1)

end A350371

/-! ## A350371.P8948380387437329593

`filter[A033992(n+1), A359466(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A350371

/-- `filter[A033992(n+1), A359466(#)]` -/
def P8948380387437329593.Spec : Prop :=
  ∀ n, P8948380387437329593.a n = A350371 (n + 1)

theorem P8948380387437329593.correct : P8948380387437329593.Spec := by
  intro n
  simp only [A350371, Nat.add_sub_cancel]

end A350371

/-! ## A350371.P6312578587957261588

`∩[A033992(n+1), A190641(n+1)]`
-/

namespace A350371.P6312578587957261588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033992 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350371.P6312578587957261588

namespace A350371

/-- `∩[A033992(n+1), A190641(n+1)]` -/
def P6312578587957261588.Spec : Prop :=
  ∀ n, (P6312578587957261588.a n : ℤ) = A350371 (n + 1)

end A350371

/-! ## A350371.P10891954284366328476

`filter[A214195(n+1), A359466(#)]`
-/

namespace A350371.P10891954284366328476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214195 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A350371.P10891954284366328476

namespace A350371

/-- `filter[A214195(n+1), A359466(#)]` -/
def P10891954284366328476.Spec : Prop :=
  ∀ n, P10891954284366328476.a n = A350371 (n + 1)

end A350371

/-! ## A350371.P1227898584612277116

`∩[A190641(n+1), A214195(n+1)]`
-/

namespace A350371.P1227898584612277116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214195 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350371.P1227898584612277116

namespace A350371

/-- `∩[A190641(n+1), A214195(n+1)]` -/
def P1227898584612277116.Spec : Prop :=
  ∀ n, (P1227898584612277116.a n : ℤ) = A350371 (n + 1)

end A350371

/-! ## A350371.P8030900607554608529

`filter[A325259(n+1), A359466(#)]`
-/

namespace A350371.P8030900607554608529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325259 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A350371.P8030900607554608529

namespace A350371

/-- `filter[A325259(n+1), A359466(#)]` -/
def P8030900607554608529.Spec : Prop :=
  ∀ n, P8030900607554608529.a n = A350371 (n + 1)

end A350371

/-! ## A350371.P14864223023440625205

`∩[A190641(n+1), A325259(n+1)]`
-/

namespace A350371.P14864223023440625205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190641 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350371.P14864223023440625205

namespace A350371

/-- `∩[A190641(n+1), A325259(n+1)]` -/
def P14864223023440625205.Spec : Prop :=
  ∀ n, (P14864223023440625205.a n : ℤ) = A350371 (n + 1)

end A350371

/-! ## A350371.P17804884821910077041

`eq[4, A086971(round(acot(n)+n))]`
-/

namespace A350371.P17804884821910077041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350371.P17804884821910077041

namespace A350371

/-- `eq[4, A086971(round(acot(n)+n))]` -/
def P17804884821910077041.Spec : Prop :=
  ∀ n, (P17804884821910077041.a n : ℤ) = A350371 (n + 1)

end A350371

/-! ## A350371.P2951399259352656783

`eq[2, sqrt(A086971(n+1))]+1`
-/

namespace A350371.P2951399259352656783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A086971 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) = f2 j) n + 1

end

end A350371.P2951399259352656783

namespace A350371

/-- `eq[2, sqrt(A086971(n+1))]+1` -/
def P2951399259352656783.Spec : Prop :=
  ∀ n, (P2951399259352656783.a n : ℤ) = A350371 (n + 1)

end A350371

/-! ## A350371.P13626195479607593349

`eq[4, A056674(C(a(n-4), n)+n)]` with `a(0)=2, a(1)=1, a(2)=0, a(3)=3`
-/

namespace A350371.P13626195479607593349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 0, 3] fun n f2 =>
  A056674 (Nat.choose (f2 (n - 4)).toNat n + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350371.P13626195479607593349

namespace A350371

/-- `eq[4, A056674(C(a(n-4), n)+n)]` -/
def P13626195479607593349.Spec : Prop :=
  ∀ n, (P13626195479607593349.a n : ℤ) = A350371 (n + 1)

end A350371

/-! ## A350371.P16070430266793834260

`eq[4, A056674(A028310(n))]`
-/

namespace A350371.P16070430266793834260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056674 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350371.P16070430266793834260

namespace A350371

/-- `eq[4, A056674(A028310(n))]` -/
def P16070430266793834260.Spec : Prop :=
  ∀ n, (P16070430266793834260.a n : ℤ) = A350371 (n + 1)

end A350371

/-! ## A350371.P7566932976875873757

`A020725(eq[4, A056674(n+1)])`
-/

namespace A350371.P7566932976875873757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056674 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350371.P7566932976875873757

namespace A350371

/-- `A020725(eq[4, A056674(n+1)])` -/
def P7566932976875873757.Spec : Prop :=
  ∀ n, P7566932976875873757.a n = A350371 (n + 1)

end A350371

/-! ## A350371.P2143723914817395857

`A011760(eq[4, A086971(n+1)])`
-/

namespace A350371.P2143723914817395857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350371.P2143723914817395857

namespace A350371

/-- `A011760(eq[4, A086971(n+1)])` -/
def P2143723914817395857.Spec : Prop :=
  ∀ n, P2143723914817395857.a n = A350371 (n + 1)

end A350371

/-! ## A350371.P17730417540788580828

`A061767(eq[4, A056674(n+1)])`
-/

namespace A350371.P17730417540788580828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056674 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061767 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350371.P17730417540788580828

namespace A350371

/-- `A061767(eq[4, A056674(n+1)])` -/
def P17730417540788580828.Spec : Prop :=
  ∀ n, P17730417540788580828.a n = A350371 (n + 1)

end A350371

/-! ## A350371.P11121698684554817986

`A065475(eq[4, A056674(n+1)])`
-/

namespace A350371.P11121698684554817986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056674 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350371.P11121698684554817986

namespace A350371

/-- `A065475(eq[4, A056674(n+1)])` -/
def P11121698684554817986.Spec : Prop :=
  ∀ n, P11121698684554817986.a n = A350371 (n + 1)

end A350371

/-!
# A350372: Numbers with exactly 5 semiprime divisors.

The programs for A350372, the canonical program `A350372.P2646849622102892745` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350372 has offset 1).

The definition of A350372 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 877 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350372.P5130197840697533785

`∩[A178212(n+1), A338539(n+1)]`
-/

namespace A350372.P5130197840697533785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350372.P5130197840697533785

namespace A350372

/-- `∩[A178212(n+1), A338539(n+1)]` -/
def P5130197840697533785.Spec : Prop :=
  ∀ n, (P5130197840697533785.a n : ℤ) = A350372 (n + 1)

end A350372

/-! ## A350372.P7802517096232904961

`∩[A119251(n+1), A178212(n+1)]`
-/

namespace A350372.P7802517096232904961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178212 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350372.P7802517096232904961

namespace A350372

/-- `∩[A119251(n+1), A178212(n+1)]` -/
def P7802517096232904961.Spec : Prop :=
  ∀ n, (P7802517096232904961.a n : ℤ) = A350372 (n + 1)

end A350372

/-! ## A350372.P13649916830805845878

`∩[A119251(n+1), A338539(n+1)]`
-/

namespace A350372.P13649916830805845878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350372.P13649916830805845878

namespace A350372

/-- `∩[A119251(n+1), A338539(n+1)]` -/
def P13649916830805845878.Spec : Prop :=
  ∀ n, (P13649916830805845878.a n : ℤ) = A350372 (n + 1)

end A350372

/-! ## A350372.P13426116570182106186

`∩[A033992(n+1), A119251(n+1)]`
-/

namespace A350372.P13426116570182106186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033992 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350372.P13426116570182106186

namespace A350372

/-- `∩[A033992(n+1), A119251(n+1)]` -/
def P13426116570182106186.Spec : Prop :=
  ∀ n, (P13426116570182106186.a n : ℤ) = A350372 (n + 1)

end A350372

/-! ## A350372.P10732368546986704782

`∩[A119251(n+1), A214195(n+1)]`
-/

namespace A350372.P10732368546986704782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119251 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214195 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350372.P10732368546986704782

namespace A350372

/-- `∩[A119251(n+1), A214195(n+1)]` -/
def P10732368546986704782.Spec : Prop :=
  ∀ n, (P10732368546986704782.a n : ℤ) = A350372 (n + 1)

end A350372

/-! ## A350372.P2646849622102892745

`∩[A033992(n+1), A338539(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A350372

/-- `∩[A033992(n+1), A338539(n+1)]` -/
def P2646849622102892745.Spec : Prop :=
  ∀ n, (P2646849622102892745.a n : ℤ) = A350372 (n + 1)

theorem P2646849622102892745.correct : P2646849622102892745.Spec := by
  intro n
  simp only [A350372, Nat.add_sub_cancel]

end A350372

/-! ## A350372.P16700488648051050915

`∩[A214195(n+1), A338539(n+1)]`
-/

namespace A350372.P16700488648051050915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214195 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350372.P16700488648051050915

namespace A350372

/-- `∩[A214195(n+1), A338539(n+1)]` -/
def P16700488648051050915.Spec : Prop :=
  ∀ n, (P16700488648051050915.a n : ℤ) = A350372 (n + 1)

end A350372

/-! ## A350372.P18421406258077257933

`eq[5, A086971(round(acot(n)+n))]`
-/

namespace A350372.P18421406258077257933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350372.P18421406258077257933

namespace A350372

/-- `eq[5, A086971(round(acot(n)+n))]` -/
def P18421406258077257933.Spec : Prop :=
  ∀ n, (P18421406258077257933.a n : ℤ) = A350372 (n + 1)

end A350372

/-! ## A350372.P14336382193212598652

`eq[5, A086971(A028310(n))]`
-/

namespace A350372.P14336382193212598652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350372.P14336382193212598652

namespace A350372

/-- `eq[5, A086971(A028310(n))]` -/
def P14336382193212598652.Spec : Prop :=
  ∀ n, (P14336382193212598652.a n : ℤ) = A350372 (n + 1)

end A350372

/-! ## A350372.P2561695930385919116

`A011760(eq[5, A086971(n+1)])`
-/

namespace A350372.P2561695930385919116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350372.P2561695930385919116

namespace A350372

/-- `A011760(eq[5, A086971(n+1)])` -/
def P2561695930385919116.Spec : Prop :=
  ∀ n, P2561695930385919116.a n = A350372 (n + 1)

end A350372

/-! ## A350372.P2237122531150083994

`A020725(eq[5, A086971(n+1)])`
-/

namespace A350372.P2237122531150083994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350372.P2237122531150083994

namespace A350372

/-- `A020725(eq[5, A086971(n+1)])` -/
def P2237122531150083994.Spec : Prop :=
  ∀ n, P2237122531150083994.a n = A350372 (n + 1)

end A350372

/-! ## A350372.P13616335189145123566

`A065475(eq[5, A086971(n+1)])`
-/

namespace A350372.P13616335189145123566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350372.P13616335189145123566

namespace A350372

/-- `A065475(eq[5, A086971(n+1)])` -/
def P13616335189145123566.Spec : Prop :=
  ∀ n, P13616335189145123566.a n = A350372 (n + 1)

end A350372

/-! ## A350372.P1968628302366842394

`filter[A338539(n+1), A092248(#)]`
-/

namespace A350372.P1968628302366842394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A092248 (f1 j).toNat = 1) n)

end

end A350372.P1968628302366842394

namespace A350372

/-- `filter[A338539(n+1), A092248(#)]` -/
def P1968628302366842394.Spec : Prop :=
  ∀ n, P1968628302366842394.a n = A350372 (n + 1)

end A350372

/-!
# A350373: Numbers with exactly 6 semiprime divisors.

The programs for A350373, the canonical program `A350373.P14960891234703651044` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350373 has offset 1).

The definition of A350373 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 447 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350373.P2086563469352169803

`eq[6, A086971(round(acot(n)+n))]`
-/

namespace A350373.P2086563469352169803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350373.P2086563469352169803

namespace A350373

/-- `eq[6, A086971(round(acot(n)+n))]` -/
def P2086563469352169803.Spec : Prop :=
  ∀ n, (P2086563469352169803.a n : ℤ) = A350373 (n + 1)

end A350373

/-! ## A350373.P14960891234703651044

`eq[6, A086971(A028310(n))]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A350373

/-- `eq[6, A086971(A028310(n))]` -/
def P14960891234703651044.Spec : Prop :=
  ∀ n, (P14960891234703651044.a n : ℤ) = A350373 (n + 1)

theorem P14960891234703651044.correct : P14960891234703651044.Spec := by
  intro n
  simp only [A350373, Nat.add_sub_cancel]

end A350373

/-! ## A350373.P9279163125249477960

`A020725(eq[6, A086971(n+1)])`
-/

namespace A350373.P9279163125249477960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350373.P9279163125249477960

namespace A350373

/-- `A020725(eq[6, A086971(n+1)])` -/
def P9279163125249477960.Spec : Prop :=
  ∀ n, P9279163125249477960.a n = A350373 (n + 1)

end A350373

/-! ## A350373.P14128002870937899622

`A065475(eq[6, A086971(n+1)])`
-/

namespace A350373.P14128002870937899622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350373.P14128002870937899622

namespace A350373

/-- `A065475(eq[6, A086971(n+1)])` -/
def P14128002870937899622.Spec : Prop :=
  ∀ n, P14128002870937899622.a n = A350373 (n + 1)

end A350373

/-! ## A350373.P7053702382424049199

`A153152(eq[6, A086971(n+1)])`
-/

namespace A350373.P7053702382424049199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350373.P7053702382424049199

namespace A350373

/-- `A153152(eq[6, A086971(n+1)])` -/
def P7053702382424049199.Spec : Prop :=
  ∀ n, P7053702382424049199.a n = A350373 (n + 1)

end A350373

/-!
# A350374: Numbers with exactly 7 semiprime divisors.

The programs for A350374, the canonical program `A350374.P13689888125791993730` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350374 has offset 1).

The definition of A350374 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6856 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350374.P13689888125791993730

`filter[A200521(1+n), A359466(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A350374

/-- `filter[A200521(1+n), A359466(#)]` -/
def P13689888125791993730.Spec : Prop :=
  ∀ n, P13689888125791993730.a n = A350374 (n + 1)

theorem P13689888125791993730.correct : P13689888125791993730.Spec := by
  intro n
  simp only [A350374, Nat.add_sub_cancel]

end A350374

/-! ## A350374.P8435702808059998977

`filter[A033993(n+1), A359466(#)]`
-/

namespace A350374.P8435702808059998977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033993 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A350374.P8435702808059998977

namespace A350374

/-- `filter[A033993(n+1), A359466(#)]` -/
def P8435702808059998977.Spec : Prop :=
  ∀ n, P8435702808059998977.a n = A350374 (n + 1)

end A350374

/-! ## A350374.P14434346974201511706

`eq[7, A086971(round(acot(n)+n))]`
-/

namespace A350374.P14434346974201511706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350374.P14434346974201511706

namespace A350374

/-- `eq[7, A086971(round(acot(n)+n))]` -/
def P14434346974201511706.Spec : Prop :=
  ∀ n, (P14434346974201511706.a n : ℤ) = A350374 (n + 1)

end A350374

/-! ## A350374.P15315045038712919728

`A065475(eq[7, A086971(n+1)])`
-/

namespace A350374.P15315045038712919728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A350374.P15315045038712919728

namespace A350374

/-- `A065475(eq[7, A086971(n+1)])` -/
def P15315045038712919728.Spec : Prop :=
  ∀ n, P15315045038712919728.a n = A350374 (n + 1)

end A350374

/-! ## A350374.P7078793660460420957

`∩[A103291(n+1), A292705(n+1)]`
-/

namespace A350374.P7078793660460420957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103291 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292705 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350374.P7078793660460420957

namespace A350374

/-- `∩[A103291(n+1), A292705(n+1)]` -/
def P7078793660460420957.Spec : Prop :=
  ∀ n, (P7078793660460420957.a n : ℤ) = A350374 (n + 1)

end A350374

/-!
# A350375: Numbers with exactly 8 semiprime divisors.

The programs for A350375, the canonical program `A350375.P15315086322075171755` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350375 has offset 1).

The definition of A350375 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3773 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350375.P15315086322075171755

`∩[A200521(n+1), A338539(n+1)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A350375

/-- `∩[A200521(n+1), A338539(n+1)]` -/
def P15315086322075171755.Spec : Prop :=
  ∀ n, (P15315086322075171755.a n : ℤ) = A350375 (n + 1)

theorem P15315086322075171755.correct : P15315086322075171755.Spec := by
  intro n
  simp only [A350375, Nat.add_sub_cancel]

end A350375

/-! ## A350375.P1074219724597671426

`filter[A348097(n+1), A379958(#)]`
-/

namespace A350375.P1074219724597671426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348097 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A379958 (f1 j).toNat = 1) n)

end

end A350375.P1074219724597671426

namespace A350375

/-- `filter[A348097(n+1), A379958(#)]` -/
def P1074219724597671426.Spec : Prop :=
  ∀ n, P1074219724597671426.a n = A350375 (n + 1)

end A350375

/-! ## A350375.P12601205301008007968

`∩[A033993(n+1), A338539(n+1)]`
-/

namespace A350375.P12601205301008007968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350375.P12601205301008007968

namespace A350375

/-- `∩[A033993(n+1), A338539(n+1)]` -/
def P12601205301008007968.Spec : Prop :=
  ∀ n, (P12601205301008007968.a n : ℤ) = A350375 (n + 1)

end A350375

/-! ## A350375.P4579611879732858312

`filter[A348097(n+1), A353625(#)]`
-/

namespace A350375.P4579611879732858312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348097 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353625 (f1 j).toNat = 1) n)

end

end A350375.P4579611879732858312

namespace A350375

/-- `filter[A348097(n+1), A353625(#)]` -/
def P4579611879732858312.Spec : Prop :=
  ∀ n, P4579611879732858312.a n = A350375 (n + 1)

end A350375

/-! ## A350375.P1503445738171457276

`∩[A036116(n+1), A338539(n+1)]`
-/

namespace A350375.P1503445738171457276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338539 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A350375.P1503445738171457276

namespace A350375

/-- `∩[A036116(n+1), A338539(n+1)]` -/
def P1503445738171457276.Spec : Prop :=
  ∀ n, (P1503445738171457276.a n : ℤ) = A350375 (n + 1)

end A350375

/-!
# A350376: a(n) = [x^n] Product_{k=1..n} 1/(1 - k*x)^2.

The programs for A350376, there is no canonical definition to state claims against.
-/

/-! ## A350376.P61305314294071615

`A383843(∑[4*n])`
-/

namespace A350376.P61305314294071615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383843 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A350376.P61305314294071615

/-! ## A350376.P16996391976437055803

`A246118(A081267(n))`
-/

namespace A350376.P16996391976437055803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246118 (A081267 n).toNat

end

end A350376.P16996391976437055803

/-!
# A350377: Numbers k such that Sum_{j=1..k} (pi(k*j-j+1) - pi(k*j-j)) = Sum_{i=1..k} (pi(k*(i-1)+i) - pi(k*(i-1)+i-1)).

The programs for A350377, there is no canonical definition to state claims against.
-/

/-! ## A350377.P8055177900532235041

`eq[A221490(n+1), A344349(n+1)]+1`
-/

namespace A350377.P8055177900532235041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221490 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344349 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A350377.P8055177900532235041

/-!
# A350379: Consider integer-sided triangles having integer area and let d be the distance between the center of the inscribed circle and the center of the circumscribed circle. The sequence lists the set of distances d which are prime numbers.

The programs for A350379, there is no canonical definition to state claims against.
-/

/-! ## A350379.P10679674978943788319

`A189411(A002263(n+1))`
-/

namespace A350379.P10679674978943788319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189411 (A002263 (n + 1)).toNat

end

end A350379.P10679674978943788319

/-!
# A350380: Triangle read by rows in which row n lists A014963(d), the exponential of Mangoldt function, for each divisor d of n.

The programs for A350380, there is no canonical definition to state claims against.
-/

/-! ## A350380.P168974723877992667

`A014963(A027750(n+1))`
-/

namespace A350380.P168974723877992667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A027750 (n + 1)).toNat

end

end A350380.P168974723877992667

/-! ## A350380.P809397205305046725

`A014973(∏{p}[A027750(n+1), #])`
-/

namespace A350380.P809397205305046725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014973 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A350380.P809397205305046725

/-! ## A350380.P7224738372153619164

`A089026(∏{p}[A027750(n+1), #])`
-/

namespace A350380.P7224738372153619164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089026 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A350380.P7224738372153619164

/-! ## A350380.P6155699823930523239

`A100994(∏{p}[A027750(n+1), #])`
-/

namespace A350380.P6155699823930523239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100994 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A350380.P6155699823930523239

/-! ## A350380.P5048285476326102299

`A307641(2*A027750(n+1)²)`
-/

namespace A350380.P5048285476326102299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307641 (2 * A027750 (n + 1) ^ 2).toNat

end

end A350380.P5048285476326102299

/-! ## A350380.P14898700201043550734

`A099635(A393396(n+1))`
-/

namespace A350380.P14898700201043550734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099635 (A393396 (n + 1)).toNat

end

end A350380.P14898700201043550734

/-!
# A350381: Composite numbers k such that the multiplicative order of 2 modulo lpf(2^k-1) is k, where lpf = least prime factor.

The programs for A350381, there is no canonical definition to state claims against.
-/

/-! ## A350381.P5921023225802940552

`record[A061019(A322568(n+1))]`
-/

namespace A350381.P5921023225802940552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061019 (A322568 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A350381.P5921023225802940552

/-! ## A350381.P14120392974968030119

`filter[A322568(n+1), A064911(#)]`
-/

namespace A350381.P14120392974968030119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322568 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A350381.P14120392974968030119

/-! ## A350381.P15029527201397427569

`filter[A322568(n+1), A065043(#)]`
-/

namespace A350381.P15029527201397427569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322568 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A350381.P15029527201397427569

/-! ## A350381.P4481047047548024329

`filter[A322568(n+1), A101040(#)]`
-/

namespace A350381.P4481047047548024329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322568 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A350381.P4481047047548024329

/-! ## A350381.P9074336088363158820

`filter[A322568(n+1), A341591(#)]`
-/

namespace A350381.P9074336088363158820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322568 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A341591 (f1 j).toNat = 1) n)

end

end A350381.P9074336088363158820

/-!
# A350382: a(n) = 9 + 4*10^n.

The programs for A350382, the canonical program `A350382.P337426675285137308` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350382 has offset 1).

The definition of A350382 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9+4*10^(n+1)` (program `A350382.P337426675285137308`, by `A350382.P337426675285137308.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A350382.P846037180955317034

`ogf((49-130x)/(1-11x+10x^2))`
-/

namespace A350382.P846037180955317034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [49, -130] [1, -11, 10] n

end

end A350382.P846037180955317034

namespace A350382

/-- `ogf((49-130x)/(1-11x+10x^2))` -/
def P846037180955317034.Spec : Prop :=
  ∀ n, P846037180955317034.a n = A350382 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P846037180955317034.correct : P846037180955317034.Spec := by
  sequence_tactic Tactics.generating_function [A350382] [A350382.P846037180955317034.a, A350382.P337426675285137308.a] [] {numerator := [49, -130], denominator := [1, -11, 10], expansion := "program", features := []}

end A350382

/-! ## A350382.P337426675285137308

`9+4*10^(n+1)`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A350382

/-- `9+4*10^(n+1)` -/
def P337426675285137308.Spec : Prop :=
  ∀ n, (P337426675285137308.a n : ℤ) = A350382 (n + 1)

theorem P337426675285137308.correct : P337426675285137308.Spec := by
  intro n
  simp only [A350382, Nat.add_sub_cancel]

end A350382

/-! ## A350382.P435985919754385465

`11*a(n-1)-10*a(n-2)` with `a(0)=49, a(1)=409`
-/

namespace A350382.P435985919754385465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [49, 409] fun n a =>
  11 * a (n - 1) - 10 * a (n - 2)

end

end A350382.P435985919754385465

namespace A350382

/-- `11*a(n-1)-10*a(n-2)` -/
def P435985919754385465.Spec : Prop :=
  ∀ n, P435985919754385465.a n = A350382 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P435985919754385465.correct : P435985919754385465.Spec := by
  sequence_tactic Tactics.recursion_induction [A350382] [A350382.P435985919754385465.a, A350382.P337426675285137308.a] [] {seeds := 2, shifts := [1, 2], recursive := "program"}

end A350382

/-! ## A350382.P9053428791469330592

`or(1, 8*A199685(n))`
-/

namespace A350382.P9053428791469330592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (8 * A199685 n)

end

end A350382.P9053428791469330592

namespace A350382

/-- `or(1, 8*A199685(n))` -/
def P9053428791469330592.Spec : Prop :=
  ∀ n, P9053428791469330592.a n = A350382 (n + 1)

/-- Found by the tactic `bitwise_constants_references`. -/
theorem P9053428791469330592.correct : P9053428791469330592.Spec := by
  sequence_tactic Tactics.bitwise_constants_references [A350382] [A350382.P9053428791469330592.a, A350382.P337426675285137308.a] [A199685, A199685.P3198493407434743827.a]

end A350382

/-! ## A350382.P2023364072223662877

`Δ[A173768(n+1)+9*n]`
-/

namespace A350382.P2023364072223662877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173768 (n + 1) + (9 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A350382.P2023364072223662877

namespace A350382

/-- `Δ[A173768(n+1)+9*n]` -/
def P2023364072223662877.Spec : Prop :=
  ∀ n, P2023364072223662877.a n = A350382 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2023364072223662877.correct : P2023364072223662877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A350382] [A350382.P2023364072223662877.f1, A350382.P2023364072223662877.a, A350382.P337426675285137308.a] [A173768, A173768.P6210835657355494694.a]

end A350382

/-! ## A350382.P2618395860205575381

`Δ[A173770(n+1)+9*n]`
-/

namespace A350382.P2618395860205575381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173770 (n + 1) + (9 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A350382.P2618395860205575381

namespace A350382

/-- `Δ[A173770(n+1)+9*n]` -/
def P2618395860205575381.Spec : Prop :=
  ∀ n, P2618395860205575381.a n = A350382 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2618395860205575381.correct : P2618395860205575381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A350382] [A350382.P2618395860205575381.f1, A350382.P2618395860205575381.a, A350382.P337426675285137308.a] [A173770, A173770.P4367014816041693148.a]

end A350382

/-! ## A350382.P16773688115280996665

`Δ[A173772(n+1)+9*n]`
-/

namespace A350382.P16773688115280996665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173772 (n + 1) + (9 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A350382.P16773688115280996665

namespace A350382

/-- `Δ[A173772(n+1)+9*n]` -/
def P16773688115280996665.Spec : Prop :=
  ∀ n, P16773688115280996665.a n = A350382 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16773688115280996665.correct : P16773688115280996665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A350382] [A350382.P16773688115280996665.f1, A350382.P16773688115280996665.a, A350382.P337426675285137308.a] [A173772, A173772.P16042904386115954110.a]

end A350382

/-!
# A350383: a(n) = [x^n] 1/(1 + x + x^2)^n.

The programs for A350383, there is no canonical definition to state claims against.
-/

/-! ## A350383.P908000458375198020

`A344566(∑[4*n])`
-/

namespace A350383.P908000458375198020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344566 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A350383.P908000458375198020

/-! ## A350383.P7094221380000113165

`A104562(A004273(n²))`
-/

namespace A350383.P7094221380000113165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104562 (A004273 (n ^ 2)).toNat

end

end A350383.P7094221380000113165

/-! ## A350383.P4189687963273116314

`A102587(A046092(n))/A040000(n)`
-/

namespace A350383.P4189687963273116314
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102587 (A046092 n).toNat : ℚ) / (A040000 n : ℚ)

end

end A350383.P4189687963273116314

/-!
# A350384: a(n) = (-1728)^n.

The programs for A350384, the canonical program `A350384.P1583791445074431816` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350384 has offset 0).

The definition of A350384 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A350384.P1583791445074431816

`(-12)^(3*n)`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A350384

/-- `(-12)^(3*n)` -/
def P1583791445074431816.Spec : Prop :=
  ∀ n, P1583791445074431816.a n = A350384 n

theorem P1583791445074431816.correct : P1583791445074431816.Spec := by
  intro n
  simp only [A350384]

end A350384

/-! ## A350384.P12994224286962179570

`A379825(A016921(n))`
-/

namespace A350384.P12994224286962179570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379825 (A016921 n).toNat

end

end A350384.P12994224286962179570

namespace A350384

/-- `A379825(A016921(n))` -/
def P12994224286962179570.Spec : Prop :=
  ∀ n, P12994224286962179570.a n = A350384 n

end A350384

/-!
# A350386: a(n) is the sum of the even exponents in the prime factorization of n.

The programs for A350386, the canonical program `A350386.P2488942611361023290` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350386 has offset 1).

The definition of A350386 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A350388, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A350386.P2488942611361023290

`A001222(A350388(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A350386

/-- `A001222(A350388(n+1))` -/
def P2488942611361023290.Spec : Prop :=
  ∀ n, P2488942611361023290.a n = A350386 (n + 1)

theorem P2488942611361023290.correct : P2488942611361023290.Spec := by
  intro n
  simp only [A350386, Nat.add_sub_cancel]

end A350386

/-! ## A350386.P13409519216955326974

`A001222(n+1)-A350387(n+1)`
-/

namespace A350386.P13409519216955326974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A350387 (n + 1)

end

end A350386.P13409519216955326974

namespace A350386

/-- `A001222(n+1)-A350387(n+1)` -/
def P13409519216955326974.Spec : Prop :=
  ∀ n, P13409519216955326974.a n = A350386 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13409519216955326974.correct : P13409519216955326974.Spec := by
  sequence_tactic Tactics.unfold_references [A350386] [A350386.P13409519216955326974.a, A350386.P2488942611361023290.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A350387, A350387.P325241865782792840.a, A350388, A350388.P14803128031435634268.a, A071974, A071974.P11043228223224666832.f1, A071974.P11043228223224666832.a, A071975, A071975.P11664215044611898026.a, A003557, A003557.P6364735403900941810.a, A007913, A007913.P8131970495124731496.a, A336551, A336551.P8666843674191054020.a] {features := []}

end A350386

/-! ## A350386.P9068210978020589952

`∑{e}[1+n, #%or(1, #)]`
-/

namespace A350386.P9068210978020589952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p % Nat.lor 1 (Nat.factorization (f1 n) p)

end

end A350386.P9068210978020589952

namespace A350386

/-- `∑{e}[1+n, #%or(1, #)]` -/
def P9068210978020589952.Spec : Prop :=
  ∀ n, (P9068210978020589952.a n : ℤ) = A350386 (n + 1)

end A350386

/-! ## A350386.P15958476077653665146

`∑{e}[n+1, #*(#+1)%2]`
-/

namespace A350386.P15958476077653665146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p * ((Nat.factorization (f1 n) p + 1) % 2)

end

end A350386.P15958476077653665146

namespace A350386

/-- `∑{e}[n+1, #*(#+1)%2]` -/
def P15958476077653665146.Spec : Prop :=
  ∀ n, (P15958476077653665146.a n : ℤ) = A350386 (n + 1)

end A350386

/-! ## A350386.P12814342305115949200

`∑{e}[n+1, A237420(#)]`
-/

namespace A350386.P12814342305115949200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A237420 (Nat.factorization (f1 n) p)

end

end A350386.P12814342305115949200

namespace A350386

/-- `∑{e}[n+1, A237420(#)]` -/
def P12814342305115949200.Spec : Prop :=
  ∀ n, P12814342305115949200.a n = A350386 (n + 1)

end A350386

/-! ## A350386.P2816723789089292055

`∑{e}[A350388(n+1), #]`
-/

namespace A350386.P2816723789089292055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350388 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A350386.P2816723789089292055

namespace A350386

/-- `∑{e}[A350388(n+1), #]` -/
def P2816723789089292055.Spec : Prop :=
  ∀ n, (P2816723789089292055.a n : ℤ) = A350386 (n + 1)

end A350386

/-! ## A350386.P7798985417107074932

`∑{e}[A071974(n+1)², #]`
-/

namespace A350386.P7798985417107074932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071974 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A350386.P7798985417107074932

namespace A350386

/-- `∑{e}[A071974(n+1)², #]` -/
def P7798985417107074932.Spec : Prop :=
  ∀ n, (P7798985417107074932.a n : ℤ) = A350386 (n + 1)

end A350386

/-! ## A350386.P9774850790162590600

`A255201(A071974(n+1))`
-/

namespace A350386.P9774850790162590600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255201 (A071974 (n + 1)).toNat

end

end A350386.P9774850790162590600

namespace A350386

/-- `A255201(A071974(n+1))` -/
def P9774850790162590600.Spec : Prop :=
  ∀ n, P9774850790162590600.a n = A350386 (n + 1)

end A350386

/-! ## A350386.P9726188387954787425

`A366531(A181819(n+1))`
-/

namespace A350386.P9726188387954787425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366531 (A181819 (n + 1)).toNat

end

end A350386.P9726188387954787425

namespace A350386

/-- `A366531(A181819(n+1))` -/
def P9726188387954787425.Spec : Prop :=
  ∀ n, P9726188387954787425.a n = A350386 (n + 1)

end A350386

/-! ## A350386.P5159914538825056093

`A350387(n+1)-A332423(n+1)`
-/

namespace A350386.P5159914538825056093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350387 (n + 1) - A332423 (n + 1)

end

end A350386.P5159914538825056093

namespace A350386

/-- `A350387(n+1)-A332423(n+1)` -/
def P5159914538825056093.Spec : Prop :=
  ∀ n, P5159914538825056093.a n = A350386 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5159914538825056093.correct : P5159914538825056093.Spec := by
  sequence_tactic Tactics.unfold_references [A350386] [A350386.P5159914538825056093.a, A350386.P2488942611361023290.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A332423, A332423.P15865407479120139828.a, A350387, A350387.P325241865782792840.a, A350388, A350388.P14803128031435634268.a, A071974, A071974.P11043228223224666832.f1, A071974.P11043228223224666832.a, A071975, A071975.P11664215044611898026.a, A003557, A003557.P6364735403900941810.a, A007913, A007913.P8131970495124731496.a, A336551, A336551.P8666843674191054020.a] {features := []}

end A350386

/-! ## A350386.P382223291210008527

`A001222(n+1)-A001222(A350389(n+1))`
-/

namespace A350386.P382223291210008527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A001222 (A350389 (n + 1)).toNat

end

end A350386.P382223291210008527

namespace A350386

/-- `A001222(n+1)-A001222(A350389(n+1))` -/
def P382223291210008527.Spec : Prop :=
  ∀ n, P382223291210008527.a n = A350386 (n + 1)

end A350386

/-! ## A350386.P6544272692092232000

`A332423(A350389(n+1))-A332423(n+1)`
-/

namespace A350386.P6544272692092232000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332423 (A350389 (n + 1)).toNat - A332423 (n + 1)

end

end A350386.P6544272692092232000

namespace A350386

/-- `A332423(A350389(n+1))-A332423(n+1)` -/
def P6544272692092232000.Spec : Prop :=
  ∀ n, P6544272692092232000.a n = A350386 (n + 1)

end A350386

/-! ## A350386.P2108101464795999916

`A123391(n+1)+A125071(n+1)-A350387(n+1)`
-/

namespace A350386.P2108101464795999916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123391 (n + 1) + (A125071 (n + 1) - A350387 (n + 1))

end

end A350386.P2108101464795999916

namespace A350386

/-- `A123391(n+1)+A125071(n+1)-A350387(n+1)` -/
def P2108101464795999916.Spec : Prop :=
  ∀ n, P2108101464795999916.a n = A350386 (n + 1)

end A350386

/-! ## A350386.P8605989524626454725

`A366533(A181819(n+1)²)`
-/

namespace A350386.P8605989524626454725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366533 (A181819 (n + 1) ^ 2).toNat

end

end A350386.P8605989524626454725

namespace A350386

/-- `A366533(A181819(n+1)²)` -/
def P8605989524626454725.Spec : Prop :=
  ∀ n, P8605989524626454725.a n = A350386 (n + 1)

end A350386

/-!
# A350387: a(n) is the sum of the odd exponents in the prime factorization of n.

The programs for A350387, the canonical program `A350387.P325241865782792840` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350387 has offset 1).

The definition of A350387 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A350386, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A350387.P11260222906860812536

`A001222(A350389(n+1))`
-/

namespace A350387.P11260222906860812536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A350389 (n + 1)).toNat

end

end A350387.P11260222906860812536

namespace A350387

/-- `A001222(A350389(n+1))` -/
def P11260222906860812536.Spec : Prop :=
  ∀ n, P11260222906860812536.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P325241865782792840

`A001222(n+1)-A350386(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A350387

/-- `A001222(n+1)-A350386(n+1)` -/
def P325241865782792840.Spec : Prop :=
  ∀ n, P325241865782792840.a n = A350387 (n + 1)

theorem P325241865782792840.correct : P325241865782792840.Spec := by
  intro n
  simp only [A350387, Nat.add_sub_cancel]

end A350387

/-! ## A350387.P9962292245881066122

`∑{e}[1+n, #*#%2]`
-/

namespace A350387.P9962292245881066122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p * (Nat.factorization (f1 n) p % 2)

end

end A350387.P9962292245881066122

namespace A350387

/-- `∑{e}[1+n, #*#%2]` -/
def P9962292245881066122.Spec : Prop :=
  ∀ n, (P9962292245881066122.a n : ℤ) = A350387 (n + 1)

end A350387

/-! ## A350387.P17128722902854405690

`∑{e}[n+1, lcm(2, #)-#]`
-/

namespace A350387.P17128722902854405690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ((Nat.lcm 2 (Nat.factorization (f1 n) p) : ℤ) - (Nat.factorization (f1 n) p : ℤ))

end

end A350387.P17128722902854405690

namespace A350387

/-- `∑{e}[n+1, lcm(2, #)-#]` -/
def P17128722902854405690.Spec : Prop :=
  ∀ n, P17128722902854405690.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P147599072930344914

`∑{e}[n+1, #*and(1, #)]`
-/

namespace A350387.P147599072930344914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p * Nat.land 1 (Nat.factorization (f1 n) p)

end

end A350387.P147599072930344914

namespace A350387

/-- `∑{e}[n+1, #*and(1, #)]` -/
def P147599072930344914.Spec : Prop :=
  ∀ n, (P147599072930344914.a n : ℤ) = A350387 (n + 1)

end A350387

/-! ## A350387.P6727799728067528323

`∑{e}[n+1, A167465(#)]`
-/

namespace A350387.P6727799728067528323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A167465 (Nat.factorization (f1 n) p)

end

end A350387.P6727799728067528323

namespace A350387

/-- `∑{e}[n+1, A167465(#)]` -/
def P6727799728067528323.Spec : Prop :=
  ∀ n, P6727799728067528323.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P7397507054427666380

`∑{e}[n+1, A193356(#)]`
-/

namespace A350387.P7397507054427666380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A193356 (Nat.factorization (f1 n) p)

end

end A350387.P7397507054427666380

namespace A350387

/-- `∑{e}[n+1, A193356(#)]` -/
def P7397507054427666380.Spec : Prop :=
  ∀ n, P7397507054427666380.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P5767776366617830887

`∑{e}[A350389(n+1), #]`
-/

namespace A350387.P5767776366617830887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350389 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A350387.P5767776366617830887

namespace A350387

/-- `∑{e}[A350389(n+1), #]` -/
def P5767776366617830887.Spec : Prop :=
  ∀ n, (P5767776366617830887.a n : ℤ) = A350387 (n + 1)

end A350387

/-! ## A350387.P17379947492474419095

`A366528(A181819(n+1))`
-/

namespace A350387.P17379947492474419095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366528 (A181819 (n + 1)).toNat

end

end A350387.P17379947492474419095

namespace A350387

/-- `A366528(A181819(n+1))` -/
def P17379947492474419095.Spec : Prop :=
  ∀ n, P17379947492474419095.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P3870250657861482467

`A350386(n+1)+A332423(n+1)`
-/

namespace A350387.P3870250657861482467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350386 (n + 1) + A332423 (n + 1)

end

end A350387.P3870250657861482467

namespace A350387

/-- `A350386(n+1)+A332423(n+1)` -/
def P3870250657861482467.Spec : Prop :=
  ∀ n, P3870250657861482467.a n = A350387 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3870250657861482467.correct : P3870250657861482467.Spec := by
  sequence_tactic Tactics.unfold_references [A350387] [A350387.P3870250657861482467.a, A350387.P325241865782792840.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A332423, A332423.P15865407479120139828.a, A350386, A350386.P2488942611361023290.a, A350388, A350388.P14803128031435634268.a, A071974, A071974.P11043228223224666832.f1, A071974.P11043228223224666832.a, A071975, A071975.P11664215044611898026.a] {features := []}

end A350387

/-! ## A350387.P12901698392596547394

`A332423((n+1)/A350388(n+1))`
-/

namespace A350387.P12901698392596547394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332423 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A350388 (n + 1) : ℚ))).toNat

end

end A350387.P12901698392596547394

namespace A350387

/-- `A332423((n+1)/A350388(n+1))` -/
def P12901698392596547394.Spec : Prop :=
  ∀ n, P12901698392596547394.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P6160228803273436060

`A349326((n+1)/A350388(n+1))`
-/

namespace A350387.P6160228803273436060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349326 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A350388 (n + 1) : ℚ))).toNat

end

end A350387.P6160228803273436060

namespace A350387

/-- `A349326((n+1)/A350388(n+1))` -/
def P6160228803273436060.Spec : Prop :=
  ∀ n, P6160228803273436060.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P3953844869057825404

`A001222(n+1)-A001222(A350388(n+1))`
-/

namespace A350387.P3953844869057825404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A001222 (A350388 (n + 1)).toNat

end

end A350387.P3953844869057825404

namespace A350387

/-- `A001222(n+1)-A001222(A350388(n+1))` -/
def P3953844869057825404.Spec : Prop :=
  ∀ n, P3953844869057825404.a n = A350387 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3953844869057825404.correct : P3953844869057825404.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A350387] [A350387.P3953844869057825404.a, A350387.P325241865782792840.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A350386, A350386.P2488942611361023290.a, A350388, A350388.P14803128031435634268.a, A071974, A071974.P11043228223224666832.f1, A071974.P11043228223224666832.a, A071975, A071975.P11664215044611898026.a, A003557, A003557.P6364735403900941810.a, A007913, A007913.P8131970495124731496.a, A336551, A336551.P8666843674191054020.a]

end A350387

/-! ## A350387.P5353276311340867630

`A332423(n+1)-A332423(A350388(n+1))`
-/

namespace A350387.P5353276311340867630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332423 (n + 1) - A332423 (A350388 (n + 1)).toNat

end

end A350387.P5353276311340867630

namespace A350387

/-- `A332423(n+1)-A332423(A350388(n+1))` -/
def P5353276311340867630.Spec : Prop :=
  ∀ n, P5353276311340867630.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P4891278111140709472

`A349326(n+1)-A349326(A350388(n+1))`
-/

namespace A350387.P4891278111140709472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349326 (n + 1) - A349326 (A350388 (n + 1)).toNat

end

end A350387.P4891278111140709472

namespace A350387

/-- `A349326(n+1)-A349326(A350388(n+1))` -/
def P4891278111140709472.Spec : Prop :=
  ∀ n, P4891278111140709472.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P12431843473852492421

`A001222(n+1)-A001222(A071974(n+1)²)`
-/

namespace A350387.P12431843473852492421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) - A001222 (A071974 (n + 1) ^ 2).toNat

end

end A350387.P12431843473852492421

namespace A350387

/-- `A001222(n+1)-A001222(A071974(n+1)²)` -/
def P12431843473852492421.Spec : Prop :=
  ∀ n, P12431843473852492421.a n = A350387 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P12431843473852492421.correct : P12431843473852492421.Spec := by
  sequence_tactic Tactics.offset_window_closers [A350387] [A350387.P12431843473852492421.a, A350387.P325241865782792840.a] []

end A350387

/-! ## A350387.P3755109302349292809

`A255201(n+1)/2-A255201(A071974(n+1))`
-/

namespace A350387.P3755109302349292809
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255201 (n + 1) : ℚ) / 2 - (A255201 (A071974 (n + 1)).toNat : ℚ)

end

end A350387.P3755109302349292809

namespace A350387

/-- `A255201(n+1)/2-A255201(A071974(n+1))` -/
def P3755109302349292809.Spec : Prop :=
  ∀ n, P3755109302349292809.a n = (A350387 (n + 1) : ℚ)

end A350387

/-! ## A350387.P8980317225468761982

`and(A196655(n), A384815(n+1))`
-/

namespace A350387.P8980317225468761982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A196655 n) (A384815 (n + 1))

end

end A350387.P8980317225468761982

namespace A350387

/-- `and(A196655(n), A384815(n+1))` -/
def P8980317225468761982.Spec : Prop :=
  ∀ n, P8980317225468761982.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P15117603952786174698

`and(A193579(n), A384815(n+1))`
-/

namespace A350387.P15117603952786174698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A193579 n) (A384815 (n + 1))

end

end A350387.P15117603952786174698

namespace A350387

/-- `and(A193579(n), A384815(n+1))` -/
def P15117603952786174698.Spec : Prop :=
  ∀ n, P15117603952786174698.a n = A350387 (n + 1)

end A350387

/-! ## A350387.P8352615062526346956

`and(A195463(n), A384815(n+1))`
-/

namespace A350387.P8352615062526346956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A195463 n) (A384815 (n + 1))

end

end A350387.P8352615062526346956

namespace A350387

/-- `and(A195463(n), A384815(n+1))` -/
def P8352615062526346956.Spec : Prop :=
  ∀ n, P8352615062526346956.a n = A350387 (n + 1)

end A350387

/-!
# A350388: a(n) is the largest unitary divisor of n that is a square.

The programs for A350388, the canonical program `A350388.P14803128031435634268` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350388 has offset 1).

The definition of A350388 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A071974, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A350388.P14803128031435634268

`A071974(n+1)²`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A350388

/-- `A071974(n+1)²` -/
def P14803128031435634268.Spec : Prop :=
  ∀ n, P14803128031435634268.a n = A350388 (n + 1)

theorem P14803128031435634268.correct : P14803128031435634268.Spec := by
  intro n
  simp only [A350388, Nat.add_sub_cancel]

end A350388

/-! ## A350388.P3508273837654813450

`(n+1)/A350389(n+1)`
-/

namespace A350388.P3508273837654813450
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A350389 (n + 1) : ℚ)

end

end A350388.P3508273837654813450

namespace A350388

/-- `(n+1)/A350389(n+1)` -/
def P3508273837654813450.Spec : Prop :=
  ∀ n, P3508273837654813450.a n = (A350388 (n + 1) : ℚ)

end A350388

/-! ## A350388.P1796086567930462734

`gcd(1+n, A331738(n+1)²)`
-/

namespace A350388.P1796086567930462734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A331738 (n + 1) ^ 2)

end

end A350388.P1796086567930462734

namespace A350388

/-- `gcd(1+n, A331738(n+1)²)` -/
def P1796086567930462734.Spec : Prop :=
  ∀ n, (P1796086567930462734.a n : ℤ) = A350388 (n + 1)

end A350388

/-! ## A350388.P956033217365588993

`gcd(n+1, A336643(n+1)^ceil(log2(n+1)))`
-/

namespace A350388.P956033217365588993
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway ((A336643 (n + 1) : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ)))

end

end A350388.P956033217365588993

namespace A350388

/-- `gcd(n+1, A336643(n+1)^ceil(log2(n+1)))` -/
def P956033217365588993.Spec : Prop :=
  ∀ n, (P956033217365588993.a n : ℤ) = A350388 (n + 1)

end A350388

/-! ## A350388.P5874361624503231494

`A000290(A071974(1+n))`
-/

namespace A350388.P5874361624503231494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A071974 (1 + n)).toNat

end

end A350388.P5874361624503231494

namespace A350388

/-- `A000290(A071974(1+n))` -/
def P5874361624503231494.Spec : Prop :=
  ∀ n, P5874361624503231494.a n = A350388 (n + 1)

end A350388

/-! ## A350388.P14112895103261432057

`A071975(A003557(n+1))²`
-/

namespace A350388.P14112895103261432057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (A003557 (n + 1)).toNat ^ 2

end

end A350388.P14112895103261432057

namespace A350388

/-- `A071975(A003557(n+1))²` -/
def P14112895103261432057.Spec : Prop :=
  ∀ n, P14112895103261432057.a n = A350388 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14112895103261432057.correct : P14112895103261432057.Spec := by
  sequence_tactic Tactics.unfold_references [A350388] [A350388.P14112895103261432057.a, A350388.P14803128031435634268.a] [A003557, A003557.P6364735403900941810.a, A071974, A071974.P11043228223224666832.f1, A071974.P11043228223224666832.a, A071975, A071975.P11664215044611898026.a, A007913, A007913.P8131970495124731496.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A336551, A336551.P8666843674191054020.a] {features := []}

end A350388

/-! ## A350388.P17592988769195694765

`A071975(A336551(n+1)+1)²`
-/

namespace A350388.P17592988769195694765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (A336551 (n + 1) + 1).toNat ^ 2

end

end A350388.P17592988769195694765

namespace A350388

/-- `A071975(A336551(n+1)+1)²` -/
def P17592988769195694765.Spec : Prop :=
  ∀ n, P17592988769195694765.a n = A350388 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17592988769195694765.correct : P17592988769195694765.Spec := by
  sequence_tactic Tactics.unfold_references [A350388] [A350388.P17592988769195694765.a, A350388.P14803128031435634268.a] [A071974, A071974.P11043228223224666832.f1, A071974.P11043228223224666832.a, A071975, A071975.P11664215044611898026.a, A336551, A336551.P8666843674191054020.a, A003557, A003557.P6364735403900941810.a, A007913, A007913.P8131970495124731496.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a] {features := []}

end A350388

/-! ## A350388.P13012607993855937790

`A008833((n+1)/A368167(n+1))`
-/

namespace A350388.P13012607993855937790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A368167 (n + 1) : ℚ))).toNat

end

end A350388.P13012607993855937790

namespace A350388

/-- `A008833((n+1)/A368167(n+1))` -/
def P13012607993855937790.Spec : Prop :=
  ∀ n, P13012607993855937790.a n = A350388 (n + 1)

end A350388

/-! ## A350388.P12590637479080983412

`A057521((n+1)/A368167(n+1))`
-/

namespace A350388.P12590637479080983412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A368167 (n + 1) : ℚ))).toNat

end

end A350388.P12590637479080983412

namespace A350388

/-- `A057521((n+1)/A368167(n+1))` -/
def P12590637479080983412.Spec : Prop :=
  ∀ n, P12590637479080983412.a n = A350388 (n + 1)

end A350388

/-! ## A350388.P3037493822148250543

`A399736(n+1)/A358346(n+1)`
-/

namespace A350388.P3037493822148250543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A399736 (n + 1) : ℚ) / (A358346 (n + 1) : ℚ)

end

end A350388.P3037493822148250543

namespace A350388

/-- `A399736(n+1)/A358346(n+1)` -/
def P3037493822148250543.Spec : Prop :=
  ∀ n, P3037493822148250543.a n = (A350388 (n + 1) : ℚ)

end A350388

/-! ## A350388.P15006991426448902593

`(A019554(n+1)/A071975(n+1))²`
-/

namespace A350388.P15006991426448902593
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A019554 (n + 1) : ℚ) / (A071975 (n + 1) : ℚ)) ^ 2

end

end A350388.P15006991426448902593

namespace A350388

/-- `(A019554(n+1)/A071975(n+1))²` -/
def P15006991426448902593.Spec : Prop :=
  ∀ n, P15006991426448902593.a n = (A350388 (n + 1) : ℚ)

end A350388

/-! ## A350388.P10964847072633384102

`A053143(n+1)/A071975(n+1)²`
-/

namespace A350388.P10964847072633384102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053143 (n + 1) : ℚ) / (A071975 (n + 1) ^ 2 : ℚ)

end

end A350388.P10964847072633384102

namespace A350388

/-- `A053143(n+1)/A071975(n+1)²` -/
def P10964847072633384102.Spec : Prop :=
  ∀ n, P10964847072633384102.a n = (A350388 (n + 1) : ℚ)

end A350388

/-! ## A350388.P30715894436439637

`A071974(A000027(n+1))*A071974(n+1)`
-/

namespace A350388.P30715894436439637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071974 (A000027 (n + 1)).toNat * A071974 (n + 1)

end

end A350388.P30715894436439637

namespace A350388

/-- `A071974(A000027(n+1))*A071974(n+1)` -/
def P30715894436439637.Spec : Prop :=
  ∀ n, P30715894436439637.a n = A350388 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P30715894436439637.correct : P30715894436439637.Spec := by
  sequence_tactic Tactics.window7_closers_references [A350388] [A350388.P30715894436439637.a, A350388.P14803128031435634268.a] [A000027, A000027.P10331202704469894836.a, A071974, A071974.P11043228223224666832.f1, A071974.P11043228223224666832.a, A071975, A071975.P11664215044611898026.a, A003557, A003557.P6364735403900941810.a, A007913, A007913.P8131970495124731496.a, A336551, A336551.P8666843674191054020.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A350388

/-! ## A350388.P10456927578941543860

`A071974(A057521(n+1))*A071974(n+1)`
-/

namespace A350388.P10456927578941543860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071974 (A057521 (n + 1)).toNat * A071974 (n + 1)

end

end A350388.P10456927578941543860

namespace A350388

/-- `A071974(A057521(n+1))*A071974(n+1)` -/
def P10456927578941543860.Spec : Prop :=
  ∀ n, P10456927578941543860.a n = A350388 (n + 1)

end A350388

/-! ## A350388.P15507569662647301571

`A071974(n+1)^A020652(A005728(2*n))`
-/

namespace A350388.P15507569662647301571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071974 (n + 1) : ℚ) ^ (A020652 (A005728 (2 * n)).toNat : ℤ)

end

end A350388.P15507569662647301571

namespace A350388

/-- `A071974(n+1)^A020652(A005728(2*n))` -/
def P15507569662647301571.Spec : Prop :=
  ∀ n, P15507569662647301571.a n = (A350388 (n + 1) : ℚ)

end A350388

/-! ## A350388.P11631341369476466626

`A268385(A270419(A268385(n+1)))²`
-/

namespace A350388.P11631341369476466626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268385 (A270419 (A268385 (n + 1)).toNat).toNat ^ 2

end

end A350388.P11631341369476466626

namespace A350388

/-- `A268385(A270419(A268385(n+1)))²` -/
def P11631341369476466626.Spec : Prop :=
  ∀ n, P11631341369476466626.a n = A350388 (n + 1)

end A350388

/-! ## A350388.P14902662932888299520

`A071975(A003557(n+1)*A008833(n+1))`
-/

namespace A350388.P14902662932888299520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (A003557 (n + 1) * A008833 (n + 1)).toNat

end

end A350388.P14902662932888299520

namespace A350388

/-- `A071975(A003557(n+1)*A008833(n+1))` -/
def P14902662932888299520.Spec : Prop :=
  ∀ n, P14902662932888299520.a n = A350388 (n + 1)

end A350388

/-! ## A350388.P13227801827273483961

`A071974(A071974(n+1)^4)`
-/

namespace A350388.P13227801827273483961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071974 (A071974 (n + 1) ^ 4).toNat

end

end A350388.P13227801827273483961

namespace A350388

/-- `A071974(A071974(n+1)^4)` -/
def P13227801827273483961.Spec : Prop :=
  ∀ n, P13227801827273483961.a n = A350388 (n + 1)

end A350388

/-!
# A350389: a(n) is the largest unitary divisor of n that is an exponentially odd number (A268335).

The programs for A350389, the canonical program `A350389.P11774881852585828410` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350389 has offset 1).

The definition of A350389 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A350388, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A350389.P11774881852585828410

`(n+1)/A350388(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A350389

/-- `(n+1)/A350388(n+1)` -/
def P11774881852585828410.Spec : Prop :=
  ∀ n, P11774881852585828410.a n = (A350389 (n + 1) : ℚ)

end A350389

/-! ## A350389.P1415857509401942070

`(1+n)/A071974(1+n)²`
-/

namespace A350389.P1415857509401942070
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A071974 (1 + n) ^ 2 : ℚ)

end

end A350389.P1415857509401942070

namespace A350389

/-- `(1+n)/A071974(1+n)²` -/
def P1415857509401942070.Spec : Prop :=
  ∀ n, P1415857509401942070.a n = (A350389 (n + 1) : ℚ)

end A350389

/-! ## A350389.P11685214583350822925

`gcd(1+n, A071975(1+n)²)`
-/

namespace A350389.P11685214583350822925
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A071975 (1 + n) ^ 2)

end

end A350389.P11685214583350822925

namespace A350389

/-- `gcd(1+n, A071975(1+n)²)` -/
def P11685214583350822925.Spec : Prop :=
  ∀ n, (P11685214583350822925.a n : ℤ) = A350389 (n + 1)

end A350389

/-! ## A350389.P2893519500007961634

`∏{p}[n+1, lcm(n+1, #²)/(n+1)]*A368167(n+1)`
-/

namespace A350389.P2893519500007961634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f1 n), (Nat.lcm (n + 1) (p ^ 2) : ℚ) / (n + 1 : ℚ)) * (A368167 (n + 1) : ℚ)

end

end A350389.P2893519500007961634

namespace A350389

/-- `∏{p}[n+1, lcm(n+1, #²)/(n+1)]*A368167(n+1)` -/
def P2893519500007961634.Spec : Prop :=
  ∀ n, P2893519500007961634.a n = (A350389 (n + 1) : ℚ)

end A350389

/-! ## A350389.P17084075854419089513

`A102631(A071975(n+1))`
-/

namespace A350389.P17084075854419089513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102631 (A071975 (n + 1)).toNat

end

end A350389.P17084075854419089513

namespace A350389

/-- `A102631(A071975(n+1))` -/
def P17084075854419089513.Spec : Prop :=
  ∀ n, P17084075854419089513.a n = A350389 (n + 1)

end A350389

/-! ## A350389.P1056011892462433990

`gcd(A071975(n+1)², A002378(n))`
-/

namespace A350389.P1056011892462433990
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071975 (n + 1) ^ 2) (A002378 n)

end

end A350389.P1056011892462433990

namespace A350389

/-- `gcd(A071975(n+1)², A002378(n))` -/
def P1056011892462433990.Spec : Prop :=
  ∀ n, (P1056011892462433990.a n : ℤ) = A350389 (n + 1)

end A350389

/-! ## A350389.P11459172412751659630

`A055231(n+1)*A368167(n+1)`
-/

namespace A350389.P11459172412751659630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (n + 1) * A368167 (n + 1)

end

end A350389.P11459172412751659630

namespace A350389

/-- `A055231(n+1)*A368167(n+1)` -/
def P11459172412751659630.Spec : Prop :=
  ∀ n, P11459172412751659630.a n = A350389 (n + 1)

end A350389

/-! ## A350389.P3073651287287057556

`A399735(n+1)/A358347(n+1)`
-/

namespace A350389.P3073651287287057556
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A399735 (n + 1) : ℚ) / (A358347 (n + 1) : ℚ)

end

end A350389.P3073651287287057556

namespace A350389

/-- `A399735(n+1)/A358347(n+1)` -/
def P3073651287287057556.Spec : Prop :=
  ∀ n, P3073651287287057556.a n = (A350389 (n + 1) : ℚ)

end A350389

/-! ## A350389.P14836871186729639825

`lcm(A071975(n+1), A368167(n+1))`
-/

namespace A350389.P14836871186729639825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A071975 (n + 1)) (A368167 (n + 1))

end

end A350389.P14836871186729639825

namespace A350389

/-- `lcm(A071975(n+1), A368167(n+1))` -/
def P14836871186729639825.Spec : Prop :=
  ∀ n, (P14836871186729639825.a n : ℤ) = A350389 (n + 1)

end A350389

/-! ## A350389.P7823449004546508591

`A071975(n+1)²/A007913(n+1)`
-/

namespace A350389.P7823449004546508591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071975 (n + 1) ^ 2 : ℚ) / (A007913 (n + 1) : ℚ)

end

end A350389.P7823449004546508591

namespace A350389

/-- `A071975(n+1)²/A007913(n+1)` -/
def P7823449004546508591.Spec : Prop :=
  ∀ n, P7823449004546508591.a n = (A350389 (n + 1) : ℚ)

end A350389

/-! ## A350389.P14109830676582922632

`A071975(A062378(n+1))*A071975(n+1)`
-/

namespace A350389.P14109830676582922632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (A062378 (n + 1)).toNat * A071975 (n + 1)

end

end A350389.P14109830676582922632

namespace A350389

/-- `A071975(A062378(n+1))*A071975(n+1)` -/
def P14109830676582922632.Spec : Prop :=
  ∀ n, P14109830676582922632.a n = A350389 (n + 1)

end A350389

/-! ## A350389.P5585404795671423351

`A331737(n+1)/A331737(A071974(n+1))`
-/

namespace A350389.P5585404795671423351
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331737 (n + 1) : ℚ) / (A331737 (A071974 (n + 1)).toNat : ℚ)

end

end A350389.P5585404795671423351

namespace A350389

/-- `A331737(n+1)/A331737(A071974(n+1))` -/
def P5585404795671423351.Spec : Prop :=
  ∀ n, P5585404795671423351.a n = (A350389 (n + 1) : ℚ)

end A350389

/-! ## A350389.P2655933421732542492

`gcd(A000027(n+1), A000290(A071975(n+1)))`
-/

namespace A350389.P2655933421732542492
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A000290 (A071975 (n + 1)).toNat)

end

end A350389.P2655933421732542492

namespace A350389

/-- `gcd(A000027(n+1), A000290(A071975(n+1)))` -/
def P2655933421732542492.Spec : Prop :=
  ∀ n, (P2655933421732542492.a n : ℤ) = A350389 (n + 1)

end A350389

/-! ## A350389.P4745043237857063548

`A071975(n+1)²/A071975(A066990(n+1))`
-/

namespace A350389.P4745043237857063548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071975 (n + 1) ^ 2 : ℚ) / (A071975 (A066990 (n + 1)).toNat : ℚ)

end

end A350389.P4745043237857063548

namespace A350389

/-- `A071975(n+1)²/A071975(A066990(n+1))` -/
def P4745043237857063548.Spec : Prop :=
  ∀ n, P4745043237857063548.a n = (A350389 (n + 1) : ℚ)

end A350389

/-! ## A350389.P13056647555361731645

`A336551(A071975(n+1)²)+1`
-/

namespace A350389.P13056647555361731645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336551 (A071975 (n + 1) ^ 2).toNat + 1

end

end A350389.P13056647555361731645

namespace A350389

/-- `A336551(A071975(n+1)²)+1` -/
def P13056647555361731645.Spec : Prop :=
  ∀ n, P13056647555361731645.a n = A350389 (n + 1)

end A350389

/-! ## A350389.P7856113187496630038

`A071975((n+1)²/A066990(n+1))`
-/

namespace A350389.P7856113187496630038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (SequenceMachineLib.roundAway (((n + 1) ^ 2 : ℚ) / (A066990 (n + 1) : ℚ))).toNat

end

end A350389.P7856113187496630038

namespace A350389

/-- `A071975((n+1)²/A066990(n+1))` -/
def P7856113187496630038.Spec : Prop :=
  ∀ n, P7856113187496630038.a n = A350389 (n + 1)

end A350389

/-! ## A350389.P15627279472050546316

`A331738((n+1)*A331737(n+1))`
-/

namespace A350389.P15627279472050546316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331738 ((n + 1 : ℤ) * A331737 (n + 1)).toNat

end

end A350389.P15627279472050546316

namespace A350389

/-- `A331738((n+1)*A331737(n+1))` -/
def P15627279472050546316.Spec : Prop :=
  ∀ n, P15627279472050546316.a n = A350389 (n + 1)

end A350389

/-! ## A350389.P6605740545735634999

`sqrt(A383764((n+1)²))`
-/

namespace A350389.P6605740545735634999
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A383764 ((n + 1) ^ 2) : ℝ)

end

end A350389.P6605740545735634999

namespace A350389

/-- `sqrt(A383764((n+1)²))` -/
def P6605740545735634999.Spec : Prop :=
  ∀ n, P6605740545735634999.a n = (A350389 (n + 1) : ℝ)

end A350389

/-! ## A350389.P17822807041849225792

`A338782((n+1)²)/A338782(n+1)`
-/

namespace A350389.P17822807041849225792
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338782 ((n + 1) ^ 2) : ℚ) / (A338782 (n + 1) : ℚ)

end

end A350389.P17822807041849225792

namespace A350389

/-- `A338782((n+1)²)/A338782(n+1)` -/
def P17822807041849225792.Spec : Prop :=
  ∀ n, P17822807041849225792.a n = (A350389 (n + 1) : ℚ)

end A350389

/-!
# A350390: a(n) is the largest exponentially odd divisor of n.

The programs for A350390, the canonical program `A350390.P13215210150180200115` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350390 has offset 1).

The definition of A350390 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A350390.P13215210150180200115

`(n+1)/A336643(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A350390

/-- `(n+1)/A336643(n+1)` -/
def P13215210150180200115.Spec : Prop :=
  ∀ n, P13215210150180200115.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P9222360925454788235

`((1+n)/∏{p}[n+1, #^val(n+1, #²)])²/∏{p}[n+1, #]`
-/

namespace A350390.P9222360925454788235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ)) ^ 2 / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

end

end A350390.P9222360925454788235

namespace A350390

/-- `((1+n)/∏{p}[n+1, #^val(n+1, #²)])²/∏{p}[n+1, #]` -/
def P9222360925454788235.Spec : Prop :=
  ∀ n, P9222360925454788235.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P17204626870696815816

`gcd(n+1, A011262(n+1))`
-/

namespace A350390.P17204626870696815816
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A011262 (n + 1))

end

end A350390.P17204626870696815816

namespace A350390

/-- `gcd(n+1, A011262(n+1))` -/
def P17204626870696815816.Spec : Prop :=
  ∀ n, (P17204626870696815816.a n : ℤ) = A350390 (n + 1)

end A350390

/-! ## A350390.P11169534298368492615

`(n+1)²/A356191(n+1)`
-/

namespace A350390.P11169534298368492615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A356191 (n + 1) : ℚ)

end

end A350390.P11169534298368492615

namespace A350390

/-- `(n+1)²/A356191(n+1)` -/
def P11169534298368492615.Spec : Prop :=
  ∀ n, P11169534298368492615.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P15708735198091442918

`(n+1)/∏{p}[n+1, #]*A007913(n+1)`
-/

namespace A350390.P15708735198091442918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * (A007913 (n + 1) : ℚ)

end

end A350390.P15708735198091442918

namespace A350390

/-- `(n+1)/∏{p}[n+1, #]*A007913(n+1)` -/
def P15708735198091442918.Spec : Prop :=
  ∀ n, P15708735198091442918.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P5394442178762014851

`(n+1)/A007913((n+1)/∏{p}[n+1, #])`
-/

namespace A350390.P5394442178762014851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A007913 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat : ℚ)

end

end A350390.P5394442178762014851

namespace A350390

/-- `(n+1)/A007913((n+1)/∏{p}[n+1, #])` -/
def P5394442178762014851.Spec : Prop :=
  ∀ n, P5394442178762014851.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P7907999468173301055

`A102631(A019554(n+1))`
-/

namespace A350390.P7907999468173301055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102631 (A019554 (n + 1)).toNat

end

end A350390.P7907999468173301055

namespace A350390

/-- `A102631(A019554(n+1))` -/
def P7907999468173301055.Spec : Prop :=
  ∀ n, P7907999468173301055.a n = A350390 (n + 1)

end A350390

/-! ## A350390.P4149352941869615304

`Δ[A069891(n)]*A003557(n+1)`
-/

namespace A350390.P4149352941869615304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A003557 (n + 1)

end

end A350390.P4149352941869615304

namespace A350390

/-- `Δ[A069891(n)]*A003557(n+1)` -/
def P4149352941869615304.Spec : Prop :=
  ∀ n, P4149352941869615304.a n = A350390 (n + 1)

end A350390

/-! ## A350390.P92232769029634792

`A003557(n+1)*A007913(n+1)`
-/

namespace A350390.P92232769029634792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) * A007913 (n + 1)

end

end A350390.P92232769029634792

namespace A350390

/-- `A003557(n+1)*A007913(n+1)` -/
def P92232769029634792.Spec : Prop :=
  ∀ n, P92232769029634792.a n = A350390 (n + 1)

end A350390

/-! ## A350390.P7450814848331384965

`A019554(n+1)*A295657(n+1)`
-/

namespace A350390.P7450814848331384965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019554 (n + 1) * A295657 (n + 1)

end

end A350390.P7450814848331384965

namespace A350390

/-- `A019554(n+1)*A295657(n+1)` -/
def P7450814848331384965.Spec : Prop :=
  ∀ n, P7450814848331384965.a n = A350390 (n + 1)

end A350390

/-! ## A350390.P12674964359885635960

`A329376(n+1)*A390371(n+1)`
-/

namespace A350390.P12674964359885635960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329376 (n + 1) * A390371 (n + 1)

end

end A350390.P12674964359885635960

namespace A350390

/-- `A329376(n+1)*A390371(n+1)` -/
def P12674964359885635960.Spec : Prop :=
  ∀ n, P12674964359885635960.a n = A350390 (n + 1)

end A350390

/-! ## A350390.P2559575717215818494

`A011262(n+1)/A007913(n+1)`
-/

namespace A350390.P2559575717215818494
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011262 (n + 1) : ℚ) / (A007913 (n + 1) : ℚ)

end

end A350390.P2559575717215818494

namespace A350390

/-- `A011262(n+1)/A007913(n+1)` -/
def P2559575717215818494.Spec : Prop :=
  ∀ n, P2559575717215818494.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P5959808642136601336

`A053143(n+1)/A007947(n+1)`
-/

namespace A350390.P5959808642136601336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053143 (n + 1) : ℚ) / (A007947 (n + 1) : ℚ)

end

end A350390.P5959808642136601336

namespace A350390

/-- `A053143(n+1)/A007947(n+1)` -/
def P5959808642136601336.Spec : Prop :=
  ∀ n, P5959808642136601336.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P8683556461737745385

`(n+1)/A000188(A066990(n+1))`
-/

namespace A350390.P8683556461737745385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A000188 (A066990 (n + 1)).toNat : ℚ)

end

end A350390.P8683556461737745385

namespace A350390

/-- `(n+1)/A000188(A066990(n+1))` -/
def P8683556461737745385.Spec : Prop :=
  ∀ n, P8683556461737745385.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P6873128801692232598

`(n+1)/A007947(A071974(n+1))`
-/

namespace A350390.P6873128801692232598
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A007947 (A071974 (n + 1)).toNat : ℚ)

end

end A350390.P6873128801692232598

namespace A350390

/-- `(n+1)/A007947(A071974(n+1))` -/
def P6873128801692232598.Spec : Prop :=
  ∀ n, P6873128801692232598.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P12586745846543411408

`A102631(n+1)/A008833(n+1)`
-/

namespace A350390.P12586745846543411408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102631 (n + 1) : ℚ) / (A008833 (n + 1) : ℚ)

end

end A350390.P12586745846543411408

namespace A350390

/-- `A102631(n+1)/A008833(n+1)` -/
def P12586745846543411408.Spec : Prop :=
  ∀ n, P12586745846543411408.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P6587316220871349525

`A064549(n+1)/A066990(n+1)`
-/

namespace A350390.P6587316220871349525
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064549 (n + 1) : ℚ) / (A066990 (n + 1) : ℚ)

end

end A350390.P6587316220871349525

namespace A350390

/-- `A064549(n+1)/A066990(n+1)` -/
def P6587316220871349525.Spec : Prop :=
  ∀ n, P6587316220871349525.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P6096588778930338647

`(n+1)/A071773(A350388(n+1))`
-/

namespace A350390.P6096588778930338647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A071773 (A350388 (n + 1)).toNat : ℚ)

end

end A350390.P6096588778930338647

namespace A350390

/-- `(n+1)/A071773(A350388(n+1))` -/
def P6096588778930338647.Spec : Prop :=
  ∀ n, P6096588778930338647.a n = (A350390 (n + 1) : ℚ)

end A350390

/-! ## A350390.P2898158104181943009

`A102631(n+1)%A254732(n+1)`
-/

namespace A350390.P2898158104181943009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102631 (n + 1)) (A254732 (n + 1))

end

end A350390.P2898158104181943009

namespace A350390

/-- `A102631(n+1)%A254732(n+1)` -/
def P2898158104181943009.Spec : Prop :=
  ∀ n, P2898158104181943009.a n = A350390 (n + 1)

end A350390

/-! ## A350390.P7926498018489207529

`lcm(A015052(n+1), A368170(n+1))`
-/

namespace A350390.P7926498018489207529
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A015052 (n + 1)) (A368170 (n + 1))

end

end A350390.P7926498018489207529

namespace A350390

/-- `lcm(A015052(n+1), A368170(n+1))` -/
def P7926498018489207529.Spec : Prop :=
  ∀ n, (P7926498018489207529.a n : ℤ) = A350390 (n + 1)

end A350390

/-!
# A350392: Lexicographically earliest infinite sequence of distinct primes such that, for n > 0, 2n | (a(n+1) - a(n)) and, for n > 0, b(n+1) > b(n) where b(n) = (a(n+1) - a(n)) / 2n.

The programs for A350392, there is no canonical definition to state claims against.
-/

/-! ## A350392.P6851618284268108491

`A167773(A090036(n+1))`
-/

namespace A350392.P6851618284268108491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167773 (A090036 (n + 1)).toNat

end

end A350392.P6851618284268108491

/-! ## A350392.P4233343469734829271

`A223036(A062493(n+1))`
-/

namespace A350392.P4233343469734829271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223036 (A062493 (n + 1)).toNat

end

end A350392.P4233343469734829271

/-! ## A350392.P10411487795262390389

`A299956(A299956(n+1)+A026811(2*(n+1)))`
-/

namespace A350392.P10411487795262390389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299956 (A299956 (n + 1) + A026811 (2 * (n + 1))).toNat

end

end A350392.P10411487795262390389

/-!
# A350393: Smallest degree of x with the largest coefficient in Product_{k=1..n} (1 + x^k).

The programs for A350393, the canonical program `A350393.P17695553635777809167` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350393 has offset 0).

The definition of A350393 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2299 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350393.P17695553635777809167

`ceil((∑[n]-A070937(n))/2)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A350393

/-- `ceil((∑[n]-A070937(n))/2)` -/
def P17695553635777809167.Spec : Prop :=
  ∀ n, P17695553635777809167.a n = A350393 n

theorem P17695553635777809167.correct : P17695553635777809167.Spec := by
  intro n
  simp only [A350393]

end A350393

/-! ## A350393.P5368021356598539842

`(A000124(n)-A070937(n))/2`
-/

namespace A350393.P5368021356598539842
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000124 n - A070937 n : ℚ) / 2

end

end A350393.P5368021356598539842

namespace A350393

/-- `(A000124(n)-A070937(n))/2` -/
def P5368021356598539842.Spec : Prop :=
  ∀ n, P5368021356598539842.a n = (A350393 n : ℚ)

end A350393

/-! ## A350393.P5917671332453520334

`(∑[val(A000040(n+1), 2)+n]-A070937(n))/2`
-/

namespace A350393.P5917671332453520334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000040 (n + 1)).toNat 2 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A070937 n : ℚ) / 2

end

end A350393.P5917671332453520334

namespace A350393

/-- `(∑[val(A000040(n+1), 2)+n]-A070937(n))/2` -/
def P5917671332453520334.Spec : Prop :=
  ∀ n, P5917671332453520334.a n = (A350393 n : ℚ)

end A350393

/-! ## A350393.P1009779733441099610

`∑[n]-A350394(n)`
-/

namespace A350393.P1009779733441099610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A350394 n

end

end A350393.P1009779733441099610

namespace A350393

/-- `∑[n]-A350394(n)` -/
def P1009779733441099610.Spec : Prop :=
  ∀ n, P1009779733441099610.a n = A350393 n

/-- Found by the tactic `unfold_references`. -/
theorem P1009779733441099610.correct : P1009779733441099610.Spec := by
  sequence_tactic Tactics.unfold_references [A350393] [A350393.P1009779733441099610.f1, A350393.P1009779733441099610.a, A350393.P17695553635777809167.f1, A350393.P17695553635777809167.a] [A070937, A070937.P1535333945602361575.a, A350394, A350394.P2277863555737792551.f1, A350394.P2277863555737792551.a] {features := []}

end A350393

/-! ## A350393.P9612923954641125011

`A000124(n)-(A350394(n)+1)`
-/

namespace A350393.P9612923954641125011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - (A350394 n + 1)

end

end A350393.P9612923954641125011

namespace A350393

/-- `A000124(n)-(A350394(n)+1)` -/
def P9612923954641125011.Spec : Prop :=
  ∀ n, P9612923954641125011.a n = A350393 n

end A350393

/-! ## A350393.P11497506799881626029

`A011848(n+1)+A054925(n+1)-A350394(n)`
-/

namespace A350393.P11497506799881626029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011848 (n + 1) + (A054925 (n + 1) - A350394 n)

end

end A350393.P11497506799881626029

namespace A350393

/-- `A011848(n+1)+A054925(n+1)-A350394(n)` -/
def P11497506799881626029.Spec : Prop :=
  ∀ n, P11497506799881626029.a n = A350393 n

end A350393

/-! ## A350393.P8399108171579238093

`∑[n]-A004526(A070937(n)+∑[n])`
-/

namespace A350393.P8399108171579238093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A004526 (A070937 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)).toNat

end

end A350393.P8399108171579238093

namespace A350393

/-- `∑[n]-A004526(A070937(n)+∑[n])` -/
def P8399108171579238093.Spec : Prop :=
  ∀ n, P8399108171579238093.a n = A350393 n

end A350393

/-! ## A350393.P7425256069366098923

`(∑[n]+1)%A008619(A070937(n)+∑[n])`
-/

namespace A350393.P7425256069366098923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) (A008619 (A070937 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)).toNat)

end

end A350393.P7425256069366098923

namespace A350393

/-- `(∑[n]+1)%A008619(A070937(n)+∑[n])` -/
def P7425256069366098923.Spec : Prop :=
  ∀ n, P7425256069366098923.a n = A350393 n

end A350393

/-! ## A350393.P3480543865151983212

`A001281(A000124(n)-A070937(n))`
-/

namespace A350393.P3480543865151983212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A000124 n - A070937 n).toNat

end

end A350393.P3480543865151983212

namespace A350393

/-- `A001281(A000124(n)-A070937(n))` -/
def P3480543865151983212.Spec : Prop :=
  ∀ n, P3480543865151983212.a n = A350393 n

end A350393

/-!
# A350394: Largest degree of x with the largest coefficient in Product_{k=1..n} (1 + x^k).

The programs for A350394, the canonical program `A350394.P2277863555737792551` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350394 has offset 0).

The definition of A350394 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2080 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350394.P2277863555737792551

`∑[n]-A350393(n)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A350394

/-- `∑[n]-A350393(n)` -/
def P2277863555737792551.Spec : Prop :=
  ∀ n, P2277863555737792551.a n = A350394 n

theorem P2277863555737792551.correct : P2277863555737792551.Spec := by
  intro n
  simp only [A350394]

end A350394

/-! ## A350394.P15859760422001972274

`floor((A070937(n)+∑[n])/2)`
-/

namespace A350394.P15859760422001972274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A070937 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℚ) / 2⌋

end

end A350394.P15859760422001972274

namespace A350394

/-- `floor((A070937(n)+∑[n])/2)` -/
def P15859760422001972274.Spec : Prop :=
  ∀ n, P15859760422001972274.a n = A350394 n

end A350394

/-! ## A350394.P15733555724963050830

`A000124(n)-(A350393(n)+1)`
-/

namespace A350394.P15733555724963050830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 n - (A350393 n + 1)

end

end A350394.P15733555724963050830

namespace A350394

/-- `A000124(n)-(A350393(n)+1)` -/
def P15733555724963050830.Spec : Prop :=
  ∀ n, P15733555724963050830.a n = A350394 n

end A350394

/-! ## A350394.P7607937251494443511

`A000096(n)-(A350393(n)+n)`
-/

namespace A350394.P7607937251494443511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000096 n - (A350393 n + (n : ℤ))

end

end A350394.P7607937251494443511

namespace A350394

/-- `A000096(n)-(A350393(n)+n)` -/
def P7607937251494443511.Spec : Prop :=
  ∀ n, P7607937251494443511.a n = A350394 n

end A350394

/-! ## A350394.P17755458625841603794

`A004526(A070937(n)+∑[n])`
-/

namespace A350394.P17755458625841603794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A070937 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A350394.P17755458625841603794

namespace A350394

/-- `A004526(A070937(n)+∑[n])` -/
def P17755458625841603794.Spec : Prop :=
  ∀ n, P17755458625841603794.a n = A350394 n

end A350394

/-! ## A350394.P5951963379615621338

`A057979(A070937(n)+∑[n])`
-/

namespace A350394.P5951963379615621338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (A070937 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A350394.P5951963379615621338

namespace A350394

/-- `A057979(A070937(n)+∑[n])` -/
def P5951963379615621338.Spec : Prop :=
  ∀ n, P5951963379615621338.a n = A350394 n

end A350394

/-! ## A350394.P17700610264677776184

`A123108(A070937(n)+∑[n])`
-/

namespace A350394.P17700610264677776184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A070937 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A350394.P17700610264677776184

namespace A350394

/-- `A123108(A070937(n)+∑[n])` -/
def P17700610264677776184.Spec : Prop :=
  ∀ n, P17700610264677776184.a n = A350394 n

end A350394

/-! ## A350394.P2891123399487229696

`A008619(A070937(n)+∑[n])-1`
-/

namespace A350394.P2891123399487229696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A070937 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat - 1

end

end A350394.P2891123399487229696

namespace A350394

/-- `A008619(A070937(n)+∑[n])-1` -/
def P2891123399487229696.Spec : Prop :=
  ∀ n, P2891123399487229696.a n = A350394 n

end A350394

/-!
# A350395: Numbers m such that a term with the largest coefficient in Product_{k=1..m} (1 + x^k) is unique.

The programs for A350395, the canonical program `A350395.P12544368965001428554` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350395 has offset 1).

The definition of A350395 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1155 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350395.P14433932254840304090

`comp[xor(a(n-1), n)]` with `a(0)=4, a(1)=7`
-/

namespace A350395.P14433932254840304090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 7] fun n f1 =>
  Nat.xor (f1 (n - 1)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A350395.P14433932254840304090

namespace A350395

/-- `comp[xor(a(n-1), n)]` -/
def P14433932254840304090.Spec : Prop :=
  ∀ n, (P14433932254840304090.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P12544368965001428554

`a(n-2)+4` with `a(0)=0, a(1)=3, a(2)=8, a(3)=11`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A350395

/-- `a(n-2)+4` -/
def P12544368965001428554.Spec : Prop :=
  ∀ n, (P12544368965001428554.a n : ℤ) = A350395 (n + 1)

theorem P12544368965001428554.correct : P12544368965001428554.Spec := by
  intro n
  simp only [A350395, Nat.add_sub_cancel]

end A350395

/-! ## A350395.P6562762791958077725

`∑[gcd(3, a(n-2))]` with `a(0)=0, a(1)=3, a(2)=5`
-/

namespace A350395.P6562762791958077725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 5] fun n f1 =>
  Nat.gcd 3 (f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350395.P6562762791958077725

namespace A350395

/-- `∑[gcd(3, a(n-2))]` -/
def P6562762791958077725.Spec : Prop :=
  ∀ n, (P6562762791958077725.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P7637792133826278036

`∑[a(n-2)%4]` with `a(0)=0, a(1)=3, a(2)=5`
-/

namespace A350395.P7637792133826278036
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 5] fun n f1 =>
  f1 (n - 2) % 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350395.P7637792133826278036

namespace A350395

/-- `∑[a(n-2)%4]` -/
def P7637792133826278036.Spec : Prop :=
  ∀ n, (P7637792133826278036.a n : ℤ) = A350395 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7637792133826278036.correct : P7637792133826278036.Spec := by
  sequence_tactic Tactics.keepers_merged [A350395] [A350395.P7637792133826278036.f1, A350395.P7637792133826278036.a, A350395.P12544368965001428554.a] []

end A350395

/-! ## A350395.P6673750005357414078

`∑[and(3, a(n-2))]` with `a(0)=0, a(1)=3, a(2)=5`
-/

namespace A350395.P6673750005357414078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 5] fun n f1 =>
  Nat.land 3 (f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350395.P6673750005357414078

namespace A350395

/-- `∑[and(3, a(n-2))]` -/
def P6673750005357414078.Spec : Prop :=
  ∀ n, (P6673750005357414078.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P11039082367896668765

`∑[4-a(n-1)]` with `a(0)=0, a(1)=3, a(2)=5, a(3)=3`
-/

namespace A350395.P11039082367896668765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 5, 3] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A350395.P11039082367896668765

namespace A350395

/-- `∑[4-a(n-1)]` -/
def P11039082367896668765.Spec : Prop :=
  ∀ n, P11039082367896668765.a n = A350395 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11039082367896668765.correct : P11039082367896668765.Spec := by
  sequence_tactic Tactics.keepers_merged [A350395] [A350395.P11039082367896668765.f1, A350395.P11039082367896668765.a, A350395.P12544368965001428554.a] []

end A350395

/-! ## A350395.P16019500797789327198

`ogf((3x+5x^2-4x^4)/(1-x-x^2+x^3))`
-/

namespace A350395.P16019500797789327198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 5, 0, -4] [1, -1, -1, 1] n

end

end A350395.P16019500797789327198

namespace A350395

/-- `ogf((3x+5x^2-4x^4)/(1-x-x^2+x^3))` -/
def P16019500797789327198.Spec : Prop :=
  ∀ n, P16019500797789327198.a n = A350395 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16019500797789327198.correct : P16019500797789327198.Spec := by
  sequence_tactic Tactics.generating_function [A350395] [A350395.P16019500797789327198.a, A350395.P12544368965001428554.a] [] {numerator := [0, 3, 5, 0, -4], denominator := [1, -1, -1, 1], expansion := "program", seeds := 4, shifts := [2], features := []}

end A350395

/-! ## A350395.P12755517223964168797

`(n²-2)%4+2*(n+1)`
-/

namespace A350395.P12755517223964168797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n ^ 2 : ℤ) - 2) 4 + (2 * (n + 1) : ℤ)

end

end A350395.P12755517223964168797

namespace A350395

/-- `(n²-2)%4+2*(n+1)` -/
def P12755517223964168797.Spec : Prop :=
  ∀ n, P12755517223964168797.a n = A350395 (n + 1)

end A350395

/-! ## A350395.P8051536339325350108

`(∑[and(3, Δ[n²])]+3)%(n+1)²`
-/

namespace A350395.P8051536339325350108
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j + 3) ((n + 1) ^ 2 : ℤ)

end

end A350395.P8051536339325350108

namespace A350395

/-- `(∑[and(3, Δ[n²])]+3)%(n+1)²` -/
def P8051536339325350108.Spec : Prop :=
  ∀ n, P8051536339325350108.a n = A350395 (n + 1)

end A350395

/-! ## A350395.P5828994551204952534

`3*n+2-abs(and(1, n)+2-n)`
-/

namespace A350395.P5828994551204952534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 2 : ℤ) - |(Nat.land 1 n + 2 : ℤ) - (n : ℤ)|

end

end A350395.P5828994551204952534

namespace A350395

/-- `3*n+2-abs(and(1, n)+2-n)` -/
def P5828994551204952534.Spec : Prop :=
  ∀ n, P5828994551204952534.a n = A350395 (n + 1)

end A350395

/-! ## A350395.P3208303029503552344

`A082108(n)%A273405(n)`
-/

namespace A350395.P3208303029503552344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A082108 n) (A273405 n)

end

end A350395.P3208303029503552344

namespace A350395

/-- `A082108(n)%A273405(n)` -/
def P3208303029503552344.Spec : Prop :=
  ∀ n, P3208303029503552344.a n = A350395 (n + 1)

end A350395

/-! ## A350395.P9849238254196407963

`eq[A060576(n), A070937(n)]`
-/

namespace A350395.P9849238254196407963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070937 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350395.P9849238254196407963

namespace A350395

/-- `eq[A060576(n), A070937(n)]` -/
def P9849238254196407963.Spec : Prop :=
  ∀ n, (P9849238254196407963.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P15120775863122339141

`eq[A070937(n), A105234(n)]`
-/

namespace A350395.P15120775863122339141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070937 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105234 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350395.P15120775863122339141

namespace A350395

/-- `eq[A070937(n), A105234(n)]` -/
def P15120775863122339141.Spec : Prop :=
  ∀ n, (P15120775863122339141.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P14106578571346933105

`eq[A070937(n), A141134(n)]`
-/

namespace A350395.P14106578571346933105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070937 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141134 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350395.P14106578571346933105

namespace A350395

/-- `eq[A070937(n), A141134(n)]` -/
def P14106578571346933105.Spec : Prop :=
  ∀ n, (P14106578571346933105.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P16478838123904493722

`eq[A070937(n), A179184(n)]`
-/

namespace A350395.P16478838123904493722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070937 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179184 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350395.P16478838123904493722

namespace A350395

/-- `eq[A070937(n), A179184(n)]` -/
def P16478838123904493722.Spec : Prop :=
  ∀ n, (P16478838123904493722.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P5174850750391278819

`eq[A070937(n), A263243(n)]`
-/

namespace A350395.P5174850750391278819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070937 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263243 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350395.P5174850750391278819

namespace A350395

/-- `eq[A070937(n), A263243(n)]` -/
def P5174850750391278819.Spec : Prop :=
  ∀ n, (P5174850750391278819.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P18230865018479784086

`eq[A070937(n), A267621(n)]`
-/

namespace A350395.P18230865018479784086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070937 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267621 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350395.P18230865018479784086

namespace A350395

/-- `eq[A070937(n), A267621(n)]` -/
def P18230865018479784086.Spec : Prop :=
  ∀ n, (P18230865018479784086.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P2823041070848433161

`eq[A070937(n), A267922(n)]`
-/

namespace A350395.P2823041070848433161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070937 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267922 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350395.P2823041070848433161

namespace A350395

/-- `eq[A070937(n), A267922(n)]` -/
def P2823041070848433161.Spec : Prop :=
  ∀ n, (P2823041070848433161.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P13703141005147718606

`eq[A070937(n), A267927(n)]`
-/

namespace A350395.P13703141005147718606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070937 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267927 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350395.P13703141005147718606

namespace A350395

/-- `eq[A070937(n), A267927(n)]` -/
def P13703141005147718606.Spec : Prop :=
  ∀ n, (P13703141005147718606.a n : ℤ) = A350395 (n + 1)

end A350395

/-! ## A350395.P5565954279339233766

`eq[A070937(n), A267936(n)]`
-/

namespace A350395.P5565954279339233766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070937 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267936 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350395.P5565954279339233766

namespace A350395

/-- `eq[A070937(n), A267936(n)]` -/
def P5565954279339233766.Spec : Prop :=
  ∀ n, (P5565954279339233766.a n : ℤ) = A350395 (n + 1)

end A350395

/-!
# A350396: Numbers m such that there are two or more terms with the largest coefficient in Product_{k=1..m} (1 + x^k).

The programs for A350396, the canonical program `A350396.P5487914748963856868` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A350396 has offset 1).

The definition of A350396 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1104 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A350396.P5487914748963856868

`comp[xor(5, comp[or(2, n)]+5)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A350396

/-- `comp[xor(5, comp[or(2, n)]+5)]` -/
def P5487914748963856868.Spec : Prop :=
  ∀ n, (P5487914748963856868.a n : ℤ) = A350396 (n + 1)

theorem P5487914748963856868.correct : P5487914748963856868.Spec := by
  intro n
  simp only [A350396, Nat.add_sub_cancel]

end A350396

/-! ## A350396.P14912454576416462136

`comp[∑[gcd(3, a(n-2))]]` with `a(0)=0, a(1)=3, a(2)=5`
-/

namespace A350396.P14912454576416462136
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 5] fun n f2 =>
  Nat.gcd 3 (f2 (n - 2))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A350396.P14912454576416462136

namespace A350396

/-- `comp[∑[gcd(3, a(n-2))]]` -/
def P14912454576416462136.Spec : Prop :=
  ∀ n, (P14912454576416462136.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P10682893996108888428

`comp[∑[a(n-2)%4]]` with `a(0)=0, a(1)=3, a(2)=5`
-/

namespace A350396.P10682893996108888428
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 5] fun n f2 =>
  f2 (n - 2) % 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A350396.P10682893996108888428

namespace A350396

/-- `comp[∑[a(n-2)%4]]` -/
def P10682893996108888428.Spec : Prop :=
  ∀ n, (P10682893996108888428.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P7794989218437460663

`comp[∑[and(3, a(n-2))]]` with `a(0)=0, a(1)=3, a(2)=5`
-/

namespace A350396.P7794989218437460663
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 5] fun n f2 =>
  Nat.land 3 (f2 (n - 2))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A350396.P7794989218437460663

namespace A350396

/-- `comp[∑[and(3, a(n-2))]]` -/
def P7794989218437460663.Spec : Prop :=
  ∀ n, (P7794989218437460663.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P6436179247021360622

`comp[xor(4, record[xor(2, n+1)+1])]`
-/

namespace A350396.P6436179247021360622
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (n + 1) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 4 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A350396.P6436179247021360622

namespace A350396

/-- `comp[xor(4, record[xor(2, n+1)+1])]` -/
def P6436179247021360622.Spec : Prop :=
  ∀ n, (P6436179247021360622.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P11864140330507254344

`comp[a(n-2)+4]` with `a(0)=0, a(1)=0, a(2)=3, a(3)=8, a(4)=11`
-/

namespace A350396.P11864140330507254344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 3, 8, 11] fun n f1 =>
  f1 (n - 2) + 4

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A350396.P11864140330507254344

namespace A350396

/-- `comp[a(n-2)+4]` -/
def P11864140330507254344.Spec : Prop :=
  ∀ n, (P11864140330507254344.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P10539288552930225724

`comp[∑[ceil(a(n-2))]]` with `a(0)=0, a(1)=3, a(2)=5, a(3)=3, a(4)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A350396.P10539288552930225724
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 5, 3, 1] fun n f2 =>
  f2 (n - 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A350396.P10539288552930225724

namespace A350396

/-- `comp[∑[ceil(a(n-2))]]` -/
def P10539288552930225724.Spec : Prop :=
  ∀ n, (P10539288552930225724.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P17430223151976531696

`comp[xor(4, 2*(n+2))+n%2]`
-/

namespace A350396.P17430223151976531696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 4 (2 * (n + 2)) + n % 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A350396.P17430223151976531696

namespace A350396

/-- `comp[xor(4, 2*(n+2))+n%2]` -/
def P17430223151976531696.Spec : Prop :=
  ∀ n, (P17430223151976531696.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P14402596939439076979

`comp[comp[or(2, n)-1]%(n²-5)]`
-/

namespace A350396.P14402596939439076979
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 2 n : ℤ) - 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) ((n ^ 2 : ℤ) - 5)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A350396.P14402596939439076979

namespace A350396

/-- `comp[comp[or(2, n)-1]%(n²-5)]` -/
def P14402596939439076979.Spec : Prop :=
  ∀ n, (P14402596939439076979.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P12134004728944748812

`comp[A350395(n+1)]`
-/

namespace A350396.P12134004728944748812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350395 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A350396.P12134004728944748812

namespace A350396

/-- `comp[A350395(n+1)]` -/
def P12134004728944748812.Spec : Prop :=
  ∀ n, (P12134004728944748812.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P4859636084330563551

`eq[0, A182056(n+1)]`
-/

namespace A350396.P4859636084330563551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182056 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A350396.P4859636084330563551

namespace A350396

/-- `eq[0, A182056(n+1)]` -/
def P4859636084330563551.Spec : Prop :=
  ∀ n, (P4859636084330563551.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P9174543405789238462

`eq[A064873(n), A137677(n)]`
-/

namespace A350396.P9174543405789238462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064873 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137677 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350396.P9174543405789238462

namespace A350396

/-- `eq[A064873(n), A137677(n)]` -/
def P9174543405789238462.Spec : Prop :=
  ∀ n, (P9174543405789238462.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P5497861063208963575

`eq[A072401(n), A137677(n)]`
-/

namespace A350396.P5497861063208963575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072401 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137677 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350396.P5497861063208963575

namespace A350396

/-- `eq[A072401(n), A137677(n)]` -/
def P5497861063208963575.Spec : Prop :=
  ∀ n, (P5497861063208963575.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P5068089692329473168

`eq[A137677(n), A185017(n)]`
-/

namespace A350396.P5068089692329473168
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137677 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185017 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350396.P5068089692329473168

namespace A350396

/-- `eq[A137677(n), A185017(n)]` -/
def P5068089692329473168.Spec : Prop :=
  ∀ n, (P5068089692329473168.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P1221571171514646536

`eq[A104488(n+1), A137677(n)]`
-/

namespace A350396.P1221571171514646536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104488 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137677 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350396.P1221571171514646536

namespace A350396

/-- `eq[A104488(n+1), A137677(n)]` -/
def P1221571171514646536.Spec : Prop :=
  ∀ n, (P1221571171514646536.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P18103578935732087996

`eq[A137677(n), A244413(n+1)]`
-/

namespace A350396.P18103578935732087996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137677 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244413 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A350396.P18103578935732087996

namespace A350396

/-- `eq[A137677(n), A244413(n+1)]` -/
def P18103578935732087996.Spec : Prop :=
  ∀ n, (P18103578935732087996.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P1015346038998696248

`∪[A004119(n), A042963(n+1)]`
-/

namespace A350396.P1015346038998696248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004119 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042963 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A350396.P1015346038998696248

namespace A350396

/-- `∪[A004119(n), A042963(n+1)]` -/
def P1015346038998696248.Spec : Prop :=
  ∀ n, (P1015346038998696248.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P11438406711884653991

`∪[A042963(n+1), A085489(n)]`
-/

namespace A350396.P11438406711884653991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085489 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A350396.P11438406711884653991

namespace A350396

/-- `∪[A042963(n+1), A085489(n)]` -/
def P11438406711884653991.Spec : Prop :=
  ∀ n, (P11438406711884653991.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P16370077086765111178

`∪[A042963(n+1), A181565(n)]`
-/

namespace A350396.P16370077086765111178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181565 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A350396.P16370077086765111178

namespace A350396

/-- `∪[A042963(n+1), A181565(n)]` -/
def P16370077086765111178.Spec : Prop :=
  ∀ n, (P16370077086765111178.a n : ℤ) = A350396 (n + 1)

end A350396

/-! ## A350396.P10128540234452859243

`∪[A042963(n+1), A291481(n)]`
-/

namespace A350396.P10128540234452859243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042963 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291481 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A350396.P10128540234452859243

namespace A350396

/-- `∪[A042963(n+1), A291481(n)]` -/
def P10128540234452859243.Spec : Prop :=
  ∀ n, (P10128540234452859243.a n : ℤ) = A350396 (n + 1)

end A350396

/-!
# A350398: Numbers k such that for all pairs of primes p,q with p+q = 2*k, p*q mod 2*k is prime.

The programs for A350398, there is no canonical definition to state claims against.
-/

/-! ## A350398.P16776547366899750605

`eq[A045917(n+1), A350399(n+1)]+1`
-/

namespace A350398.P16776547366899750605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350399 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A350398.P16776547366899750605

