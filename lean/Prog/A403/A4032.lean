import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C007
import Seq.B000.C011
import Seq.B000.C015
import Seq.B000.C020
import Seq.B000.C034
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
import Seq.B007.C001
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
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
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A403211: Number of integers k with 1 <= k <= 2*n-1 and k*(k-1) mod n = 0.

The programs for A403211, the canonical program `A403211.P8866426801972769973` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403211 has offset 1).

The definition of A403211 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403211.P8866426801972769973

`2*A034444(n+1)-1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A403211

/-- `2*A034444(n+1)-1` -/
def P8866426801972769973.Spec : Prop :=
  ∀ n, P8866426801972769973.a n = A403211 (n + 1)

theorem P8866426801972769973.correct : P8866426801972769973.Spec := by
  intro n
  simp only [A403211, Nat.add_sub_cancel]

end A403211

/-! ## A403211.P7886784409738902321

`2^(1+A001221(n+1))-1`
-/

namespace A403211.P7886784409738902321
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (1 + A001221 (n + 1) : ℤ) - 1

end

end A403211.P7886784409738902321

namespace A403211

/-- `2^(1+A001221(n+1))-1` -/
def P7886784409738902321.Spec : Prop :=
  ∀ n, P7886784409738902321.a n = (A403211 (n + 1) : ℚ)

end A403211

/-! ## A403211.P3715401404607165337

`∑{d}[A034444(n+1), #]`
-/

namespace A403211.P3715401404607165337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A403211.P3715401404607165337

namespace A403211

/-- `∑{d}[A034444(n+1), #]` -/
def P3715401404607165337.Spec : Prop :=
  ∀ n, (P3715401404607165337.a n : ℤ) = A403211 (n + 1)

end A403211

/-! ## A403211.P14844131657267963645

`∑{d}[A158522(n+1), #]`
-/

namespace A403211.P14844131657267963645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158522 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A403211.P14844131657267963645

namespace A403211

/-- `∑{d}[A158522(n+1), #]` -/
def P14844131657267963645.Spec : Prop :=
  ∀ n, (P14844131657267963645.a n : ℤ) = A403211 (n + 1)

end A403211

/-! ## A403211.P17624990009127149853

`A062069(∏{p}[n+1, #])`
-/

namespace A403211.P17624990009127149853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062069 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A403211.P17624990009127149853

namespace A403211

/-- `A062069(∏{p}[n+1, #])` -/
def P17624990009127149853.Spec : Prop :=
  ∀ n, P17624990009127149853.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P2893220120152420951

`A114003(∏{p}[n+1, #])`
-/

namespace A403211.P2893220120152420951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114003 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A403211.P2893220120152420951

namespace A403211

/-- `A114003(∏{p}[n+1, #])` -/
def P2893220120152420951.Spec : Prop :=
  ∀ n, P2893220120152420951.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P10239781858756492379

`2*A309307(n+1)+1`
-/

namespace A403211.P10239781858756492379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A309307 (n + 1) + 1

end

end A403211.P10239781858756492379

namespace A403211

/-- `2*A309307(n+1)+1` -/
def P10239781858756492379.Spec : Prop :=
  ∀ n, P10239781858756492379.a n = A403211 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10239781858756492379.correct : P10239781858756492379.Spec := by
  sequence_tactic Tactics.unfold_references [A403211] [A403211.P10239781858756492379.a, A403211.P8866426801972769973.a] [A034444, A034444.P6574915864346323298.a, A309307, A309307.P44992058381034953.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a] {features := ["zpow"]}

end A403211

/-! ## A403211.P8208108580185410400

`2^A083399(n+1)-1`
-/

namespace A403211.P8208108580185410400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A083399 (n + 1) : ℤ) - 1

end

end A403211.P8208108580185410400

namespace A403211

/-- `2^A083399(n+1)-1` -/
def P8208108580185410400.Spec : Prop :=
  ∀ n, P8208108580185410400.a n = (A403211 (n + 1) : ℚ)

end A403211

/-! ## A403211.P16793628387690044922

`A000203(A034444(n+1))`
-/

namespace A403211.P16793628387690044922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A034444 (n + 1)).toNat

end

end A403211.P16793628387690044922

namespace A403211

/-- `A000203(A034444(n+1))` -/
def P16793628387690044922.Spec : Prop :=
  ∀ n, P16793628387690044922.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P15244675536250355905

`A003967(A074816(n+1))`
-/

namespace A403211.P15244675536250355905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003967 (A074816 (n + 1)).toNat

end

end A403211.P15244675536250355905

namespace A403211

/-- `A003967(A074816(n+1))` -/
def P15244675536250355905.Spec : Prop :=
  ∀ n, P15244675536250355905.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P6923692382592915862

`A083262(A082476(n+1))`
-/

namespace A403211.P6923692382592915862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083262 (A082476 (n + 1)).toNat

end

end A403211.P6923692382592915862

namespace A403211

/-- `A083262(A082476(n+1))` -/
def P6923692382592915862.Spec : Prop :=
  ∀ n, P6923692382592915862.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P13731763938090254073

`A069290(A034444(n+1)²)`
-/

namespace A403211.P13731763938090254073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069290 (A034444 (n + 1) ^ 2).toNat

end

end A403211.P13731763938090254073

namespace A403211

/-- `A069290(A034444(n+1)²)` -/
def P13731763938090254073.Spec : Prop :=
  ∀ n, P13731763938090254073.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P1384168216729367665

`A365347(A034444(n+1)²)`
-/

namespace A403211.P1384168216729367665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365347 (A034444 (n + 1) ^ 2).toNat

end

end A403211.P1384168216729367665

namespace A403211

/-- `A365347(A034444(n+1)²)` -/
def P1384168216729367665.Spec : Prop :=
  ∀ n, P1384168216729367665.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P11513987018357495002

`A400398(A034444(n+1)²)`
-/

namespace A403211.P11513987018357495002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400398 (A034444 (n + 1) ^ 2).toNat

end

end A403211.P11513987018357495002

namespace A403211

/-- `A400398(A034444(n+1)²)` -/
def P11513987018357495002.Spec : Prop :=
  ∀ n, P11513987018357495002.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P15416859483648476109

`A047994(2*A034444(n+1))`
-/

namespace A403211.P15416859483648476109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047994 (2 * A034444 (n + 1)).toNat

end

end A403211.P15416859483648476109

namespace A403211

/-- `A047994(2*A034444(n+1))` -/
def P15416859483648476109.Spec : Prop :=
  ∀ n, P15416859483648476109.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P13693453489467436559

`A156552(2*A034444(n+1))`
-/

namespace A403211.P13693453489467436559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (2 * A034444 (n + 1)).toNat

end

end A403211.P13693453489467436559

namespace A403211

/-- `A156552(2*A034444(n+1))` -/
def P13693453489467436559.Spec : Prop :=
  ∀ n, P13693453489467436559.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P9076894099527138487

`A363318(2*A034444(n+1))`
-/

namespace A403211.P9076894099527138487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363318 (2 * A034444 (n + 1)).toNat

end

end A403211.P9076894099527138487

namespace A403211

/-- `A363318(2*A034444(n+1))` -/
def P9076894099527138487.Spec : Prop :=
  ∀ n, P9076894099527138487.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P3967353314220385221

`A309307(n+1)+A034444(n+1)`
-/

namespace A403211.P3967353314220385221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309307 (n + 1) + A034444 (n + 1)

end

end A403211.P3967353314220385221

namespace A403211

/-- `A309307(n+1)+A034444(n+1)` -/
def P3967353314220385221.Spec : Prop :=
  ∀ n, P3967353314220385221.a n = A403211 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3967353314220385221.correct : P3967353314220385221.Spec := by
  sequence_tactic Tactics.unfold_references [A403211] [A403211.P3967353314220385221.a, A403211.P8866426801972769973.a] [A034444, A034444.P6574915864346323298.a, A309307, A309307.P44992058381034953.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a] {features := ["zpow"]}

end A403211

/-! ## A403211.P1063236485290824906

`∑{d}[n+1, A008966(#)*A275437((n+1)/#-1)]`
-/

namespace A403211.P1063236485290824906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008966 d * A275437 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A403211.P1063236485290824906

namespace A403211

/-- `∑{d}[n+1, A008966(#)*A275437((n+1)/#-1)]` -/
def P1063236485290824906.Spec : Prop :=
  ∀ n, P1063236485290824906.a n = A403211 (n + 1)

end A403211

/-! ## A403211.P7131941655598425784

`A095960(A007947(n+1))+A034444(n+1)`
-/

namespace A403211.P7131941655598425784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095960 (A007947 (n + 1)).toNat + A034444 (n + 1)

end

end A403211.P7131941655598425784

namespace A403211

/-- `A095960(A007947(n+1))+A034444(n+1)` -/
def P7131941655598425784.Spec : Prop :=
  ∀ n, P7131941655598425784.a n = A403211 (n + 1)

end A403211

/-!
# A403213: Sum over all partitions of n of the number of distinct hook lengths in the Young diagram of the partition.

The programs for A403213, there is no canonical definition to state claims against.
-/

/-! ## A403213.P14719736222045103115

`A377028(A060188(n+2))`
-/

namespace A403213.P14719736222045103115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377028 (A060188 (n + 2)).toNat

end

end A403213.P14719736222045103115

/-!
# A403214: Numerators of the convergents of the generalized continued fraction 7 + 2/(31 + 72/(69 + ...)), with partial denominators 7*n^2 + 17*n + 7 and partial numerators 2*n^2*(2*n-1)^2, whose limit is 1/(Pi-3).

The programs for A403214, the canonical program `A403214.P1761717578813396566` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403214 has offset 0).

The definition of A403214 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403214.P1761717578813396566

`(7*n²+17*n+7)*a(n-1)+2*n²*(2*n-1)²*a(n-2)` with `a(0)=7, a(1)=219`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403214

/-- `(7*n²+17*n+7)*a(n-1)+2*n²*(2*n-1)²*a(n-2)` -/
def P1761717578813396566.Spec : Prop :=
  ∀ n, P1761717578813396566.a n = A403214 n

theorem P1761717578813396566.correct : P1761717578813396566.Spec := by
  intro n
  simp only [A403214]

end A403214

/-!
# A403215: Denominators of the convergents of the generalized continued fraction 7 + 2/(31 + 72/(69 + ...)), with partial denominators 7*n^2 + 17*n + 7 and partial numerators 2*n^2*(2*n-1)^2, whose limit is 1/(Pi-3).

The programs for A403215, the canonical program `A403215.P2094655105352847926` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403215 has offset 0).

The definition of A403215 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403215.P2094655105352847926

`(7*n²+17*n+7)*a(n-1)+2*n²*(2*n-1)²*a(n-2)` with `a(0)=1, a(1)=31`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403215

/-- `(7*n²+17*n+7)*a(n-1)+2*n²*(2*n-1)²*a(n-2)` -/
def P2094655105352847926.Spec : Prop :=
  ∀ n, P2094655105352847926.a n = A403215 n

theorem P2094655105352847926.correct : P2094655105352847926.Spec := by
  intro n
  simp only [A403215]

end A403215

/-!
# A403216: Maximum number of minimal vertex cuts in a simple graph on n vertices.

The programs for A403216, there is no canonical definition to state claims against.
-/

/-! ## A403216.P8409137080991299892

`A007599(A374145(n))`
-/

namespace A403216.P8409137080991299892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007599 (A374145 n).toNat

end

end A403216.P8409137080991299892

/-! ## A403216.P1917445821799298589

`A166387(n+2)+A134181(n+1)`
-/

namespace A403216.P1917445821799298589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166387 (n + 2) + A134181 (n + 1)

end

end A403216.P1917445821799298589

/-!
# A403223: Sum of two squares obtained by one generalized Lucas recurrence step on Pythagorean legs: a(n) = (4*v^2 + 9*(u+v)^2)/gcd(3,v)^2, where u and v are the longer and shorter legs of the primitive Pythagorean triangle with hypotenuse A002144(n).

The programs for A403223, there is no canonical definition to state claims against.
-/

/-! ## A403223.P7774628171547832718

`(4*A002366(n+1)²+9*(A002365(n+1)+A002366(n+1))²)/gcd(3, A002366(n+1))²`
-/

namespace A403223.P7774628171547832718
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A002366 (n + 1) ^ 2 + 9 * (A002365 (n + 1) + A002366 (n + 1)) ^ 2 : ℚ) / (Int.gcd 3 (A002366 (n + 1)) ^ 2 : ℚ)

end

end A403223.P7774628171547832718

/-! ## A403223.P11016086569832839675

`A403224(n+1)/A002144(n+1)`
-/

namespace A403223.P11016086569832839675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A403224 (n + 1) : ℚ) / (A002144 (n + 1) : ℚ)

end

end A403223.P11016086569832839675

/-!
# A403224: Square roots of the central entries in a six-square 3 X 3 magic-square construction from Pythagorean primes using a generalized Lucas recurrence step on the legs.

The programs for A403224, there is no canonical definition to state claims against.
-/

/-! ## A403224.P10256180766083011675

`A002144(n+1)*A403223(n+1)`
-/

namespace A403224.P10256180766083011675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002144 (n + 1) * A403223 (n + 1)

end

end A403224.P10256180766083011675

/-! ## A403224.P3380392658804474943

`A002313(n+2)*A403223(n+1)`
-/

namespace A403224.P3380392658804474943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 2) * A403223 (n + 1)

end

end A403224.P3380392658804474943

/-!
# A403228: Number of compositions of 2*n whose sum of distinct multiplicities is n.

The programs for A403228, there is no canonical definition to state claims against.
-/

/-! ## A403228.P336163864412297220

`A400483(C(2*n+1, 2)+n)`
-/

namespace A403228.P336163864412297220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400483 (Nat.choose (2 * n + 1) 2 + n)

end

end A403228.P336163864412297220

/-! ## A403228.P14550967568662953891

`A400483(4*∑[n])`
-/

namespace A403228.P14550967568662953891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400483 (4 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A403228.P14550967568662953891

/-!
# A403231: Number of partitions of n in which the mapping from distinct parts to their multiplicities is a permutation consisting of exactly one transposition and any number of fixed points.

The programs for A403231, there is no canonical definition to state claims against.
-/

/-! ## A403231.P1402439542457922874

`A297034(A105606(n+2))`
-/

namespace A403231.P1402439542457922874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297034 (A105606 (n + 2)).toNat

end

end A403231.P1402439542457922874

/-! ## A403231.P10780897272526464346

`A101606(A288368(n))`
-/

namespace A403231.P10780897272526464346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101606 (A288368 n).toNat

end

end A403231.P10780897272526464346

/-! ## A403231.P8247140187962171784

`A359326(A151378(n))`
-/

namespace A403231.P8247140187962171784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359326 (A151378 n).toNat

end

end A403231.P8247140187962171784

/-! ## A403231.P411247919184179313

`A364420(A285646(n))`
-/

namespace A403231.P411247919184179313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364420 (A285646 n).toNat

end

end A403231.P411247919184179313

/-! ## A403231.P7766672340184163561

`A037813(A145966(n+1))`
-/

namespace A403231.P7766672340184163561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037813 (A145966 (n + 1)).toNat

end

end A403231.P7766672340184163561

/-!
# A403237: Maximum number of edges in a connected simple graph G on n vertices such that R(K_3,G) = 2*n - 1, where R is the graph Ramsey number.

The programs for A403237, there is no canonical definition to state claims against.
-/

/-! ## A403237.P158836666545913211

`A183139(n+1)-A059648(n)`
-/

namespace A403237.P158836666545913211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183139 (n + 1) - A059648 n

end

end A403237.P158836666545913211

/-! ## A403237.P11130653564511420608

`A225088(n+1)-A035561(n)`
-/

namespace A403237.P11130653564511420608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225088 (n + 1) - A035561 n

end

end A403237.P11130653564511420608

/-!
# A403239: Number of S_4-symmetric strictly distinct 4-dimensional vector partitions of (n, n, n, n).

The programs for A403239, there is no canonical definition to state claims against.
-/

/-! ## A403239.P17526935226827129276

`A166018(A303664(n))`
-/

namespace A403239.P17526935226827129276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166018 (A303664 n).toNat

end

end A403239.P17526935226827129276

/-!
# A403243: Square array A(n,q), n >= 1, q >= 1, read by antidiagonals n + q = s with n increasing (q decreasing): A(n,q) = Product_{i=1..n} (q^i + 1).

The programs for A403243, there is no canonical definition to state claims against.
-/

/-! ## A403243.P4944863791145388562

`A399295(n+1)/A051128(n+1)`
-/

namespace A403243.P4944863791145388562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A399295 (n + 1) : ℚ) / (A051128 (n + 1) : ℚ)

end

end A403243.P4944863791145388562

/-!
# A403244: Number of acyclic orientations of the complete multipartite graph K_{e_1, e_2, ..., e_k}, where n = Product_{i=1..k} p_i^{e_i} is the prime factorization of n.

The programs for A403244, there is no canonical definition to state claims against.
-/

/-! ## A403244.P10350203799328725976

`A032550(A016008(n+1))`
-/

namespace A403244.P10350203799328725976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032550 (A016008 (n + 1)).toNat

end

end A403244.P10350203799328725976

/-! ## A403244.P1534229855998283329

`A083837(A016009(n+1))`
-/

namespace A403244.P1534229855998283329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083837 (A016009 (n + 1)).toNat

end

end A403244.P1534229855998283329

/-! ## A403244.P3848510500130767187

`A034444(A113196(n+1))`
-/

namespace A403244.P3848510500130767187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A113196 (n + 1)).toNat

end

end A403244.P3848510500130767187

/-! ## A403244.P7384596199373763788

`A101819(A076413(n+1))`
-/

namespace A403244.P7384596199373763788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101819 (A076413 (n + 1)).toNat

end

end A403244.P7384596199373763788

/-! ## A403244.P4989085223326071890

`A174631(A016005(n+1))`
-/

namespace A403244.P4989085223326071890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174631 (A016005 (n + 1)).toNat

end

end A403244.P4989085223326071890

/-!
# A403245: Number of nonisomorphic simple graphs on n vertices that are not word-representable.

The programs for A403245, there is no canonical definition to state claims against.
-/

/-! ## A403245.P4447587550601504616

`∑{#}[n-5, A290814(#+6)*A000088(n+1-(#+6))]`
-/

namespace A403245.P4447587550601504616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A290814 (k + 6) * A000088 (n + 1 - (k + 6))

end

end A403245.P4447587550601504616

/-!
# A403246: Number of ways to express n as a sum of terms of the form i*j + j*k + k*i, where 0 < i < j < k and the triples are pairwise disjoint.

The programs for A403246, there is no canonical definition to state claims against.
-/

/-! ## A403246.P6159139939971521348

`A115198(A339354(n+1))`
-/

namespace A403246.P6159139939971521348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115198 (A339354 (n + 1)).toNat

end

end A403246.P6159139939971521348

/-! ## A403246.P5961435099346174487

`A117567(A357312(n+1))`
-/

namespace A403246.P5961435099346174487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117567 (A357312 (n + 1)).toNat

end

end A403246.P5961435099346174487

/-! ## A403246.P13786313754630370250

`A181406(A326842(n+1))`
-/

namespace A403246.P13786313754630370250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181406 (A326842 (n + 1)).toNat

end

end A403246.P13786313754630370250

/-! ## A403246.P16935548662747433955

`A143222(A390032(n+1))`
-/

namespace A403246.P16935548662747433955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143222 (A390032 (n + 1)).toNat

end

end A403246.P16935548662747433955

/-! ## A403246.P16141416800595580831

`A252488(A349213(n+1))`
-/

namespace A403246.P16141416800595580831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252488 (A349213 (n + 1)).toNat

end

end A403246.P16141416800595580831

/-!
# A403250: a(0) = 0, a(1) = 1; for n >= 2, if n mod 4 = 0 then a(n) = a(n/4), and if n mod 4 != 0 then a(n) = a(floor(n/4)) + a(floor(n/4) + 1).

The programs for A403250, there is no canonical definition to state claims against.
-/

/-! ## A403250.P4040103358473149288

`A403251(A023725(n+1))`
-/

namespace A403250.P4040103358473149288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403251 (A023725 (n + 1)).toNat

end

end A403250.P4040103358473149288

/-!
# A403257: a(n) = max{k >= 1 : R(3,k) <= n}, where R(3,k) is the Ramsey number (A000791).

The programs for A403257, there is no canonical definition to state claims against.
-/

/-! ## A403257.P16753457881126341486

`A076471(A112250(n+1))`
-/

namespace A403257.P16753457881126341486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076471 (A112250 (n + 1)).toNat

end

end A403257.P16753457881126341486

/-! ## A403257.P3746901504828810055

`A083023(A166246(n+1))`
-/

namespace A403257.P3746901504828810055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083023 (A166246 (n + 1)).toNat

end

end A403257.P3746901504828810055

/-! ## A403257.P12983919758104126690

`A005041(A284006(n+1))`
-/

namespace A403257.P12983919758104126690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (A284006 (n + 1)).toNat

end

end A403257.P12983919758104126690

/-! ## A403257.P125838140535943762

`A204551(A040112(n+2))`
-/

namespace A403257.P125838140535943762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204551 (A040112 (n + 2)).toNat

end

end A403257.P125838140535943762

/-! ## A403257.P10891206268038130271

`A100719(A337979(n+2))`
-/

namespace A403257.P10891206268038130271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100719 (A337979 (n + 2)).toNat

end

end A403257.P10891206268038130271

/-!
# A403258: a(n) = R(C_4,K_n), where R is the graph Ramsey number.

The programs for A403258, there is no canonical definition to state claims against.
-/

/-! ## A403258.P13940430749249135785

`∑[floor(3^sqrt(floor(sqrt(n))))]`
-/

namespace A403258.P13940430749249135785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 : ℝ) ^ (Real.sqrt (Nat.sqrt n : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A403258.P13940430749249135785

/-! ## A403258.P4987880714317892191

`∑[fp[∏{digits}[n², #]]]+n`
-/

namespace A403258.P4987880714317892191
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).prod

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A403258.P4987880714317892191

/-! ## A403258.P12408060507682029250

`∑[2^fp[(n+2)²]]+2*n`
-/

namespace A403258.P12408060507682029250
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * n

end

end A403258.P12408060507682029250

/-! ## A403258.P3359745210145934764

`A162800(n)+n+1`
-/

namespace A403258.P3359745210145934764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162800 n + (n + 1 : ℤ)

end

end A403258.P3359745210145934764

/-! ## A403258.P11008411707674114353

`A229511(n)+Δ[n²]`
-/

namespace A403258.P11008411707674114353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229511 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A403258.P11008411707674114353

/-!
# A403268: a(n) = J_n(4)/A079612(n), where J_n is the n-th Jordan function (A059379 and A059380).

The programs for A403268, there is no canonical definition to state claims against.
-/

/-! ## A403268.P4416219187089956634

`2^(n+3)*(2^(n+3)-1)/A079612(n+3)`
-/

namespace A403268.P4416219187089956634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 3) : ℤ) * ((2 ^ (n + 3) : ℤ) - 1) : ℚ) / (A079612 (n + 3) : ℚ)

end

end A403268.P4416219187089956634

/-!
# A403269: a(n) = J_n(6)/A079612(n), where J_n is the n-th Jordan function (A059379 and A059380).

The programs for A403269, there is no canonical definition to state claims against.
-/

/-! ## A403269.P13276894341538604244

`(2^(n+1)-1)*(3^(n+1)-1)/A079612(n+1)`
-/

namespace A403269.P13276894341538604244
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 ^ (n + 1) : ℤ) - 1) * ((3 ^ (n + 1) : ℤ) - 1) : ℚ) / (A079612 (n + 1) : ℚ)

end

end A403269.P13276894341538604244

/-!
# A403270: a(n) = J_n(9)/(3*A079612(n)), where J_n is the n-th Jordan function (A059379 and A059380).

The programs for A403270, there is no canonical definition to state claims against.
-/

/-! ## A403270.P12812351574000869802

`3^n*(3^(n+1)-1)/A079612(n+1)`
-/

namespace A403270.P12812351574000869802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ n : ℤ) * ((3 ^ (n + 1) : ℤ) - 1) : ℚ) / (A079612 (n + 1) : ℚ)

end

end A403270.P12812351574000869802

/-!
# A403271: a(n) = J_n(10)/A079612(n), where J_n is the n-th Jordan function (A059379 and A059380).

The programs for A403271, there is no canonical definition to state claims against.
-/

/-! ## A403271.P9814115005482891675

`(2^(n+1)-1)*(5^(n+1)-1)/A079612(n+1)`
-/

namespace A403271.P9814115005482891675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 ^ (n + 1) : ℤ) - 1) * ((5 ^ (n + 1) : ℤ) - 1) : ℚ) / (A079612 (n + 1) : ℚ)

end

end A403271.P9814115005482891675

/-!
# A403276: Maximum size of a subset S of {1, ..., n} such that no sum of two or more consecutive elements of S (in increasing order) belongs to S.

The programs for A403276, there is no canonical definition to state claims against.
-/

/-! ## A403276.P4060200960651007212

`A305233(A320270(n+2))`
-/

namespace A403276.P4060200960651007212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305233 (A320270 (n + 2)).toNat

end

end A403276.P4060200960651007212

/-! ## A403276.P3609322449547429625

`A111393(A033320(n+1))`
-/

namespace A403276.P3609322449547429625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111393 (A033320 (n + 1)).toNat

end

end A403276.P3609322449547429625

/-! ## A403276.P13287965501725522835

`A183927(A074314(n+2))`
-/

namespace A403276.P13287965501725522835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183927 (A074314 (n + 2)).toNat

end

end A403276.P13287965501725522835

/-! ## A403276.P18189498924823400354

`A029836(A105614(n))`
-/

namespace A403276.P18189498924823400354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029836 (A105614 n).toNat

end

end A403276.P18189498924823400354

/-! ## A403276.P15908475516176580571

`A286103(A236021(n+2))`
-/

namespace A403276.P15908475516176580571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286103 (A236021 (n + 2)).toNat

end

end A403276.P15908475516176580571

/-!
# A403281: Triangle read by rows: T(n,k) is the number of cographs on n unlabeled vertices with independence number k, 1 <= k <= n.

The programs for A403281, there is no canonical definition to state claims against.
-/

/-! ## A403281.P7138314114547327405

`A195872(A084268(n+1))`
-/

namespace A403281.P7138314114547327405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195872 (A084268 (n + 1)).toNat

end

end A403281.P7138314114547327405

/-! ## A403281.P9318622514859137331

`A282347(A297762(n+1))`
-/

namespace A403281.P9318622514859137331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282347 (A297762 (n + 1)).toNat

end

end A403281.P9318622514859137331

/-! ## A403281.P9005991749901509059

`A349983(A284308(n+1))`
-/

namespace A403281.P9005991749901509059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349983 (A284308 (n + 1)).toNat

end

end A403281.P9005991749901509059

/-!
# A403282: Number of minimum resolving sets in the n-hypercube graph.

The programs for A403282, there is no canonical definition to state claims against.
-/

/-! ## A403282.P12655331644266145269

`A132425(A042139(n))`
-/

namespace A403282.P12655331644266145269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132425 (A042139 n).toNat

end

end A403282.P12655331644266145269

/-!
# A403291: Coordination sequence for the cubic-layer atoms of the 6H (ABCACB) stacking of diamond that are bonded to a hexagonal layer.

The programs for A403291, the canonical program `A403291.P13183145180429182587` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403291 has offset 0).

The definition of A403291 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 819 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A403291.P13183145180429182587

`ogf((1+2x+5x^2+5x^3+5x^4+5x^5+7x^6+3x^7+7x^8+5x^9+5x^10+5x^11+5x^12+2x^13+x^14)/(1-2x+x^2-x^12+2x^13-x^14))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403291

/-- `ogf((1+2x+5x^2+5x^3+5x^4+5x^5+7x^6+3x^7+7x^8+5x^9+5x^10+5x^11+5x^12+2x^13+x^14)/(1-2x+x^2-x^12+2x^13-x^14))` -/
def P13183145180429182587.Spec : Prop :=
  ∀ n, P13183145180429182587.a n = A403291 n

theorem P13183145180429182587.correct : P13183145180429182587.Spec := by
  intro n
  simp only [A403291]

end A403291

/-! ## A403291.P7757562541615902296

`A071520(A308288(n))`
-/

namespace A403291.P7757562541615902296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071520 (A308288 n).toNat

end

end A403291.P7757562541615902296

namespace A403291

/-- `A071520(A308288(n))` -/
def P7757562541615902296.Spec : Prop :=
  ∀ n, P7757562541615902296.a n = A403291 n

end A403291

/-!
# A403299: Number of unordered pairs of distinct triples (a,b,c) in {0,...,n}^3 having equal sums a+b+c and equal differences c-a.

The programs for A403299, the canonical program `A403299.P15722611571346976716` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403299 has offset 0).

The definition of A403299 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403299.P15722611571346976716

`ogf((4x^2+10x^3+13x^4+6x^5+x^6)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403299

/-- `ogf((4x^2+10x^3+13x^4+6x^5+x^6)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))` -/
def P15722611571346976716.Spec : Prop :=
  ∀ n, P15722611571346976716.a n = A403299 n

theorem P15722611571346976716.correct : P15722611571346976716.Spec := by
  intro n
  simp only [A403299]

end A403299

/-! ## A403299.P17649810839696752172

`A332246(A279163(n+1))`
-/

namespace A403299.P17649810839696752172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332246 (A279163 (n + 1)).toNat

end

end A403299.P17649810839696752172

namespace A403299

/-- `A332246(A279163(n+1))` -/
def P17649810839696752172.Spec : Prop :=
  ∀ n, P17649810839696752172.a n = A403299 n

end A403299

