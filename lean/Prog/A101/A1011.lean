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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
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
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B009.C000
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
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A101100: The first summation of row 5 of Euler's triangle - a row that will recursively accumulate to the power of 5.

The programs for A101100, the canonical program `A101100.P9010328296574536525` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101100 has offset 1).

The definition of A101100 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101100.P9010328296574536525

`ogf((1+26x+66x^2+26x^3+x^4)/(1-x))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101100

/-- `ogf((1+26x+66x^2+26x^3+x^4)/(1-x))` -/
def P9010328296574536525.Spec : Prop :=
  ∀ n, P9010328296574536525.a n = A101100 (n + 1)

theorem P9010328296574536525.correct : P9010328296574536525.Spec := by
  intro n
  simp only [A101100, Nat.add_sub_cancel]

end A101100

/-!
# A101101: a(1)=1, a(2)=5, and a(n)=6 for n >= 3.

The programs for A101101, the canonical program `A101101.P7844844165456895433` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101101 has offset 1).

The definition of A101101 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(2)` (program `A101101.P7844844165456895433`, by `A101101.P7844844165456895433.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101101.P7844844165456895433

`a(2)` with `a(0)=1, a(1)=5, a(2)=6`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101101

/-- `a(2)` -/
def P7844844165456895433.Spec : Prop :=
  ∀ n, (P7844844165456895433.a n : ℤ) = A101101 (n + 1)

theorem P7844844165456895433.correct : P7844844165456895433.Spec := by
  intro n
  simp only [A101101, Nat.add_sub_cancel]

end A101101

/-!
# A101102: Fifth partial sums of cubes (A000578).

The programs for A101102, the canonical program `A101102.P9491014438487427286` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101102 has offset 1).

The definition of A101102 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101102.P3406496490645638221

`ogf((1+4x+x^2)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`
-/

namespace A101102.P3406496490645638221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 1] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] n

end

end A101102.P3406496490645638221

namespace A101102

/-- `ogf((1+4x+x^2)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P3406496490645638221.Spec : Prop :=
  ∀ n, P3406496490645638221.a n = A101102 (n + 1)

end A101102

/-! ## A101102.P9491014438487427286

`C(n+6, 6)*(3*(n+1)²+15*(n+1)+10)/28`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101102

/-- `C(n+6, 6)*(3*(n+1)²+15*(n+1)+10)/28` -/
def P9491014438487427286.Spec : Prop :=
  ∀ n, P9491014438487427286.a n = (A101102 (n + 1) : ℚ)

end A101102

/-! ## A101102.P3777976200428387701

`∑[∑[∑[∑[∑[n+1]²]]]]`
-/

namespace A101102.P3777976200428387701
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f5 j) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101102.P3777976200428387701

namespace A101102

/-- `∑[∑[∑[∑[∑[n+1]²]]]]` -/
def P3777976200428387701.Spec : Prop :=
  ∀ n, (P3777976200428387701.a n : ℤ) = A101102 (n + 1)

end A101102

/-! ## A101102.P3898999282488413895

`∑[∑[∑[∑[(n+1)^3]+a(n-1)]]]` with `a(0)=1`
-/

namespace A101102.P3898999282488413895
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 3

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f3 =>
  ∑ j ∈ Finset.range (n + 1), f4 j + f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101102.P3898999282488413895

namespace A101102

/-- `∑[∑[∑[∑[(n+1)^3]+a(n-1)]]]` -/
def P3898999282488413895.Spec : Prop :=
  ∀ n, (P3898999282488413895.a n : ℤ) = A101102 (n + 1)

end A101102

/-! ## A101102.P648917725402180028

`A254469(n+2)-(A254469(n+1)+A101097(n+2))`
-/

namespace A101102.P648917725402180028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254469 (n + 2) - (A254469 (n + 1) + A101097 (n + 2))

end

end A101102.P648917725402180028

namespace A101102

/-- `A254469(n+2)-(A254469(n+1)+A101097(n+2))` -/
def P648917725402180028.Spec : Prop :=
  ∀ n, P648917725402180028.a n = A101102 (n + 1)

end A101102

/-! ## A101102.P2963229200008213143

`A046902(eq[7, A025581(n)])`
-/

namespace A101102.P2963229200008213143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046902 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A101102.P2963229200008213143

namespace A101102

/-- `A046902(eq[7, A025581(n)])` -/
def P2963229200008213143.Spec : Prop :=
  ∀ n, P2963229200008213143.a n = A101102 (n + 1)

end A101102

/-!
# A101103: Partial sums of A101104. First differences of A005914.

The programs for A101103, the canonical program `A101103.P13469225776050488903` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101103 has offset 1).

The definition of A101103 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101103.P13469225776050488903

`ogf((1+11x+11x^2+x^3)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101103

/-- `ogf((1+11x+11x^2+x^3)/(1-2x+x^2))` -/
def P13469225776050488903.Spec : Prop :=
  ∀ n, P13469225776050488903.a n = A101103 (n + 1)

theorem P13469225776050488903.correct : P13469225776050488903.Spec := by
  intro n
  simp only [A101103, Nat.add_sub_cancel]

end A101103

/-!
# A101104: a(1)=1, a(2)=12, a(3)=23, and a(n)=24 for n>=4.

The programs for A101104, the canonical program `A101104.P5538353629167204384` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101104 has offset 1).

The definition of A101104 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(3)` (program `A101104.P5538353629167204384`, by `A101104.P5538353629167204384.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101104.P5538353629167204384

`a(3)` with `a(0)=1, a(1)=12, a(2)=23, a(3)=24`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101104

/-- `a(3)` -/
def P5538353629167204384.Spec : Prop :=
  ∀ n, (P5538353629167204384.a n : ℤ) = A101104 (n + 1)

theorem P5538353629167204384.correct : P5538353629167204384.Spec := by
  intro n
  simp only [A101104, Nat.add_sub_cancel]

end A101104

/-!
# A101105: Row sums of triangle A101224, which is related to the Flavius sieve (A000960).

The programs for A101105, there is no canonical definition to state claims against.
-/

/-! ## A101105.P9314890595720561320

`A087990(A002110(n))+A027444(n)`
-/

namespace A101105.P9314890595720561320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087990 (A002110 n).toNat + A027444 n

end

end A101105.P9314890595720561320

/-! ## A101105.P13249317607488371605

`A299278(n)-A305614(A078125(n))`
-/

namespace A101105.P13249317607488371605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299278 n - A305614 (A078125 n).toNat

end

end A101105.P13249317607488371605

/-!
# A101106: A Chebyshev transform of the central Delannoy numbers.

The programs for A101106, there is no canonical definition to state claims against.
-/

/-! ## A101106.P9025600841332951344

`A004396(A225887(n))-A002265(n)`
-/

namespace A101106.P9025600841332951344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A225887 n).toNat - A002265 n

end

end A101106.P9025600841332951344

/-! ## A101106.P7144840544806996454

`A004396(A225887(n))-A011865(n)`
-/

namespace A101106.P7144840544806996454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A225887 n).toNat - A011865 n

end

end A101106.P7144840544806996454

/-!
# A101107: Sorted and uniqued list of class numbers (number of conjugacy classes) of all non-Abelian simple groups.

The programs for A101107, there is no canonical definition to state claims against.
-/

/-! ## A101107.P15352218599314751016

`lt[∏{p}[n+1, 2-#], 2]+5`
-/

namespace A101107.P15352218599314751016
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (2 - (p : ℤ))

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 5

end

end A101107.P15352218599314751016

/-! ## A101107.P14444368181271414894

`lt[A229653(n), 5]+5`
-/

namespace A101107.P14444368181271414894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229653 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 5

end

end A101107.P14444368181271414894

/-! ## A101107.P8855735604764514109

`lt[4, gcd(n, A394742(n))]`
-/

namespace A101107.P8855735604764514109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A394742 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A101107.P8855735604764514109

/-! ## A101107.P8548996372371843678

`comp[A198680(n+1)]+4`
-/

namespace A101107.P8548996372371843678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198680 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 4

end

end A101107.P8548996372371843678

/-!
# A101109: Number of sets of lists (sequences) of n labeled elements with k=3 elements per list.

The programs for A101109, there is no canonical definition to state claims against.
-/

/-! ## A101109.P4100859041470897520

`6*C(n-1, 2)*a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A101109.P4100859041470897520
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  6 * Nat.choose ((n : ℤ) - 1).toNat 2 * a (n - 3)

end

end A101109.P4100859041470897520

/-! ## A101109.P8584161894095992779

`3*(n-1)*(n-2)*a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A101109.P8584161894095992779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  3 * (((n : ℤ) - 1) * (((n : ℤ) - 2) * a (n - 3)))

end

end A101109.P8584161894095992779

/-! ## A101109.P10942484959473587470

`char[3*n]*A355988(n)`
-/

namespace A101109.P10942484959473587470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A355988 n

end

end A101109.P10942484959473587470

/-! ## A101109.P8320893380061284945

`∑{#}[n, (-1)^(n-#)*C(n, #)*A118395(#)]`
-/

namespace A101109.P8320893380061284945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A118395 k : ℚ)

end

end A101109.P8320893380061284945

/-! ## A101109.P37938455245673989

`lcm(Δ[A008615(2*n)], A355988(n))`
-/

namespace A101109.P37938455245673989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A355988 n)

end

end A101109.P37938455245673989

/-!
# A101113: Let t(G) = number of unitary factors of the Abelian group G. Then a(n) = Sum t(G) over all Abelian groups G of order exactly n.

The programs for A101113, there is no canonical definition to state claims against.
-/

/-! ## A101113.P118376517561163280

`A034444(n+1)*A000688(n+1)`
-/

namespace A101113.P118376517561163280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1) * A000688 (n + 1)

end

end A101113.P118376517561163280

/-! ## A101113.P17160861404581882592

`∏{e}[1+n, A139582(#)]`
-/

namespace A101113.P17160861404581882592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A139582 (Nat.factorization (f1 n) p)

end

end A101113.P17160861404581882592

/-! ## A101113.P12591390389275357668

`∏{e}[1+n, 2*A000041(#)]`
-/

namespace A101113.P12591390389275357668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), 2 * A000041 (Nat.factorization (f1 n) p)

end

end A101113.P12591390389275357668

/-! ## A101113.P11609354109969535110

`abs(∏{e}[n+1, 2*(-1)^#])*A000688(n+1)`
-/

namespace A101113.P11609354109969535110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ p ∈ Nat.primeFactors (f1 n), 2 * (-1) ^ Nat.factorization (f1 n) p| * A000688 (n + 1)

end

end A101113.P11609354109969535110

/-! ## A101113.P13155063799760609004

`∏{e}[n+1, A004277(A000041(#))]`
-/

namespace A101113.P13155063799760609004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A004277 (A000041 (Nat.factorization (f1 n) p)).toNat

end

end A101113.P13155063799760609004

/-! ## A101113.P7683562807656543299

`∏{e}[n+1, A213598(#)+A213598(#)]`
-/

namespace A101113.P7683562807656543299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (A213598 (Nat.factorization (f1 n) p) + A213598 (Nat.factorization (f1 n) p))

end

end A101113.P7683562807656543299

/-! ## A101113.P3250935306103417149

`2^A001221(n+1)*A000688(n+1)`
-/

namespace A101113.P3250935306103417149
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001221 (n + 1) : ℤ) * (A000688 (n + 1) : ℚ)

end

end A101113.P3250935306103417149

/-! ## A101113.P7545605872758115812

`A000005(∏{p}[n+1, #])*A000688(n+1)`
-/

namespace A101113.P7545605872758115812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ p ∈ Nat.primeFactors (f1 n), p) * A000688 (n + 1)

end

end A101113.P7545605872758115812

/-! ## A101113.P10346977552035212286

`A000005(A007947(n+1))*A000688(n+1)`
-/

namespace A101113.P10346977552035212286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A007947 (n + 1)).toNat * A000688 (n + 1)

end

end A101113.P10346977552035212286

/-! ## A101113.P17317326080353025278

`(A048106(n+1)+A048105(n+1))*A000688(n+1)`
-/

namespace A101113.P17317326080353025278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048106 (n + 1) + A048105 (n + 1)) * A000688 (n + 1)

end

end A101113.P17317326080353025278

/-! ## A101113.P1612721183673668188

`runs[fp[A101114(n+1)]]`
-/

namespace A101113.P1612721183673668188
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101114 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A101113.P1612721183673668188

/-! ## A101113.P16156345830929522480

`A000688(n+1)*A000688(A078615(n+1))`
-/

namespace A101113.P16156345830929522480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (n + 1) * A000688 (A078615 (n + 1)).toNat

end

end A101113.P16156345830929522480

/-! ## A101113.P15320711175989147925

`A000688(n+1)*A000688(A007947(n+1)²)`
-/

namespace A101113.P15320711175989147925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (n + 1) * A000688 (A007947 (n + 1) ^ 2).toNat

end

end A101113.P15320711175989147925

/-! ## A101113.P9731947025400148480

`A000688(n+1)*A000688(A064549(n+1)/A003557(n+1))`
-/

namespace A101113.P9731947025400148480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (n + 1) * A000688 (SequenceMachineLib.roundAway ((A064549 (n + 1) : ℚ) / (A003557 (n + 1) : ℚ))).toNat

end

end A101113.P9731947025400148480

/-!
# A101114: Let t(G) = number of unitary factors of the Abelian group G. Then a(n) = sum t(G) over all Abelian groups G of order <= n.

The programs for A101114, there is no canonical definition to state claims against.
-/

/-! ## A101114.P15026796473292853567

`∑[A101113(1+n)]`
-/

namespace A101114.P15026796473292853567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101113 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101114.P15026796473292853567

/-! ## A101114.P3702518445554791384

`∑[∏{e}[1+n, A139582(#)]]`
-/

namespace A101114.P3702518445554791384
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A139582 (Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101114.P3702518445554791384

/-! ## A101114.P6248575062062539333

`∑[∏{e}[1+n, 2*A000041(#)]]`
-/

namespace A101114.P6248575062062539333
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), 2 * A000041 (Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101114.P6248575062062539333

/-! ## A101114.P16202560986172031889

`A101113(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A101114.P16202560986172031889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A101113 (n + 1) + a (n - 1)

end

end A101114.P16202560986172031889

/-! ## A101114.P17364537960225692841

`∑[A000688(n+1)*A034444(n+1)]`
-/

namespace A101114.P17364537960225692841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (n + 1) * A034444 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101114.P17364537960225692841

/-! ## A101114.P3718221700998098422

`∑[2^A001221(n+1)*A000688(n+1)]`
-/

namespace A101114.P3718221700998098422
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001221 (n + 1) : ℤ) * (A000688 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101114.P3718221700998098422

/-! ## A101114.P13877793937593082091

`∑[∑{d}[n+1, A188585(#)]*A034444(n+1)]`
-/

namespace A101114.P13877793937593082091
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f2 n), A188585 d) * A034444 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101114.P13877793937593082091

/-! ## A101114.P15886887872321571898

`∑[∏{e}[n+1, A213598(#)]*A034444(n+1)]`
-/

namespace A101114.P15886887872321571898
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f2 n), A213598 (Nat.factorization (f2 n) p)) * A034444 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101114.P15886887872321571898

/-! ## A101114.P1394771760776933451

`∑[A034444(n+1)*A238877(Δ[n²])]`
-/

namespace A101114.P1394771760776933451
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (n + 1) * A238877 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101114.P1394771760776933451

/-! ## A101114.P9628049977624268469

`∑[A000005(∏{p}[n+1, #])*A238877(2*n+1)]`
-/

namespace A101114.P9628049977624268469
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ p ∈ Nat.primeFactors (f2 n), p) * A238877 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101114.P9628049977624268469

/-!
# A101117: a(n) = the first prime yielding the record value A101116(n).

The programs for A101117, there is no canonical definition to state claims against.
-/

/-! ## A101117.P31018018934275806

`A000040(∑[A160794(n!)])`
-/

namespace A101117.P31018018934275806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160794 (Nat.factorial n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A101117.P31018018934275806

/-!
# A101119: Nonzero differences of A006519 (highest power of 2 dividing n) and A003484 (Radon function).

The programs for A101119, the canonical program `A101119.P8853717879846159972` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101119 has offset 1).

The definition of A101119 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101119.P4084363377222162323

`2^val(16*(n+1), 2)-8*floor(val(16*(n+1), 2)/4)-2^(val(16*(n+1), 2)%4)`
-/

namespace A101119.P4084363377222162323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.valuation (16 * (n + 1)) 2 : ℤ) - 8 * ⌊(SequenceMachineLib.valuation (16 * (n + 1)) 2 : ℚ) / 4⌋ - (2 ^ (SequenceMachineLib.valuation (16 * (n + 1)) 2 % 4) : ℤ)

end

end A101119.P4084363377222162323

namespace A101119

/-- `2^val(16*(n+1), 2)-8*floor(val(16*(n+1), 2)/4)-2^(val(16*(n+1), 2)%4)` -/
def P4084363377222162323.Spec : Prop :=
  ∀ n, P4084363377222162323.a n = A101119 (n + 1)

end A101119

/-! ## A101119.P8853717879846159972

`A006519(16*(n+1))-A003484(16*(n+1))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A101119

/-- `A006519(16*(n+1))-A003484(16*(n+1))` -/
def P8853717879846159972.Spec : Prop :=
  ∀ n, P8853717879846159972.a n = A101119 (n + 1)

theorem P8853717879846159972.correct : P8853717879846159972.Spec := by
  intro n
  simp only [A101119, Nat.add_sub_cancel]

end A101119

/-! ## A101119.P9958977417921486909

`A101120(val(1+n, 2)+1)`
-/

namespace A101119.P9958977417921486909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101120 (SequenceMachineLib.valuation (1 + n) 2 + 1)

end

end A101119.P9958977417921486909

namespace A101119

/-- `A101120(val(1+n, 2)+1)` -/
def P9958977417921486909.Spec : Prop :=
  ∀ n, P9958977417921486909.a n = A101119 (n + 1)

end A101119

/-! ## A101119.P16777424225294319859

`A059164(n)-A003484(A059164(n))`
-/

namespace A101119.P16777424225294319859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059164 n - A003484 (A059164 n).toNat

end

end A101119.P16777424225294319859

namespace A101119

/-- `A059164(n)-A003484(A059164(n))` -/
def P16777424225294319859.Spec : Prop :=
  ∀ n, P16777424225294319859.a n = A101119 (n + 1)

end A101119

/-!
# A101120: Records in A101119, which forms the nonzero differences of A006519 and A003484.

The programs for A101120, the canonical program `A101120.P1894096200389633546` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101120 has offset 1).

The definition of A101120 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101120.P11654656885386186619

`ogf((7+x)/(1-3x+2x^2-x^4+3x^5-2x^6))`
-/

namespace A101120.P11654656885386186619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 1] [1, -3, 2, 0, -1, 3, -2] n

end

end A101120.P11654656885386186619

namespace A101120

/-- `ogf((7+x)/(1-3x+2x^2-x^4+3x^5-2x^6))` -/
def P11654656885386186619.Spec : Prop :=
  ∀ n, P11654656885386186619.a n = A101120 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11654656885386186619.correct : P11654656885386186619.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101120, Nat.add_sub_cancel, A101120.P11654656885386186619.a, A101120.P1894096200389633546.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A101120

/-! ## A101120.P1713871546988569968

`2^(n+4)-A003485(n+4)`
-/

namespace A101120.P1713871546988569968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 4) : ℤ) - A003485 (n + 4)

end

end A101120.P1713871546988569968

namespace A101120

/-- `2^(n+4)-A003485(n+4)` -/
def P1713871546988569968.Spec : Prop :=
  ∀ n, P1713871546988569968.a n = A101120 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1713871546988569968.correct : P1713871546988569968.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101120] [A101120.P1713871546988569968.a, A101120.P1894096200389633546.a] [A003485, A003485.P11545397103152559337.a]

end A101120

/-! ## A101120.P1894096200389633546

`3*a(n-1)-2*a(n-2)+a(n-4)-3*a(n-5)+2*a(n-6)` with `a(0)=7, a(1)=22, a(2)=52, a(3)=112, a(4)=239, a(5)=494`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101120

/-- `3*a(n-1)-2*a(n-2)+a(n-4)-3*a(n-5)+2*a(n-6)` -/
def P1894096200389633546.Spec : Prop :=
  ∀ n, P1894096200389633546.a n = A101120 (n + 1)

theorem P1894096200389633546.correct : P1894096200389633546.Spec := by
  intro n
  simp only [A101120, Nat.add_sub_cancel]

end A101120

/-! ## A101120.P50290895638757964

`A101119(2^n)`
-/

namespace A101120.P50290895638757964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101119 (2 ^ n)

end

end A101120.P50290895638757964

namespace A101120

/-- `A101119(2^n)` -/
def P50290895638757964.Spec : Prop :=
  ∀ n, P50290895638757964.a n = A101120 (n + 1)

end A101120

/-! ## A101120.P15314065444967902441

`A159741(n+1)-A047466(n+2)`
-/

namespace A101120.P15314065444967902441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159741 (n + 1) - A047466 (n + 2)

end

end A101120.P15314065444967902441

namespace A101120

/-- `A159741(n+1)-A047466(n+2)` -/
def P15314065444967902441.Spec : Prop :=
  ∀ n, P15314065444967902441.a n = A101120 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15314065444967902441.correct : P15314065444967902441.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101120] [A101120.P15314065444967902441.a, A101120.P1894096200389633546.a] [A047466, A047466.P14048993821726217485.a, A159741, A159741.P12178551765370653186.a]

end A101120

/-!
# A101121: Bitwise XOR of adjacent terms of A101120; also the nonzero terms of A101122.

The programs for A101121, there is no canonical definition to state claims against.
-/

/-! ## A101121.P15102308478926988939

`A101122(2^n)`
-/

namespace A101121.P15102308478926988939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101122 (2 ^ n)

end

end A101121.P15102308478926988939

/-! ## A101121.P415602335120937050

`record[A101122(1+n)]`
-/

namespace A101121.P415602335120937050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101122 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101121.P415602335120937050

/-! ## A101121.P3425869721795749155

`filter[A101122(n+1), A011558(#)]`
-/

namespace A101121.P3425869721795749155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101122 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A101121.P3425869721795749155

/-!
# A101122: XOR BINOMIAL transform of A101119.

The programs for A101122, there is no canonical definition to state claims against.
-/

/-! ## A101122.P6301711943236108633

`char[2^n-1]*A101121(val(n+1, 2)+1)`
-/

namespace A101122.P6301711943236108633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A101121 (SequenceMachineLib.valuation (n + 1) 2 + 1)

end

end A101122.P6301711943236108633

/-! ## A101122.P14065302614419137674

`char[2^n-1]*A101121(A001511(n+1))`
-/

namespace A101122.P14065302614419137674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A101121 (A001511 (n + 1)).toNat

end

end A101122.P14065302614419137674

/-! ## A101122.P16975220002661043015

`char[2^n-1]*A101121(A023416(n+1)+1)`
-/

namespace A101122.P16975220002661043015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A101121 (A023416 (n + 1) + 1).toNat

end

end A101122.P16975220002661043015

/-! ## A101122.P445261640176018825

`A036987(n)*A101121(∑[A036987(n)])`
-/

namespace A101122.P445261640176018825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n * A101121 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A101122.P445261640176018825

/-! ## A101122.P12674897705776752072

`A036987(n)*A101121(A275314(n+1))`
-/

namespace A101122.P12674897705776752072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n * A101121 (A275314 (n + 1)).toNat

end

end A101122.P12674897705776752072

/-!
# A101123: Numbers k for which 7*k + 11 is prime.

The programs for A101123, the canonical program `A101123.P11429342087697624490` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101123 has offset 1).

The definition of A101123 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101123.P11429342087697624490

`A024902(1+n)-1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A101123

/-- `A024902(1+n)-1` -/
def P11429342087697624490.Spec : Prop :=
  ∀ n, P11429342087697624490.a n = A101123 (n + 1)

theorem P11429342087697624490.correct : P11429342087697624490.Spec := by
  intro n
  simp only [A101123, Nat.add_sub_cancel]

end A101123

/-! ## A101123.P6589002583643051982

`xor(1, A024902(n+1))`
-/

namespace A101123.P6589002583643051982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A024902 (n + 1))

end

end A101123.P6589002583643051982

namespace A101123

/-- `xor(1, A024902(n+1))` -/
def P6589002583643051982.Spec : Prop :=
  ∀ n, P6589002583643051982.a n = A101123 (n + 1)

end A101123

/-! ## A101123.P35333822943169014

`(A111517(1+n)-3)/2`
-/

namespace A101123.P35333822943169014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111517 (1 + n) - 3 : ℚ) / 2

end

end A101123.P35333822943169014

namespace A101123

/-- `(A111517(1+n)-3)/2` -/
def P35333822943169014.Spec : Prop :=
  ∀ n, P35333822943169014.a n = (A101123 (n + 1) : ℚ)

end A101123

/-! ## A101123.P4850472354817567624

`lt[A001222(7*n+11), 2]`
-/

namespace A101123.P4850472354817567624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (7 * n + 11)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A101123.P4850472354817567624

namespace A101123

/-- `lt[A001222(7*n+11), 2]` -/
def P4850472354817567624.Spec : Prop :=
  ∀ n, (P4850472354817567624.a n : ℤ) = A101123 (n + 1)

end A101123

/-! ## A101123.P2375969534310307765

`lt[A000005(7*n+11), 3]`
-/

namespace A101123.P2375969534310307765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (7 * n + 11)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A101123.P2375969534310307765

namespace A101123

/-- `lt[A000005(7*n+11), 3]` -/
def P2375969534310307765.Spec : Prop :=
  ∀ n, (P2375969534310307765.a n : ℤ) = A101123 (n + 1)

end A101123

/-! ## A101123.P442733644361826000

`eq[2, A000005(7*(n+1)+4)]`
-/

namespace A101123.P442733644361826000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (7 * (n + 1) + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A101123.P442733644361826000

namespace A101123

/-- `eq[2, A000005(7*(n+1)+4)]` -/
def P442733644361826000.Spec : Prop :=
  ∀ n, (P442733644361826000.a n : ℤ) = A101123 (n + 1)

end A101123

/-! ## A101123.P9675239294106736599

`eq[1, A001222(6*n+11+n)]`
-/

namespace A101123.P9675239294106736599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (6 * n + 11 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A101123.P9675239294106736599

namespace A101123

/-- `eq[1, A001222(6*n+11+n)]` -/
def P9675239294106736599.Spec : Prop :=
  ∀ n, (P9675239294106736599.a n : ℤ) = A101123 (n + 1)

end A101123

/-! ## A101123.P12829550825840824927

`lt[n+2, A020639(7*n+4)]-1`
-/

namespace A101123.P12829550825840824927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (7 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 1

end

end A101123.P12829550825840824927

namespace A101123

/-- `lt[n+2, A020639(7*n+4)]-1` -/
def P12829550825840824927.Spec : Prop :=
  ∀ n, P12829550825840824927.a n = A101123 (n + 1)

end A101123

/-! ## A101123.P7267049522507112846

`lt[n+3, A020639(5*(n+2)+2*n+1)]`
-/

namespace A101123.P7267049522507112846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (5 * (n + 2) + (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A101123.P7267049522507112846

namespace A101123

/-- `lt[n+3, A020639(5*(n+2)+2*n+1)]` -/
def P7267049522507112846.Spec : Prop :=
  ∀ n, (P7267049522507112846.a n : ℤ) = A101123 (n + 1)

end A101123

/-! ## A101123.P303111565763739872

`comp[A153350(n+1)]`
-/

namespace A101123.P303111565763739872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153350 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A101123.P303111565763739872

namespace A101123

/-- `comp[A153350(n+1)]` -/
def P303111565763739872.Spec : Prop :=
  ∀ n, (P303111565763739872.a n : ℤ) = A101123 (n + 1)

end A101123

/-! ## A101123.P12139111847895290923

`lt[∏{e}[7*n+11, #+1]-1, 2]`
-/

namespace A101123.P12139111847895290923
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * n + 11

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ) - 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A101123.P12139111847895290923

namespace A101123

/-- `lt[∏{e}[7*n+11, #+1]-1, 2]` -/
def P12139111847895290923.Spec : Prop :=
  ∀ n, (P12139111847895290923.a n : ℤ) = A101123 (n + 1)

end A101123

/-! ## A101123.P752637547167781109

`eq[1, ∑{e}[abs(3*n-A008592(n+1))+1, #]]`
-/

namespace A101123.P752637547167781109
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * n : ℤ) - A008592 (n + 1)| + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A101123.P752637547167781109

namespace A101123

/-- `eq[1, ∑{e}[abs(3*n-A008592(n+1))+1, #]]` -/
def P752637547167781109.Spec : Prop :=
  ∀ n, (P752637547167781109.a n : ℤ) = A101123 (n + 1)

end A101123

/-! ## A101123.P4282205163678802456

`A004442(A024902(n+1))`
-/

namespace A101123.P4282205163678802456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A024902 (n + 1)).toNat

end

end A101123.P4282205163678802456

namespace A101123

/-- `A004442(A024902(n+1))` -/
def P4282205163678802456.Spec : Prop :=
  ∀ n, P4282205163678802456.a n = A101123 (n + 1)

end A101123

/-! ## A101123.P12485888515243113953

`eq[1, A001222(A017029(n))]-1`
-/

namespace A101123.P12485888515243113953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A017029 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A101123.P12485888515243113953

namespace A101123

/-- `eq[1, A001222(A017029(n))]-1` -/
def P12485888515243113953.Spec : Prop :=
  ∀ n, P12485888515243113953.a n = A101123 (n + 1)

end A101123

/-! ## A101123.P14179872452402246500

`record[A171435(2*(n+1))-A171435(A017029(n+1))]`
-/

namespace A101123.P14179872452402246500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (2 * (n + 1)) - A171435 (A017029 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101123.P14179872452402246500

namespace A101123

/-- `record[A171435(2*(n+1))-A171435(A017029(n+1))]` -/
def P14179872452402246500.Spec : Prop :=
  ∀ n, P14179872452402246500.a n = A101123 (n + 1)

end A101123

/-! ## A101123.P5569511394403125663

`A097065(A111517(n+1))`
-/

namespace A101123.P5569511394403125663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097065 (A111517 (n + 1)).toNat

end

end A101123.P5569511394403125663

namespace A101123

/-- `A097065(A111517(n+1))` -/
def P5569511394403125663.Spec : Prop :=
  ∀ n, P5569511394403125663.a n = A101123 (n + 1)

end A101123

/-! ## A101123.P12795413402590832823

`A004524(A111517(n+1)-1)`
-/

namespace A101123.P12795413402590832823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A111517 (n + 1) - 1).toNat

end

end A101123.P12795413402590832823

namespace A101123

/-- `A004524(A111517(n+1)-1)` -/
def P12795413402590832823.Spec : Prop :=
  ∀ n, P12795413402590832823.a n = A101123 (n + 1)

end A101123

/-! ## A101123.P5414625374606911862

`and(A024902(n+1), A228038(n+2))`
-/

namespace A101123.P5414625374606911862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A024902 (n + 1)) (A228038 (n + 2))

end

end A101123.P5414625374606911862

namespace A101123

/-- `and(A024902(n+1), A228038(n+2))` -/
def P5414625374606911862.Spec : Prop :=
  ∀ n, P5414625374606911862.a n = A101123 (n + 1)

end A101123

/-! ## A101123.P13122243943533256233

`eq[1, A032741(7*(n+1)-3)]-1`
-/

namespace A101123.P13122243943533256233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (7 * (n + 1) - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A101123.P13122243943533256233

namespace A101123

/-- `eq[1, A032741(7*(n+1)-3)]-1` -/
def P13122243943533256233.Spec : Prop :=
  ∀ n, P13122243943533256233.a n = A101123 (n + 1)

end A101123

/-! ## A101123.P12901886181401589315

`and(A024902(n+1), A158525(n+4))`
-/

namespace A101123.P12901886181401589315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A024902 (n + 1)) (A158525 (n + 4))

end

end A101123.P12901886181401589315

namespace A101123

/-- `and(A024902(n+1), A158525(n+4))` -/
def P12901886181401589315.Spec : Prop :=
  ∀ n, P12901886181401589315.a n = A101123 (n + 1)

end A101123

/-!
# A101124: Number triangle associated to Chebyshev polynomials of first kind.

The programs for A101124, there is no canonical definition to state claims against.
-/

/-! ## A101124.P9377308541665594178

`A322836(∑[char[∑[n]]]²-n-1)`
-/

namespace A101124.P9377308541665594178
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322836 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) - 1).toNat

end

end A101124.P9377308541665594178

/-!
# A101125: Row sums of a Chebyshev number triangle.

The programs for A101125, there is no canonical definition to state claims against.
-/

/-! ## A101125.P16923760351218332369

`A116045(A304201(n))`
-/

namespace A101125.P16923760351218332369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116045 (A304201 n).toNat

end

end A101125.P16923760351218332369

/-! ## A101125.P18072831224382539881

`A000961(C(A000682(n+1), A344612(3*n+4)))`
-/

namespace A101125.P18072831224382539881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (Nat.choose (A000682 (n + 1)).toNat (A344612 (3 * n + 4)).toNat)

end

end A101125.P18072831224382539881

/-!
# A101127: McKay-Thompson series of class 12D for the Monster group.

The programs for A101127, there is no canonical definition to state claims against.
-/

/-! ## A101127.P18336947817194920362

`abs(A007259(n))`
-/

namespace A101127.P18336947817194920362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A007259 n|

end

end A101127.P18336947817194920362

/-! ## A101127.P14540963961576610916

`A007259(n)*A033999(n)`
-/

namespace A101127.P14540963961576610916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007259 n * A033999 n

end

end A101127.P14540963961576610916

/-! ## A101127.P704175505771627362

`gcd(A000038(n), A007259(n))`
-/

namespace A101127.P704175505771627362
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A007259 n)

end

end A101127.P704175505771627362

/-! ## A101127.P7927887882220496443

`lcm(A000034(n), A007259(n))`
-/

namespace A101127.P7927887882220496443
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A007259 n)

end

end A101127.P7927887882220496443

/-! ## A101127.P829874473170885452

`A007259(n)*A057077(2*n)`
-/

namespace A101127.P829874473170885452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007259 n * A057077 (2 * n)

end

end A101127.P829874473170885452

/-! ## A101127.P16724068362020819425

`∑{#}[n, A112160(#)*A112160(n-#)]`
-/

namespace A101127.P16724068362020819425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A112160 k * A112160 (n - k)

end

end A101127.P16724068362020819425

/-!
# A101128: Indices of primes in sequence defined by A(0) = 71, A(n) = 10*A(n-1) - 9 for n > 0.

The programs for A101128, there is no canonical definition to state claims against.
-/

/-! ## A101128.P14644069184037461228

`A056804(n+1)-1`
-/

namespace A101128.P14644069184037461228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056804 (n + 1) - 1

end

end A101128.P14644069184037461228

/-! ## A101128.P12219659362546228304

`record[Δ[A056804(A152271(n))]]`
-/

namespace A101128.P12219659362546228304
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056804 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101128.P12219659362546228304

/-! ## A101128.P5467933146858324950

`record[Δ[A056804(A158416(n))]]`
-/

namespace A101128.P5467933146858324950
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056804 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101128.P5467933146858324950

/-! ## A101128.P2243574948239040456

`record[A056804(A193592(n))-1]`
-/

namespace A101128.P2243574948239040456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056804 (A193592 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101128.P2243574948239040456

/-! ## A101128.P13735931974592490239

`record[A056804(A324347(n))-1]`
-/

namespace A101128.P13735931974592490239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056804 (A324347 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101128.P13735931974592490239

/-!
# A101129: Indices of primes in sequence defined by A(0) = 73, A(n) = 10*A(n-1) - 27 for n > 0.

The programs for A101129, there is no canonical definition to state claims against.
-/

/-! ## A101129.P5399604718147110558

`A097970(n+1)-1`
-/

namespace A101129.P5399604718147110558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097970 (n + 1) - 1

end

end A101129.P5399604718147110558

/-! ## A101129.P18206187208662441412

`record[Δ[A097970(A152271(n))]]`
-/

namespace A101129.P18206187208662441412
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097970 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101129.P18206187208662441412

/-! ## A101129.P13726508559131304639

`A001478(n+1)+A097970(n+1)+n`
-/

namespace A101129.P13726508559131304639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + (A097970 (n + 1) + (n : ℤ))

end

end A101129.P13726508559131304639

/-!
# A101130: Indices of primes in sequence defined by A(0) = 79, A(k) = 10*A(k-1) - 81 for k > 0.

The programs for A101130, there is no canonical definition to state claims against.
-/

/-! ## A101130.P6761955085076036155

`A097954(n+1)-1`
-/

namespace A101130.P6761955085076036155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097954 (n + 1) - 1

end

end A101130.P6761955085076036155

/-! ## A101130.P4461893537974227781

`A023443(A097954(n+1))`
-/

namespace A101130.P4461893537974227781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A097954 (n + 1)).toNat

end

end A101130.P4461893537974227781

/-!
# A101131: Indices of primes in sequence defined by A(0) = 73, A(n) = 10*A(n-1) - 17 for n > 0.

The programs for A101131, there is no canonical definition to state claims against.
-/

/-! ## A101131.P8957543539632426199

`A103050(n+1)-1`
-/

namespace A101131.P8957543539632426199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103050 (n + 1) - 1

end

end A101131.P8957543539632426199

/-! ## A101131.P8599979983966857509

`record[Δ[A103050(A152271(n))]]`
-/

namespace A101131.P8599979983966857509
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103050 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101131.P8599979983966857509

/-! ## A101131.P15848300419457843099

`record[Δ[A103050(A181935(n))]]`
-/

namespace A101131.P15848300419457843099
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103050 (A181935 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101131.P15848300419457843099

/-!
# A101132: Indices of primes in sequence defined by A(0) = 79, A(n) = 10*A(n-1) - 71 for n > 0.

The programs for A101132, there is no canonical definition to state claims against.
-/

/-! ## A101132.P3104438061354971085

`A103051(n+1)-1`
-/

namespace A101132.P3104438061354971085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103051 (n + 1) - 1

end

end A101132.P3104438061354971085

/-! ## A101132.P8686987123417447693

`A134824(n+2)+A103051(n+1)`
-/

namespace A101132.P8686987123417447693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134824 (n + 2) + A103051 (n + 1)

end

end A101132.P8686987123417447693

/-! ## A101132.P6079322549155021871

`A153881(2*(n+2))+A103051(n+1)`
-/

namespace A101132.P6079322549155021871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (2 * (n + 2)) + A103051 (n + 1)

end

end A101132.P6079322549155021871

/-! ## A101132.P7391207254671655119

`A106400(A000079(n))+A103051(n+1)`
-/

namespace A101132.P7391207254671655119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (A000079 n).toNat + A103051 (n + 1)

end

end A101132.P7391207254671655119

/-! ## A101132.P9767270713050536023

`A118830(A109613(n))+A103051(n+1)`
-/

namespace A101132.P9767270713050536023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118830 (A109613 n).toNat + A103051 (n + 1)

end

end A101132.P9767270713050536023

/-!
# A101133: Indices of primes in sequence defined by A(0) = 71, A(n) = 10*A(n-1) + 11 for n > 0.

The programs for A101133, there is no canonical definition to state claims against.
-/

/-! ## A101133.P8786669590976380352

`A103052(n+1)-1`
-/

namespace A101133.P8786669590976380352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103052 (n + 1) - 1

end

end A101133.P8786669590976380352

/-! ## A101133.P16693515050586365224

`A103115(floor(n/10))+A103052(n+1)`
-/

namespace A101133.P16693515050586365224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103115 ⌊(n : ℚ) / 10⌋.toNat + A103052 (n + 1)

end

end A101133.P16693515050586365224

/-! ## A101133.P12441616283225636931

`A153881(2*n+3)+A103052(n+1)`
-/

namespace A101133.P12441616283225636931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (2 * n + 3) + A103052 (n + 1)

end

end A101133.P12441616283225636931

/-! ## A101133.P1461055679987792847

`A131505(A016754(n))+A103052(n+1)`
-/

namespace A101133.P1461055679987792847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131505 (A016754 n).toNat + A103052 (n + 1)

end

end A101133.P1461055679987792847

/-! ## A101133.P3465268762124196488

`A131505(A017533(n))+A103052(n+1)`
-/

namespace A101133.P3465268762124196488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131505 (A017533 n).toNat + A103052 (n + 1)

end

end A101133.P3465268762124196488

/-!
# A101134: Indices of primes in sequence defined by A(0) = 73, A(n) = 10*A(n-1) - 7 for n > 0.

The programs for A101134, there is no canonical definition to state claims against.
-/

/-! ## A101134.P14098208054818856721

`A103053(n+1)-1`
-/

namespace A101134.P14098208054818856721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103053 (n + 1) - 1

end

end A101134.P14098208054818856721

/-! ## A101134.P16521058022778681035

`record[Δ[A103053(A152271(n))]]`
-/

namespace A101134.P16521058022778681035
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103053 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101134.P16521058022778681035

/-! ## A101134.P10414599993995141020

`A134824(n+2)+A103053(n+1)`
-/

namespace A101134.P10414599993995141020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134824 (n + 2) + A103053 (n + 1)

end

end A101134.P10414599993995141020

/-! ## A101134.P11418420025589213280

`A103053(n+1)+A001478(n+1)+n`
-/

namespace A101134.P11418420025589213280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103053 (n + 1) + A001478 (n + 1) + (n : ℤ)

end

end A101134.P11418420025589213280

/-! ## A101134.P11096816531341719935

`A110514(A001844(n))+A103053(n+1)`
-/

namespace A101134.P11096816531341719935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110514 (A001844 n).toNat + A103053 (n + 1)

end

end A101134.P11096816531341719935

/-!
# A101135: a(1)=1. a(n) = a(n-1) + sum of the squares which are among the first (n-1) terms of the sequence.

The programs for A101135, there is no canonical definition to state claims against.
-/

/-! ## A101135.P1148498509440876206

`∑[A134202(A060143(n)!)]`
-/

namespace A101135.P1148498509440876206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134202 (Nat.factorial (A060143 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101135.P1148498509440876206

/-!
# A101136: Indices of primes in sequence defined by A(0) = 79, A(n) = 10*A(n-1) - 61 for n > 0.

The programs for A101136, there is no canonical definition to state claims against.
-/

/-! ## A101136.P16889064860085768161

`A103054(n+1)-1`
-/

namespace A101136.P16889064860085768161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103054 (n + 1) - 1

end

end A101136.P16889064860085768161

/-! ## A101136.P7876717728821064792

`A153881(n+2)+A103054(n+1)`
-/

namespace A101136.P7876717728821064792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (n + 2) + A103054 (n + 1)

end

end A101136.P7876717728821064792

/-! ## A101136.P7356057698075092566

`A105812(2*(n+2))+A103054(n+1)`
-/

namespace A101136.P7356057698075092566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105812 (2 * (n + 2)) + A103054 (n + 1)

end

end A101136.P7356057698075092566

/-! ## A101136.P234011515048114160

`A260447(Δ[floor(ϕ*n)])+A103054(n+1)`
-/

namespace A101136.P234011515048114160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260447 (f1 (n + 1) - f1 n).toNat + A103054 (n + 1)

end

end A101136.P234011515048114160

/-! ## A101136.P9008846265809271555

`A110315(A055801(n))+A103054(n+1)`
-/

namespace A101136.P9008846265809271555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110315 (A055801 n).toNat + A103054 (n + 1)

end

end A101136.P9008846265809271555

/-!
# A101137: Indices of primes in sequence defined by A(0) = 71, A(n) = 10*A(n-1) + 21 for n > 0.

The programs for A101137, there is no canonical definition to state claims against.
-/

/-! ## A101137.P14359435153479050868

`A103055(n+1)-1`
-/

namespace A101137.P14359435153479050868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103055 (n + 1) - 1

end

end A101137.P14359435153479050868

/-! ## A101137.P1827010378304712959

`A023443(A103055(n+1))`
-/

namespace A101137.P1827010378304712959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A103055 (n + 1)).toNat

end

end A101137.P1827010378304712959

/-!
# A101138: Indices of primes in sequence defined by A(0) = 79, A(n) = 10*A(n-1) - 51 for n > 0.

The programs for A101138, there is no canonical definition to state claims against.
-/

/-! ## A101138.P14745667090550481403

`A103056(n+2)-1`
-/

namespace A101138.P14745667090550481403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103056 (n + 2) - 1

end

end A101138.P14745667090550481403

/-! ## A101138.P8197049234292896389

`∑[Δ[A103056(n+1)]%A002275(2*n+1)]`
-/

namespace A101138.P8197049234292896389
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103056 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A002275 (2 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101138.P8197049234292896389

/-! ## A101138.P7138328451208004426

`A023443(A103056(n+2))`
-/

namespace A101138.P7138328451208004426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A103056 (n + 2)).toNat

end

end A101138.P7138328451208004426

/-!
# A101139: Indices of primes in sequence defined by A(0) = 71, A(n) = 10*A(n-1) + 31 for n > 0.

The programs for A101139, there is no canonical definition to state claims against.
-/

/-! ## A101139.P2340356007457716569

`A103057(n+1)-1`
-/

namespace A101139.P2340356007457716569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103057 (n + 1) - 1

end

end A101139.P2340356007457716569

/-! ## A101139.P10526769531957077717

`record[A103057(A141256(n))-1]`
-/

namespace A101139.P10526769531957077717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103057 (A141256 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101139.P10526769531957077717

/-! ## A101139.P5704575848280331444

`A308778(n²)+A103057(n+1)`
-/

namespace A101139.P5704575848280331444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308778 (n ^ 2) + A103057 (n + 1)

end

end A101139.P5704575848280331444

/-! ## A101139.P13443414609875963232

`A153881(2*n+3)+A103057(n+1)`
-/

namespace A101139.P13443414609875963232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (2 * n + 3) + A103057 (n + 1)

end

end A101139.P13443414609875963232

/-!
# A101140: Indices of primes in sequence defined by A(0) = 73, A(n) = 10*A(n-1) + 13 for n > 0.

The programs for A101140, there is no canonical definition to state claims against.
-/

/-! ## A101140.P2665419022842486353

`A103058(n+1)-1`
-/

namespace A101140.P2665419022842486353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103058 (n + 1) - 1

end

end A101140.P2665419022842486353

/-! ## A101140.P5434998326276577197

`record[Δ[A103058(A051340(n))]]`
-/

namespace A101140.P5434998326276577197
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103058 (A051340 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101140.P5434998326276577197

/-! ## A101140.P2606269233622005044

`record[Δ[A103058(A099246(n))]]`
-/

namespace A101140.P2606269233622005044
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103058 (A099246 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101140.P2606269233622005044

/-!
# A101142: Indices of primes in sequence defined by A(0) = 79, A(n) = 10*A(n-1) - 41 for n > 0.

The programs for A101142, there is no canonical definition to state claims against.
-/

/-! ## A101142.P12592390193011716633

`A103059(n+1)-1`
-/

namespace A101142.P12592390193011716633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103059 (n + 1) - 1

end

end A101142.P12592390193011716633

/-! ## A101142.P8882760265346530907

`A308778(n²)+A103059(n+1)`
-/

namespace A101142.P8882760265346530907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308778 (n ^ 2) + A103059 (n + 1)

end

end A101142.P8882760265346530907

/-! ## A101142.P5734219047307034478

`A134824(n+2)+A103059(n+1)`
-/

namespace A101142.P5734219047307034478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134824 (n + 2) + A103059 (n + 1)

end

end A101142.P5734219047307034478

/-! ## A101142.P16946267560471484

`A256448(2^C(n, 59))+A103059(n+1)`
-/

namespace A101142.P16946267560471484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256448 (2 ^ Nat.choose n 59) + A103059 (n + 1)

end

end A101142.P16946267560471484

/-! ## A101142.P3562853948788654054

`A166711(3*(n+1))+A103059(n+1)+n`
-/

namespace A101142.P3562853948788654054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166711 (3 * (n + 1)) + (A103059 (n + 1) + (n : ℤ))

end

end A101142.P3562853948788654054

/-!
# A101143: Indices of primes in sequence defined by A(0) = 71, A(n) = 10*A(n-1) + 41 for n > 0.

The programs for A101143, there is no canonical definition to state claims against.
-/

/-! ## A101143.P1920770535321105609

`A103060(n+1)-1`
-/

namespace A101143.P1920770535321105609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103060 (n + 1) - 1

end

end A101143.P1920770535321105609

/-! ## A101143.P3819421694802417183

`record[Δ[A103060(A158416(n))]]`
-/

namespace A101143.P3819421694802417183
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103060 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101143.P3819421694802417183

/-!
# A101144: Indices of primes in sequence defined by A(0) = 73, A(n) = 10*A(n-1) + 23 for n > 0.

The programs for A101144, there is no canonical definition to state claims against.
-/

/-! ## A101144.P15536512249334866972

`A103061(n+2)-1`
-/

namespace A101144.P15536512249334866972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103061 (n + 2) - 1

end

end A101144.P15536512249334866972

/-! ## A101144.P5941212340219283368

`∑[Δ[A103061(n+1)]%A000533(n)]`
-/

namespace A101144.P5941212340219283368
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103061 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A000533 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101144.P5941212340219283368

/-! ## A101144.P16853202575988232545

`A378645(3*n+4)+A103061(n+2)`
-/

namespace A101144.P16853202575988232545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378645 (3 * n + 4) + A103061 (n + 2)

end

end A101144.P16853202575988232545

/-! ## A101144.P11877241619291565333

`A228826(A067059(n))+A103061(n+2)`
-/

namespace A101144.P11877241619291565333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228826 (A067059 n).toNat + A103061 (n + 2)

end

end A101144.P11877241619291565333

/-! ## A101144.P3320065679157227937

`A354173(A300385(2*n+3))+A103061(n+2)`
-/

namespace A101144.P3320065679157227937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354173 (A300385 (2 * n + 3)).toNat + A103061 (n + 2)

end

end A101144.P3320065679157227937

/-!
# A101145: List of molecules in Hintze-Adami artificial chemistry (see comments for definition).

The programs for A101145, there is no canonical definition to state claims against.
-/

/-! ## A101145.P852969597387459793

`11*∑[A066657(A076113(n))]`
-/

namespace A101145.P852969597387459793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 (A076113 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101145.P852969597387459793

/-!
# A101146: Indices of primes in sequence defined by A(0) = 79, A(n) = 10*A(n-1) - 31 for n > 0.

The programs for A101146, there is no canonical definition to state claims against.
-/

/-! ## A101146.P7375946482572629746

`A103062(n+2)-1`
-/

namespace A101146.P7375946482572629746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103062 (n + 2) - 1

end

end A101146.P7375946482572629746

/-! ## A101146.P14070005045070219758

`xor(1, A103062(A028310(n+2)))`
-/

namespace A101146.P14070005045070219758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A103062 (A028310 (n + 2)).toNat)

end

end A101146.P14070005045070219758

/-! ## A101146.P14486916855953914460

`xor(1, A103062(A297280(n+2)))`
-/

namespace A101146.P14486916855953914460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A103062 (A297280 (n + 2)).toNat)

end

end A101146.P14486916855953914460

/-! ## A101146.P14826554475619258971

`xor(A103062(n+2), A103380(n+1))`
-/

namespace A101146.P14826554475619258971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A103062 (n + 2)) (A103380 (n + 1))

end

end A101146.P14826554475619258971

/-! ## A101146.P7288498991441122

`xor(A008683(4*(n+1))!, A103062(n+2))`
-/

namespace A101146.P7288498991441122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Nat.factorial (A008683 (4 * (n + 1))).toNat : ℤ) (A103062 (n + 2))

end

end A101146.P7288498991441122

/-!
# A101147: Indices of primes in sequence defined by A(0) = 71, A(n) = 10*A(n-1) + 51 for n > 0.

The programs for A101147, there is no canonical definition to state claims against.
-/

/-! ## A101147.P2340335060863360603

`A103063(n+2)-1`
-/

namespace A101147.P2340335060863360603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103063 (n + 2) - 1

end

end A101147.P2340335060863360603

/-! ## A101147.P1680299063902487036

`A260196(n+2)+A103063(n+2)`
-/

namespace A101147.P1680299063902487036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 (n + 2) + A103063 (n + 2)

end

end A101147.P1680299063902487036

/-! ## A101147.P2084590916007415321

`A153881(2*n+3)+A103063(n+2)`
-/

namespace A101147.P2084590916007415321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (2 * n + 3) + A103063 (n + 2)

end

end A101147.P2084590916007415321

/-! ## A101147.P11665600746008980487

`A110315(2*n+1)+A103063(n+2)+n`
-/

namespace A101147.P11665600746008980487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110315 (2 * n + 1) + (A103063 (n + 2) + (n : ℤ))

end

end A101147.P11665600746008980487

/-! ## A101147.P10893590969237011886

`A114592(A000040(n+1))+A103063(n+2)`
-/

namespace A101147.P10893590969237011886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114592 (A000040 (n + 1)).toNat + A103063 (n + 2)

end

end A101147.P10893590969237011886

/-!
# A101148: Indices of primes in sequence defined by A(0) = 73, A(n) = 10*A(n-1) + 33 for n > 0.

The programs for A101148, there is no canonical definition to state claims against.
-/

/-! ## A101148.P8649340099925106766

`A103064(n+1)-1`
-/

namespace A101148.P8649340099925106766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103064 (n + 1) - 1

end

end A101148.P8649340099925106766

/-! ## A101148.P9751814005044181151

`record[Δ[A103064(A152271(n))]]`
-/

namespace A101148.P9751814005044181151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103064 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101148.P9751814005044181151

/-!
# A101150: Indices of primes in sequence defined by A(0) = 79, A(n) = 10*A(n-1) - 21 for n > 0.

The programs for A101150, there is no canonical definition to state claims against.
-/

/-! ## A101150.P9994041103175490061

`A103065(n+1)-1`
-/

namespace A101150.P9994041103175490061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103065 (n + 1) - 1

end

end A101150.P9994041103175490061

/-! ## A101150.P926252089647119267

`record[A103065(A324347(n))-1]`
-/

namespace A101150.P926252089647119267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103065 (A324347 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101150.P926252089647119267

/-! ## A101150.P9022802304334977524

`A023443(A103065(n+1))`
-/

namespace A101150.P9022802304334977524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A103065 (n + 1)).toNat

end

end A101150.P9022802304334977524

/-!
# A101151: Indices of primes in sequence defined by A(0) = 73, A(n) = 10*A(n-1) + 53 for n > 0.

The programs for A101151, there is no canonical definition to state claims against.
-/

/-! ## A101151.P5408646827616804806

`A103066(n+2)-1`
-/

namespace A101151.P5408646827616804806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103066 (n + 2) - 1

end

end A101151.P5408646827616804806

/-! ## A101151.P15522319315854501281

`A153881(n+2)+A103066(n+2)`
-/

namespace A101151.P15522319315854501281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (n + 2) + A103066 (n + 2)

end

end A101151.P15522319315854501281

/-! ## A101151.P10698661851926611053

`∑[Δ[A103066(n+1)]%A000533(n)]`
-/

namespace A101151.P10698661851926611053
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103066 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A000533 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101151.P10698661851926611053

/-! ## A101151.P318408026282012408

`A103115(A052605(C(n, 11)))+A103066(n+2)`
-/

namespace A101151.P318408026282012408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103115 (A052605 (Nat.choose n 11)).toNat + A103066 (n + 2)

end

end A101151.P318408026282012408

/-!
# A101152: Nonnegative values x of solutions (x, y) to the Diophantine equation x^2+(x+569)^2 = y^2.

The programs for A101152, the canonical program `A101152.P9130423455693822452` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101152 has offset 1).

The definition of A101152 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 383 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101152.P15897503315292349063

`A118676(n+1)+A115135(n+1)-A129992(n+1)`
-/

namespace A101152.P15897503315292349063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118676 (n + 1) + A115135 (n + 1) - A129992 (n + 1)

end

end A101152.P15897503315292349063

namespace A101152

/-- `A118676(n+1)+A115135(n+1)-A129992(n+1)` -/
def P15897503315292349063.Spec : Prop :=
  ∀ n, P15897503315292349063.a n = A101152 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15897503315292349063.correct : P15897503315292349063.Spec := by
  intro n
  simp only [A101152, Nat.add_sub_cancel, A101152.P15897503315292349063.a, A101152.P9130423455693822452.a, A115135, A115135.P10370817073513357646.a, A118676, A118676.P10706902638805042976.a, A129640, A129640.P2138394427975730016.a, A129992, A129992.P11505391980868388180.a, A130610, A130610.P2162091638436673758.a, A157119, A157119.P18206226386205261388.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A101152

/-! ## A101152.P45082752261315136

`A118676(n+1)+A129725(n+1)-A118674(n+1)`
-/

namespace A101152.P45082752261315136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118676 (n + 1) + (A129725 (n + 1) - A118674 (n + 1))

end

end A101152.P45082752261315136

namespace A101152

/-- `A118676(n+1)+A129725(n+1)-A118674(n+1)` -/
def P45082752261315136.Spec : Prop :=
  ∀ n, P45082752261315136.a n = A101152 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P45082752261315136.correct : P45082752261315136.Spec := by
  intro n
  simp only [A101152, Nat.add_sub_cancel, A101152.P45082752261315136.a, A101152.P9130423455693822452.a, A118674, A118674.P5978535402460963575.a, A118676, A118676.P10706902638805042976.a, A129640, A129640.P2138394427975730016.a, A129725, A129725.P10096754800279936803.a, A130610, A130610.P2162091638436673758.a, A157119, A157119.P18206226386205261388.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A101152

/-! ## A101152.P9130423455693822452

`A130610(n+1)+A129640(n+1)-A157119(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101152

/-- `A130610(n+1)+A129640(n+1)-A157119(n+1)` -/
def P9130423455693822452.Spec : Prop :=
  ∀ n, P9130423455693822452.a n = A101152 (n + 1)

theorem P9130423455693822452.correct : P9130423455693822452.Spec := by
  intro n
  simp only [A101152, Nat.add_sub_cancel]

end A101152

/-! ## A101152.P14863685356731636407

`A207061(n+1)+A130608(n+1)-A118674(n+1)`
-/

namespace A101152.P14863685356731636407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207061 (n + 1) + A130608 (n + 1) - A118674 (n + 1)

end

end A101152.P14863685356731636407

namespace A101152

/-- `A207061(n+1)+A130608(n+1)-A118674(n+1)` -/
def P14863685356731636407.Spec : Prop :=
  ∀ n, P14863685356731636407.a n = A101152 (n + 1)

end A101152

/-!
# A101153: Indices of primes in sequence defined by A(0) = 79, A(n) = 10*A(n-1) - 1 for n > 0.

The programs for A101153, there is no canonical definition to state claims against.
-/

/-! ## A101153.P7739803837785349200

`A103067(n+1)-1`
-/

namespace A101153.P7739803837785349200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103067 (n + 1) - 1

end

end A101153.P7739803837785349200

/-! ## A101153.P8160050656893052126

`record[Δ[A103067(A152271(n))]]`
-/

namespace A101153.P8160050656893052126
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103067 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101153.P8160050656893052126

/-! ## A101153.P6589162352562266967

`record[A103067(A263131(n))-1]`
-/

namespace A101153.P6589162352562266967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103067 (A263131 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101153.P6589162352562266967

/-! ## A101153.P3316013014558509804

`record[Δ[A103067(A260438(n+1))]]`
-/

namespace A101153.P3316013014558509804
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103067 (A260438 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101153.P3316013014558509804

/-! ## A101153.P1656553429317743270

`A308778(n²)+A103067(n+1)`
-/

namespace A101153.P1656553429317743270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308778 (n ^ 2) + A103067 (n + 1)

end

end A101153.P1656553429317743270

/-!
# A101154: Indices of primes in sequence defined by A(0) = 71, A(n) = 10*A(n-1) + 81 for n > 0.

The programs for A101154, there is no canonical definition to state claims against.
-/

/-! ## A101154.P16007019115948184072

`A103068(n+1)-1`
-/

namespace A101154.P16007019115948184072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103068 (n + 1) - 1

end

end A101154.P16007019115948184072

/-! ## A101154.P6453651107618589571

`record[Δ[A103068(A152271(n))]]`
-/

namespace A101154.P6453651107618589571
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103068 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101154.P6453651107618589571

/-! ## A101154.P11755124469002217399

`record[A103068(A291769(n))-1]`
-/

namespace A101154.P11755124469002217399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103068 (A291769 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101154.P11755124469002217399

/-!
# A101155: Indices of primes in sequence defined by A(0) = 73, A(n) = 10*A(n-1) + 63 for n > 0.

The programs for A101155, there is no canonical definition to state claims against.
-/

/-! ## A101155.P9525170831083726615

`A099190(n+1)-1`
-/

namespace A101155.P9525170831083726615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099190 (n + 1) - 1

end

end A101155.P9525170831083726615

/-! ## A101155.P7110667602070518433

`record[Δ[A099190(A152271(n))]]`
-/

namespace A101155.P7110667602070518433
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099190 (A152271 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101155.P7110667602070518433

/-! ## A101155.P4087289750399291991

`record[Δ[A099190(A158416(n))]]`
-/

namespace A101155.P4087289750399291991
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099190 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101155.P4087289750399291991

/-! ## A101155.P13163777084237692730

`record[Δ[A099190(A210959(n+1))]]`
-/

namespace A101155.P13163777084237692730
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099190 (A210959 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101155.P13163777084237692730

/-!
# A101156: a(n) = 2*Fibonacci(n) + 8*Fibonacci(n-5).

The programs for A101156, the canonical program `A101156.P10211239756045113296` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101156 has offset 5).

The definition of A101156 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A000045(n+5)+8*A000045(n)` (program `A101156.P10211239756045113296`, by `A101156.P10211239756045113296.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101156.P6269815084812291375

`ogf((10+14x)/(1-x-x^2))`
-/

namespace A101156.P6269815084812291375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, 14] [1, -1, -1] n

end

end A101156.P6269815084812291375

namespace A101156

/-- `ogf((10+14x)/(1-x-x^2))` -/
def P6269815084812291375.Spec : Prop :=
  ∀ n, P6269815084812291375.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6269815084812291375.correct : P6269815084812291375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P6269815084812291375.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a]

end A101156

/-! ## A101156.P4643517739568143560

`a(n-1)+a(n-2)` with `a(0)=10, a(1)=24`
-/

namespace A101156.P4643517739568143560
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [10, 24] fun n a =>
  a (n - 1) + a (n - 2)

end

end A101156.P4643517739568143560

namespace A101156

/-- `a(n-1)+a(n-2)` -/
def P4643517739568143560.Spec : Prop :=
  ∀ n, (P4643517739568143560.a n : ℤ) = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4643517739568143560.correct : P4643517739568143560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P4643517739568143560.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a]

end A101156

/-! ## A101156.P10211239756045113296

`2*A000045(n+5)+8*A000045(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101156

/-- `2*A000045(n+5)+8*A000045(n)` -/
def P10211239756045113296.Spec : Prop :=
  ∀ n, P10211239756045113296.a n = A101156 (n + 5)

theorem P10211239756045113296.correct : P10211239756045113296.Spec := by
  intro n
  simp only [A101156, Nat.add_sub_cancel]

end A101156

/-! ## A101156.P4666440788998094450

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=4, a(1)=14`
-/

namespace A101156.P4666440788998094450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 14] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A101156.P4666440788998094450

namespace A101156

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P4666440788998094450.Spec : Prop :=
  ∀ n, P4666440788998094450.a n = A101156 (n + 5)

end A101156

/-! ## A101156.P13117497975106053778

`a(n-1)-(char[1]-a(n-2))` with `a(0)=10, a(1)=24`
-/

namespace A101156.P13117497975106053778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [10, 24] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A101156.P13117497975106053778

namespace A101156

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P13117497975106053778.Spec : Prop :=
  ∀ n, P13117497975106053778.a n = A101156 (n + 5)

end A101156

/-! ## A101156.P16968733942565582828

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=10, a(1)=24`

`floor` is left out, it is the identity on integers.
-/

namespace A101156.P16968733942565582828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10, 24] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A101156.P16968733942565582828

namespace A101156

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P16968733942565582828.Spec : Prop :=
  ∀ n, P16968733942565582828.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16968733942565582828.correct : P16968733942565582828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P16968733942565582828.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a]

end A101156

/-! ## A101156.P1426773804186057485

`2*A022137(n)`
-/

namespace A101156.P1426773804186057485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022137 n

end

end A101156.P1426773804186057485

namespace A101156

/-- `2*A022137(n)` -/
def P1426773804186057485.Spec : Prop :=
  ∀ n, P1426773804186057485.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1426773804186057485.correct : P1426773804186057485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P1426773804186057485.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022137, A022137.P8840843518044374614.a]

end A101156

/-! ## A101156.P13255125186222674762

`A022140(n)+A020712(n)`
-/

namespace A101156.P13255125186222674762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022140 n + A020712 n

end

end A101156.P13255125186222674762

namespace A101156

/-- `A022140(n)+A020712(n)` -/
def P13255125186222674762.Spec : Prop :=
  ∀ n, P13255125186222674762.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13255125186222674762.correct : P13255125186222674762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P13255125186222674762.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A020712, A020712.P17792486667251270204.a, A022140, A022140.P16595851793550894815.a]

end A101156

/-! ## A101156.P8566652029139421344

`A022138(n)+A022136(n)`
-/

namespace A101156.P8566652029139421344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022138 n + A022136 n

end

end A101156.P8566652029139421344

namespace A101156

/-- `A022138(n)+A022136(n)` -/
def P8566652029139421344.Spec : Prop :=
  ∀ n, P8566652029139421344.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8566652029139421344.correct : P8566652029139421344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P8566652029139421344.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022136, A022136.P11480540574135327618.a, A022138, A022138.P2384255640127107707.a, A000032, A000032.P8352177345629330861.a]

end A101156

/-! ## A101156.P4011772400368824386

`A022390(n)+A022113(n)`
-/

namespace A101156.P4011772400368824386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022390 n + A022113 n

end

end A101156.P4011772400368824386

namespace A101156

/-- `A022390(n)+A022113(n)` -/
def P4011772400368824386.Spec : Prop :=
  ∀ n, P4011772400368824386.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4011772400368824386.correct : P4011772400368824386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P4011772400368824386.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022113, A022113.P17723061418092029972.a, A022390, A022390.P7615081049216638561.a]

end A101156

/-! ## A101156.P2441373754099053460

`A022388(n)+A022131(n)`
-/

namespace A101156.P2441373754099053460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022388 n + A022131 n

end

end A101156.P2441373754099053460

namespace A101156

/-- `A022388(n)+A022131(n)` -/
def P2441373754099053460.Spec : Prop :=
  ∀ n, P2441373754099053460.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2441373754099053460.correct : P2441373754099053460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P2441373754099053460.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022131, A022131.P12698839390701528726.a, A022388, A022388.P5916021880425732869.a]

end A101156

/-! ## A101156.P11813188848451920240

`A022389(n)+A022379(n)`
-/

namespace A101156.P11813188848451920240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022389 n + A022379 n

end

end A101156.P11813188848451920240

namespace A101156

/-- `A022389(n)+A022379(n)` -/
def P11813188848451920240.Spec : Prop :=
  ∀ n, P11813188848451920240.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11813188848451920240.correct : P11813188848451920240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P11813188848451920240.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022379, A022379.P17167522457306540419.a, A022389, A022389.P8122599839796764298.a, A000032, A000032.P8352177345629330861.a]

end A101156

/-! ## A101156.P504577153072448651

`A156279(n)+A022372(n)`
-/

namespace A101156.P504577153072448651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156279 n + A022372 n

end

end A101156.P504577153072448651

namespace A101156

/-- `A156279(n)+A022372(n)` -/
def P504577153072448651.Spec : Prop :=
  ∀ n, P504577153072448651.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P504577153072448651.correct : P504577153072448651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P504577153072448651.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022372, A022372.P3318322918414077424.a, A156279, A156279.P9077705383115846954.a, A022100, A022100.P15671973216480644968.a]

end A101156

/-! ## A101156.P9314913419096846134

`A184959(n)+A022349(n)`
-/

namespace A101156.P9314913419096846134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184959 n + A022349 n

end

end A101156.P9314913419096846134

namespace A101156

/-- `A184959(n)+A022349(n)` -/
def P9314913419096846134.Spec : Prop :=
  ∀ n, P9314913419096846134.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9314913419096846134.correct : P9314913419096846134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P9314913419096846134.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022349, A022349.P10870212278406772653.a, A184959, A184959.P7984108584746166401.a]

end A101156

/-! ## A101156.P4542070819236497001

`A185691(n)+A022086(n)`
-/

namespace A101156.P4542070819236497001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185691 n + A022086 n

end

end A101156.P4542070819236497001

namespace A101156

/-- `A185691(n)+A022086(n)` -/
def P4542070819236497001.Spec : Prop :=
  ∀ n, P4542070819236497001.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4542070819236497001.correct : P4542070819236497001.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P4542070819236497001.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022086, A022086.P12032342305681498850.a, A185691, A185691.P5650969394531008940.a, A000032, A000032.P8352177345629330861.a, A187893, A187893.P11336405958645449488.a]

end A101156

/-! ## A101156.P13502775293730296742

`A190995(n)+A022107(n)`
-/

namespace A101156.P13502775293730296742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190995 n + A022107 n

end

end A101156.P13502775293730296742

namespace A101156

/-- `A190995(n)+A022107(n)` -/
def P13502775293730296742.Spec : Prop :=
  ∀ n, P13502775293730296742.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13502775293730296742.correct : P13502775293730296742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P13502775293730296742.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022107, A022107.P10338226301340057203.a, A190995, A190995.P18057764635252338058.a]

end A101156

/-! ## A101156.P5937963494026243004

`A190996(n)+A022351(n)`
-/

namespace A101156.P5937963494026243004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190996 n + A022351 n

end

end A101156.P5937963494026243004

namespace A101156

/-- `A190996(n)+A022351(n)` -/
def P5937963494026243004.Spec : Prop :=
  ∀ n, P5937963494026243004.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5937963494026243004.correct : P5937963494026243004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P5937963494026243004.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022351, A022351.P1553212968435598646.a, A190996, A190996.P13109645690583072028.a, A000032, A000032.P8352177345629330861.a]

end A101156

/-! ## A101156.P7789990364144300197

`A280154(n)+A022353(n)`
-/

namespace A101156.P7789990364144300197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280154 n + A022353 n

end

end A101156.P7789990364144300197

namespace A101156

/-- `A280154(n)+A022353(n)` -/
def P7789990364144300197.Spec : Prop :=
  ∀ n, P7789990364144300197.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7789990364144300197.correct : P7789990364144300197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P7789990364144300197.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022353, A022353.P4384315512974334384.a, A280154, A280154.P2275525319764460113.a, A000032, A000032.P8352177345629330861.a]

end A101156

/-! ## A101156.P16500100998739422759

`A097657(n)-A152163(n)`
-/

namespace A101156.P16500100998739422759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097657 n - A152163 n

end

end A101156.P16500100998739422759

namespace A101156

/-- `A097657(n)-A152163(n)` -/
def P16500100998739422759.Spec : Prop :=
  ∀ n, P16500100998739422759.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16500100998739422759.correct : P16500100998739422759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P16500100998739422759.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A097657, A097657.P2126889802834623100.a, A152163, A152163.P15912959983015136417.a]

end A101156

/-! ## A101156.P12975084565529482828

`A022105(n)+A022092(n+1)`
-/

namespace A101156.P12975084565529482828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022105 n + A022092 (n + 1)

end

end A101156.P12975084565529482828

namespace A101156

/-- `A022105(n)+A022092(n+1)` -/
def P12975084565529482828.Spec : Prop :=
  ∀ n, P12975084565529482828.a n = A101156 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12975084565529482828.correct : P12975084565529482828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101156] [A101156.P12975084565529482828.a, A101156.P10211239756045113296.a] [A000045, A000045.P11838749114346432762.a, A022092, A022092.P12154545116690058814.a, A022105, A022105.P6847273964616847296.a]

end A101156

/-!
# A101157: Let j be the smallest integer for which n+(n+1)+...+(n+j) is a square, say k^2; then a(n)=k.

The programs for A101157, there is no canonical definition to state claims against.
-/

/-! ## A101157.P1379768722828404244

`sqrt(A101158(1+n))`
-/

namespace A101157.P1379768722828404244
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A101158 (1 + n) : ℝ)

end

end A101157.P1379768722828404244

/-! ## A101157.P8973762712726412318

`root(A101158(n+1), 2)`
-/

namespace A101157.P8973762712726412318
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A101158 (n + 1) : ℝ) ^ (1 / (2 : ℝ))

end

end A101157.P8973762712726412318

/-! ## A101157.P1294808761861670275

`A101158(n+1)^(A005843(n)/A008574(n))`
-/

namespace A101157.P1294808761861670275
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A101158 (n + 1) : ℝ) ^ ((A005843 n : ℚ) / (A008574 n : ℚ) : ℝ)

end

end A101157.P1294808761861670275

/-! ## A101157.P15925471983978313581

`A056926(A101158(n+1))`
-/

namespace A101157.P15925471983978313581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A101158 (n + 1)).toNat

end

end A101157.P15925471983978313581

/-! ## A101157.P17202625310252277670

`A262689(A101158(n+1)+1)`
-/

namespace A101157.P17202625310252277670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262689 (A101158 (n + 1) + 1).toNat

end

end A101157.P17202625310252277670

/-! ## A101157.P397376132514840306

`A000188(A101158(n+1))`
-/

namespace A101157.P397376132514840306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A101158 (n + 1)).toNat

end

end A101157.P397376132514840306

/-!
# A101158: Let j be the smallest integer for which n+(n+1)+...+(n+j) is a square; sequence gives the squares.

The programs for A101158, there is no canonical definition to state claims against.
-/

/-! ## A101158.P10315013155960437437

`A101157(n+1)²`
-/

namespace A101158.P10315013155960437437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101157 (n + 1) ^ 2

end

end A101158.P10315013155960437437

/-! ## A101158.P12368393767478669252

`A002620(2*A101157(1+n))`
-/

namespace A101158.P12368393767478669252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A101157 (1 + n)).toNat

end

end A101158.P12368393767478669252

/-! ## A101158.P15178988276290670136

`A000290(xor(xor(A101157(n+1), n), n))`
-/

namespace A101158.P15178988276290670136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (Int.xor (Int.xor (A101157 (n + 1)) (n : ℤ)) (n : ℤ)).toNat

end

end A101158.P15178988276290670136

/-! ## A101158.P15735757636019997726

`A101157(n+1)^(2%A000404(n+1))`
-/

namespace A101158.P15735757636019997726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101157 (n + 1) : ℚ) ^ (Int.tmod 2 (A000404 (n + 1)) : ℤ)

end

end A101158.P15735757636019997726

/-! ## A101158.P7990302559987611522

`(A101157(n+1)%A050801(n+1))^2`
-/

namespace A101158.P7990302559987611522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A101157 (n + 1)) (A050801 (n + 1)) ^ 2

end

end A101158.P7990302559987611522

/-! ## A101158.P9627817044071112754

`A000217(A101159(n+1))-A000217(n)`
-/

namespace A101158.P9627817044071112754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A101159 (n + 1)).toNat - A000217 n

end

end A101158.P9627817044071112754

/-! ## A101158.P11750914293673562716

`A253909(A101157(n+1)-A000007(n))`
-/

namespace A101158.P11750914293673562716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253909 (A101157 (n + 1) - A000007 n).toNat

end

end A101158.P11750914293673562716

/-! ## A101158.P11891140264940657879

`A101157(n+1)^A280193(A005843(n))`
-/

namespace A101158.P11891140264940657879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101157 (n + 1) : ℚ) ^ (A280193 (A005843 n).toNat : ℤ)

end

end A101158.P11891140264940657879

/-! ## A101158.P4713089392737159033

`A289438(A101157(3*n+2))^2`
-/

namespace A101158.P4713089392737159033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289438 (A101157 (3 * n + 2)).toNat ^ 2

end

end A101158.P4713089392737159033

/-!
# A101159: Let j be the smallest integer for which n+(n+1)+...+(n+j) is a square; then a(n) = n+j.

The programs for A101159, there is no canonical definition to state claims against.
-/

/-! ## A101159.P14123873337572671910

`n+1+A101160(n+1)`
-/

namespace A101159.P14123873337572671910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A101160 (n + 1)

end

end A101159.P14123873337572671910

/-! ## A101159.P15201858233017688240

`A214728(1+n)+n`
-/

namespace A101159.P15201858233017688240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214728 (1 + n) + (n : ℤ)

end

end A101159.P15201858233017688240

/-! ## A101159.P14168413137422286201

`1+A101160(n+1)+n`
-/

namespace A101159.P14168413137422286201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A101160 (n + 1) + (n : ℤ)

end

end A101159.P14168413137422286201

/-! ## A101159.P18425511098745483445

`∑[2-Δ[n-A214728(n)]]`
-/

namespace A101159.P18425511098745483445
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A214728 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101159.P18425511098745483445

/-! ## A101159.P9618357463840425856

`∑[Δ[A101160(A028310(n))]+1]`
-/

namespace A101159.P9618357463840425856
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101160 (A028310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101159.P9618357463840425856

/-! ## A101159.P17701386126305023307

`A113881(A101158(n+1)+A000217(n))`
-/

namespace A101159.P17701386126305023307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113881 (A101158 (n + 1) + A000217 n).toNat

end

end A101159.P17701386126305023307

/-! ## A101159.P17251654878779640692

`A280172(A101158(n+1)+A000217(n))`
-/

namespace A101159.P17251654878779640692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280172 (A101158 (n + 1) + A000217 n).toNat

end

end A101159.P17251654878779640692

/-! ## A101159.P13018105415279066196

`A172471(A101158(n+1)+A000217(n))`
-/

namespace A101159.P13018105415279066196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A101158 (n + 1) + A000217 n).toNat

end

end A101159.P13018105415279066196

/-!
# A101160: a(n) is the smallest integer j for which n+(n+1)+...+(n+j) is a square.

The programs for A101160, there is no canonical definition to state claims against.
-/

/-! ## A101160.P9504675435010423127

`A214728(1+n)-1`
-/

namespace A101160.P9504675435010423127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214728 (1 + n) - 1

end

end A101160.P9504675435010423127

/-! ## A101160.P12072387867040587429

`Δ[∑[A214728(n)]-n]`
-/

namespace A101160.P12072387867040587429
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214728 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101160.P12072387867040587429

/-! ## A101160.P6721681701009727857

`A101159(1+n)-(1+n)`
-/

namespace A101160.P6721681701009727857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101159 (1 + n) - (1 + n : ℤ)

end

end A101160.P6721681701009727857

/-! ## A101160.P9787599231921620109

`A023443(A214728(n+1))`
-/

namespace A101160.P9787599231921620109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A214728 (n + 1)).toNat

end

end A101160.P9787599231921620109

/-! ## A101160.P895276846851372318

`∑[Δ[A214728(n)]%A008256(n)]`
-/

namespace A101160.P895276846851372318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214728 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (A008256 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101160.P895276846851372318

/-! ## A101160.P3054126569836630725

`A259361(A214728(n+1)²)`
-/

namespace A101160.P3054126569836630725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A214728 (n + 1) ^ 2).toNat

end

end A101160.P3054126569836630725

/-!
# A101161: A number triangle associated with the Chebyshev polynomials of the first kind.

The programs for A101161, there is no canonical definition to state claims against.
-/

/-! ## A101161.P7028891342811442410

`A299741(A061579(n))-char[∑[n-1]]`
-/

namespace A101161.P7028891342811442410
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299741 (A061579 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A101161.P7028891342811442410

/-! ## A101161.P6009373251777726929

`A299741(A038722(n+1)-1)-char[∑[n-1]]`
-/

namespace A101161.P6009373251777726929
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299741 (A038722 (n + 1) - 1).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A101161.P6009373251777726929

/-! ## A101161.P12724599039862226652

`A299741(A061579(n))^Δ[A083920(n)]`
-/

namespace A101161.P12724599039862226652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083920 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299741 (A061579 n).toNat : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A101161.P12724599039862226652

/-! ## A101161.P533404807837168675

`A299741(A061579(n))/A035214(n+1)`
-/

namespace A101161.P533404807837168675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299741 (A061579 n).toNat : ℚ) / (A035214 (n + 1) : ℚ)

end

end A101161.P533404807837168675

/-! ## A101161.P3776957595173949237

`gcd(A106459(n+1), A299741(A061579(n)))`
-/

namespace A101161.P3776957595173949237
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A106459 (n + 1)) (A299741 (A061579 n).toNat)

end

end A101161.P3776957595173949237

/-! ## A101161.P4675308826209215800

`A299741(A061579(n))/Δ[A007401(n+1)]`
-/

namespace A101161.P4675308826209215800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007401 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299741 (A061579 n).toNat : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A101161.P4675308826209215800

/-! ## A101161.P6829230042836902066

`A299741(A061579(n))/Δ[A014132(n+1)]`
-/

namespace A101161.P6829230042836902066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014132 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299741 (A061579 n).toNat : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A101161.P6829230042836902066

/-! ## A101161.P10740700025826643996

`A299741(A061579(n))^Δ[A122797(n+1)]`
-/

namespace A101161.P10740700025826643996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122797 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A299741 (A061579 n).toNat : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A101161.P10740700025826643996

/-!
# A101162: Row sums of a Chebyshev number triangle.

The programs for A101162, there is no canonical definition to state claims against.
-/

/-! ## A101162.P1933796412860668986

`A248227(A149957(n)+A062972(n+1))`
-/

namespace A101162.P1933796412860668986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248227 (A149957 n + A062972 (n + 1)).toNat

end

end A101162.P1933796412860668986

/-! ## A101162.P12689030513039585822

`A325946(a(n-1))+n` with `a(0)=1, a(1)=3, a(2)=6`
-/

namespace A101162.P12689030513039585822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 6] fun n a =>
  A325946 (a (n - 1)).toNat + (n : ℤ)

end

end A101162.P12689030513039585822

/-!
# A101163: Diagonal sums of a Chebyshev number triangle.

The programs for A101163, there is no canonical definition to state claims against.
-/

/-! ## A101163.P11531009808334381232

`∑[A157271(A309159(n))]`
-/

namespace A101163.P11531009808334381232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A309159 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101163.P11531009808334381232

/-! ## A101163.P17591103429663888543

`A061017(∑[∑[A257290(n)]])`
-/

namespace A101163.P17591103429663888543
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257290 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061017 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A101163.P17591103429663888543

/-! ## A101163.P3620739172055822746

`A325921(n)-A052146(A088218(n)+1)`
-/

namespace A101163.P3620739172055822746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325921 n - A052146 (A088218 n + 1).toNat

end

end A101163.P3620739172055822746

/-! ## A101163.P15625657601974401085

`a(n-1)+A157271(A309159(n))%A034472(n)` with `a(0)=1`
-/

namespace A101163.P15625657601974401085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A157271 (A309159 n).toNat) (A034472 n)

end

end A101163.P15625657601974401085

/-!
# A101164: Triangle read by rows: Delannoy numbers minus binomial coefficients.

The programs for A101164, the canonical program `A101164.P12326998442168415454` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101164 has offset 0).

The definition of A101164 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101164.P15193760176324352150

`A008288(n)-C(row(n), col(n))`
-/

namespace A101164.P15193760176324352150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008288 n - (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A101164.P15193760176324352150

namespace A101164

/-- `A008288(n)-C(row(n), col(n))` -/
def P15193760176324352150.Spec : Prop :=
  ∀ n, P15193760176324352150.a n = A101164 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15193760176324352150.correct : P15193760176324352150.Spec := by
  sequence_tactic Tactics.offset_window_closers [A101164] [A101164.P15193760176324352150.a, A101164.P12326998442168415454.a] []

end A101164

/-! ## A101164.P12326998442168415454

`A008288(n)-A007318(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101164

/-- `A008288(n)-A007318(n)` -/
def P12326998442168415454.Spec : Prop :=
  ∀ n, P12326998442168415454.a n = A101164 n

theorem P12326998442168415454.correct : P12326998442168415454.Spec := by
  intro n
  simp only [A101164]

end A101164

/-! ## A101164.P5020555466942887546

`A008288(n)-abs(A130595(n))`
-/

namespace A101164.P5020555466942887546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008288 n - |A130595 n|

end

end A101164.P5020555466942887546

namespace A101164

/-- `A008288(n)-abs(A130595(n))` -/
def P5020555466942887546.Spec : Prop :=
  ∀ n, P5020555466942887546.a n = A101164 n

end A101164

/-! ## A101164.P1197648632879998465

`A008288(n)-sqrt(A008459(n))`
-/

namespace A101164.P1197648632879998465
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A008288 n : ℝ) - Real.sqrt (A008459 n : ℝ)

end

end A101164.P1197648632879998465

namespace A101164

/-- `A008288(n)-sqrt(A008459(n))` -/
def P1197648632879998465.Spec : Prop :=
  ∀ n, P1197648632879998465.a n = (A101164 n : ℝ)

end A101164

/-! ## A101164.P4763386845610327764

`A008288(n)-Δ[A102363(n)]`
-/

namespace A101164.P4763386845610327764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008288 n - (f1 (n + 1) - f1 n)

end

end A101164.P4763386845610327764

namespace A101164

/-- `A008288(n)-Δ[A102363(n)]` -/
def P4763386845610327764.Spec : Prop :=
  ∀ n, P4763386845610327764.a n = A101164 n

end A101164

/-! ## A101164.P14247295788879964830

`A008288(n)-(A014473(n)+1)`
-/

namespace A101164.P14247295788879964830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008288 n - (A014473 n + 1)

end

end A101164.P14247295788879964830

namespace A101164

/-- `A008288(n)-(A014473(n)+1)` -/
def P14247295788879964830.Spec : Prop :=
  ∀ n, P14247295788879964830.a n = A101164 n

end A101164

/-! ## A101164.P18339867754042498793

`A014473(n)+2*A225413(n)`
-/

namespace A101164.P18339867754042498793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + 2 * A225413 n

end

end A101164.P18339867754042498793

namespace A101164

/-- `A014473(n)+2*A225413(n)` -/
def P18339867754042498793.Spec : Prop :=
  ∀ n, P18339867754042498793.a n = A101164 n

end A101164

/-! ## A101164.P7773568437465364244

`2*A108350(n)-1-A007318(n)`
-/

namespace A101164.P7773568437465364244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108350 n - 1 - A007318 n

end

end A101164.P7773568437465364244

namespace A101164

/-- `2*A108350(n)-1-A007318(n)` -/
def P7773568437465364244.Spec : Prop :=
  ∀ n, P7773568437465364244.a n = A101164 n

end A101164

/-! ## A101164.P13707452219494347665

`A140750(eq[1, A071028(n)]+1)-A007318(n)`
-/

namespace A101164.P13707452219494347665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071028 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140750 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) - A007318 n

end

end A101164.P13707452219494347665

namespace A101164

/-- `A140750(eq[1, A071028(n)]+1)-A007318(n)` -/
def P13707452219494347665.Spec : Prop :=
  ∀ n, P13707452219494347665.a n = A101164 n

end A101164

/-! ## A101164.P16931648138843538642

`A008288(n)-A014682(A109128(n)+1)`
-/

namespace A101164.P16931648138843538642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008288 n - A014682 (A109128 n + 1).toNat

end

end A101164.P16931648138843538642

namespace A101164

/-- `A008288(n)-A014682(A109128(n)+1)` -/
def P16931648138843538642.Spec : Prop :=
  ∀ n, P16931648138843538642.a n = A101164 n

end A101164

/-!
# A101165: a(n) = (7*n^3 + 6*n^2 + 5*n) / 6.

The programs for A101165, the canonical program `A101165.P6282767770251905788` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101165 has offset 0).

The definition of A101165 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7*n^3+6*n²+5*n)/6` (program `A101165.P7039608793594956974`, by `A101165.P7039608793594956974.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101165.P10166385904631315072

`ogf((3x+3x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A101165.P10166385904631315072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 3, 1] [1, -4, 6, -4, 1] n

end

end A101165.P10166385904631315072

namespace A101165

/-- `ogf((3x+3x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P10166385904631315072.Spec : Prop :=
  ∀ n, P10166385904631315072.a n = A101165 n

/-- Found by the tactic `generating_function`. -/
theorem P10166385904631315072.correct : P10166385904631315072.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101165, Nat.add_sub_cancel, A101165.P10166385904631315072.a, A101165.P6282767770251905788.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A101165

/-! ## A101165.P7039608793594956974

`(7*n^3+6*n²+5*n)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A101165.P7039608793594956974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 * n ^ 3 + 6 * n ^ 2 + 5 * n : ℚ) / 6

end

end A101165.P7039608793594956974

namespace A101165

/-- `(7*n^3+6*n²+5*n)/6` -/
def P7039608793594956974.Spec : Prop :=
  ∀ n, P7039608793594956974.a n = (A101165 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7039608793594956974.correct : P7039608793594956974.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A101165, Nat.add_sub_cancel, A101165.P7039608793594956974.a, A101165.P6282767770251905788.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A101165, Nat.add_sub_cancel, A101165.P7039608793594956974.a, A101165.P6282767770251905788.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A101165

/-! ## A101165.P6282767770251905788

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=15, a(3)=43`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101165

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P6282767770251905788.Spec : Prop :=
  ∀ n, P6282767770251905788.a n = A101165 n

theorem P6282767770251905788.correct : P6282767770251905788.Spec := by
  intro n
  simp only [A101165]

end A101165

/-! ## A101165.P13689801657881564518

`∑[3*n²]+C(n, 3)`
-/

namespace A101165.P13689801657881564518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose n 3

end

end A101165.P13689801657881564518

namespace A101165

/-- `∑[3*n²]+C(n, 3)` -/
def P13689801657881564518.Spec : Prop :=
  ∀ n, (P13689801657881564518.a n : ℤ) = A101165 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13689801657881564518.correct : P13689801657881564518.Spec := by
  sequence_tactic Tactics.keepers_merged [A101165] [A101165.P13689801657881564518.f1, A101165.P13689801657881564518.a, A101165.P6282767770251905788.a] []

end A101165

/-! ## A101165.P8398197344239490636

`∑[∑[a(n-1)+7]]` with `a(0)=0, a(1)=3, a(2)=9`
-/

namespace A101165.P8398197344239490636
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 9] fun n f2 =>
  f2 (n - 1) + 7

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101165.P8398197344239490636

namespace A101165

/-- `∑[∑[a(n-1)+7]]` -/
def P8398197344239490636.Spec : Prop :=
  ∀ n, (P8398197344239490636.a n : ℤ) = A101165 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8398197344239490636.correct : P8398197344239490636.Spec := by
  sequence_tactic Tactics.keepers_merged [A101165] [A101165.P8398197344239490636.f2, A101165.P8398197344239490636.f1, A101165.P8398197344239490636.a, A101165.P6282767770251905788.a] []

end A101165

/-! ## A101165.P16677286870151731112

`C(n, 3)+(2*n+1)*∑[n]`
-/

namespace A101165.P16677286870151731112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3 + (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101165.P16677286870151731112

namespace A101165

/-- `C(n, 3)+(2*n+1)*∑[n]` -/
def P16677286870151731112.Spec : Prop :=
  ∀ n, (P16677286870151731112.a n : ℤ) = A101165 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16677286870151731112.correct : P16677286870151731112.Spec := by
  sequence_tactic Tactics.keepers_merged [A101165] [A101165.P16677286870151731112.f1, A101165.P16677286870151731112.a, A101165.P6282767770251905788.a] []

end A101165

/-! ## A101165.P12829259252818152511

`∑[floor((2/acot(n))²)-∑[n+1]]`
-/

namespace A101165.P12829259252818152511
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 / SequenceMachineLib.acot (n : ℝ)) ^ 2⌋ - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101165.P12829259252818152511

namespace A101165

/-- `∑[floor((2/acot(n))²)-∑[n+1]]` -/
def P12829259252818152511.Spec : Prop :=
  ∀ n, P12829259252818152511.a n = A101165 n

end A101165

/-! ## A101165.P8699335219631364096

`C(n+1, 3)+2*n*C(n+1, 2)+n`
-/

namespace A101165.P8699335219631364096
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 3 + 2 * n * Nat.choose (n + 1) 2 + n

end

end A101165.P8699335219631364096

namespace A101165

/-- `C(n+1, 3)+2*n*C(n+1, 2)+n` -/
def P8699335219631364096.Spec : Prop :=
  ∀ n, (P8699335219631364096.a n : ℤ) = A101165 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P8699335219631364096.correct : P8699335219631364096.Spec := by
  sequence_tactic Tactics.offset_window_closers [A101165] [A101165.P8699335219631364096.a, A101165.P6282767770251905788.a] []

end A101165

/-! ## A101165.P4918051526414332602

`A304993(n)-n²`
-/

namespace A101165.P4918051526414332602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304993 n - (n ^ 2 : ℤ)

end

end A101165.P4918051526414332602

namespace A101165

/-- `A304993(n)-n²` -/
def P4918051526414332602.Spec : Prop :=
  ∀ n, P4918051526414332602.a n = A101165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4918051526414332602.correct : P4918051526414332602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101165] [A101165.P4918051526414332602.a, A101165.P6282767770251905788.a] [A304993, A304993.P13883220675694656387.a]

end A101165

/-! ## A101165.P13323119318949334139

`∑[A218471(n)]+n`
-/

namespace A101165.P13323119318949334139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218471 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A101165.P13323119318949334139

namespace A101165

/-- `∑[A218471(n)]+n` -/
def P13323119318949334139.Spec : Prop :=
  ∀ n, P13323119318949334139.a n = A101165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13323119318949334139.correct : P13323119318949334139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101165] [A101165.P13323119318949334139.f1, A101165.P13323119318949334139.a, A101165.P6282767770251905788.a] [A218471, A218471.P15875399518389417074.a]

end A101165

/-! ## A101165.P7880114030563866902

`A203551(n)+∑[n²]`
-/

namespace A101165.P7880114030563866902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203551 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A101165.P7880114030563866902

namespace A101165

/-- `A203551(n)+∑[n²]` -/
def P7880114030563866902.Spec : Prop :=
  ∀ n, P7880114030563866902.a n = A101165 n

end A101165

/-! ## A101165.P16024729581843467148

`∑[A022265(n)]-n²`
-/

namespace A101165.P16024729581843467148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022265 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n ^ 2 : ℤ)

end

end A101165.P16024729581843467148

namespace A101165

/-- `∑[A022265(n)]-n²` -/
def P16024729581843467148.Spec : Prop :=
  ∀ n, P16024729581843467148.a n = A101165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16024729581843467148.correct : P16024729581843467148.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101165] [A101165.P16024729581843467148.f1, A101165.P16024729581843467148.a, A101165.P6282767770251905788.a] [A022265, A022265.P16574911985288338222.a]

end A101165

/-! ## A101165.P6685209703219082609

`∑[A140065(n+1)]-1`
-/

namespace A101165.P6685209703219082609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140065 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A101165.P6685209703219082609

namespace A101165

/-- `∑[A140065(n+1)]-1` -/
def P6685209703219082609.Spec : Prop :=
  ∀ n, P6685209703219082609.a n = A101165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6685209703219082609.correct : P6685209703219082609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101165] [A101165.P6685209703219082609.f1, A101165.P6685209703219082609.a, A101165.P6282767770251905788.a] [A140065, A140065.P8537564728411649119.a]

end A101165

/-! ## A101165.P3144428847028708577

`A185788(n+1)+∑[n]`
-/

namespace A101165.P3144428847028708577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185788 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A101165.P3144428847028708577

namespace A101165

/-- `A185788(n+1)+∑[n]` -/
def P3144428847028708577.Spec : Prop :=
  ∀ n, P3144428847028708577.a n = A101165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3144428847028708577.correct : P3144428847028708577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101165] [A101165.P3144428847028708577.f1, A101165.P3144428847028708577.a, A101165.P6282767770251905788.a] [A185788, A185788.P12793349720463774638.a]

end A101165

/-! ## A101165.P16300637687798480425

`A004126(n)+n²+n`
-/

namespace A101165.P16300637687798480425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004126 n + (n ^ 2 + n : ℤ)

end

end A101165.P16300637687798480425

namespace A101165

/-- `A004126(n)+n²+n` -/
def P16300637687798480425.Spec : Prop :=
  ∀ n, P16300637687798480425.a n = A101165 n

end A101165

/-! ## A101165.P15053445376707745874

`∑[A056105(n)+∑[n]]-1`
-/

namespace A101165.P15053445376707745874
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056105 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A101165.P15053445376707745874

namespace A101165

/-- `∑[A056105(n)+∑[n]]-1` -/
def P15053445376707745874.Spec : Prop :=
  ∀ n, P15053445376707745874.a n = A101165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15053445376707745874.correct : P15053445376707745874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101165] [A101165.P15053445376707745874.f2, A101165.P15053445376707745874.f1, A101165.P15053445376707745874.a, A101165.P6282767770251905788.a] [A056105, A056105.P6848475420530033714.a]

end A101165

/-! ## A101165.P3546202779530798489

`A006331(n)+n*(n²+1)/2`
-/

namespace A101165.P3546202779530798489
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006331 n : ℚ) + (n * (n ^ 2 + 1) : ℚ) / 2

end

end A101165.P3546202779530798489

namespace A101165

/-- `A006331(n)+n*(n²+1)/2` -/
def P3546202779530798489.Spec : Prop :=
  ∀ n, P3546202779530798489.a n = (A101165 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3546202779530798489.correct : P3546202779530798489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101165] [A101165.P3546202779530798489.a, A101165.P6282767770251905788.a] [A006331, A006331.P17861476964948562924.a]

end A101165

/-! ## A101165.P16529425800068586611

`(n²+A004006(n)/(n+1))*(n+1)`
-/

namespace A101165.P16529425800068586611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℚ) + (A004006 n : ℚ) / (n + 1 : ℚ)) * (n + 1 : ℚ)

end

end A101165.P16529425800068586611

namespace A101165

/-- `(n²+A004006(n)/(n+1))*(n+1)` -/
def P16529425800068586611.Spec : Prop :=
  ∀ n, P16529425800068586611.a n = (A101165 n : ℚ)

end A101165

/-! ## A101165.P11652736728981726728

`A007584(n)+A000096(n)`
-/

namespace A101165.P11652736728981726728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007584 n + A000096 n

end

end A101165.P11652736728981726728

namespace A101165

/-- `A007584(n)+A000096(n)` -/
def P11652736728981726728.Spec : Prop :=
  ∀ n, P11652736728981726728.a n = A101165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11652736728981726728.correct : P11652736728981726728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101165] [A101165.P11652736728981726728.a, A101165.P6282767770251905788.a] [A000096, A000096.P6925830517264718723.a, A007584, A007584.P4702603288148869977.a]

end A101165

/-! ## A101165.P2995902762810751884

`A006002(n)+A005900(n)`
-/

namespace A101165.P2995902762810751884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 n + A005900 n

end

end A101165.P2995902762810751884

namespace A101165

/-- `A006002(n)+A005900(n)` -/
def P2995902762810751884.Spec : Prop :=
  ∀ n, P2995902762810751884.a n = A101165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2995902762810751884.correct : P2995902762810751884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101165] [A101165.P2995902762810751884.a, A101165.P6282767770251905788.a] [A005900, A005900.P11090799480023705185.a, A006002, A006002.P5274110491547706922.a]

end A101165

/-!
# A101166: a(n) = (15*n^4 + 22*n^3 + 45*n^2 + 14*n) / 24.

The programs for A101166, the canonical program `A101166.P2197240350239130181` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101166 has offset 0).

The definition of A101166 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(15*n^4+22*n^3+45*n²+14*n)/24` (program `A101166.P11104443325193639305`, by `A101166.P11104443325193639305.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A101166.P4970212781735806498

`ogf((4x+6x^2+4x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A101166.P4970212781735806498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 6, 4, 1] [1, -5, 10, -10, 5, -1] n

end

end A101166.P4970212781735806498

namespace A101166

/-- `ogf((4x+6x^2+4x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4970212781735806498.Spec : Prop :=
  ∀ n, P4970212781735806498.a n = A101166 n

/-- Found by the tactic `generating_function`. -/
theorem P4970212781735806498.correct : P4970212781735806498.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101166, Nat.add_sub_cancel, A101166.P4970212781735806498.a, A101166.P2197240350239130181.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A101166

/-! ## A101166.P11104443325193639305

`(15*n^4+22*n^3+45*n²+14*n)/24`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A101166.P11104443325193639305
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (15 * n ^ 4 + 22 * n ^ 3 + 45 * n ^ 2 + 14 * n : ℚ) / 24

end

end A101166.P11104443325193639305

namespace A101166

/-- `(15*n^4+22*n^3+45*n²+14*n)/24` -/
def P11104443325193639305.Spec : Prop :=
  ∀ n, P11104443325193639305.a n = (A101166 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11104443325193639305.correct : P11104443325193639305.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A101166, Nat.add_sub_cancel, A101166.P11104443325193639305.a, A101166.P2197240350239130181.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A101166, Nat.add_sub_cancel, A101166.P11104443325193639305.a, A101166.P2197240350239130181.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A101166

/-! ## A101166.P2197240350239130181

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=4, a(2)=26, a(3)=94, a(4)=251`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101166

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P2197240350239130181.Spec : Prop :=
  ∀ n, P2197240350239130181.a n = A101166 n

theorem P2197240350239130181.correct : P2197240350239130181.Spec := by
  intro n
  simp only [A101166]

end A101166

/-! ## A101166.P15445378659093294906

`A001846(n)-C(n+4, 4)`
-/

namespace A101166.P15445378659093294906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001846 n - (Nat.choose (n + 4) 4 : ℤ)

end

end A101166.P15445378659093294906

namespace A101166

/-- `A001846(n)-C(n+4, 4)` -/
def P15445378659093294906.Spec : Prop :=
  ∀ n, P15445378659093294906.a n = A101166 n

end A101166

/-! ## A101166.P16093694090041775560

`∑[(3*n+1)*A000217(n)]+(n-∑[n])²`
-/

namespace A101166.P16093694090041775560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 1 : ℤ) * A000217 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)) ^ 2

end

end A101166.P16093694090041775560

namespace A101166

/-- `∑[(3*n+1)*A000217(n)]+(n-∑[n])²` -/
def P16093694090041775560.Spec : Prop :=
  ∀ n, P16093694090041775560.a n = A101166 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16093694090041775560.correct : P16093694090041775560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101166] [A101166.P16093694090041775560.f1, A101166.P16093694090041775560.f2, A101166.P16093694090041775560.a, A101166.P2197240350239130181.a] [A000217, A000217.P10269402890581615239.a]

end A101166

/-! ## A101166.P17078131142104162937

`A163943(n)+A027441(n)`
-/

namespace A101166.P17078131142104162937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163943 n + A027441 n

end

end A101166.P17078131142104162937

namespace A101166

/-- `A163943(n)+A027441(n)` -/
def P17078131142104162937.Spec : Prop :=
  ∀ n, P17078131142104162937.a n = A101166 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17078131142104162937.correct : P17078131142104162937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101166] [A101166.P17078131142104162937.a, A101166.P2197240350239130181.a] [A027441, A027441.P15301790606305427808.a, A163943, A163943.P5944201467939367758.a]

end A101166

/-! ## A101166.P3538661528440921108

`A302560(n+1)-A005898(n)`
-/

namespace A101166.P3538661528440921108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302560 (n + 1) - A005898 n

end

end A101166.P3538661528440921108

namespace A101166

/-- `A302560(n+1)-A005898(n)` -/
def P3538661528440921108.Spec : Prop :=
  ∀ n, P3538661528440921108.a n = A101166 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3538661528440921108.correct : P3538661528440921108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101166] [A101166.P3538661528440921108.a, A101166.P2197240350239130181.a] [A005898, A005898.P8127451400230703254.a, A302560, A302560.P10239202043613080348.a]

end A101166

/-! ## A101166.P9825666608941657

`A302560(n+1)-(A000578(n+1)+A000578(n))`
-/

namespace A101166.P9825666608941657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302560 (n + 1) - (A000578 (n + 1) + A000578 n)

end

end A101166.P9825666608941657

namespace A101166

/-- `A302560(n+1)-(A000578(n+1)+A000578(n))` -/
def P9825666608941657.Spec : Prop :=
  ∀ n, P9825666608941657.a n = A101166 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9825666608941657.correct : P9825666608941657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101166] [A101166.P9825666608941657.a, A101166.P2197240350239130181.a] [A000578, A000578.P12162961755414704816.a, A302560, A302560.P10239202043613080348.a]

end A101166

/-! ## A101166.P391041409642605076

`Δ[n*A090809(n)]`
-/

namespace A101166.P391041409642605076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A090809 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101166.P391041409642605076

namespace A101166

/-- `Δ[n*A090809(n)]` -/
def P391041409642605076.Spec : Prop :=
  ∀ n, P391041409642605076.a n = A101166 n

end A101166

/-! ## A101166.P4549356225453180908

`∑[∑{#}[n, #*(n+1+#)]]+n²*(7+5*n²)/12`
-/

namespace A101166.P4549356225453180908
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), k * (n + 1 + k)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (n ^ 2 * (7 + 5 * n ^ 2) : ℚ) / 12

end

end A101166.P4549356225453180908

namespace A101166

/-- `∑[∑{#}[n, #*(n+1+#)]]+n²*(7+5*n²)/12` -/
def P4549356225453180908.Spec : Prop :=
  ∀ n, P4549356225453180908.a n = (A101166 n : ℚ)

end A101166

/-!
# A101167: Nontrivial Delannoy numbers that are primes.

The programs for A101167, there is no canonical definition to state claims against.
-/

/-! ## A101167.P3148259284901812547

`p?[∪[A001844(n+2), A001846(n)]]`
-/

namespace A101167.P3148259284901812547
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001846 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A101167.P3148259284901812547

/-! ## A101167.P6610660909526648438

`p?[∪[A133322(n+2), A001846(n)]]`
-/

namespace A101167.P6610660909526648438
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133322 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001846 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A101167.P6610660909526648438

/-! ## A101167.P4556422890874716182

`p?[A003602((4*n+10)²)]`
-/

namespace A101167.P4556422890874716182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 ((4 * n + 10) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A101167.P4556422890874716182

/-! ## A101167.P1217638883898127934

`filter[A301857(n+2), A185907(#)]`
-/

namespace A101167.P1217638883898127934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301857 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185907 (f1 j).toNat = 1) n)

end

end A101167.P1217638883898127934

/-!
# A101168: Lengths of successive words (starting with a) under the substitution: {a -> aab, b -> aac, c -> a}.

The programs for A101168, the canonical program `A101168.P1306397963761767710` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101168 has offset 0).

The definition of A101168 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101168.P18158079001686463720

`ogf((1+x+x^2)/(1-2x-2x^2-x^3))`
-/

namespace A101168.P18158079001686463720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1] [1, -2, -2, -1] n

end

end A101168.P18158079001686463720

namespace A101168

/-- `ogf((1+x+x^2)/(1-2x-2x^2-x^3))` -/
def P18158079001686463720.Spec : Prop :=
  ∀ n, P18158079001686463720.a n = A101168 n

/-- Found by the tactic `generating_function`. -/
theorem P18158079001686463720.correct : P18158079001686463720.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101168, Nat.add_sub_cancel, A101168.P18158079001686463720.a, A101168.P1306397963761767710.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A101168

/-! ## A101168.P1306397963761767710

`2*a(n-1)+2*a(n-2)+a(n-3)` with `a(0)=1, a(1)=3, a(2)=9`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101168

/-- `2*a(n-1)+2*a(n-2)+a(n-3)` -/
def P1306397963761767710.Spec : Prop :=
  ∀ n, (P1306397963761767710.a n : ℤ) = A101168 n

theorem P1306397963761767710.correct : P1306397963761767710.Spec := by
  intro n
  simp only [A101168]

end A101168

/-! ## A101168.P14004766466602815076

`a(n-3)+2*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A101168.P14004766466602815076
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  a (n - 3) + 2 * (a (n - 1) + a (n - 2))

end

end A101168.P14004766466602815076

namespace A101168

/-- `a(n-3)+2*(a(n-1)+a(n-2))` -/
def P14004766466602815076.Spec : Prop :=
  ∀ n, (P14004766466602815076.a n : ℤ) = A101168 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14004766466602815076.correct : P14004766466602815076.Spec := by
  sequence_tactic Tactics.keepers_merged [A101168] [A101168.P14004766466602815076.a, A101168.P1306397963761767710.a] []

end A101168

/-! ## A101168.P5668967699307577787

`A233828(n+2)`
-/

namespace A101168.P5668967699307577787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233828 (n + 2)

end

end A101168.P5668967699307577787

namespace A101168

/-- `A233828(n+2)` -/
def P5668967699307577787.Spec : Prop :=
  ∀ n, P5668967699307577787.a n = A101168 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5668967699307577787.correct : P5668967699307577787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101168] [A101168.P5668967699307577787.a, A101168.P1306397963761767710.a] [A233828, A233828.P661258529299210402.a]

end A101168

/-! ## A101168.P9694510557105903767

`record[A233828(abs(1-n))]`
-/

namespace A101168.P9694510557105903767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233828 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101168.P9694510557105903767

namespace A101168

/-- `record[A233828(abs(1-n))]` -/
def P9694510557105903767.Spec : Prop :=
  ∀ n, P9694510557105903767.a n = A101168 n

end A101168

/-! ## A101168.P6831498914272088932

`abs(1-2*A077918(n))`
-/

namespace A101168.P6831498914272088932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - 2 * A077918 n|

end

end A101168.P6831498914272088932

namespace A101168

/-- `abs(1-2*A077918(n))` -/
def P6831498914272088932.Spec : Prop :=
  ∀ n, P6831498914272088932.a n = A101168 n

end A101168

/-! ## A101168.P9900354677030835967

`A221677(n+1)+A077995(n)`
-/

namespace A101168.P9900354677030835967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221677 (n + 1) + A077995 n

end

end A101168.P9900354677030835967

namespace A101168

/-- `A221677(n+1)+A077995(n)` -/
def P9900354677030835967.Spec : Prop :=
  ∀ n, P9900354677030835967.a n = A101168 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9900354677030835967.correct : P9900354677030835967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101168] [A101168.P9900354677030835967.a, A101168.P1306397963761767710.a] [A077995, A077995.P1544260862908855110.a, A221677, A221677.P5112293346657275236.a]

end A101168

/-! ## A101168.P9734127655652318974

`A221510(n+1)+A221677(n+1)+A033999(n)`
-/

namespace A101168.P9734127655652318974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221510 (n + 1) + (A221677 (n + 1) + A033999 n)

end

end A101168.P9734127655652318974

namespace A101168

/-- `A221510(n+1)+A221677(n+1)+A033999(n)` -/
def P9734127655652318974.Spec : Prop :=
  ∀ n, P9734127655652318974.a n = A101168 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9734127655652318974.correct : P9734127655652318974.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101168] [A101168.P9734127655652318974.a, A101168.P1306397963761767710.a] [A033999, A033999.P17703899380244199787.a, A221510, A221510.P16975581712339998623.a, A221677, A221677.P5112293346657275236.a]

end A101168

/-! ## A101168.P17269750531134776425

`2*A077936(n)-a(n-1)` with `a(0)=1`
-/

namespace A101168.P17269750531134776425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A077936 n - a (n - 1)

end

end A101168.P17269750531134776425

namespace A101168

/-- `2*A077936(n)-a(n-1)` -/
def P17269750531134776425.Spec : Prop :=
  ∀ n, P17269750531134776425.a n = A101168 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17269750531134776425.correct : P17269750531134776425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101168] [A101168.P17269750531134776425.a, A101168.P1306397963761767710.a] [A077936, A077936.P9789707933178327542.a]

end A101168

/-! ## A101168.P3503239167746300625

`Δ[A077936(n)]+A077995(n)-A077936(n)`
-/

namespace A101168.P3503239167746300625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077936 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A077995 n - A077936 n)

end

end A101168.P3503239167746300625

namespace A101168

/-- `Δ[A077936(n)]+A077995(n)-A077936(n)` -/
def P3503239167746300625.Spec : Prop :=
  ∀ n, P3503239167746300625.a n = A101168 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3503239167746300625.correct : P3503239167746300625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101168] [A101168.P3503239167746300625.f1, A101168.P3503239167746300625.a, A101168.P1306397963761767710.a] [A077936, A077936.P9789707933178327542.a, A077995, A077995.P1544260862908855110.a]

end A101168

/-! ## A101168.P348837950593148632

`record[abs(A233828(A002262(n)))]`
-/

namespace A101168.P348837950593148632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A233828 (A002262 n).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101168.P348837950593148632

namespace A101168

/-- `record[abs(A233828(A002262(n)))]` -/
def P348837950593148632.Spec : Prop :=
  ∀ n, P348837950593148632.a n = A101168 n

end A101168

/-!
# A101169: Lengths of successive words (starting with a) under the substitution: {a -> aab, b -> aac, c -> ab}.

The programs for A101169, the canonical program `A101169.P498368695790101017` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101169 has offset 0).

The definition of A101169 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101169.P391711447939496437

`ogf((1+x)/(1-2x-3x^2+x^3))`
-/

namespace A101169.P391711447939496437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -2, -3, 1] n

end

end A101169.P391711447939496437

namespace A101169

/-- `ogf((1+x)/(1-2x-3x^2+x^3))` -/
def P391711447939496437.Spec : Prop :=
  ∀ n, P391711447939496437.a n = A101169 n

/-- Found by the tactic `generating_function`. -/
theorem P391711447939496437.correct : P391711447939496437.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101169, Nat.add_sub_cancel, A101169.P391711447939496437.a, A101169.P498368695790101017.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A101169

/-! ## A101169.P498368695790101017

`2*a(n-1)+3*a(n-2)-a(n-3)` with `a(0)=1, a(1)=3, a(2)=9`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101169

/-- `2*a(n-1)+3*a(n-2)-a(n-3)` -/
def P498368695790101017.Spec : Prop :=
  ∀ n, P498368695790101017.a n = A101169 n

theorem P498368695790101017.correct : P498368695790101017.Spec := by
  intro n
  simp only [A101169]

end A101169

/-! ## A101169.P14899493048694624788

`∑[∑[A143787(n)]]`
-/

namespace A101169.P14899493048694624788
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143787 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101169.P14899493048694624788

namespace A101169

/-- `∑[∑[A143787(n)]]` -/
def P14899493048694624788.Spec : Prop :=
  ∀ n, P14899493048694624788.a n = A101169 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14899493048694624788.correct : P14899493048694624788.Spec := by
  sequence_tactic Tactics.window7_closers_references [A101169] [A101169.P14899493048694624788.f2, A101169.P14899493048694624788.f1, A101169.P14899493048694624788.a, A101169.P498368695790101017.a] [A143787, A143787.P16915911732339481930.a]

end A101169

/-! ## A101169.P9664017483988448033

`a(n-1)+A095125(n)+a(n-1)` with `a(0)=1`
-/

namespace A101169.P9664017483988448033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A095125 n + a (n - 1))

end

end A101169.P9664017483988448033

namespace A101169

/-- `a(n-1)+A095125(n)+a(n-1)` -/
def P9664017483988448033.Spec : Prop :=
  ∀ n, P9664017483988448033.a n = A101169 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9664017483988448033.correct : P9664017483988448033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101169] [A101169.P9664017483988448033.a, A101169.P498368695790101017.a] [A095125, A095125.P15906161963637185253.a]

end A101169

/-! ## A101169.P18001529725491285436

`A095127(1+n)-A122299(n+1)`
-/

namespace A101169.P18001529725491285436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095127 (1 + n) - A122299 (n + 1)

end

end A101169.P18001529725491285436

namespace A101169

/-- `A095127(1+n)-A122299(n+1)` -/
def P18001529725491285436.Spec : Prop :=
  ∀ n, P18001529725491285436.a n = A101169 n

end A101169

/-! ## A101169.P17521784943432164199

`∑[A122299(n+1)+A122299(n+2)]`
-/

namespace A101169.P17521784943432164199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122299 (n + 1) + A122299 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101169.P17521784943432164199

namespace A101169

/-- `∑[A122299(n+1)+A122299(n+2)]` -/
def P17521784943432164199.Spec : Prop :=
  ∀ n, P17521784943432164199.a n = A101169 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17521784943432164199.correct : P17521784943432164199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101169] [A101169.P17521784943432164199.f1, A101169.P17521784943432164199.a, A101169.P498368695790101017.a] [A122299, A122299.P17467584302610295398.a]

end A101169

/-! ## A101169.P5002023555867496038

`A095310(n+1)+A122299(n+2)-A095125(n+1)`
-/

namespace A101169.P5002023555867496038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095310 (n + 1) + (A122299 (n + 2) - A095125 (n + 1))

end

end A101169.P5002023555867496038

namespace A101169

/-- `A095310(n+1)+A122299(n+2)-A095125(n+1)` -/
def P5002023555867496038.Spec : Prop :=
  ∀ n, P5002023555867496038.a n = A101169 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5002023555867496038.correct : P5002023555867496038.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101169] [A101169.P5002023555867496038.a, A101169.P498368695790101017.a] [A095125, A095125.P15906161963637185253.a, A095310, A095310.P5249881107789928398.a, A122299, A122299.P17467584302610295398.a]

end A101169

/-! ## A101169.P2126148940826319360

`∑[A095125(n+1)+A095125(n+1)-A095127(n+1)]`
-/

namespace A101169.P2126148940826319360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095125 (n + 1) + (A095125 (n + 1) - A095127 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101169.P2126148940826319360

namespace A101169

/-- `∑[A095125(n+1)+A095125(n+1)-A095127(n+1)]` -/
def P2126148940826319360.Spec : Prop :=
  ∀ n, P2126148940826319360.a n = A101169 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2126148940826319360.correct : P2126148940826319360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101169] [A101169.P2126148940826319360.f1, A101169.P2126148940826319360.a, A101169.P498368695790101017.a] [A095125, A095125.P15906161963637185253.a, A095127, A095127.P12873937581092107135.a]

end A101169

/-! ## A101169.P8870988568949704414

`∑[2*A095125(n+1)-A095127(n+1)]`
-/

namespace A101169.P8870988568949704414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A095125 (n + 1) - A095127 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101169.P8870988568949704414

namespace A101169

/-- `∑[2*A095125(n+1)-A095127(n+1)]` -/
def P8870988568949704414.Spec : Prop :=
  ∀ n, P8870988568949704414.a n = A101169 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8870988568949704414.correct : P8870988568949704414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101169] [A101169.P8870988568949704414.f1, A101169.P8870988568949704414.a, A101169.P498368695790101017.a] [A095125, A095125.P15906161963637185253.a, A095127, A095127.P12873937581092107135.a]

end A101169

/-!
# A101170: a(n) divides the number formed by concatenating the sum of the digits of a(n) with a(n).

The programs for A101170, there is no canonical definition to state claims against.
-/

/-! ## A101170.P13131225615529800449

`record[gcd(n+1, A136613(n+1))]`
-/

namespace A101170.P13131225615529800449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A136613 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101170.P13131225615529800449

/-! ## A101170.P8264060067306894521

`record[A028310(gcd(n, A136613(n)))]`
-/

namespace A101170.P8264060067306894521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (Int.gcd (n : ℤ) (A136613 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101170.P8264060067306894521

/-! ## A101170.P7745069419403968751

`eq[A136613(n)%A028310(n), A000007(n)]`
-/

namespace A101170.P7745069419403968751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A136613 n) (A028310 n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A101170.P7745069419403968751

/-! ## A101170.P5459374070935589119

`∩[A083970(n+1), A108549(n+1)]`
-/

namespace A101170.P5459374070935589119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108549 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A101170.P5459374070935589119

/-!
# A101172: Sequence whose Mobius transform leads to the first differences of the terms.

The programs for A101172, there is no canonical definition to state claims against.
-/

/-! ## A101172.P11941051656245965516

`∑[A101173(round(acot(n)+n))]`
-/

namespace A101172.P11941051656245965516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101173 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101172.P11941051656245965516

/-! ## A101172.P12979313247545705511

`A101173(n)+a(n-1)` with `a(0)=1`
-/

namespace A101172.P12979313247545705511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A101173 n + a (n - 1)

end

end A101172.P12979313247545705511

/-! ## A101172.P8009789515931508598

`∑[A101173(abs(1-n)+1)]`
-/

namespace A101172.P8009789515931508598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101173 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101172.P8009789515931508598

/-! ## A101172.P16824925104508393163

`∑{d}[n+1, A101173(#)]`
-/

namespace A101172.P16824925104508393163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A101173 d

end

end A101172.P16824925104508393163

/-! ## A101172.P14526768248266341489

`∑[A101173(n+1)]+1-A101173(n+1)`
-/

namespace A101172.P14526768248266341489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101173 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A101173 (n + 1))

end

end A101172.P14526768248266341489

/-!
# A101173: First differences of sequence defined in A101172. Also, the Mobius transform of that sequence.

The programs for A101173, there is no canonical definition to state claims against.
-/

/-! ## A101173.P13103708269174383728

`Δ[A101172(n+1)]`
-/

namespace A101173.P13103708269174383728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101172 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101173.P13103708269174383728

/-! ## A101173.P14204889437020896293

`2^n-A155042(n+1)`
-/

namespace A101173.P14204889437020896293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A155042 (n + 1)

end

end A101173.P14204889437020896293

/-! ## A101173.P10142156053378599133

`Δ[record[A101172(A038569(n))]]`
-/

namespace A101173.P10142156053378599133
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101172 (A038569 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101173.P10142156053378599133

/-! ## A101173.P9422801293942161357

`Δ[record[A101172(A065648(n))]]`
-/

namespace A101173.P9422801293942161357
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101172 (A065648 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101173.P9422801293942161357

/-! ## A101173.P9759764736746588470

`A101172(n+2)-A101172(n+1)`
-/

namespace A101173.P9759764736746588470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101172 (n + 2) - A101172 (n + 1)

end

end A101173.P9759764736746588470

/-! ## A101173.P17884012588685964649

`∑{d}[n+1, A008683(#)*A101172((n+1)/#)]`
-/

namespace A101173.P17884012588685964649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A101172 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A101173.P17884012588685964649

/-! ## A101173.P1411266777730493874

`Δ[record[A101172(A028920(n))]]`
-/

namespace A101173.P1411266777730493874
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101172 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101173.P1411266777730493874

/-! ## A101173.P17457988922154679809

`Δ[record[A101172(A051340(n))]]`
-/

namespace A101173.P17457988922154679809
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101172 (A051340 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A101173.P17457988922154679809

/-!
# A101175: Initial terms of rows of triangle in A101174.

The programs for A101175, there is no canonical definition to state claims against.
-/

/-! ## A101175.P7469650753570602478

`A101174(∑[n]+1)`
-/

namespace A101175.P7469650753570602478
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101174 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A101175.P7469650753570602478

/-!
# A101176: Final terms of rows of triangle in A101174.

The programs for A101176, there is no canonical definition to state claims against.
-/

/-! ## A101176.P18378858988352228861

`A101174(∑[1+n])`
-/

namespace A101176.P18378858988352228861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101174 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A101176.P18378858988352228861

/-! ## A101176.P5803911844051285314

`record[A101174(A133825(n))]`
-/

namespace A101176.P5803911844051285314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101174 (A133825 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101176.P5803911844051285314

/-! ## A101176.P12536152223729008410

`record[A101174(A260220(n))]`
-/

namespace A101176.P12536152223729008410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101174 (A260220 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101176.P12536152223729008410

/-! ## A101176.P6118068663754747919

`record[A101174(A038722(n+1))]`
-/

namespace A101176.P6118068663754747919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101174 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101176.P6118068663754747919

/-! ## A101176.P6901810567846706804

`record[A101174(A059399(n+1))]`
-/

namespace A101176.P6901810567846706804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101174 (A059399 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A101176.P6901810567846706804

/-!
# A101177: Product of terms in n-th row of triangle in A101174.

The programs for A101177, there is no canonical definition to state claims against.
-/

/-! ## A101177.P8814825698692517923

`A077176(n+1)*A101179(n+1)`
-/

namespace A101177.P8814825698692517923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077176 (n + 1) * A101179 (n + 1)

end

end A101177.P8814825698692517923

/-! ## A101177.P10055894189265404615

`A077175(n+1)/A100918(n+1)*A101179(n+1)`
-/

namespace A101177.P10055894189265404615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077175 (n + 1) : ℚ) / (A100918 (n + 1) : ℚ) * (A101179 (n + 1) : ℚ)

end

end A101177.P10055894189265404615

/-! ## A101177.P4541991925427197966

`A077176(n+1)*A181440(A100918(n+1)+A000007(n))`
-/

namespace A101177.P4541991925427197966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077176 (n + 1) * A181440 (A100918 (n + 1) + A000007 n).toNat

end

end A101177.P4541991925427197966

/-!
# A101179: A101177(n) / A101178(n).

The programs for A101179, there is no canonical definition to state claims against.
-/

/-! ## A101179.P8435089009355768260

`A101177(n+1)/A077176(n+1)`
-/

namespace A101179.P8435089009355768260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101177 (n + 1) : ℚ) / (A077176 (n + 1) : ℚ)

end

end A101179.P8435089009355768260

/-! ## A101179.P14424766754110461709

`A100918(n+1)/A077175(n+1)*A101177(n+1)`
-/

namespace A101179.P14424766754110461709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100918 (n + 1) : ℚ) / (A077175 (n + 1) : ℚ) * (A101177 (n + 1) : ℚ)

end

end A101179.P14424766754110461709

/-! ## A101179.P16944802648861403726

`A101177(n+1)/(A185236(n)+A077175(n+1)/A100918(n+1))`
-/

namespace A101179.P16944802648861403726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101177 (n + 1) : ℚ) / ((A185236 n : ℚ) + (A077175 (n + 1) : ℚ) / (A100918 (n + 1) : ℚ))

end

end A101179.P16944802648861403726

/-! ## A101179.P1788773241389799218

`A101177(n+1)/(A077175(n+1)/A100918(n+1))%A077175(n+2)`
-/

namespace A101179.P1788773241389799218
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101177 (n + 1) : ℚ) / (Int.tmod (SequenceMachineLib.roundAway ((A077175 (n + 1) : ℚ) / (A100918 (n + 1) : ℚ))) (A077175 (n + 2)) : ℚ)

end

end A101179.P1788773241389799218

/-! ## A101179.P6782732005031479246

`A100918(n+1)-A117200(A208573(n+1))`
-/

namespace A101179.P6782732005031479246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100918 (n + 1) - A117200 (A208573 (n + 1)).toNat

end

end A101179.P6782732005031479246

/-!
# A101183: Number of times (>0) function f must be applied in A100800 to arrive at multiple of n, or 0 if multiple of n is never reached.

The programs for A101183, there is no canonical definition to state claims against.
-/

/-! ## A101183.P17894831539227978809

`∏{e}[A029576(n), #]`
-/

namespace A101183.P17894831539227978809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029576 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A101183.P17894831539227978809

/-! ## A101183.P17181316099705160011

`A291168(∑[4+a(n-1)])` with `a(0)=4, a(1)=6, a(2)=4, a(3)=1, a(4)=0, a(5)=-2, a(6)=2`
-/

namespace A101183.P17181316099705160011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4, 6, 4, 1, 0, -2, 2] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291168 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A101183.P17181316099705160011

/-! ## A101183.P5058149437484610483

`A274105(A035040(n))`
-/

namespace A101183.P5058149437484610483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274105 (A035040 n).toNat

end

end A101183.P5058149437484610483

/-! ## A101183.P11236075022230483148

`A213001(A099884(n))`
-/

namespace A101183.P11236075022230483148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213001 (A099884 n).toNat

end

end A101183.P11236075022230483148

/-! ## A101183.P18339131949373971037

`A139246(A229888(n))`
-/

namespace A101183.P18339131949373971037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139246 (A229888 n).toNat

end

end A101183.P18339131949373971037

/-!
# A101184: a(n) = n + pi(n) + pi(pi(n)) + pi(pi(pi(n))) + pi(pi(pi(pi(n)))) + ...

The programs for A101184, the canonical program `A101184.P10140231563246294860` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101184 has offset 1).

The definition of A101184 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A101184.P3660373473147711712

`∑[A049076(1+n)]`
-/

namespace A101184.P3660373473147711712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049076 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P3660373473147711712

namespace A101184

/-- `∑[A049076(1+n)]` -/
def P3660373473147711712.Spec : Prop :=
  ∀ n, P3660373473147711712.a n = A101184 (n + 1)

end A101184

/-! ## A101184.P16472822540518368101

`∑[1+A078442(n+1)]`
-/

namespace A101184.P16472822540518368101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A078442 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P16472822540518368101

namespace A101184

/-- `∑[1+A078442(n+1)]` -/
def P16472822540518368101.Spec : Prop :=
  ∀ n, P16472822540518368101.a n = A101184 (n + 1)

end A101184

/-! ## A101184.P12025001496592069960

`∑[1+val(A135141(1+n), 2)]`
-/

namespace A101184.P12025001496592069960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.valuation (A135141 (1 + n)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P12025001496592069960

namespace A101184

/-- `∑[1+val(A135141(1+n), 2)]` -/
def P12025001496592069960.Spec : Prop :=
  ∀ n, (P12025001496592069960.a n : ℤ) = A101184 (n + 1)

end A101184

/-! ## A101184.P10140231563246294860

`record[n+a(A000720(n))]` with `a(0)=1, a(1)=0, a(2)=3`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A101184

/-- `record[n+a(A000720(n))]` -/
def P10140231563246294860.Spec : Prop :=
  ∀ n, (P10140231563246294860.a n : ℤ) = A101184 (n + 1)

theorem P10140231563246294860.correct : P10140231563246294860.Spec := by
  intro n
  simp only [A101184, Nat.add_sub_cancel]

end A101184

/-! ## A101184.P16113404312555312262

`1+a(A033270(n+1))+n` with `a(0)=1`
-/

namespace A101184.P16113404312555312262
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + a (A033270 (n + 1)).toNat + n

end

end A101184.P16113404312555312262

namespace A101184

/-- `1+a(A033270(n+1))+n` -/
def P16113404312555312262.Spec : Prop :=
  ∀ n, (P16113404312555312262.a n : ℤ) = A101184 (n + 1)

end A101184

/-! ## A101184.P5160660135851748724

`A049076(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A101184.P5160660135851748724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A049076 (n + 1) + a (n - 1)

end

end A101184.P5160660135851748724

namespace A101184

/-- `A049076(n+1)+a(n-1)` -/
def P5160660135851748724.Spec : Prop :=
  ∀ n, P5160660135851748724.a n = A101184 (n + 1)

end A101184

/-! ## A101184.P16174221189022445465

`a(A082460(or(1, n)))+n+1` with `a(0)=1`
-/

namespace A101184.P16174221189022445465
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (A082460 (Nat.lor 1 n)).toNat + (n + 1)

end

end A101184.P16174221189022445465

namespace A101184

/-- `a(A082460(or(1, n)))+n+1` -/
def P16174221189022445465.Spec : Prop :=
  ∀ n, (P16174221189022445465.a n : ℤ) = A101184 (n + 1)

end A101184

/-! ## A101184.P2558513130854579599

`n+1+a(A000720(n+1)-1)` with `a(0)=1`
-/

namespace A101184.P2558513130854579599
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n + (1 + a (A000720 (n + 1) - 1).toNat)

end

end A101184.P2558513130854579599

namespace A101184

/-- `n+1+a(A000720(n+1)-1)` -/
def P2558513130854579599.Spec : Prop :=
  ∀ n, (P2558513130854579599.a n : ℤ) = A101184 (n + 1)

end A101184

/-! ## A101184.P9243396710230312160

`a(∑[A010051(n+1)]-1)+n+1` with `a(0)=1`
-/

namespace A101184.P9243396710230312160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat + (n + 1)

end

end A101184.P9243396710230312160

namespace A101184

/-- `a(∑[A010051(n+1)]-1)+n+1` -/
def P9243396710230312160.Spec : Prop :=
  ∀ n, (P9243396710230312160.a n : ℤ) = A101184 (n + 1)

end A101184

/-! ## A101184.P8379022679104657234

`a(∑[char[A000040(n+1)-1]]-1)+1+n` with `a(0)=1`
-/

namespace A101184.P8379022679104657234
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1) + 1 + n

end

end A101184.P8379022679104657234

namespace A101184

/-- `a(∑[char[A000040(n+1)-1]]-1)+1+n` -/
def P8379022679104657234.Spec : Prop :=
  ∀ n, (P8379022679104657234.a n : ℤ) = A101184 (n + 1)

end A101184

/-! ## A101184.P4158791299555583203

`a(∑[char[A006530(2*(n+1))-1]]-1)+1+n` with `a(0)=1`
-/

namespace A101184.P4158791299555583203
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (2 * (n + 1)) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (∑ j ∈ Finset.range (n + 1), f1 j - 1) + 1 + n

end

end A101184.P4158791299555583203

namespace A101184

/-- `a(∑[char[A006530(2*(n+1))-1]]-1)+1+n` -/
def P4158791299555583203.Spec : Prop :=
  ∀ n, (P4158791299555583203.a n : ℤ) = A101184 (n + 1)

end A101184

/-! ## A101184.P14736567036980321216

`a(A230980(n+1)-1)+n+1` with `a(0)=1`
-/

namespace A101184.P14736567036980321216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (A230980 (n + 1) - 1).toNat + (n + 1)

end

end A101184.P14736567036980321216

namespace A101184

/-- `a(A230980(n+1)-1)+n+1` -/
def P14736567036980321216.Spec : Prop :=
  ∀ n, (P14736567036980321216.a n : ℤ) = A101184 (n + 1)

end A101184

/-! ## A101184.P14508401498153404951

`∑[A322027(A000040(n+1))]`
-/

namespace A101184.P14508401498153404951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322027 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P14508401498153404951

namespace A101184

/-- `∑[A322027(A000040(n+1))]` -/
def P14508401498153404951.Spec : Prop :=
  ∀ n, P14508401498153404951.a n = A101184 (n + 1)

end A101184

/-! ## A101184.P4245137995703599823

`∑[A322027(A001747(n+2)/2)]`
-/

namespace A101184.P4245137995703599823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322027 (SequenceMachineLib.roundAway ((A001747 (n + 2) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P4245137995703599823

namespace A101184

/-- `∑[A322027(A001747(n+2)/2)]` -/
def P4245137995703599823.Spec : Prop :=
  ∀ n, P4245137995703599823.a n = A101184 (n + 1)

end A101184

/-! ## A101184.P9334509096298952071

`∑[A322027(p?[A322030(n+1)])]`
-/

namespace A101184.P9334509096298952071
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322030 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322027 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P9334509096298952071

namespace A101184

/-- `∑[A322027(p?[A322030(n+1)])]` -/
def P9334509096298952071.Spec : Prop :=
  ∀ n, P9334509096298952071.a n = A101184 (n + 1)

end A101184

/-! ## A101184.P18343277506274094997

`∑[A322027(A001747(n+2))]`
-/

namespace A101184.P18343277506274094997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322027 (A001747 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P18343277506274094997

namespace A101184

/-- `∑[A322027(A001747(n+2))]` -/
def P18343277506274094997.Spec : Prop :=
  ∀ n, P18343277506274094997.a n = A101184 (n + 1)

end A101184

/-! ## A101184.P5420023176487276165

`∑[A078442(A008578(n+2))]`
-/

namespace A101184.P5420023176487276165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078442 (A008578 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P5420023176487276165

namespace A101184

/-- `∑[A078442(A008578(n+2))]` -/
def P5420023176487276165.Spec : Prop :=
  ∀ n, P5420023176487276165.a n = A101184 (n + 1)

end A101184

/-! ## A101184.P7887682525005871549

`∑[A001511(A135141(n+1))]`
-/

namespace A101184.P7887682525005871549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A135141 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P7887682525005871549

namespace A101184

/-- `∑[A001511(A135141(n+1))]` -/
def P7887682525005871549.Spec : Prop :=
  ∀ n, P7887682525005871549.a n = A101184 (n + 1)

end A101184

/-! ## A101184.P15653349548081731051

`∑[A055396(A246681(n+1))]`
-/

namespace A101184.P15653349548081731051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A246681 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P15653349548081731051

namespace A101184

/-- `∑[A055396(A246681(n+1))]` -/
def P15653349548081731051.Spec : Prop :=
  ∀ n, P15653349548081731051.a n = A101184 (n + 1)

end A101184

/-! ## A101184.P12029039436024215755

`∑[A001511(A246367(n+1))]`
-/

namespace A101184.P12029039436024215755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A246367 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101184.P12029039436024215755

namespace A101184

/-- `∑[A001511(A246367(n+1))]` -/
def P12029039436024215755.Spec : Prop :=
  ∀ n, P12029039436024215755.a n = A101184 (n + 1)

end A101184

/-!
# A101185: Complement of A101184.

The programs for A101185, there is no canonical definition to state claims against.
-/

/-! ## A101185.P9975436569553917887

`comp[n+a(A000720(n))]` with `a(0)=0`
-/

namespace A101185.P9975436569553917887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  n + f1 (A000720 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A101185.P9975436569553917887

/-! ## A101185.P1556458291142204651

`comp[A101184(n+1)-1]+1`
-/

namespace A101185.P1556458291142204651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101184 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A101185.P1556458291142204651

/-! ## A101185.P12098576291854838037

`eq[char[A101184(n+1)], A000007(n)]`
-/

namespace A101185.P12098576291854838037
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101184 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A101185.P12098576291854838037

/-! ## A101185.P3601178778863696400

`eq[char[A101184(n+1)], A000038(n)]`
-/

namespace A101185.P3601178778863696400
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101184 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A101185.P3601178778863696400

/-! ## A101185.P4850936179035162075

`comp[∪[A101165(2*n), A101184(n+1)]]`
-/

namespace A101185.P4850936179035162075
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101165 (2 * n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101184 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A101185.P4850936179035162075

/-! ## A101185.P18135422162633989500

`comp[∪[A101166(2*n), A101184(n+1)]]`
-/

namespace A101185.P18135422162633989500
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101166 (2 * n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101184 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A101185.P18135422162633989500

/-!
# A101190: G.f.: A(x) = Sum_{n>=0} a(n)/2^A005187(n) * x^n = lim_{n->oo} F(n)^(1/2^n) where F(n) is defined by F(n) = F(n-1)^2 + x^(2^n-1) for n >= 1 with F(0) = 1.

The programs for A101190, there is no canonical definition to state claims against.
-/

/-! ## A101190.P18157728348945208275

`A358378(A000108(n))-A278385(2*n+5)`
-/

namespace A101190.P18157728348945208275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358378 (A000108 n).toNat - A278385 (2 * n + 5)

end

end A101190.P18157728348945208275

/-!
# A101191: G.f.: A(x) = Sum_{n>=0}a(n)/2^A004134(n)*x^n = limit_{n->oo} F(n)^(1/2^(n+1)) where F(n) is the n-th iteration of: F(0) = 1, F(n) = F(n-1)^2 + x^(2^n-1) for n>=1.

The programs for A101191, there is no canonical definition to state claims against.
-/

/-! ## A101191.P10250013413657518891

`A001057(floor((A354233(n)+1)/2))`
-/

namespace A101191.P10250013413657518891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 ⌊(A354233 n + 1 : ℚ) / 2⌋.toNat

end

end A101191.P10250013413657518891

/-!
# A101192: G.f. defined as the limit: A(x) = lim_{n->oo} F(n)^(1/3^(n-1)) where F(n) is the n-th iteration of: F(0) = 1, F(n) = F(n-1)^3 + (3x)^((3^n-1)/2) for n >= 1.

The programs for A101192, there is no canonical definition to state claims against.
-/

/-! ## A101192.P15850548426420067093

`A288571(lcm(A013939(n+3), A014068(n)))`
-/

namespace A101192.P15850548426420067093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288571 (Int.lcm (A013939 (n + 3)) (A014068 n))

end

end A101192.P15850548426420067093

/-! ## A101192.P9518728220666422778

`A111575(3*(n+1))*A117449(A000578(2*n))`
-/

namespace A101192.P9518728220666422778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111575 (3 * (n + 1)) * A117449 (A000578 (2 * n)).toNat

end

end A101192.P9518728220666422778

/-!
# A101193: G.f. defined as the limit: A(x) = lim_{n->oo} F(n)^(1/4^(n-1)) where F(n) is the n-th iteration of: F(0) = 1, F(n) = F(n-1)^4 + (4x)^((4^n-1)/3) for n >= 1.

The programs for A101193, there is no canonical definition to state claims against.
-/

/-! ## A101193.P8113705570651979506

`∑{p}[3-n, #]^∑{p}[n+1, #!]`
-/

namespace A101193.P8113705570651979506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f1 n).natAbs, p) ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorial p)

end

end A101193.P8113705570651979506

/-! ## A101193.P14812776952186068679

`4^(a(n-1)+4)` with `a(0)=1, a(1)=4, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A101193.P14812776952186068679
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 0, 0, 0] fun n a =>
  4 ^ (a (n - 1) + 4)

end

end A101193.P14812776952186068679

/-!
# A101194: G.f. defined as the limit: A(x) = lim_{n->oo} F(n)^(1/5^(n-1)) where F(n) is the n-th iteration of: F(0) = 1, F(n) = F(n-1)^5 + (5x)^((5^n-1)/4) for n >= 1.

The programs for A101194, there is no canonical definition to state claims against.
-/

/-! ## A101194.P12041493908594959461

`∏{p}[A281619(n+1), A010676(#)]`
-/

namespace A101194.P12041493908594959461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281619 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A010676 p

end

end A101194.P12041493908594959461

/-! ## A101194.P6343188639753022265

`A057637(xor(2*n, A120033(2*(n+1))))`
-/

namespace A101194.P6343188639753022265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057637 (Int.xor (2 * n : ℤ) (A120033 (2 * (n + 1)))).toNat

end

end A101194.P6343188639753022265

/-! ## A101194.P12750491694489766062

`A133337(comp[or(n, n+3)]+A032551(n+2)+1)`
-/

namespace A101194.P12750491694489766062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 3)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133337 ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) + (A032551 (n + 2) + 1)).toNat

end

end A101194.P12750491694489766062

/-!
# A101195: Expansion of psi(x^3) / psi(x) in powers of x where psi() is a Ramanujan theta function.

The programs for A101195, there is no canonical definition to state claims against.
-/

/-! ## A101195.P16794767253536029074

`(-1)^n*A036018(n)`
-/

namespace A101195.P16794767253536029074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A036018 n

end

end A101195.P16794767253536029074

/-! ## A101195.P8609924659933815774

`A036018(n)*(-1)^n`
-/

namespace A101195.P8609924659933815774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036018 n * (-1) ^ n

end

end A101195.P8609924659933815774

/-! ## A101195.P3887236556362132948

`A036018(n)/A033999(n)`
-/

namespace A101195.P3887236556362132948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036018 n : ℚ) / (A033999 n : ℚ)

end

end A101195.P3887236556362132948

/-! ## A101195.P6391907997418743638

`A036018(n)/ratio[A057077(n)]`
-/

namespace A101195.P6391907997418743638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036018 n : ℚ) / ((f1 (n + 1) : ℚ) / (f1 n : ℚ))

end

end A101195.P6391907997418743638

/-! ## A101195.P3553608510360107472

`A271722(Δ[n²])`
-/

namespace A101195.P3553608510360107472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271722 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A101195.P3553608510360107472

/-! ## A101195.P5110494438527198943

`A256626(3*n+1)`
-/

namespace A101195.P5110494438527198943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256626 (3 * n + 1)

end

end A101195.P5110494438527198943

/-! ## A101195.P16979062038738168440

`A256626(A008486(n)+1)+A000007(n)`
-/

namespace A101195.P16979062038738168440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256626 (A008486 n + 1).toNat + A000007 n

end

end A101195.P16979062038738168440

/-!
# A101196: Position of n-th n after the decimal point in Pi.

The programs for A101196, there is no canonical definition to state claims against.
-/

/-! ## A101196.P15677365429662793187

`A196732(n+1)-A009001(A077957(n))`
-/

namespace A101196.P15677365429662793187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196732 (n + 1) - A009001 (A077957 n).toNat

end

end A101196.P15677365429662793187

/-! ## A101196.P16094425859507316483

`A196732(n+1)-A009001(A011782(n))`
-/

namespace A101196.P16094425859507316483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196732 (n + 1) - A009001 (A011782 n).toNat

end

end A101196.P16094425859507316483

/-! ## A101196.P9070130320011447852

`A196732(n+1)-A009001(A131577(n))`
-/

namespace A101196.P9070130320011447852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196732 (n + 1) - A009001 (A131577 n).toNat

end

end A101196.P9070130320011447852

/-! ## A101196.P7301636156088500792

`A065254(A078213(n+1)+10*n)-A009001(A011782(n))`
-/

namespace A101196.P7301636156088500792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065254 (A078213 (n + 1) + (10 * n : ℤ)).toNat - A009001 (A011782 n).toNat

end

end A101196.P7301636156088500792

/-! ## A101196.P12878583558121306134

`A065254(A078213(n+1)+10*n)-A009001(A077957(n))`
-/

namespace A101196.P12878583558121306134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065254 (A078213 (n + 1) + (10 * n : ℤ)).toNat - A009001 (A077957 n).toNat

end

end A101196.P12878583558121306134

/-!
# A101197: Lengths of successive words (starting with a) under the substitution: {a -> aab, b -> aac, c -> b}.

The programs for A101197, the canonical program `A101197.P1686148446952103945` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A101197 has offset 0).

The definition of A101197 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A101197.P9363644632473156754

`ogf((1+x)/(1-2x-3x^2+2x^3))`
-/

namespace A101197.P9363644632473156754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -2, -3, 2] n

end

end A101197.P9363644632473156754

namespace A101197

/-- `ogf((1+x)/(1-2x-3x^2+2x^3))` -/
def P9363644632473156754.Spec : Prop :=
  ∀ n, P9363644632473156754.a n = A101197 n

/-- Found by the tactic `generating_function`. -/
theorem P9363644632473156754.correct : P9363644632473156754.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A101197, Nat.add_sub_cancel, A101197.P9363644632473156754.a, A101197.P1686148446952103945.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A101197

/-! ## A101197.P1686148446952103945

`2*a(n-1)+3*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=3, a(2)=9`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A101197

/-- `2*a(n-1)+3*a(n-2)-2*a(n-3)` -/
def P1686148446952103945.Spec : Prop :=
  ∀ n, P1686148446952103945.a n = A101197 n

theorem P1686148446952103945.correct : P1686148446952103945.Spec := by
  intro n
  simp only [A101197]

end A101197

/-! ## A101197.P16076961515004859298

`2*A046672(n)-A054854(n)`
-/

namespace A101197.P16076961515004859298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046672 n - A054854 n

end

end A101197.P16076961515004859298

namespace A101197

/-- `2*A046672(n)-A054854(n)` -/
def P16076961515004859298.Spec : Prop :=
  ∀ n, P16076961515004859298.a n = A101197 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16076961515004859298.correct : P16076961515004859298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101197] [A101197.P16076961515004859298.a, A101197.P1686148446952103945.a] [A046672, A046672.P6292427835853316728.a, A054854, A054854.P3746837891486373270.a]

end A101197

/-! ## A101197.P1713686021907985852

`A054854(n)+∑[A230893(n+1)]`
-/

namespace A101197.P1713686021907985852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054854 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A101197.P1713686021907985852

namespace A101197

/-- `A054854(n)+∑[A230893(n+1)]` -/
def P1713686021907985852.Spec : Prop :=
  ∀ n, P1713686021907985852.a n = A101197 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1713686021907985852.correct : P1713686021907985852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101197] [A101197.P1713686021907985852.f1, A101197.P1713686021907985852.a, A101197.P1686148446952103945.a] [A054854, A054854.P3746837891486373270.a, A230893, A230893.P10344782664287852436.a]

end A101197

/-! ## A101197.P14510114325176433277

`A054854(n+1)-A230893(n+1)`
-/

namespace A101197.P14510114325176433277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054854 (n + 1) - A230893 (n + 1)

end

end A101197.P14510114325176433277

namespace A101197

/-- `A054854(n+1)-A230893(n+1)` -/
def P14510114325176433277.Spec : Prop :=
  ∀ n, P14510114325176433277.a n = A101197 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14510114325176433277.correct : P14510114325176433277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101197] [A101197.P14510114325176433277.a, A101197.P1686148446952103945.a] [A054854, A054854.P3746837891486373270.a, A230893, A230893.P10344782664287852436.a]

end A101197

/-! ## A101197.P2142013211102024923

`Δ[A046672(n)]-A230893(n+1)`
-/

namespace A101197.P2142013211102024923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046672 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A230893 (n + 1)

end

end A101197.P2142013211102024923

namespace A101197

/-- `Δ[A046672(n)]-A230893(n+1)` -/
def P2142013211102024923.Spec : Prop :=
  ∀ n, P2142013211102024923.a n = A101197 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2142013211102024923.correct : P2142013211102024923.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101197] [A101197.P2142013211102024923.f1, A101197.P2142013211102024923.a, A101197.P1686148446952103945.a] [A046672, A046672.P6292427835853316728.a, A230893, A230893.P10344782664287852436.a]

end A101197

/-! ## A101197.P11298514933818148199

`3*A046672(n)-A228501(n+1)`
-/

namespace A101197.P11298514933818148199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A046672 n - A228501 (n + 1)

end

end A101197.P11298514933818148199

namespace A101197

/-- `3*A046672(n)-A228501(n+1)` -/
def P11298514933818148199.Spec : Prop :=
  ∀ n, P11298514933818148199.a n = A101197 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11298514933818148199.correct : P11298514933818148199.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101197] [A101197.P11298514933818148199.a, A101197.P1686148446952103945.a] [A046672, A046672.P6292427835853316728.a, A228501, A228501.P7214165198873070640.a]

end A101197

/-! ## A101197.P16516141107445006125

`A259508(n+1)-A251319(n+1)`
-/

namespace A101197.P16516141107445006125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259508 (n + 1) - A251319 (n + 1)

end

end A101197.P16516141107445006125

namespace A101197

/-- `A259508(n+1)-A251319(n+1)` -/
def P16516141107445006125.Spec : Prop :=
  ∀ n, P16516141107445006125.a n = A101197 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16516141107445006125.correct : P16516141107445006125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A101197] [A101197.P16516141107445006125.a, A101197.P1686148446952103945.a] [A251319, A251319.P15527386144910276059.a, A259508, A259508.P4171524389760513125.a]

end A101197

/-! ## A101197.P354116724805112880

`Δ[A259508(n+2)]%A259508(n+1)`
-/

namespace A101197.P354116724805112880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259508 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A259508 (n + 1))

end

end A101197.P354116724805112880

namespace A101197

/-- `Δ[A259508(n+2)]%A259508(n+1)` -/
def P354116724805112880.Spec : Prop :=
  ∀ n, P354116724805112880.a n = A101197 n

end A101197

/-!
# A101198: Number of partitions of n with rank 1 (the rank of a partition is the largest part minus the number of parts).

The programs for A101198, there is no canonical definition to state claims against.
-/

/-! ## A101198.P7251595353979749731

`A064173(n+1)-A123975(n+1)`
-/

namespace A101198.P7251595353979749731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064173 (n + 1) - A123975 (n + 1)

end

end A101198.P7251595353979749731

/-! ## A101198.P6996397075396065704

`A064174(n+1)-(A123975(n+1)+A047993(n+1))`
-/

namespace A101198.P6996397075396065704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064174 (n + 1) - (A123975 (n + 1) + A047993 (n + 1))

end

end A101198.P6996397075396065704

/-! ## A101198.P9264409981413058521

`Δ[A064174(n+1)]-A101199(n+1)`
-/

namespace A101198.P9264409981413058521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064174 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A101199 (n + 1)

end

end A101198.P9264409981413058521

/-! ## A101198.P12933356664926994721

`A064174(n+2)-(A101199(n+1)+A064174(n+1))`
-/

namespace A101198.P12933356664926994721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064174 (n + 2) - (A101199 (n + 1) + A064174 (n + 1))

end

end A101198.P12933356664926994721

/-! ## A101198.P7737832549174135552

`A000041(n+1)-(A123975(n+1)+A064174(n+1))`
-/

namespace A101198.P7737832549174135552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - (A123975 (n + 1) + A064174 (n + 1))

end

end A101198.P7737832549174135552

/-! ## A101198.P9878158963871590470

`Δ[A000041(n+1)-A064173(n+1)]-A101199(n+1)`
-/

namespace A101198.P9878158963871590470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A064173 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A101199 (n + 1)

end

end A101198.P9878158963871590470

/-! ## A101198.P7543994885309294308

`Δ[(A047993(n+1)+A000041(n+1))/2]-A101199(n+1)`
-/

namespace A101198.P7543994885309294308
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A047993 (n + 1) + A000041 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A101199 (n + 1) : ℚ)

end

end A101198.P7543994885309294308

/-! ## A101198.P17663583869384846522

`A129528(n+1)-A047993(n+1)`
-/

namespace A101198.P17663583869384846522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129528 (n + 1) - A047993 (n + 1)

end

end A101198.P17663583869384846522

/-! ## A101198.P15108499575633470472

`A105806(∑[n]+2)`
-/

namespace A101198.P15108499575633470472
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105806 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A101198.P15108499575633470472

/-! ## A101198.P14011945996537438375

`A105806(A133263(n))-A000007(n)`
-/

namespace A101198.P14011945996537438375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105806 (A133263 n).toNat - A000007 n

end

end A101198.P14011945996537438375

/-! ## A101198.P13588912205263858151

`A105806(A133263(n))%A000070(n)`
-/

namespace A101198.P13588912205263858151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A105806 (A133263 n).toNat) (A000070 n)

end

end A101198.P13588912205263858151

/-! ## A101198.P4453702348100195709

`A105806(A133263(n))-A000038(n)/2`
-/

namespace A101198.P4453702348100195709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105806 (A133263 n).toNat : ℚ) - (A000038 n : ℚ) / 2

end

end A101198.P4453702348100195709

/-! ## A101198.P7535894513232163276

`xor(A000007(2*n), A105806(A133263(n)))`
-/

namespace A101198.P7535894513232163276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 (2 * n)) (A105806 (A133263 n).toNat)

end

end A101198.P7535894513232163276

/-! ## A101198.P3544465870274945156

`char[A120385(n+1)]*A105806(A133263(n))`
-/

namespace A101198.P3544465870274945156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120385 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A105806 (A133263 n).toNat

end

end A101198.P3544465870274945156

/-!
# A101199: Number of partitions of n with rank 2 (the rank of a partition is the largest part minus the number of parts).

The programs for A101199, there is no canonical definition to state claims against.
-/

/-! ## A101199.P17009648549290763571

`A123975(1+n)-A363230(n+1)`
-/

namespace A101199.P17009648549290763571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123975 (1 + n) - A363230 (n + 1)

end

end A101199.P17009648549290763571

/-! ## A101199.P12673701697983511411

`A123975(n+1)-(A363231(n+1)+A101200(n+1))`
-/

namespace A101199.P12673701697983511411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123975 (n + 1) - (A363231 (n + 1) + A101200 (n + 1))

end

end A101199.P12673701697983511411

/-! ## A101199.P10565825712568628770

`A064173(n+1)-(A363230(n+1)+A101198(n+1))`
-/

namespace A101199.P10565825712568628770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064173 (n + 1) - (A363230 (n + 1) + A101198 (n + 1))

end

end A101199.P10565825712568628770

/-! ## A101199.P17401371487458936723

`Δ[A064174(n+1)]-A101198(n+1)`
-/

namespace A101199.P17401371487458936723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064174 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A101198 (n + 1)

end

end A101199.P17401371487458936723

/-! ## A101199.P12204450611359381571

`A064174(n+2)-(A101198(n+1)+A064174(n+1))`
-/

namespace A101199.P12204450611359381571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064174 (n + 2) - (A101198 (n + 1) + A064174 (n + 1))

end

end A101199.P12204450611359381571

/-! ## A101199.P16119153671246720577

`A123975(n+1)+A064174(n+2)-A000041(n+1)`
-/

namespace A101199.P16119153671246720577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123975 (n + 1) + (A064174 (n + 2) - A000041 (n + 1))

end

end A101199.P16119153671246720577

/-! ## A101199.P9910823456529390517

`Δ[A064174(n+1)]-(A129528(n+1)-A047993(n+1))`
-/

namespace A101199.P9910823456529390517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064174 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A129528 (n + 1) - A047993 (n + 1))

end

end A101199.P9910823456529390517

/-! ## A101199.P13410730949730467163

`A063995(A027688(n)+char[1])`
-/

namespace A101199.P13410730949730467163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063995 (A027688 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A101199.P13410730949730467163

/-! ## A101199.P14247102258336078047

`A060576(n)*A063995(A027688(n))`
-/

namespace A101199.P14247102258336078047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n * A063995 (A027688 n).toNat

end

end A101199.P14247102258336078047

/-! ## A101199.P3386989159902090605

`A105806(A152950(n+1))%A199927(n)`
-/

namespace A101199.P3386989159902090605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A105806 (A152950 (n + 1)).toNat) (A199927 n)

end

end A101199.P3386989159902090605

/-! ## A101199.P7199389378269983389

`C(A105806(A152950(n+1)), A141044(n))`
-/

namespace A101199.P7199389378269983389
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A105806 (A152950 (n + 1)).toNat).toNat (A141044 n).toNat

end

end A101199.P7199389378269983389

