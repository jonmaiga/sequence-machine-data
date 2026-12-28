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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C036
import Seq.B000.C038
import Seq.B000.C040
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
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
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
import Seq.B007.C001
import Seq.B008.C000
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.offset_window_closers
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.unfold_ring
import Tactics.Generated.window7_closers_references
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A373300: Sum of successive integers in a row of length p(n) where p counts integer partitions.

The programs for A373300, there is no canonical definition to state claims against.
-/

/-! ## A373300.P3561517958394661393

`Δ[C(A000070(n), 2)]`
-/

namespace A373300.P3561517958394661393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000070 n).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373300.P3561517958394661393

/-! ## A373300.P8097491555421867582

`Δ[C(∑[A000041(n)], 2)]`
-/

namespace A373300.P8097491555421867582
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373300.P8097491555421867582

/-! ## A373300.P13730982682491580474

`Δ[C(A025065(2*n), 2)]`
-/

namespace A373300.P13730982682491580474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A025065 (2 * n)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373300.P13730982682491580474

/-! ## A373300.P1112585098265483726

`Δ[C(∑[A000065(n)+1], 2)]`
-/

namespace A373300.P1112585098265483726
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373300.P1112585098265483726

/-! ## A373300.P9096139436634555802

`Δ[C(∑[A035363(2*n)], 2)]`
-/

namespace A373300.P9096139436634555802
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373300.P9096139436634555802

/-!
# A373301: Sum of successive nonnegative integers in a row of length p(n) where p counts integer partitions.

The programs for A373301, there is no canonical definition to state claims against.
-/

/-! ## A373301.P6441725429738691634

`Δ[C(A000070(n)-1, 2)]`
-/

namespace A373301.P6441725429738691634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000070 n - 1).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373301.P6441725429738691634

/-! ## A373301.P11040000513564024601

`Δ[C(n+A058682(n), 2)]`
-/

namespace A373301.P11040000513564024601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n : ℤ) + A058682 n).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373301.P11040000513564024601

/-! ## A373301.P4117096908756479057

`Δ[C(∑[A000041(n)]-1, 2)]`
-/

namespace A373301.P4117096908756479057
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j - 1).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373301.P4117096908756479057

/-! ## A373301.P14751257960072230736

`A373300(n+1)-Δ[A000070(n)]`
-/

namespace A373301.P14751257960072230736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373300 (n + 1) - (f1 (n + 1) - f1 n)

end

end A373301.P14751257960072230736

/-! ## A373301.P12492532871277231891

`A373300(n+1)-record[A035363(n)]`
-/

namespace A373301.P12492532871277231891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373300 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373301.P12492532871277231891

/-!
# A373302: Number of compositions of 6*n-2 into parts 1 and 6.

The programs for A373302, the canonical program `A373302.P16178244919817638420` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373302 has offset 1).

The definition of A373302 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373302.P7554312992451733965

`ogf((1-x)/(1-7x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A373302.P7554312992451733965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -7, 15, -20, 15, -6, 1] n

end

end A373302.P7554312992451733965

namespace A373302

/-- `ogf((1-x)/(1-7x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P7554312992451733965.Spec : Prop :=
  ∀ n, P7554312992451733965.a n = A373302 (n + 1)

end A373302

/-! ## A373302.P16178244919817638420

`A005708(6*(n+1)-2)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373302

/-- `A005708(6*(n+1)-2)` -/
def P16178244919817638420.Spec : Prop :=
  ∀ n, P16178244919817638420.a n = A373302 (n + 1)

theorem P16178244919817638420.correct : P16178244919817638420.Spec := by
  intro n
  simp only [A373302, Nat.add_sub_cancel]

end A373302

/-! ## A373302.P5549904100595433015

`∑[A373958(1+n)]`
-/

namespace A373302.P5549904100595433015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373958 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373302.P5549904100595433015

namespace A373302

/-- `∑[A373958(1+n)]` -/
def P5549904100595433015.Spec : Prop :=
  ∀ n, P5549904100595433015.a n = A373302 (n + 1)

end A373302

/-! ## A373302.P17331595264596981247

`∑[A373638(Δ[n²])]`
-/

namespace A373302.P17331595264596981247
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373638 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373302.P17331595264596981247

namespace A373302

/-- `∑[A373638(Δ[n²])]` -/
def P17331595264596981247.Spec : Prop :=
  ∀ n, P17331595264596981247.a n = A373302 (n + 1)

end A373302

/-! ## A373302.P12867367967885197696

`A373639(3*n+2)`
-/

namespace A373302.P12867367967885197696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373639 (3 * n + 2)

end

end A373302.P12867367967885197696

namespace A373302

/-- `A373639(3*n+2)` -/
def P12867367967885197696.Spec : Prop :=
  ∀ n, P12867367967885197696.a n = A373302 (n + 1)

end A373302

/-! ## A373302.P14843381166626999028

`∑[∑[A373959(n+1)]]`
-/

namespace A373302.P14843381166626999028
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373959 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373302.P14843381166626999028

namespace A373302

/-- `∑[∑[A373959(n+1)]]` -/
def P14843381166626999028.Spec : Prop :=
  ∀ n, P14843381166626999028.a n = A373302 (n + 1)

end A373302

/-! ## A373302.P17297706751036944464

`∑[∑[A373653(2*n+1)]]`
-/

namespace A373302.P17297706751036944464
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373653 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373302.P17297706751036944464

namespace A373302

/-- `∑[∑[A373653(2*n+1)]]` -/
def P17297706751036944464.Spec : Prop :=
  ∀ n, P17297706751036944464.a n = A373302 (n + 1)

end A373302

/-! ## A373302.P12015890484476610424

`Δ[A017900(A016969(n))]`
-/

namespace A373302.P12015890484476610424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017900 (A016969 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373302.P12015890484476610424

namespace A373302

/-- `Δ[A017900(A016969(n))]` -/
def P12015890484476610424.Spec : Prop :=
  ∀ n, P12015890484476610424.a n = A373302 (n + 1)

end A373302

/-! ## A373302.P5018838299515405645

`A017900(A016957(n+1))`
-/

namespace A373302.P5018838299515405645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017900 (A016957 (n + 1)).toNat

end

end A373302.P5018838299515405645

namespace A373302

/-- `A017900(A016957(n+1))` -/
def P5018838299515405645.Spec : Prop :=
  ∀ n, P5018838299515405645.a n = A373302 (n + 1)

end A373302

/-! ## A373302.P16882947250020051575

`A099242(n+1)-(A373958(n+2)+A099242(n))`
-/

namespace A373302.P16882947250020051575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099242 (n + 1) - (A373958 (n + 2) + A099242 n)

end

end A373302.P16882947250020051575

namespace A373302

/-- `A099242(n+1)-(A373958(n+2)+A099242(n))` -/
def P16882947250020051575.Spec : Prop :=
  ∀ n, P16882947250020051575.a n = A373302 (n + 1)

end A373302

/-!
# A373303: First differences of A371176.

The programs for A373303, the canonical program `A373303.P10871280826768265393` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373303 has offset 1).

The definition of A373303 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A371176, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373303.P10871280826768265393

`A371176(n+2)-A371176(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373303

/-- `A371176(n+2)-A371176(n+1)` -/
def P10871280826768265393.Spec : Prop :=
  ∀ n, P10871280826768265393.a n = A373303 (n + 1)

theorem P10871280826768265393.correct : P10871280826768265393.Spec := by
  intro n
  simp only [A373303, Nat.add_sub_cancel]

end A373303

/-! ## A373303.P2662741558348321918

`Δ[A371176(1+n)]`
-/

namespace A373303.P2662741558348321918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371176 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373303.P2662741558348321918

namespace A373303

/-- `Δ[A371176(1+n)]` -/
def P2662741558348321918.Spec : Prop :=
  ∀ n, P2662741558348321918.a n = A373303 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P2662741558348321918.correct : P2662741558348321918.Spec := by
  sequence_tactic Tactics.unfold_ring [A373303] [A373303.P2662741558348321918.f1, A373303.P2662741558348321918.a, A373303.P10871280826768265393.a] []

end A373303

/-! ## A373303.P8455041622872378071

`2^A213911(1+n)`
-/

namespace A373303.P8455041622872378071
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A213911 (1 + n) : ℤ)

end

end A373303.P8455041622872378071

namespace A373303

/-- `2^A213911(1+n)` -/
def P8455041622872378071.Spec : Prop :=
  ∀ n, P8455041622872378071.a n = (A373303 (n + 1) : ℚ)

end A373303

/-! ## A373303.P15739740484226007388

`A016116(A104324(n+1))`
-/

namespace A373303.P15739740484226007388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A104324 (n + 1)).toNat

end

end A373303.P15739740484226007388

namespace A373303

/-- `A016116(A104324(n+1))` -/
def P15739740484226007388.Spec : Prop :=
  ∀ n, P15739740484226007388.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P10582094819925258844

`A060632(A048679(n+1))`
-/

namespace A373303.P10582094819925258844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (A048679 (n + 1)).toNat

end

end A373303.P10582094819925258844

namespace A373303

/-- `A060632(A048679(n+1))` -/
def P10582094819925258844.Spec : Prop :=
  ∀ n, P10582094819925258844.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P2195071008832236515

`A106737(A295897(n+2)-A003714(n+1))`
-/

namespace A373303.P2195071008832236515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106737 (A295897 (n + 2) - A003714 (n + 1)).toNat

end

end A373303.P2195071008832236515

namespace A373303

/-- `A106737(A295897(n+2)-A003714(n+1))` -/
def P2195071008832236515.Spec : Prop :=
  ∀ n, P2195071008832236515.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P10778596330439370558

`A048896(A003714(n+1))`
-/

namespace A373303.P10778596330439370558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048896 (A003714 (n + 1)).toNat

end

end A373303.P10778596330439370558

namespace A373303

/-- `A048896(A003714(n+1))` -/
def P10778596330439370558.Spec : Prop :=
  ∀ n, P10778596330439370558.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P6866598676789830078

`A277561(A003714(n+1)-1)`
-/

namespace A373303.P6866598676789830078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277561 (A003714 (n + 1) - 1).toNat

end

end A373303.P6866598676789830078

namespace A373303

/-- `A277561(A003714(n+1)-1)` -/
def P6866598676789830078.Spec : Prop :=
  ∀ n, P6866598676789830078.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P6834074586898997576

`filter[A365538(n+1), A010060(#)]`
-/

namespace A373303.P6834074586898997576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010060 (f1 j).toNat = 1) n)

end

end A373303.P6834074586898997576

namespace A373303

/-- `filter[A365538(n+1), A010060(#)]` -/
def P6834074586898997576.Spec : Prop :=
  ∀ n, P6834074586898997576.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P41421923034041494

`filter[A365538(n+1), A011558(#)]`
-/

namespace A373303.P41421923034041494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A373303.P41421923034041494

namespace A373303

/-- `filter[A365538(n+1), A011558(#)]` -/
def P41421923034041494.Spec : Prop :=
  ∀ n, P41421923034041494.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P13578358222553539735

`filter[A365538(n+1), A011655(#)]`
-/

namespace A373303.P13578358222553539735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011655 (f1 j).toNat = 1) n)

end

end A373303.P13578358222553539735

namespace A373303

/-- `filter[A365538(n+1), A011655(#)]` -/
def P13578358222553539735.Spec : Prop :=
  ∀ n, P13578358222553539735.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P7604567868968935379

`filter[A365538(n+1), A014578(#)]`
-/

namespace A373303.P7604567868968935379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A014578 (f1 j).toNat = 1) n)

end

end A373303.P7604567868968935379

namespace A373303

/-- `filter[A365538(n+1), A014578(#)]` -/
def P7604567868968935379.Spec : Prop :=
  ∀ n, P7604567868968935379.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P8002990700583926579

`filter[A365538(n+1), A022928(#)]`
-/

namespace A373303.P8002990700583926579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A022928 (f1 j).toNat = 1) n)

end

end A373303.P8002990700583926579

namespace A373303

/-- `filter[A365538(n+1), A022928(#)]` -/
def P8002990700583926579.Spec : Prop :=
  ∀ n, P8002990700583926579.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P8115147253034894745

`filter[A365538(n+1), A022932(#)]`
-/

namespace A373303.P8115147253034894745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A022932 (f1 j).toNat = 1) n)

end

end A373303.P8115147253034894745

namespace A373303

/-- `filter[A365538(n+1), A022932(#)]` -/
def P8115147253034894745.Spec : Prop :=
  ∀ n, P8115147253034894745.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P8660360251430377422

`filter[A365538(n+1), A048820(#)]`
-/

namespace A373303.P8660360251430377422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A048820 (f1 j).toNat = 1) n)

end

end A373303.P8660360251430377422

namespace A373303

/-- `filter[A365538(n+1), A048820(#)]` -/
def P8660360251430377422.Spec : Prop :=
  ∀ n, P8660360251430377422.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P8481594005543533382

`filter[A365538(n+1), A075897(#)]`
-/

namespace A373303.P8481594005543533382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A075897 (f1 j).toNat = 1) n)

end

end A373303.P8481594005543533382

namespace A373303

/-- `filter[A365538(n+1), A075897(#)]` -/
def P8481594005543533382.Spec : Prop :=
  ∀ n, P8481594005543533382.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P11123556061576124055

`filter[A365538(n+1), A097325(#)]`
-/

namespace A373303.P11123556061576124055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A097325 (f1 j).toNat = 1) n)

end

end A373303.P11123556061576124055

namespace A373303

/-- `filter[A365538(n+1), A097325(#)]` -/
def P11123556061576124055.Spec : Prop :=
  ∀ n, P11123556061576124055.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P5874529047566466657

`filter[A365538(n+1), A109720(#)]`
-/

namespace A373303.P5874529047566466657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A109720 (f1 j).toNat = 1) n)

end

end A373303.P5874529047566466657

namespace A373303

/-- `filter[A365538(n+1), A109720(#)]` -/
def P5874529047566466657.Spec : Prop :=
  ∀ n, P5874529047566466657.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P3203392524703447340

`filter[A365538(n+1), A118247(#)]`
-/

namespace A373303.P3203392524703447340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A118247 (f1 j).toNat = 1) n)

end

end A373303.P3203392524703447340

namespace A373303

/-- `filter[A365538(n+1), A118247(#)]` -/
def P3203392524703447340.Spec : Prop :=
  ∀ n, P3203392524703447340.a n = A373303 (n + 1)

end A373303

/-! ## A373303.P12053576178455895592

`filter[A365538(n+1), A131719(#)]`
-/

namespace A373303.P12053576178455895592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365538 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A131719 (f1 j).toNat = 1) n)

end

end A373303.P12053576178455895592

namespace A373303

/-- `filter[A365538(n+1), A131719(#)]` -/
def P12053576178455895592.Spec : Prop :=
  ∀ n, P12053576178455895592.a n = A373303 (n + 1)

end A373303

/-!
# A373307: Binary digits of Pi selected by stepping forward d+1 places at digit d, i.e., by skipping the next d places.

The programs for A373307, there is no canonical definition to state claims against.
-/

/-! ## A373307.P6553369241544695926

`A155014(A372025(n+5))%2`
-/

namespace A373307.P6553369241544695926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A155014 (A372025 (n + 5)).toNat) 2

end

end A373307.P6553369241544695926

/-! ## A373307.P12122624613116460342

`A179763(xor(2, A031149(n+4)))`
-/

namespace A373307.P12122624613116460342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179763 (Int.xor 2 (A031149 (n + 4))).toNat

end

end A373307.P12122624613116460342

/-! ## A373307.P1543227467411401286

`A051731(A283056(2*(n+1))+A033184(n+1))`
-/

namespace A373307.P1543227467411401286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051731 (A283056 (2 * (n + 1)) + A033184 (n + 1)).toNat

end

end A373307.P1543227467411401286

/-! ## A373307.P6140254882122020016

`A145273(A313364(n))`
-/

namespace A373307.P6140254882122020016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145273 (A313364 n).toNat

end

end A373307.P6140254882122020016

/-! ## A373307.P9648589107400261558

`A010060(A250120(n)+A220595(n+1))`
-/

namespace A373307.P9648589107400261558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A250120 n + A220595 (n + 1)).toNat

end

end A373307.P9648589107400261558

/-!
# A373308: Expansion of Product_{n>=0} (1 - x^(2^n))^3.

The programs for A373308, the canonical program `A373308.P3476267260338702901` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373308 has offset 0).

The definition of A373308 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A106407, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373308.P3476267260338702901

`∑{#}[n, A106400(#)*A106407(n-#+1)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373308

/-- `∑{#}[n, A106400(#)*A106407(n-#+1)]` -/
def P3476267260338702901.Spec : Prop :=
  ∀ n, P3476267260338702901.a n = A373308 n

theorem P3476267260338702901.correct : P3476267260338702901.Spec := by
  intro n
  simp only [A373308]

end A373308

/-!
# A373310: Expansion of g.f. A(x) satisfying A( A(x) - C(x) ) = x^2, where C(x) = x + C(x)^2 is the Catalan function (A000108).

The programs for A373310, there is no canonical definition to state claims against.
-/

/-! ## A373310.P7257802199380612221

`A322530(A163477(n)+6)`
-/

namespace A373310.P7257802199380612221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322530 (A163477 n + 6).toNat

end

end A373310.P7257802199380612221

/-! ## A373310.P4148264305103846559

`and(A099629(2*n+5)+20, A133602(n))`
-/

namespace A373310.P4148264305103846559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A099629 (2 * n + 5) + 20) (A133602 n)

end

end A373310.P4148264305103846559

/-! ## A373310.P17005682528700713370

`A331499(A051686(n+1)*A333785(n+1))`
-/

namespace A373310.P17005682528700713370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331499 (A051686 (n + 1) * A333785 (n + 1)).toNat

end

end A373310.P17005682528700713370

/-!
# A373311: Expansion of g.f. A(x) satisfying A( A(x^2) + C(x) ) = x, where C(x) = x + C(x)^2 is the Catalan function (A000108).

The programs for A373311, there is no canonical definition to state claims against.
-/

/-! ## A373311.P1496076702919290168

`A373310(2*(n+1))-A000108(2*n+1)`
-/

namespace A373311.P1496076702919290168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373310 (2 * (n + 1)) - A000108 (2 * n + 1)

end

end A373311.P1496076702919290168

/-!
# A373312: Expansion of g.f. A(x) satisfying A(x)^2 = A( x*A(x)/(1 - A(x))^2 ).

The programs for A373312, there is no canonical definition to state claims against.
-/

/-! ## A373312.P14927623872122493360

`A337736(A002110(n))+A015451(n)`
-/

namespace A373312.P14927623872122493360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337736 (A002110 n).toNat + A015451 n

end

end A373312.P14927623872122493360

/-!
# A373313: Expansion of g.f. A(x) satisfying A(x)^2 = A( x*A(x)/(1 - A(x))^3 ).

The programs for A373313, there is no canonical definition to state claims against.
-/

/-! ## A373313.P15228876311102187780

`∑[A004001(((∑[n-1]+5)*2^(n-2))²)]`
-/

namespace A373313.P15228876311102187780
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004001 (SequenceMachineLib.roundAway ((((∑ j ∈ Finset.range (n + 1), f2 j + 5 : ℤ) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373313.P15228876311102187780

/-!
# A373314: Expansion of g.f. A(x) satisfying A(A(x)) - 4*A(A(A(x)))^2 = x.

The programs for A373314, there is no canonical definition to state claims against.
-/

/-! ## A373314.P12661670282332484231

`A024893(A063902(n+1))+1`
-/

namespace A373314.P12661670282332484231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024893 (A063902 (n + 1)).toNat + 1

end

end A373314.P12661670282332484231

/-!
# A373316: Numbers k such that k and k+2 are both primitive abundant numbers.

The programs for A373316, the canonical program `A373316.P9821015898385036712` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373316 has offset 1).

The definition of A373316 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 152 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373316.P7505400149516315475

`∩[A091191(n+1)-2, A091191(n+1)]`
-/

namespace A373316.P7505400149516315475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091191 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091191 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373316.P7505400149516315475

namespace A373316

/-- `∩[A091191(n+1)-2, A091191(n+1)]` -/
def P7505400149516315475.Spec : Prop :=
  ∀ n, (P7505400149516315475.a n : ℤ) = A373316 (n + 1)

end A373316

/-! ## A373316.P9821015898385036712

`filter[filter[2*(n+1), A294930(#)]-2, A294930(#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373316

/-- `filter[filter[2*(n+1), A294930(#)]-2, A294930(#)]` -/
def P9821015898385036712.Spec : Prop :=
  ∀ n, P9821015898385036712.a n = A373316 (n + 1)

theorem P9821015898385036712.correct : P9821015898385036712.Spec := by
  intro n
  simp only [A373316, Nat.add_sub_cancel]

end A373316

/-! ## A373316.P11878896670511376645

`∩[A091191(n+1), A023444(A091191(n+1))]`
-/

namespace A373316.P11878896670511376645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A091191 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373316.P11878896670511376645

namespace A373316

/-- `∩[A091191(n+1), A023444(A091191(n+1))]` -/
def P11878896670511376645.Spec : Prop :=
  ∀ n, (P11878896670511376645.a n : ℤ) = A373316 (n + 1)

end A373316

/-!
# A373318: Numerator of the asymptotic density of numbers that are unitarily divided by n.

The programs for A373318, there is no canonical definition to state claims against.
-/

/-! ## A373318.P14447269830721611510

`A063994(A353694(n+1)²)`
-/

namespace A373318.P14447269830721611510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063994 (A353694 (n + 1) ^ 2).toNat

end

end A373318.P14447269830721611510

/-! ## A373318.P5333653238274056876

`gcd(A000010(n+1), A033593(A062509(n+1)))`
-/

namespace A373318.P5333653238274056876
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000010 (n + 1)) (A033593 (A062509 (n + 1)).toNat)

end

end A373318.P5333653238274056876

/-! ## A373318.P9215695996374555676

`A049559(A193679(n+1))`
-/

namespace A373318.P9215695996374555676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049559 (A193679 (n + 1)).toNat

end

end A373318.P9215695996374555676

/-! ## A373318.P988917720952699953

`A063994(A080613(n+1))`
-/

namespace A373318.P988917720952699953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063994 (A080613 (n + 1)).toNat

end

end A373318.P988917720952699953

/-! ## A373318.P14008189872408370212

`A049559(A176029(n+1))`
-/

namespace A373318.P14008189872408370212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049559 (A176029 (n + 1)).toNat

end

end A373318.P14008189872408370212

/-!
# A373319: Denominator of the asymptotic density of numbers that are unitarily divided by n.

The programs for A373319, the canonical program `A373319.P5027003426323900100` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373319 has offset 1).

The definition of A373319 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373319.P5027003426323900100

`(n+1)/gcd((n+1)², A000010(n+1))*(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A373319

/-- `(n+1)/gcd((n+1)², A000010(n+1))*(n+1)` -/
def P5027003426323900100.Spec : Prop :=
  ∀ n, P5027003426323900100.a n = (A373319 (n + 1) : ℚ)

end A373319

/-! ## A373319.P7142569383289786764

`(n+1)*∏{p}[n+1, #]/A126864((n+1)*∏{p}[n+1, #])`
-/

namespace A373319.P7142569383289786764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p) : ℕ) : ℚ) / (A126864 ((n + 1) * (∏ p ∈ Nat.primeFactors (f2 n), p)) : ℚ)

end

end A373319.P7142569383289786764

namespace A373319

/-- `(n+1)*∏{p}[n+1, #]/A126864((n+1)*∏{p}[n+1, #])` -/
def P7142569383289786764.Spec : Prop :=
  ∀ n, P7142569383289786764.a n = (A373319 (n + 1) : ℚ)

end A373319

/-! ## A373319.P8850744109525749199

`A295126((n+1)*∏{p}[n+1, #])`
-/

namespace A373319.P8850744109525749199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295126 ((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p))

end

end A373319.P8850744109525749199

namespace A373319

/-- `A295126((n+1)*∏{p}[n+1, #])` -/
def P8850744109525749199.Spec : Prop :=
  ∀ n, P8850744109525749199.a n = A373319 (n + 1)

end A373319

/-! ## A373319.P11862175617736047751

`A253560(n+1)/A030579(A030633(n+2))`
-/

namespace A373319.P11862175617736047751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A253560 (n + 1) : ℚ) / (A030579 (A030633 (n + 2)).toNat : ℚ)

end

end A373319.P11862175617736047751

namespace A373319

/-- `A253560(n+1)/A030579(A030633(n+2))` -/
def P11862175617736047751.Spec : Prop :=
  ∀ n, P11862175617736047751.a n = (A373319 (n + 1) : ℚ)

end A373319

/-! ## A373319.P10022816308821920060

`A275823(A275823(A308474(n+1)))`
-/

namespace A373319.P10022816308821920060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275823 (A275823 (A308474 (n + 1)).toNat).toNat

end

end A373319.P10022816308821920060

namespace A373319

/-- `A275823(A275823(A308474(n+1)))` -/
def P10022816308821920060.Spec : Prop :=
  ∀ n, P10022816308821920060.a n = A373319 (n + 1)

end A373319

/-!
# A373322: The number of indecomposable summands, counted with multiplicity, in tensor powers of the vector representation of SL2 in characteristic 2.

The programs for A373322, there is no canonical definition to state claims against.
-/

/-! ## A373322.P469125638519018851

`A124741(A100066(n)+1)`
-/

namespace A373322.P469125638519018851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124741 (A100066 n + 1).toNat

end

end A373322.P469125638519018851

/-! ## A373322.P7942894879786101126

`A331216(A058764(n+1))`
-/

namespace A373322.P7942894879786101126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331216 (A058764 (n + 1)).toNat

end

end A373322.P7942894879786101126

/-!
# A373325: Number of semi-infinite curves of the plane with n simple, transverse self-intersections and no other self-intersections, up to an orientation-preserving homeomorphism.

The programs for A373325, there is no canonical definition to state claims against.
-/

/-! ## A373325.P11798735099441278648

`A040000(n)*A268563(n)`
-/

namespace A373325.P11798735099441278648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A268563 n

end

end A373325.P11798735099441278648

/-! ## A373325.P13284000352830465141

`A036450(n+1)*A268563(n)`
-/

namespace A373325.P13284000352830465141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036450 (n + 1) * A268563 n

end

end A373325.P13284000352830465141

/-! ## A373325.P9363697813774545555

`(1+A057427(n))*A268563(n)`
-/

namespace A373325.P9363697813774545555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + A057427 n) * A268563 n

end

end A373325.P9363697813774545555

/-! ## A373325.P669240185297125147

`A104435(record[2-xor(1, -n)])*A268563(n)`
-/

namespace A373325.P669240185297125147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - Int.xor 1 (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104435 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat * A268563 n

end

end A373325.P669240185297125147

/-! ## A373325.P4813222084769951458

`A104435(∑{d}[n+1, lcm(#, n+1)])*A268563(n)`
-/

namespace A373325.P4813222084769951458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104435 (∑ d ∈ Nat.divisors (f1 n), Nat.lcm d (n + 1)) * A268563 n

end

end A373325.P4813222084769951458

/-!
# A373327: Records of A064784.

The programs for A373327, the canonical program `A373327.P9323461838594572864` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373327 has offset 1).

The definition of A373327 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 219 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373327.P9323461838594572864

`record[A064784(n+1)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373327

/-- `record[A064784(n+1)]` -/
def P9323461838594572864.Spec : Prop :=
  ∀ n, P9323461838594572864.a n = A373327 (n + 1)

theorem P9323461838594572864.correct : P9323461838594572864.Spec := by
  intro n
  simp only [A373327, Nat.add_sub_cancel]

end A373327

/-! ## A373327.P17750441288124648293

`record[n²-C(n, 2)-A065737(n+1)]`
-/

namespace A373327.P17750441288124648293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ) - A065737 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373327.P17750441288124648293

namespace A373327

/-- `record[n²-C(n, 2)-A065737(n+1)]` -/
def P17750441288124648293.Spec : Prop :=
  ∀ n, P17750441288124648293.a n = A373327 (n + 1)

end A373327

/-! ## A373327.P2407697988349799455

`record[A000217(n)-A065737(n+1)]`
-/

namespace A373327.P2407697988349799455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n - A065737 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373327.P2407697988349799455

namespace A373327

/-- `record[A000217(n)-A065737(n+1)]` -/
def P2407697988349799455.Spec : Prop :=
  ∀ n, P2407697988349799455.a n = A373327 (n + 1)

end A373327

/-! ## A373327.P3706001993707713559

`A064784(A373328(n+1)+A000007(n))`
-/

namespace A373327.P3706001993707713559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064784 (A373328 (n + 1) + A000007 n).toNat

end

end A373327.P3706001993707713559

namespace A373327

/-- `A064784(A373328(n+1)+A000007(n))` -/
def P3706001993707713559.Spec : Prop :=
  ∀ n, P3706001993707713559.a n = A373327 (n + 1)

end A373327

/-! ## A373327.P3950642302821413093

`record[n²-C(n, 2)-A008794(A001953(n))]`
-/

namespace A373327.P3950642302821413093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ) - A008794 (A001953 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373327.P3950642302821413093

namespace A373327

/-- `record[n²-C(n, 2)-A008794(A001953(n))]` -/
def P3950642302821413093.Spec : Prop :=
  ∀ n, P3950642302821413093.a n = A373327 (n + 1)

end A373327

/-! ## A373327.P8864092925332682845

`record[n²-C(n, 2)-A295643(A342281(n))]`
-/

namespace A373327.P8864092925332682845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ) - A295643 (A342281 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373327.P8864092925332682845

namespace A373327

/-- `record[n²-C(n, 2)-A295643(A342281(n))]` -/
def P8864092925332682845.Spec : Prop :=
  ∀ n, P8864092925332682845.a n = A373327 (n + 1)

end A373327

/-!
# A373328: Numbers k such that the difference between T = k*(k+1)/2 = A000217(k) and the largest square <= T reaches a new record.

The programs for A373328, there is no canonical definition to state claims against.
-/

/-! ## A373328.P13467830223572042372

`lt[A386726(n+1), A001274(A007953(3*n+2))]`
-/

namespace A373328.P13467830223572042372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386726 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001274 (A007953 (3 * n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373328.P13467830223572042372

/-! ## A373328.P9944467695577962252

`lt[A319137(2*(n+2)), A364022(A161442(3*n+5))]`
-/

namespace A373328.P9944467695577962252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319137 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364022 (A161442 (3 * n + 5)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373328.P9944467695577962252

/-!
# A373329: a(n)^2 is the greatest square not exceeding A000217(n^2).

The programs for A373329, the canonical program `A373329.P3228160346676462800` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373329 has offset 0).

The definition of A373329 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373329.P3228160346676462800

`A000196((n^4+n²)/2)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373329

/-- `A000196((n^4+n²)/2)` -/
def P3228160346676462800.Spec : Prop :=
  ∀ n, P3228160346676462800.a n = A373329 n

theorem P3228160346676462800.correct : P3228160346676462800.Spec := by
  intro n
  simp only [A373329]

end A373329

/-! ## A373329.P16689128296919526658

`floor(sqrt(C(1+n², 2)))`
-/

namespace A373329.P16689128296919526658
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt (Nat.choose (1 + n ^ 2) 2)

end

end A373329.P16689128296919526658

namespace A373329

/-- `floor(sqrt(C(1+n², 2)))` -/
def P16689128296919526658.Spec : Prop :=
  ∀ n, (P16689128296919526658.a n : ℤ) = A373329 n

end A373329

/-! ## A373329.P1035092274090441701

`floor((1/2+n²)/sqrt(2))`
-/

namespace A373329.P1035092274090441701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((1 : ℚ) / 2 + (n ^ 2 : ℚ) : ℝ) / Real.sqrt (2 : ℝ)⌋

end

end A373329.P1035092274090441701

namespace A373329

/-- `floor((1/2+n²)/sqrt(2))` -/
def P1035092274090441701.Spec : Prop :=
  ∀ n, P1035092274090441701.a n = A373329 n

end A373329

/-! ## A373329.P11902118328594622080

`ceil(sqrt(∑{#}[2, C(n², #)]))-1`
-/

namespace A373329.P11902118328594622080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n ^ 2) k : ℕ) : ℝ)⌉ - 1

end

end A373329.P11902118328594622080

namespace A373329

/-- `ceil(sqrt(∑{#}[2, C(n², #)]))-1` -/
def P11902118328594622080.Spec : Prop :=
  ∀ n, P11902118328594622080.a n = A373329 n

end A373329

/-! ## A373329.P6394308193713765476

`ceil(sqrt(1+C(n²+1, 2)))-1`
-/

namespace A373329.P6394308193713765476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (1 + Nat.choose (n ^ 2 + 1) 2 : ℝ)⌉ - 1

end

end A373329.P6394308193713765476

namespace A373329

/-- `ceil(sqrt(1+C(n²+1, 2)))-1` -/
def P6394308193713765476.Spec : Prop :=
  ∀ n, P6394308193713765476.a n = A373329 n

end A373329

/-! ## A373329.P17039625519828896283

`ceil(sqrt(A037270(n)+1))-1`
-/

namespace A373329.P17039625519828896283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A037270 n + 1 : ℝ)⌉ - 1

end

end A373329.P17039625519828896283

namespace A373329

/-- `ceil(sqrt(A037270(n)+1))-1` -/
def P17039625519828896283.Spec : Prop :=
  ∀ n, P17039625519828896283.a n = A373329 n

end A373329

/-! ## A373329.P9582324728489348540

`ceil(sqrt(A000217(n²)+1))-1`
-/

namespace A373329.P9582324728489348540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A000217 (n ^ 2) + 1 : ℝ)⌉ - 1

end

end A373329.P9582324728489348540

namespace A373329

/-- `ceil(sqrt(A000217(n²)+1))-1` -/
def P9582324728489348540.Spec : Prop :=
  ∀ n, P9582324728489348540.a n = A373329 n

end A373329

/-! ## A373329.P15074445249842398801

`fp[sqrt(A022846(n+1))]`
-/

namespace A373329.P15074445249842398801
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A022846 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A373329.P15074445249842398801

namespace A373329

/-- `fp[sqrt(A022846(n+1))]` -/
def P15074445249842398801.Spec : Prop :=
  ∀ n, (P15074445249842398801.a n : ℤ) = A373329 n

end A373329

/-! ## A373329.P17871184136959668708

`A004526(A001953(n²))`
-/

namespace A373329.P17871184136959668708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A001953 (n ^ 2)).toNat

end

end A373329.P17871184136959668708

namespace A373329

/-- `A004526(A001953(n²))` -/
def P17871184136959668708.Spec : Prop :=
  ∀ n, P17871184136959668708.a n = A373329 n

end A373329

/-! ## A373329.P1173718751804867950

`A172474(A058331(n))`
-/

namespace A373329.P1173718751804867950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172474 (A058331 n).toNat

end

end A373329.P1173718751804867950

namespace A373329

/-- `A172474(A058331(n))` -/
def P1173718751804867950.Spec : Prop :=
  ∀ n, P1173718751804867950.a n = A373329 n

end A373329

/-!
# A373330: a(n) is the difference between T = A000217(n^2) and the greatest square not exceeding T.

The programs for A373330, the canonical program `A373330.P5187937937214076457` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373330 has offset 0).

The definition of A373330 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373330.P5187937937214076457

`A000217(n²)-A373329(n)²`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373330

/-- `A000217(n²)-A373329(n)²` -/
def P5187937937214076457.Spec : Prop :=
  ∀ n, P5187937937214076457.a n = A373330 n

theorem P5187937937214076457.correct : P5187937937214076457.Spec := by
  intro n
  simp only [A373330]

end A373330

/-! ## A373330.P9115812748721609366

`(n^4+n²)/2-floor(sqrt(n*A006003(n)))²`
-/

namespace A373330.P9115812748721609366
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 4 + n ^ 2 : ℚ) / 2 - (Int.sqrt ((n : ℤ) * A006003 n) ^ 2 : ℚ)

end

end A373330.P9115812748721609366

namespace A373330

/-- `(n^4+n²)/2-floor(sqrt(n*A006003(n)))²` -/
def P9115812748721609366.Spec : Prop :=
  ∀ n, P9115812748721609366.a n = (A373330 n : ℚ)

end A373330

/-! ## A373330.P5266584107700828928

`A037270(n)-A373329(n)²`
-/

namespace A373330.P5266584107700828928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037270 n - A373329 n ^ 2

end

end A373330.P5266584107700828928

namespace A373330

/-- `A037270(n)-A373329(n)²` -/
def P5266584107700828928.Spec : Prop :=
  ∀ n, P5266584107700828928.a n = A373330 n

end A373330

/-! ## A373330.P16369880118599350937

`A037270(n)+A373329(n)²*A057428(n)`
-/

namespace A373330.P16369880118599350937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037270 n + A373329 n ^ 2 * A057428 n

end

end A373330.P16369880118599350937

namespace A373330

/-- `A037270(n)+A373329(n)²*A057428(n)` -/
def P16369880118599350937.Spec : Prop :=
  ∀ n, P16369880118599350937.a n = A373330 n

end A373330

/-! ## A373330.P15427395815819079643

`(n^4+n²)/2-floor(sqrt(A317714(2*n+1)))²`
-/

namespace A373330.P15427395815819079643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 4 + n ^ 2 : ℚ) / 2 - (Int.sqrt (A317714 (2 * n + 1)) ^ 2 : ℚ)

end

end A373330.P15427395815819079643

namespace A373330

/-- `(n^4+n²)/2-floor(sqrt(A317714(2*n+1)))²` -/
def P15427395815819079643.Spec : Prop :=
  ∀ n, P15427395815819079643.a n = (A373330 n : ℚ)

end A373330

/-! ## A373330.P3516052862296859765

`A064784(A253909(n))`
-/

namespace A373330.P3516052862296859765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064784 (A253909 n).toNat

end

end A373330.P3516052862296859765

namespace A373330

/-- `A064784(A253909(n))` -/
def P3516052862296859765.Spec : Prop :=
  ∀ n, P3516052862296859765.a n = A373330 n

end A373330

/-!
# A373332: Y-coordinates of the lower envelope of A373330.

The programs for A373332, there is no canonical definition to state claims against.
-/

/-! ## A373332.P3918192153267960055

`A373330(A373331(n+1))`
-/

namespace A373332.P3918192153267960055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373330 (A373331 (n + 1)).toNat

end

end A373332.P3918192153267960055

/-!
# A373334: a(n) is the least prime power (A246655) P such that P-n is the next smaller prime power below P.

The programs for A373334, there is no canonical definition to state claims against.
-/

/-! ## A373334.P8877236048107396708

`A290515(n+1)+A028310(n)+1`
-/

namespace A373334.P8877236048107396708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290515 (n + 1) + (A028310 n + 1)

end

end A373334.P8877236048107396708

/-! ## A373334.P2424533192433302107

`A290515(n+1)+A000720(A028815(n+1))`
-/

namespace A373334.P2424533192433302107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290515 (n + 1) + A000720 (A028815 (n + 1)).toNat

end

end A373334.P2424533192433302107

/-! ## A373334.P2310602070828746113

`A290515(n+1)+A000720(Δ[A007504(n)]+1)`
-/

namespace A373334.P2310602070828746113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290515 (n + 1) + A000720 (f1 (n + 1) - f1 n + 1).toNat

end

end A373334.P2310602070828746113

/-! ## A373334.P3291495944130250415

`A290515(n+1)+A000720(∑[A075526(n)]+2)`
-/

namespace A373334.P3291495944130250415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290515 (n + 1) + A000720 (∑ j ∈ Finset.range (n + 1), f1 j + 2).toNat

end

end A373334.P3291495944130250415

/-! ## A373334.P16426209947732346734

`A290515(n+1)+A000720(A006093(n+1)+2)`
-/

namespace A373334.P16426209947732346734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290515 (n + 1) + A000720 (A006093 (n + 1) + 2).toNat

end

end A373334.P16426209947732346734

/-!
# A373335: Expansion of Sum_{k>=1} x^k / (1 + x^k + x^(2*k) + x^(3*k) + x^(4*k)).

The programs for A373335, the canonical program `A373335.P16851351623866250956` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373335 has offset 1).

The definition of A373335 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001876, A001877, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373335.P16851351623866250956

`A001876(n+1)-A001877(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373335

/-- `A001876(n+1)-A001877(n+1)` -/
def P16851351623866250956.Spec : Prop :=
  ∀ n, P16851351623866250956.a n = A373335 (n + 1)

theorem P16851351623866250956.correct : P16851351623866250956.Spec := by
  intro n
  simp only [A373335, Nat.add_sub_cancel]

end A373335

/-! ## A373335.P14380738742579620753

`∑{d}[1+n, A010891(#-1)]`
-/

namespace A373335.P14380738742579620753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010891 (d - 1)

end

end A373335.P14380738742579620753

namespace A373335

/-- `∑{d}[1+n, A010891(#-1)]` -/
def P14380738742579620753.Spec : Prop :=
  ∀ n, P14380738742579620753.a n = A373335 (n + 1)

end A373335

/-! ## A373335.P196783459651624342

`A083912(2*(n+1))-A001877(n+1)`
-/

namespace A373335.P196783459651624342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083912 (2 * (n + 1)) - A001877 (n + 1)

end

end A373335.P196783459651624342

namespace A373335

/-- `A083912(2*(n+1))-A001877(n+1)` -/
def P196783459651624342.Spec : Prop :=
  ∀ n, P196783459651624342.a n = A373335 (n + 1)

end A373335

/-! ## A373335.P16717496926403505825

`A218444(n+1)-(A218444(n)+A001877(n+1))`
-/

namespace A373335.P16717496926403505825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218444 (n + 1) - (A218444 n + A001877 (n + 1))

end

end A373335.P16717496926403505825

namespace A373335

/-- `A218444(n+1)-(A218444(n)+A001877(n+1))` -/
def P16717496926403505825.Spec : Prop :=
  ∀ n, P16717496926403505825.a n = A373335 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16717496926403505825.correct : P16717496926403505825.Spec := by
  sequence_tactic Tactics.window7_closers_references [A373335] [A373335.P16717496926403505825.a, A373335.P16851351623866250956.a] [A001876, A001876.P1528332183595955459.f1, A001876.P1528332183595955459.a, A001877, A001877.P11806035189121010381.f1, A001877.P11806035189121010381.a, A218444, A218444.P10091015155135104589.f1, A218444.P10091015155135104589.a, A047412, A047412.P4762915060399373107.a, A079998, A079998.P5984370107414098605.a]

end A373335

/-! ## A373335.P11858366229216334679

`A001876(n+1)+A218445(n)-A218445(n+1)`
-/

namespace A373335.P11858366229216334679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001876 (n + 1) + (A218445 n - A218445 (n + 1))

end

end A373335.P11858366229216334679

namespace A373335

/-- `A001876(n+1)+A218445(n)-A218445(n+1)` -/
def P11858366229216334679.Spec : Prop :=
  ∀ n, P11858366229216334679.a n = A373335 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11858366229216334679.correct : P11858366229216334679.Spec := by
  sequence_tactic Tactics.window7_closers_references [A373335] [A373335.P11858366229216334679.a, A373335.P16851351623866250956.a] [A001876, A001876.P1528332183595955459.f1, A001876.P1528332183595955459.a, A001877, A001877.P11806035189121010381.f1, A001877.P11806035189121010381.a, A218445, A218445.P17304662535675583263.f1, A218445.P17304662535675583263.a, A047412, A047412.P4762915060399373107.a, A079998, A079998.P5984370107414098605.a]

end A373335

/-! ## A373335.P10233679781382406839

`∑{d}[n+1, A105384(#)]`
-/

namespace A373335.P10233679781382406839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A105384 d

end

end A373335.P10233679781382406839

namespace A373335

/-- `∑{d}[n+1, A105384(#)]` -/
def P10233679781382406839.Spec : Prop :=
  ∀ n, P10233679781382406839.a n = A373335 (n + 1)

end A373335

/-! ## A373335.P12994600543868153781

`A083912(2*(n+1))-A083914(2*(n+1))`
-/

namespace A373335.P12994600543868153781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083912 (2 * (n + 1)) - A083914 (2 * (n + 1))

end

end A373335.P12994600543868153781

namespace A373335

/-- `A083912(2*(n+1))-A083914(2*(n+1))` -/
def P12994600543868153781.Spec : Prop :=
  ∀ n, P12994600543868153781.a n = A373335 (n + 1)

end A373335

/-!
# A373336: Expansion of Sum_{k>=1} x^k / (1 + x^k + x^(2*k) + x^(3*k) + x^(4*k) + x^(5*k) + x^(6*k)).

The programs for A373336, the canonical program `A373336.P12067862293443695425` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373336 has offset 1).

The definition of A373336 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A279061, A363795, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373336.P12067862293443695425

`A279061(n+1)-A363795(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373336

/-- `A279061(n+1)-A363795(n+1)` -/
def P12067862293443695425.Spec : Prop :=
  ∀ n, P12067862293443695425.a n = A373336 (n + 1)

theorem P12067862293443695425.correct : P12067862293443695425.Spec := by
  intro n
  simp only [A373336, Nat.add_sub_cancel]

end A373336

/-! ## A373336.P12802574140635146509

`∑{d}[1+n, A014016(#-1)]`
-/

namespace A373336.P12802574140635146509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A014016 (d - 1)

end

end A373336.P12802574140635146509

namespace A373336

/-- `∑{d}[1+n, A014016(#-1)]` -/
def P12802574140635146509.Spec : Prop :=
  ∀ n, P12802574140635146509.a n = A373336 (n + 1)

end A373336

/-! ## A373336.P12743504316050048525

`A186006(A056166(2*n+5))-A333750(3*n+1)`
-/

namespace A373336.P12743504316050048525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186006 (A056166 (2 * n + 5)).toNat - A333750 (3 * n + 1)

end

end A373336.P12743504316050048525

namespace A373336

/-- `A186006(A056166(2*n+5))-A333750(3*n+1)` -/
def P12743504316050048525.Spec : Prop :=
  ∀ n, P12743504316050048525.a n = A373336 (n + 1)

end A373336

/-! ## A373336.P183062704004581328

`A322353(A034678(n+1))`
-/

namespace A373336.P183062704004581328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322353 (A034678 (n + 1)).toNat

end

end A373336.P183062704004581328

namespace A373336

/-- `A322353(A034678(n+1))` -/
def P183062704004581328.Spec : Prop :=
  ∀ n, P183062704004581328.a n = A373336 (n + 1)

end A373336

/-! ## A373336.P5470132976211034623

`and(A007692(n+4), A263294(A046741(n)))`
-/

namespace A373336.P5470132976211034623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007692 (n + 4)) (A263294 (A046741 n).toNat)

end

end A373336.P5470132976211034623

namespace A373336

/-- `and(A007692(n+4), A263294(A046741(n)))` -/
def P5470132976211034623.Spec : Prop :=
  ∀ n, P5470132976211034623.a n = A373336 (n + 1)

end A373336

/-!
# A373337: Records in A045537.

The programs for A373337, there is no canonical definition to state claims against.
-/

/-! ## A373337.P10766823028476746353

`record[A045537(n)]`
-/

namespace A373337.P10766823028476746353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045537 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373337.P10766823028476746353

/-! ## A373337.P1635737895813410344

`A045537(A373942(1+n))`
-/

namespace A373337.P1635737895813410344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045537 (A373942 (1 + n)).toNat

end

end A373337.P1635737895813410344

/-!
# A373338: Characteristic function of A333242: a(n) = 1 if n is a term of A333242.

The programs for A373338, the canonical program `A373338.P13828395552644185944` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373338 has offset 1).

The definition of A373338 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A078442, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373338.P13828395552644185944

`A078442(n+1)%2`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373338

/-- `A078442(n+1)%2` -/
def P13828395552644185944.Spec : Prop :=
  ∀ n, P13828395552644185944.a n = A373338 (n + 1)

theorem P13828395552644185944.correct : P13828395552644185944.Spec := by
  intro n
  simp only [A373338, Nat.add_sub_cancel]

end A373338

/-! ## A373338.P11712815952283133863

`and(1, A078442(1+n))`
-/

namespace A373338.P11712815952283133863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A078442 (1 + n))

end

end A373338.P11712815952283133863

namespace A373338

/-- `and(1, A078442(1+n))` -/
def P11712815952283133863.Spec : Prop :=
  ∀ n, P11712815952283133863.a n = A373338 (n + 1)

end A373338

/-! ## A373338.P4149640861069116135

`Δ[fp[A333242(n+1)]]`
-/

namespace A373338.P4149640861069116135
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373338.P4149640861069116135

namespace A373338

/-- `Δ[fp[A333242(n+1)]]` -/
def P4149640861069116135.Spec : Prop :=
  ∀ n, P4149640861069116135.a n = A373338 (n + 1)

end A373338

/-! ## A373338.P18188973009454594160

`log2(gcd(2, A049076(n+1)))`
-/

namespace A373338.P18188973009454594160
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A049076 (n + 1)) : ℝ)

end

end A373338.P18188973009454594160

namespace A373338

/-- `log2(gcd(2, A049076(n+1)))` -/
def P18188973009454594160.Spec : Prop :=
  ∀ n, P18188973009454594160.a n = (A373338 (n + 1) : ℝ)

end A373338

/-! ## A373338.P2174904507568365781

`char[A333242(1+n)-1]`
-/

namespace A373338.P2174904507568365781
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333242 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373338.P2174904507568365781

namespace A373338

/-- `char[A333242(1+n)-1]` -/
def P2174904507568365781.Spec : Prop :=
  ∀ n, (P2174904507568365781.a n : ℤ) = A373338 (n + 1)

end A373338

/-! ## A373338.P7657982095664715842

`(A049076(1+n)+1)%2`
-/

namespace A373338.P7657982095664715842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049076 (1 + n) + 1) 2

end

end A373338.P7657982095664715842

namespace A373338

/-- `(A049076(1+n)+1)%2` -/
def P7657982095664715842.Spec : Prop :=
  ∀ n, P7657982095664715842.a n = A373338 (n + 1)

end A373338

/-! ## A373338.P220849868901177665

`val(A135141(1+n), 2)%2`
-/

namespace A373338.P220849868901177665
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A135141 (1 + n)).toNat 2 % 2

end

end A373338.P220849868901177665

namespace A373338

/-- `val(A135141(1+n), 2)%2` -/
def P220849868901177665.Spec : Prop :=
  ∀ n, (P220849868901177665.a n : ℤ) = A373338 (n + 1)

end A373338

/-! ## A373338.P13533013856909185183

`and(1, val(A135141(n+1), 2))`
-/

namespace A373338.P13533013856909185183
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.valuation (A135141 (n + 1)).toNat 2)

end

end A373338.P13533013856909185183

namespace A373338

/-- `and(1, val(A135141(n+1), 2))` -/
def P13533013856909185183.Spec : Prop :=
  ∀ n, (P13533013856909185183.a n : ℤ) = A373338 (n + 1)

end A373338

/-! ## A373338.P7941036423234736105

`A049076(A000040(n+1))%2`
-/

namespace A373338.P7941036423234736105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049076 (A000040 (n + 1)).toNat) 2

end

end A373338.P7941036423234736105

namespace A373338

/-- `A049076(A000040(n+1))%2` -/
def P7941036423234736105.Spec : Prop :=
  ∀ n, P7941036423234736105.a n = A373338 (n + 1)

end A373338

/-! ## A373338.P18207823036421338624

`A056832(A135141(n+1))-1`
-/

namespace A373338.P18207823036421338624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056832 (A135141 (n + 1)).toNat - 1

end

end A373338.P18207823036421338624

namespace A373338

/-- `A056832(A135141(n+1))-1` -/
def P18207823036421338624.Spec : Prop :=
  ∀ n, P18207823036421338624.a n = A373338 (n + 1)

end A373338

/-! ## A373338.P11260097237810686722

`A096268(A071574(n+1))`
-/

namespace A373338.P11260097237810686722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096268 (A071574 (n + 1)).toNat

end

end A373338.P11260097237810686722

namespace A373338

/-- `A096268(A071574(n+1))` -/
def P11260097237810686722.Spec : Prop :=
  ∀ n, P11260097237810686722.a n = A373338 (n + 1)

end A373338

/-! ## A373338.P8394001437883249547

`Δ[fp[A131200(2*n+1)]]`
-/

namespace A373338.P8394001437883249547
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131200 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373338.P8394001437883249547

namespace A373338

/-- `Δ[fp[A131200(2*n+1)]]` -/
def P8394001437883249547.Spec : Prop :=
  ∀ n, P8394001437883249547.a n = A373338 (n + 1)

end A373338

/-!
# A373339: Number of permutations in symmetric group S_n with an even number of cycles of length 2 or more.

The programs for A373339, the canonical program `A373339.P8015805142081677594` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373339 has offset 0).

The definition of A373339 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373339.P8015805142081677594

`n!/2-(n-2)*2^(n-2)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373339

/-- `n!/2-(n-2)*2^(n-2)` -/
def P8015805142081677594.Spec : Prop :=
  ∀ n, P8015805142081677594.a n = (A373339 n : ℚ)

end A373339

/-! ## A373339.P481516993851956365

`A000142(n)-A373340(n)`
-/

namespace A373339.P481516993851956365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A373340 n

end

end A373339.P481516993851956365

namespace A373339

/-- `A000142(n)-A373340(n)` -/
def P481516993851956365.Spec : Prop :=
  ∀ n, P481516993851956365.a n = A373339 n

end A373339

/-! ## A373339.P11527567176374906133

`A374419(∑[n])`
-/

namespace A373339.P11527567176374906133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374419 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373339.P11527567176374906133

namespace A373339

/-- `A374419(∑[n])` -/
def P11527567176374906133.Spec : Prop :=
  ∀ n, P11527567176374906133.a n = A373339 n

end A373339

/-! ## A373339.P17735813252234261368

`n!-A373340(n)`
-/

namespace A373339.P17735813252234261368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A373340 n

end

end A373339.P17735813252234261368

namespace A373339

/-- `n!-A373340(n)` -/
def P17735813252234261368.Spec : Prop :=
  ∀ n, P17735813252234261368.a n = A373339 n

end A373339

/-! ## A373339.P8173627568495554158

`A347210(n+2)/(n+1)`
-/

namespace A373339.P8173627568495554158
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A347210 (n + 2) : ℚ) / (n + 1 : ℚ)

end

end A373339.P8173627568495554158

namespace A373339

/-- `A347210(n+2)/(n+1)` -/
def P8173627568495554158.Spec : Prop :=
  ∀ n, P8173627568495554158.a n = (A373339 n : ℚ)

end A373339

/-! ## A373339.P3432720918849024047

`(A127986(n)-A001787(n)+1)/2`
-/

namespace A373339.P3432720918849024047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127986 n - A001787 n + 1 : ℚ) / 2

end

end A373339.P3432720918849024047

namespace A373339

/-- `(A127986(n)-A001787(n)+1)/2` -/
def P3432720918849024047.Spec : Prop :=
  ∀ n, P3432720918849024047.a n = (A373339 n : ℚ)

end A373339

/-!
# A373340: Number of permutations of symmetric group S_n with an odd number of cycles of length 2 or more.

The programs for A373340, the canonical program `A373340.P8185917160170023749` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373340 has offset 0).

The definition of A373340 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373340.P7470015430216588381

`n!/2+(n-2)*2^(n-2)`
-/

namespace A373340.P7470015430216588381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / 2 + ((n : ℤ) - 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A373340.P7470015430216588381

namespace A373340

/-- `n!/2+(n-2)*2^(n-2)` -/
def P7470015430216588381.Spec : Prop :=
  ∀ n, P7470015430216588381.a n = (A373340 n : ℚ)

end A373340

/-! ## A373340.P8185917160170023749

`A000142(n)-A373339(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373340

/-- `A000142(n)-A373339(n)` -/
def P8185917160170023749.Spec : Prop :=
  ∀ n, P8185917160170023749.a n = A373340 n

theorem P8185917160170023749.correct : P8185917160170023749.Spec := by
  intro n
  simp only [A373340]

end A373340

/-! ## A373340.P13968769658120282188

`A374420(∑[n])`
-/

namespace A373340.P13968769658120282188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374420 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373340.P13968769658120282188

namespace A373340

/-- `A374420(∑[n])` -/
def P13968769658120282188.Spec : Prop :=
  ∀ n, P13968769658120282188.a n = A373340 n

end A373340

/-! ## A373340.P10244884873575077359

`n!-(n!/2-(n-2)*2^(n-2))`
-/

namespace A373340.P10244884873575077359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) - ((Nat.factorial n : ℚ) / 2 - ((n : ℤ) - 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ))

end

end A373340.P10244884873575077359

namespace A373340

/-- `n!-(n!/2-(n-2)*2^(n-2))` -/
def P10244884873575077359.Spec : Prop :=
  ∀ n, P10244884873575077359.a n = (A373340 n : ℚ)

end A373340

/-! ## A373340.P7201569285184767920

`n!-A373339(n)`
-/

namespace A373340.P7201569285184767920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A373339 n

end

end A373340.P7201569285184767920

namespace A373340

/-- `n!-A373339(n)` -/
def P7201569285184767920.Spec : Prop :=
  ∀ n, P7201569285184767920.a n = A373340 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7201569285184767920.correct : P7201569285184767920.Spec := by
  sequence_tactic Tactics.offset_window_closers [A373340] [A373340.P7201569285184767920.a, A373340.P8185917160170023749.a] []

end A373340

/-! ## A373340.P7296516085763184084

`(n!+A001792(n))/2-2^n`
-/

namespace A373340.P7296516085763184084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial n : ℤ) + A001792 n : ℚ) / 2 - (2 ^ n : ℚ)

end

end A373340.P7296516085763184084

namespace A373340

/-- `(n!+A001792(n))/2-2^n` -/
def P7296516085763184084.Spec : Prop :=
  ∀ n, P7296516085763184084.a n = (A373340 n : ℚ)

end A373340

/-! ## A373340.P13379051922581274418

`(∑[A139756(n)]+A000142(n)-1)/2`
-/

namespace A373340.P13379051922581274418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139756 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + (A000142 n - 1) : ℤ) : ℚ) / 2

end

end A373340.P13379051922581274418

namespace A373340

/-- `(∑[A139756(n)]+A000142(n)-1)/2` -/
def P13379051922581274418.Spec : Prop :=
  ∀ n, P13379051922581274418.a n = (A373340 n : ℚ)

end A373340

/-! ## A373340.P14146850321522373021

`A008279(n*(n+3)/2)-A373339(n)`
-/

namespace A373340.P14146850321522373021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008279 (SequenceMachineLib.roundAway ((n : ℚ) * ((n + 3 : ℚ) / 2))).toNat - A373339 n

end

end A373340.P14146850321522373021

namespace A373340

/-- `A008279(n*(n+3)/2)-A373339(n)` -/
def P14146850321522373021.Spec : Prop :=
  ∀ n, P14146850321522373021.a n = A373340 n

end A373340

/-!
# A373341: Array read by ascending antidiagonals: A(n,k) is the number of acyclic de Bruijn sequences of order k and alphabet of size n, with k > 0.

The programs for A373341, the canonical program `A373341.P10952291249052365136` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373341 has offset 1).

The definition of A373341 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373341.P10952291249052365136

`(row(n)-col(n)+1)!^(row(n)-col(n)+1)^col(n)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373341

/-- `(row(n)-col(n)+1)!^(row(n)-col(n)+1)^col(n)` -/
def P10952291249052365136.Spec : Prop :=
  ∀ n, P10952291249052365136.a n = (A373341 (n + 1) : ℚ)

end A373341

/-! ## A373341.P3219703958578878665

`A004736(n+1)!^A009999(n)`
-/

namespace A373341.P3219703958578878665
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A004736 (n + 1)).toNat : ℚ) ^ (A009999 n : ℤ)

end

end A373341.P3219703958578878665

namespace A373341

/-- `A004736(n+1)!^A009999(n)` -/
def P3219703958578878665.Spec : Prop :=
  ∀ n, P3219703958578878665.a n = (A373341 (n + 1) : ℚ)

end A373341

/-! ## A373341.P6468285588268298407

`A051128(n+1)*A373343(n+1)`
-/

namespace A373341.P6468285588268298407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051128 (n + 1) * A373343 (n + 1)

end

end A373341.P6468285588268298407

namespace A373341

/-- `A051128(n+1)*A373343(n+1)` -/
def P6468285588268298407.Spec : Prop :=
  ∀ n, P6468285588268298407.a n = A373341 (n + 1)

end A373341

/-! ## A373341.P18019486107103893962

`A132159(n)*A216702(A337889(n+2))`
-/

namespace A373341.P18019486107103893962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132159 n * A216702 (A337889 (n + 2)).toNat

end

end A373341.P18019486107103893962

namespace A373341

/-- `A132159(n)*A216702(A337889(n+2))` -/
def P18019486107103893962.Spec : Prop :=
  ∀ n, P18019486107103893962.a n = A373341 (n + 1)

end A373341

/-!
# A373343: Array read by ascending antidiagonals: A(n,k) is the number of cyclic de Bruijn sequences of order k and alphabet of size n, with k > 0.

The programs for A373343, the canonical program `A373343.P3922496766566749130` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373343 has offset 1).

The definition of A373343 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373343.P3922496766566749130

`(row(n)-col(n)+1)!^(row(n)-col(n)+1)^col(n)/(row(n)-col(n)+1)^(col(n)+1)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373343

/-- `(row(n)-col(n)+1)!^(row(n)-col(n)+1)^col(n)/(row(n)-col(n)+1)^(col(n)+1)` -/
def P3922496766566749130.Spec : Prop :=
  ∀ n, P3922496766566749130.a n = (A373343 (n + 1) : ℚ)

end A373343

/-! ## A373343.P3714705198666963260

`A373341(n+1)/A051128(n+1)`
-/

namespace A373343.P3714705198666963260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A373341 (n + 1) : ℚ) / (A051128 (n + 1) : ℚ)

end

end A373343.P3714705198666963260

namespace A373343

/-- `A373341(n+1)/A051128(n+1)` -/
def P3714705198666963260.Spec : Prop :=
  ∀ n, P3714705198666963260.a n = (A373343 (n + 1) : ℚ)

end A373343

/-!
# A373345: Irregular triangle read by rows where row n lists (in decreasing order) the elements of the Schreier set encoded by A371176(n).

The programs for A373345, there is no canonical definition to state claims against.
-/

/-! ## A373345.P6532008444003587463

`A373557(1+n)-1`
-/

namespace A373345.P6532008444003587463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373557 (1 + n) - 1

end

end A373345.P6532008444003587463

/-! ## A373345.P6861747972974909326

`A023443(A373557(n+1))`
-/

namespace A373345.P6861747972974909326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A373557 (n + 1)).toNat

end

end A373345.P6861747972974909326

/-! ## A373345.P4619293642832838611

`A078510(A373557(1+n)+5)`
-/

namespace A373345.P4619293642832838611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078510 (A373557 (1 + n) + 5).toNat

end

end A373345.P4619293642832838611

/-! ## A373345.P4423877848671911821

`A002260(C(A373557(n+1), 2))`
-/

namespace A373345.P4423877848671911821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (Nat.choose (A373557 (n + 1)).toNat 2)

end

end A373345.P4423877848671911821

/-! ## A373345.P16209269347455233229

`A180281(C(A373557(n+1), 2))`
-/

namespace A373345.P16209269347455233229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180281 (Nat.choose (A373557 (n + 1)).toNat 2)

end

end A373345.P16209269347455233229

/-! ## A373345.P3473585135968775591

`A325224(2^A373557(n+1))`
-/

namespace A373345.P3473585135968775591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325224 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A373557 (n + 1) : ℤ))).toNat

end

end A373345.P3473585135968775591

/-! ## A373345.P11617933239618719024

`A072828(n+1)%A373557(n+1)`
-/

namespace A373345.P11617933239618719024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A373557 (n + 1))

end

end A373345.P11617933239618719024

/-!
# A373346: Row sums of A373345.

The programs for A373346, there is no canonical definition to state claims against.
-/

/-! ## A373346.P18174691577982683486

`A373853(n+1)-A007895(n+1)`
-/

namespace A373346.P18174691577982683486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373853 (n + 1) - A007895 (n + 1)

end

end A373346.P18174691577982683486

/-! ## A373346.P11511387335055595004

`A029931(A371176(1+n))`
-/

namespace A373346.P11511387335055595004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 (A371176 (1 + n)).toNat

end

end A373346.P11511387335055595004

/-! ## A373346.P14356304176507044590

`A373853(n+1)-A000120(A371176(n+1))`
-/

namespace A373346.P14356304176507044590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373853 (n + 1) - A000120 (A371176 (n + 1)).toNat

end

end A373346.P14356304176507044590

/-! ## A373346.P6080210145216812013

`A073642(2*A371176(n+1))`
-/

namespace A373346.P6080210145216812013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073642 (2 * A371176 (n + 1)).toNat

end

end A373346.P6080210145216812013

/-!
# A373347: Positive integers k such that A000120(k) > A001511(k).

The programs for A373347, the canonical program `A373347.P5073638856647458269` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373347 has offset 1).

The definition of A373347 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7582 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373347.P7323657803626957615

`comp[lcm(n, A060632(n))]`
-/

namespace A373347.P7323657803626957615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A060632 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A373347.P7323657803626957615

namespace A373347

/-- `comp[lcm(n, A060632(n))]` -/
def P7323657803626957615.Spec : Prop :=
  ∀ n, (P7323657803626957615.a n : ℤ) = A373347 (n + 1)

end A373347

/-! ## A373347.P18122388802249105332

`lt[A373990(n+1), 1]+1`
-/

namespace A373347.P18122388802249105332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373990 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A373347.P18122388802249105332

namespace A373347

/-- `lt[A373990(n+1), 1]+1` -/
def P18122388802249105332.Spec : Prop :=
  ∀ n, (P18122388802249105332.a n : ℤ) = A373347 (n + 1)

end A373347

/-! ## A373347.P11088723255594790956

`A373360(n)+a(n-1)` with `a(0)=3`
-/

namespace A373347.P11088723255594790956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A373360 n + a (n - 1)

end

end A373347.P11088723255594790956

namespace A373347

/-- `A373360(n)+a(n-1)` -/
def P11088723255594790956.Spec : Prop :=
  ∀ n, P11088723255594790956.a n = A373347 (n + 1)

end A373347

/-! ## A373347.P3591500807555700047

`comp[A371176(n+1)-1]+1`
-/

namespace A373347.P3591500807555700047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371176 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373347.P3591500807555700047

namespace A373347

/-- `comp[A371176(n+1)-1]+1` -/
def P3591500807555700047.Spec : Prop :=
  ∀ n, (P3591500807555700047.a n : ℤ) = A373347 (n + 1)

end A373347

/-! ## A373347.P516064680416559180

`lt[A007814(n+1), A048881(n)]+1`
-/

namespace A373347.P516064680416559180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A373347.P516064680416559180

namespace A373347

/-- `lt[A007814(n+1), A048881(n)]+1` -/
def P516064680416559180.Spec : Prop :=
  ∀ n, (P516064680416559180.a n : ℤ) = A373347 (n + 1)

end A373347

/-! ## A373347.P16500278209566170705

`lt[A089080(n+1), A000120(n)+1]`
-/

namespace A373347.P16500278209566170705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089080 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373347.P16500278209566170705

namespace A373347

/-- `lt[A089080(n+1), A000120(n)+1]` -/
def P16500278209566170705.Spec : Prop :=
  ∀ n, (P16500278209566170705.a n : ℤ) = A373347 (n + 1)

end A373347

/-! ## A373347.P5073638856647458269

`comp[A335063(n)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A373347

/-- `comp[A335063(n)]` -/
def P5073638856647458269.Spec : Prop :=
  ∀ n, (P5073638856647458269.a n : ℤ) = A373347 (n + 1)

theorem P5073638856647458269.correct : P5073638856647458269.Spec := by
  intro n
  simp only [A373347, Nat.add_sub_cancel]

end A373347

/-! ## A373347.P4654047760761562958

`comp[ceil(n/2)*A048896(n)]`
-/

namespace A373347.P4654047760761562958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉ * A048896 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A373347.P4654047760761562958

namespace A373347

/-- `comp[ceil(n/2)*A048896(n)]` -/
def P4654047760761562958.Spec : Prop :=
  ∀ n, (P4654047760761562958.a n : ℤ) = A373347 (n + 1)

end A373347

/-! ## A373347.P10136661785199352466

`comp[n*A011782(A000120(n))]`
-/

namespace A373347.P10136661785199352466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A011782 (A000120 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A373347.P10136661785199352466

namespace A373347

/-- `comp[n*A011782(A000120(n))]` -/
def P10136661785199352466.Spec : Prop :=
  ∀ n, (P10136661785199352466.a n : ℤ) = A373347 (n + 1)

end A373347

/-! ## A373347.P6671396516969692346

`comp[A335587(n)]`
-/

namespace A373347.P6671396516969692346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335587 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A373347.P6671396516969692346

namespace A373347

/-- `comp[A335587(n)]` -/
def P6671396516969692346.Spec : Prop :=
  ∀ n, (P6671396516969692346.a n : ℤ) = A373347 (n + 1)

end A373347

/-! ## A373347.P9836498448893645821

`lt[A257990(A005940(n+1)), A000120(n)]`
-/

namespace A373347.P9836498448893645821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257990 (A005940 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373347.P9836498448893645821

namespace A373347

/-- `lt[A257990(A005940(n+1)), A000120(n)]` -/
def P9836498448893645821.Spec : Prop :=
  ∀ n, (P9836498448893645821.a n : ℤ) = A373347 (n + 1)

end A373347

/-!
# A373352: Factor of n generated by William B. Hart's 'one line' factoring algorithm.

The programs for A373352, there is no canonical definition to state claims against.
-/

/-! ## A373352.P17492060720147627275

`gcd(1+n, A373461(n+1))`
-/

namespace A373352.P17492060720147627275
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A373461 (n + 1))

end

end A373352.P17492060720147627275

/-! ## A373352.P11817383193338007964

`A050873(A373461(1+n)+A000217(n))`
-/

namespace A373352.P11817383193338007964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050873 (A373461 (1 + n) + A000217 n).toNat

end

end A373352.P11817383193338007964

/-! ## A373352.P3662623991759135858

`gcd(A278220(n+1)-A051596(n+1), A174228(n+1))`
-/

namespace A373352.P3662623991759135858
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A278220 (n + 1) - A051596 (n + 1)) (A174228 (n + 1))

end

end A373352.P3662623991759135858

/-! ## A373352.P501437376928917123

`gcd(A019555(n+1), A070528(A196166(n+2)))`
-/

namespace A373352.P501437376928917123
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A019555 (n + 1)) (A070528 (A196166 (n + 2)).toNat)

end

end A373352.P501437376928917123

/-! ## A373352.P1008068731149345822

`gcd(A293448(n+1), A293473(A238279(n+3)))`
-/

namespace A373352.P1008068731149345822
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A293448 (n + 1)) (A293473 (A238279 (n + 3)).toNat)

end

end A373352.P1008068731149345822

/-!
# A373353: Row sums of A373424.

The programs for A373353, there is no canonical definition to state claims against.
-/

/-! ## A373353.P10644743156477759974

`A024417(A391629(n+1)+∑{#}[n, C(n, #)²]/(n+1))`
-/

namespace A373353.P10644743156477759974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (SequenceMachineLib.roundAway ((A391629 (n + 1) : ℚ) + ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2 : ℕ) : ℚ) / (n + 1 : ℚ))).toNat

end

end A373353.P10644743156477759974

/-! ## A373353.P3178520894295812304

`A001462(A105479(n)+A032200(n+1))`
-/

namespace A373353.P3178520894295812304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A105479 n + A032200 (n + 1)).toNat

end

end A373353.P3178520894295812304

/-!
# A373354: Triangle read by rows: T(n, k) = [n - k + 1 | k] where [n | k] is defined below.

The programs for A373354, there is no canonical definition to state claims against.
-/

/-! ## A373354.P7008055745721647626

`gcd(A071927(A380974(n+1)), A104443(n+1))`
-/

namespace A373354.P7008055745721647626
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071927 (A380974 (n + 1)).toNat) (A104443 (n + 1))

end

end A373354.P7008055745721647626

/-! ## A373354.P3109362811734559683

`A194823(A271852(n+2))`
-/

namespace A373354.P3109362811734559683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194823 (A271852 (n + 2)).toNat

end

end A373354.P3109362811734559683

/-! ## A373354.P7882221647067552266

`gcd(6, A327987(A104443(n+1)²))`
-/

namespace A373354.P7882221647067552266
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 (A327987 (A104443 (n + 1) ^ 2).toNat)

end

end A373354.P7882221647067552266

/-! ## A373354.P3486276454239690171

`gcd(A162823(2*n+5), A286478(A011371(n)))`
-/

namespace A373354.P3486276454239690171
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A162823 (2 * n + 5)) (A286478 (A011371 n).toNat)

end

end A373354.P3486276454239690171

/-!
# A373358: a(n) = 4*a(n-1) -5*a(n-2) +2*a(n-3) +2*a(n-4) for a(0) = a(1) = 0, a(2) = 1, a(3) = 4 for n >= 4.

The programs for A373358, the canonical program `A373358.P11543098806142221436` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373358 has offset 0).

The definition of A373358 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-5*a(n-2)+2*a(n-3)+2*a(n-4)` (program `A373358.P11543098806142221436`, by `A373358.P11543098806142221436.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373358.P8872856907696741978

`ogf(x^2/(1-4x+5x^2-2x^3-2x^4))`
-/

namespace A373358.P8872856907696741978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -4, 5, -2, -2] n

end

end A373358.P8872856907696741978

namespace A373358

/-- `ogf(x^2/(1-4x+5x^2-2x^3-2x^4))` -/
def P8872856907696741978.Spec : Prop :=
  ∀ n, P8872856907696741978.a n = A373358 n

/-- Found by the tactic `generating_function`. -/
theorem P8872856907696741978.correct : P8872856907696741978.Spec := by
  sequence_tactic Tactics.generating_function [A373358] [A373358.P8872856907696741978.a, A373358.P11543098806142221436.a] [] {numerator := [0, 0, 1], denominator := [1, -4, 5, -2, -2], expansion := "program", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A373358

/-! ## A373358.P11543098806142221436

`4*a(n-1)-5*a(n-2)+2*a(n-3)+2*a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=4`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373358

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)+2*a(n-4)` -/
def P11543098806142221436.Spec : Prop :=
  ∀ n, P11543098806142221436.a n = A373358 n

theorem P11543098806142221436.correct : P11543098806142221436.Spec := by
  intro n
  simp only [A373358]

end A373358

/-! ## A373358.P13727076298504224746

`(A000129(n+1)-A009545(n+1))/3`
-/

namespace A373358.P13727076298504224746
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000129 (n + 1) - A009545 (n + 1) : ℚ) / 3

end

end A373358.P13727076298504224746

namespace A373358

/-- `(A000129(n+1)-A009545(n+1))/3` -/
def P13727076298504224746.Spec : Prop :=
  ∀ n, P13727076298504224746.a n = (A373358 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13727076298504224746.correct : P13727076298504224746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373358] [A373358.P13727076298504224746.a, A373358.P11543098806142221436.a] [A000129, A000129.P3563729298025900801.a, A009545, A009545.P3649878572304201088.a]

end A373358

/-! ## A373358.P2031332691404741415

`A373245(n+1)-A114203(n+1)`
-/

namespace A373358.P2031332691404741415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373245 (n + 1) - A114203 (n + 1)

end

end A373358.P2031332691404741415

namespace A373358

/-- `A373245(n+1)-A114203(n+1)` -/
def P2031332691404741415.Spec : Prop :=
  ∀ n, P2031332691404741415.a n = A373358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2031332691404741415.correct : P2031332691404741415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373358] [A373358.P2031332691404741415.a, A373358.P11543098806142221436.a] [A114203, A114203.P17904306399853117387.a, A373245, A373245.P12999637739843625158.a]

end A373358

/-! ## A373358.P10664170271867952335

`∑[A101892(n)]`
-/

namespace A373358.P10664170271867952335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A373358.P10664170271867952335

namespace A373358

/-- `∑[A101892(n)]` -/
def P10664170271867952335.Spec : Prop :=
  ∀ n, P10664170271867952335.a n = A373358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10664170271867952335.correct : P10664170271867952335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373358] [A373358.P10664170271867952335.f1, A373358.P10664170271867952335.a, A373358.P11543098806142221436.a] [A101892, A101892.P15812653183657537113.a]

end A373358

/-! ## A373358.P9567370416667897100

`A100137(n)-A307089(n)`
-/

namespace A373358.P9567370416667897100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100137 n - A307089 n

end

end A373358.P9567370416667897100

namespace A373358

/-- `A100137(n)-A307089(n)` -/
def P9567370416667897100.Spec : Prop :=
  ∀ n, P9567370416667897100.a n = A373358 n

end A373358

/-! ## A373358.P15436110148098974363

`A000129(n+1)-A114203(n)`
-/

namespace A373358.P15436110148098974363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) - A114203 n

end

end A373358.P15436110148098974363

namespace A373358

/-- `A000129(n+1)-A114203(n)` -/
def P15436110148098974363.Spec : Prop :=
  ∀ n, P15436110148098974363.a n = A373358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15436110148098974363.correct : P15436110148098974363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373358] [A373358.P15436110148098974363.a, A373358.P11543098806142221436.a] [A000129, A000129.P3563729298025900801.a, A114203, A114203.P17904306399853117387.a]

end A373358

/-! ## A373358.P1073772757066296815

`A373245(n+1)-2*A373245(n)`
-/

namespace A373358.P1073772757066296815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373245 (n + 1) - 2 * A373245 n

end

end A373358.P1073772757066296815

namespace A373358

/-- `A373245(n+1)-2*A373245(n)` -/
def P1073772757066296815.Spec : Prop :=
  ∀ n, P1073772757066296815.a n = A373358 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1073772757066296815.correct : P1073772757066296815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373358] [A373358.P1073772757066296815.a, A373358.P11543098806142221436.a] [A373245, A373245.P12999637739843625158.a]

end A373358

/-!
# A373359: Irregular triangle read by rows where row n lists (in increasing order) the elements of the Schreier set encoded by A371176(n).

The programs for A373359, there is no canonical definition to state claims against.
-/

/-! ## A373359.P1950928071513949640

`A373579(n+1)-1`
-/

namespace A373359.P1950928071513949640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373579 (n + 1) - 1

end

end A373359.P1950928071513949640

/-! ## A373359.P17489825237494173825

`A023443(A373579(1+n))`
-/

namespace A373359.P17489825237494173825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A373579 (1 + n)).toNat

end

end A373359.P17489825237494173825

/-! ## A373359.P9986729240545343838

`A247751(A373579(n+1))`
-/

namespace A373359.P9986729240545343838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247751 (A373579 (n + 1)).toNat

end

end A373359.P9986729240545343838

/-! ## A373359.P18279571941916801931

`A023444(A373579(n+1)+1)`
-/

namespace A373359.P18279571941916801931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A373579 (n + 1) + 1).toNat

end

end A373359.P18279571941916801931

/-! ## A373359.P13907034872761997496

`A259361(A373579(1+n)^2)`
-/

namespace A373359.P13907034872761997496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A373579 (1 + n) ^ 2).toNat

end

end A373359.P13907034872761997496

/-! ## A373359.P18174943298971026567

`A163937(C(A373579(n+1), 2))`
-/

namespace A373359.P18174943298971026567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163937 (Nat.choose (A373579 (n + 1)).toNat 2)

end

end A373359.P18174943298971026567

/-! ## A373359.P2642323993125108152

`A003056(floor(A373579(n+1)^2/2))`
-/

namespace A373359.P2642323993125108152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 ⌊(A373579 (n + 1) ^ 2 : ℚ) / 2⌋.toNat

end

end A373359.P2642323993125108152

/-! ## A373359.P14044361662884069632

`A072828(n+1)%A373579(n+1)`
-/

namespace A373359.P14044361662884069632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A373579 (n + 1))

end

end A373359.P14044361662884069632

/-!
# A373360: First differences of A373347.

The programs for A373360, the canonical program `A373360.P3869209732951132874` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373360 has offset 1).

The definition of A373360 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373347, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373360.P3869209732951132874

`A373347(n+2)-A373347(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373360

/-- `A373347(n+2)-A373347(n+1)` -/
def P3869209732951132874.Spec : Prop :=
  ∀ n, P3869209732951132874.a n = A373360 (n + 1)

theorem P3869209732951132874.correct : P3869209732951132874.Spec := by
  intro n
  simp only [A373360, Nat.add_sub_cancel]

end A373360

/-! ## A373360.P17689090782118070969

`Δ[comp[lcm(n, A060632(n))]]`
-/

namespace A373360.P17689090782118070969
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A060632 n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373360.P17689090782118070969

namespace A373360

/-- `Δ[comp[lcm(n, A060632(n))]]` -/
def P17689090782118070969.Spec : Prop :=
  ∀ n, P17689090782118070969.a n = A373360 (n + 1)

end A373360

/-! ## A373360.P8621118904354793443

`Δ[lt[A373990(n+1), 1]]`
-/

namespace A373360.P8621118904354793443
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373990 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373360.P8621118904354793443

namespace A373360

/-- `Δ[lt[A373990(n+1), 1]]` -/
def P8621118904354793443.Spec : Prop :=
  ∀ n, P8621118904354793443.a n = A373360 (n + 1)

end A373360

/-! ## A373360.P14898374788076758842

`Δ[comp[A371176(n+1)-1]]`
-/

namespace A373360.P14898374788076758842
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371176 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373360.P14898374788076758842

namespace A373360

/-- `Δ[comp[A371176(n+1)-1]]` -/
def P14898374788076758842.Spec : Prop :=
  ∀ n, P14898374788076758842.a n = A373360 (n + 1)

end A373360

/-! ## A373360.P12007531983955185025

`Δ[A373347(1+n)]`
-/

namespace A373360.P12007531983955185025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373347 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373360.P12007531983955185025

namespace A373360

/-- `Δ[A373347(1+n)]` -/
def P12007531983955185025.Spec : Prop :=
  ∀ n, P12007531983955185025.a n = A373360 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12007531983955185025.correct : P12007531983955185025.Spec := by
  sequence_tactic Tactics.unfold_ring [A373360] [A373360.P12007531983955185025.f1, A373360.P12007531983955185025.a, A373360.P3869209732951132874.a] []

end A373360

/-! ## A373360.P13954008865653396890

`Δ[record[A373347(A286378(n))]]`
-/

namespace A373360.P13954008865653396890
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373347 (A286378 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373360.P13954008865653396890

namespace A373360

/-- `Δ[record[A373347(A286378(n))]]` -/
def P13954008865653396890.Spec : Prop :=
  ∀ n, P13954008865653396890.a n = A373360 (n + 1)

end A373360

/-! ## A373360.P10660630818094422588

`Δ[lt[2^val(n+1, 2), A048896(n)]]`
-/

namespace A373360.P10660630818094422588
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (n + 1) 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048896 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373360.P10660630818094422588

namespace A373360

/-- `Δ[lt[2^val(n+1, 2), A048896(n)]]` -/
def P10660630818094422588.Spec : Prop :=
  ∀ n, P10660630818094422588.a n = A373360 (n + 1)

end A373360

/-! ## A373360.P3477382651596560135

`Δ[lt[A007814(n+1), A048881(n)]]`
-/

namespace A373360.P3477382651596560135
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373360.P3477382651596560135

namespace A373360

/-- `Δ[lt[A007814(n+1), A048881(n)]]` -/
def P3477382651596560135.Spec : Prop :=
  ∀ n, P3477382651596560135.a n = A373360 (n + 1)

end A373360

/-! ## A373360.P13931820244588165579

`Δ[comp[A335063(n)]]`
-/

namespace A373360.P13931820244588165579
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335063 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373360.P13931820244588165579

namespace A373360

/-- `Δ[comp[A335063(n)]]` -/
def P13931820244588165579.Spec : Prop :=
  ∀ n, P13931820244588165579.a n = A373360 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13931820244588165579.correct : P13931820244588165579.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373360] [A373360.P13931820244588165579.f2, A373360.P13931820244588165579.f1, A373360.P13931820244588165579.a, A373360.P3869209732951132874.a] [A335063, A335063.P5061981489259275631.f1, A335063.P5061981489259275631.a, A373347, A373347.P5073638856647458269.f1, A373347.P5073638856647458269.a]

end A373360

/-! ## A373360.P1706267424249583059

`Δ[record[A373347(A126759(n))]]`
-/

namespace A373360.P1706267424249583059
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373347 (A126759 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A373360.P1706267424249583059

namespace A373360

/-- `Δ[record[A373347(A126759(n))]]` -/
def P1706267424249583059.Spec : Prop :=
  ∀ n, P1706267424249583059.a n = A373360 (n + 1)

end A373360

/-!
# A373361: a(n) = gcd(n, A276085(n)), where A276085 is the primorial base log-function.

The programs for A373361, the canonical program `A373361.P8190983480698914622` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373361 has offset 1).

The definition of A373361 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276085, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373361.P8190983480698914622

`gcd(n+1, A276085(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373361

/-- `gcd(n+1, A276085(n+1))` -/
def P8190983480698914622.Spec : Prop :=
  ∀ n, (P8190983480698914622.a n : ℤ) = A373361 (n + 1)

theorem P8190983480698914622.correct : P8190983480698914622.Spec := by
  intro n
  simp only [A373361, Nat.add_sub_cancel]

end A373361

/-! ## A373361.P1850258866506453571

`gcd(1+n, ∑{d}[n+1, A328768(A014963(#))])`
-/

namespace A373361.P1850258866506453571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (∑ d ∈ Nat.divisors (f1 n), A328768 (A014963 d).toNat)

end

end A373361.P1850258866506453571

namespace A373361

/-- `gcd(1+n, ∑{d}[n+1, A328768(A014963(#))])` -/
def P1850258866506453571.Spec : Prop :=
  ∀ n, (P1850258866506453571.a n : ℤ) = A373361 (n + 1)

end A373361

/-! ## A373361.P11513199173527014506

`gcd(A328769(n+1)/(n+1), A000027(n+1))`
-/

namespace A373361.P11513199173527014506
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((A328769 (n + 1) : ℚ) / (n + 1 : ℚ))) (A000027 (n + 1))

end

end A373361.P11513199173527014506

namespace A373361

/-- `gcd(A328769(n+1)/(n+1), A000027(n+1))` -/
def P11513199173527014506.Spec : Prop :=
  ∀ n, (P11513199173527014506.a n : ℤ) = A373361 (n + 1)

end A373361

/-! ## A373361.P3836227755870676738

`gcd(A151714(n), A359301(n+1))`
-/

namespace A373361.P3836227755870676738
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A151714 n) (A359301 (n + 1))

end

end A373361.P3836227755870676738

namespace A373361

/-- `gcd(A151714(n), A359301(n+1))` -/
def P3836227755870676738.Spec : Prop :=
  ∀ n, (P3836227755870676738.a n : ℤ) = A373361 (n + 1)

end A373361

/-! ## A373361.P6839384769140203176

`gcd(A192344(n+1), A309155(n+1))`
-/

namespace A373361.P6839384769140203176
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A192344 (n + 1)) (A309155 (n + 1))

end

end A373361.P6839384769140203176

namespace A373361

/-- `gcd(A192344(n+1), A309155(n+1))` -/
def P6839384769140203176.Spec : Prop :=
  ∀ n, (P6839384769140203176.a n : ℤ) = A373361 (n + 1)

end A373361

/-!
# A373362: a(n) = gcd(A001414(n), A276085(n)), where A001414 is the sum of prime factors with repetition, and A276085 is the primorial base log-function.

The programs for A373362, the canonical program `A373362.P8186546928861798187` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373362 has offset 1).

The definition of A373362 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276085, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373362.P8186546928861798187

`gcd(A001414(n+1), A276085(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373362

/-- `gcd(A001414(n+1), A276085(n+1))` -/
def P8186546928861798187.Spec : Prop :=
  ∀ n, (P8186546928861798187.a n : ℤ) = A373362 (n + 1)

theorem P8186546928861798187.correct : P8186546928861798187.Spec := by
  intro n
  simp only [A373362, Nat.add_sub_cancel]

end A373362

/-! ## A373362.P14696260736391380399

`gcd(∑{p}[n+1, #*val(n+1, #)], A276085(n+1))`
-/

namespace A373362.P14696260736391380399
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) (A276085 (n + 1))

end

end A373362.P14696260736391380399

namespace A373362

/-- `gcd(∑{p}[n+1, #*val(n+1, #)], A276085(n+1))` -/
def P14696260736391380399.Spec : Prop :=
  ∀ n, (P14696260736391380399.a n : ℤ) = A373362 (n + 1)

end A373362

/-! ## A373362.P1117175482240196796

`A373367((n+1)^3)/3`
-/

namespace A373362.P1117175482240196796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A373367 ((n + 1) ^ 3) : ℚ) / 3

end

end A373362.P1117175482240196796

namespace A373362

/-- `A373367((n+1)^3)/3` -/
def P1117175482240196796.Spec : Prop :=
  ∀ n, P1117175482240196796.a n = (A373362 (n + 1) : ℚ)

end A373362

/-! ## A373362.P16104197729890615949

`and(A335574(n), A373367(n+1))`
-/

namespace A373362.P16104197729890615949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A335574 n) (A373367 (n + 1))

end

end A373362.P16104197729890615949

namespace A373362

/-- `and(A335574(n), A373367(n+1))` -/
def P16104197729890615949.Spec : Prop :=
  ∀ n, P16104197729890615949.a n = A373362 (n + 1)

end A373362

/-! ## A373362.P3101870493653992339

`and(A059960(n+1), A373367(n+1))`
-/

namespace A373362.P3101870493653992339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A059960 (n + 1)) (A373367 (n + 1))

end

end A373362.P3101870493653992339

namespace A373362

/-- `and(A059960(n+1), A373367(n+1))` -/
def P3101870493653992339.Spec : Prop :=
  ∀ n, P3101870493653992339.a n = A373362 (n + 1)

end A373362

/-!
# A373363: a(n) = gcd(A001414(n), A083345(n)), where A001414 is the sum of prime factors with repetition, and A083345 is the numerator of the sum of the inverses of prime factors with repetition.

The programs for A373363, the canonical program `A373363.P15575351710331824762` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373363 has offset 1).

The definition of A373363 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373363.P15575351710331824762

`gcd(A001414(n+1), A083345(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A373363

/-- `gcd(A001414(n+1), A083345(n+1))` -/
def P15575351710331824762.Spec : Prop :=
  ∀ n, (P15575351710331824762.a n : ℤ) = A373363 (n + 1)

theorem P15575351710331824762.correct : P15575351710331824762.Spec := by
  intro n
  simp only [A373363, Nat.add_sub_cancel]

end A373363

/-! ## A373363.P11180322572120287561

`gcd(∑{p}[n+1, #*val(n+1, #)], A083345(n+1))`
-/

namespace A373363.P11180322572120287561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) (A083345 (n + 1))

end

end A373363.P11180322572120287561

namespace A373363

/-- `gcd(∑{p}[n+1, #*val(n+1, #)], A083345(n+1))` -/
def P11180322572120287561.Spec : Prop :=
  ∀ n, (P11180322572120287561.a n : ℤ) = A373363 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11180322572120287561.correct : P11180322572120287561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373363] [A373363.P11180322572120287561.f1, A373363.P11180322572120287561.a, A373363.P15575351710331824762.a] [A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A083345, A083345.P17056663291398447745.a, A342001, A342001.P4805983025243635594.a, A369008, A369008.P206606723966136315.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A003557, A003557.P6364735403900941810.a, A085731, A085731.P17818604226734037125.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A349394, A349394.P210516795435731064.a]

end A373363

/-! ## A373363.P14553823389487250245

`gcd(A051180(A337272(n)), A083345(n+1))`
-/

namespace A373363.P14553823389487250245
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051180 (A337272 n).toNat) (A083345 (n + 1))

end

end A373363.P14553823389487250245

namespace A373363

/-- `gcd(A051180(A337272(n)), A083345(n+1))` -/
def P14553823389487250245.Spec : Prop :=
  ∀ n, (P14553823389487250245.a n : ℤ) = A373363 (n + 1)

end A373363

/-! ## A373363.P638524071917587870

`A083345(n+1)%A094343(A033842(n+3))`
-/

namespace A373363.P638524071917587870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083345 (n + 1)) (A094343 (A033842 (n + 3)).toNat)

end

end A373363.P638524071917587870

namespace A373363

/-- `A083345(n+1)%A094343(A033842(n+3))` -/
def P638524071917587870.Spec : Prop :=
  ∀ n, P638524071917587870.a n = A373363 (n + 1)

end A373363

/-!
# A373364: a(n) = gcd(A001414(n), A003415(n)), where A001414 is the sum of prime factors with repetition, and A003415 is the arithmetic derivative.

The programs for A373364, the canonical program `A373364.P8547950682954605811` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373364 has offset 1).

The definition of A373364 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(A001414(n+1), A003415(n+1))` (program `A373364.P8547950682954605811`, by `A373364.P8547950682954605811.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A373364.P8547950682954605811

`gcd(A001414(n+1), A003415(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373364

/-- `gcd(A001414(n+1), A003415(n+1))` -/
def P8547950682954605811.Spec : Prop :=
  ∀ n, (P8547950682954605811.a n : ℤ) = A373364 (n + 1)

theorem P8547950682954605811.correct : P8547950682954605811.Spec := by
  intro n
  simp only [A373364, Nat.add_sub_cancel]

end A373364

/-! ## A373364.P6021847025175795108

`gcd(∑{p}[n+1, #*val(n+1, #)], A003415(n+1))`
-/

namespace A373364.P6021847025175795108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) (A003415 (n + 1))

end

end A373364.P6021847025175795108

namespace A373364

/-- `gcd(∑{p}[n+1, #*val(n+1, #)], A003415(n+1))` -/
def P6021847025175795108.Spec : Prop :=
  ∀ n, (P6021847025175795108.a n : ℤ) = A373364 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6021847025175795108.correct : P6021847025175795108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373364] [A373364.P6021847025175795108.f1, A373364.P6021847025175795108.a, A373364.P8547950682954605811.a] [A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A373364

/-! ## A373364.P7864694039870722048

`gcd(∑[A258057(n)], A001414(n+1))`
-/

namespace A373364.P7864694039870722048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258057 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (A001414 (n + 1))

end

end A373364.P7864694039870722048

namespace A373364

/-- `gcd(∑[A258057(n)], A001414(n+1))` -/
def P7864694039870722048.Spec : Prop :=
  ∀ n, (P7864694039870722048.a n : ℤ) = A373364 (n + 1)

end A373364

/-!
# A373365: a(n) = gcd(A001414(n), A064097(n)), where A001414 is the sum of prime factors with repetition, and A064097 is a quasi-logarithm defined inductively by a(1) = 0 and a(p) = 1 + a(p-1) if p is prime and a(n*m) = a(n) + a(m) if m,n > 1.

The programs for A373365, the canonical program `A373365.P4265331062570760901` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373365 has offset 1).

The definition of A373365 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373365.P4265331062570760901

`gcd(A001414(n+1), A064097(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373365

/-- `gcd(A001414(n+1), A064097(n+1))` -/
def P4265331062570760901.Spec : Prop :=
  ∀ n, (P4265331062570760901.a n : ℤ) = A373365 (n + 1)

theorem P4265331062570760901.correct : P4265331062570760901.Spec := by
  intro n
  simp only [A373365, Nat.add_sub_cancel]

end A373365

/-! ## A373365.P15329021776305907927

`gcd(A073933(n+1)-1, sqrt(A074373(n+1)))`
-/

namespace A373365.P15329021776305907927
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A073933 (n + 1) - 1) (SequenceMachineLib.roundAway (Real.sqrt (A074373 (n + 1) : ℝ)))

end

end A373365.P15329021776305907927

namespace A373365

/-- `gcd(A073933(n+1)-1, sqrt(A074373(n+1)))` -/
def P15329021776305907927.Spec : Prop :=
  ∀ n, (P15329021776305907927.a n : ℤ) = A373365 (n + 1)

end A373365

/-! ## A373365.P13716537016650662935

`A052409(n+1)*A348039(A006261(n))`
-/

namespace A373365.P13716537016650662935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052409 (n + 1) * A348039 (A006261 n).toNat

end

end A373365.P13716537016650662935

namespace A373365

/-- `A052409(n+1)*A348039(A006261(n))` -/
def P13716537016650662935.Spec : Prop :=
  ∀ n, P13716537016650662935.a n = A373365 (n + 1)

end A373365

/-! ## A373365.P15852820786721915671

`A122840(A185316(n+1))+A051904(n+1)`
-/

namespace A373365.P15852820786721915671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122840 (A185316 (n + 1)).toNat + A051904 (n + 1)

end

end A373365.P15852820786721915671

namespace A373365

/-- `A122840(A185316(n+1))+A051904(n+1)` -/
def P15852820786721915671.Spec : Prop :=
  ∀ n, P15852820786721915671.a n = A373365 (n + 1)

end A373365

/-! ## A373365.P14761485155143268396

`A051904(n+1)*A051904(A002417(n+3))`
-/

namespace A373365.P14761485155143268396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051904 (n + 1) * A051904 (A002417 (n + 3)).toNat

end

end A373365.P14761485155143268396

namespace A373365

/-- `A051904(n+1)*A051904(A002417(n+3))` -/
def P14761485155143268396.Spec : Prop :=
  ∀ n, P14761485155143268396.a n = A373365 (n + 1)

end A373365

/-!
# A373366: a(n) = gcd(A064097(n), A083345(n)).

The programs for A373366, the canonical program `A373366.P11726240671660243097` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373366 has offset 1).

The definition of A373366 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373366.P11726240671660243097

`gcd(A064097(n+1), A083345(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A373366

/-- `gcd(A064097(n+1), A083345(n+1))` -/
def P11726240671660243097.Spec : Prop :=
  ∀ n, (P11726240671660243097.a n : ℤ) = A373366 (n + 1)

theorem P11726240671660243097.correct : P11726240671660243097.Spec := by
  intro n
  simp only [A373366, Nat.add_sub_cancel]

end A373366

/-! ## A373366.P7583814002454227681

`gcd(A000120(A352833(3*n+2)), A373377(n+1))`
-/

namespace A373366.P7583814002454227681
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000120 (A352833 (3 * n + 2)).toNat) (A373377 (n + 1))

end

end A373366.P7583814002454227681

namespace A373366

/-- `gcd(A000120(A352833(3*n+2)), A373377(n+1))` -/
def P7583814002454227681.Spec : Prop :=
  ∀ n, (P7583814002454227681.a n : ℤ) = A373366 (n + 1)

end A373366

/-! ## A373366.P13745495823768766060

`gcd(A083345(n+1), A277890(A257609(n)))`
-/

namespace A373366.P13745495823768766060
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A083345 (n + 1)) (A277890 (A257609 n).toNat)

end

end A373366.P13745495823768766060

namespace A373366

/-- `gcd(A083345(n+1), A277890(A257609(n)))` -/
def P13745495823768766060.Spec : Prop :=
  ∀ n, (P13745495823768766060.a n : ℤ) = A373366 (n + 1)

end A373366

/-! ## A373366.P15698718844991518615

`gcd(A049990(A357644(n+1)), A373485(n+1))`
-/

namespace A373366.P15698718844991518615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049990 (A357644 (n + 1)).toNat) (A373485 (n + 1))

end

end A373366.P15698718844991518615

namespace A373366

/-- `gcd(A049990(A357644(n+1)), A373485(n+1))` -/
def P15698718844991518615.Spec : Prop :=
  ∀ n, (P15698718844991518615.a n : ℤ) = A373366 (n + 1)

end A373366

/-! ## A373366.P12567880475540367928

`gcd(A037800(A081487(3*n+5)), A056239(n+1))`
-/

namespace A373366.P12567880475540367928
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037800 (A081487 (3 * n + 5)).toNat) (A056239 (n + 1))

end

end A373366.P12567880475540367928

namespace A373366

/-- `gcd(A037800(A081487(3*n+5)), A056239(n+1))` -/
def P12567880475540367928.Spec : Prop :=
  ∀ n, (P12567880475540367928.a n : ℤ) = A373366 (n + 1)

end A373366

/-!
# A373367: a(n) is the greatest common divisor of A001414(n), A003415(n), and A276085(n).

The programs for A373367, the canonical program `A373367.P11671728222294017214` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373367 has offset 1).

The definition of A373367 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A373145, A373362, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373367.P11671728222294017214

`gcd(A373145(n+1), A373362(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373367

/-- `gcd(A373145(n+1), A373362(n+1))` -/
def P11671728222294017214.Spec : Prop :=
  ∀ n, (P11671728222294017214.a n : ℤ) = A373367 (n + 1)

theorem P11671728222294017214.correct : P11671728222294017214.Spec := by
  intro n
  simp only [A373367, Nat.add_sub_cancel]

end A373367

/-! ## A373367.P13361779387532010100

`gcd(A373145(n+1), A373364(n+1))`
-/

namespace A373367.P13361779387532010100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A373145 (n + 1)) (A373364 (n + 1))

end

end A373367.P13361779387532010100

namespace A373367

/-- `gcd(A373145(n+1), A373364(n+1))` -/
def P13361779387532010100.Spec : Prop :=
  ∀ n, (P13361779387532010100.a n : ℤ) = A373367 (n + 1)

end A373367

/-! ## A373367.P5809966801968521507

`gcd(A373362(n+1), A373364(n+1))`
-/

namespace A373367.P5809966801968521507
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A373362 (n + 1)) (A373364 (n + 1))

end

end A373367.P5809966801968521507

namespace A373367

/-- `gcd(A373362(n+1), A373364(n+1))` -/
def P5809966801968521507.Spec : Prop :=
  ∀ n, (P5809966801968521507.a n : ℤ) = A373367 (n + 1)

end A373367

/-! ## A373367.P14051221172057459714

`gcd(A001414(n+1), A373145(n+1))`
-/

namespace A373367.P14051221172057459714
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001414 (n + 1)) (A373145 (n + 1))

end

end A373367.P14051221172057459714

namespace A373367

/-- `gcd(A001414(n+1), A373145(n+1))` -/
def P14051221172057459714.Spec : Prop :=
  ∀ n, (P14051221172057459714.a n : ℤ) = A373367 (n + 1)

end A373367

/-! ## A373367.P9984206779672452383

`gcd(A276085(n+1), A373364(n+1))`
-/

namespace A373367.P9984206779672452383
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A276085 (n + 1)) (A373364 (n + 1))

end

end A373367.P9984206779672452383

namespace A373367

/-- `gcd(A276085(n+1), A373364(n+1))` -/
def P9984206779672452383.Spec : Prop :=
  ∀ n, (P9984206779672452383.a n : ℤ) = A373367 (n + 1)

end A373367

/-! ## A373367.P10829733137546035826

`A373362(A293448((n+1)²))/2`
-/

namespace A373367.P10829733137546035826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A373362 (A293448 ((n + 1) ^ 2)).toNat : ℚ) / 2

end

end A373367.P10829733137546035826

namespace A373367

/-- `A373362(A293448((n+1)²))/2` -/
def P10829733137546035826.Spec : Prop :=
  ∀ n, P10829733137546035826.a n = (A373367 (n + 1) : ℚ)

end A373367

/-!
# A373368: a(n) = gcd(n, A059975(n)), where A059975 is fully additive with a(p) = p-1.

The programs for A373368, the canonical program `A373368.P10076584005763956220` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373368 has offset 1).

The definition of A373368 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373368.P10076584005763956220

`gcd(n+1, A059975(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373368

/-- `gcd(n+1, A059975(n+1))` -/
def P10076584005763956220.Spec : Prop :=
  ∀ n, (P10076584005763956220.a n : ℤ) = A373368 (n + 1)

theorem P10076584005763956220.correct : P10076584005763956220.Spec := by
  intro n
  simp only [A373368, Nat.add_sub_cancel]

end A373368

/-! ## A373368.P18324368538564488801

`gcd(1+n, ∑{p}[n+1, #*val(n+1, #)]-∑{e}[n+1, #])`
-/

namespace A373368.P18324368538564488801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ))

end

end A373368.P18324368538564488801

namespace A373368

/-- `gcd(1+n, ∑{p}[n+1, #*val(n+1, #)]-∑{e}[n+1, #])` -/
def P18324368538564488801.Spec : Prop :=
  ∀ n, (P18324368538564488801.a n : ℤ) = A373368 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18324368538564488801.correct : P18324368538564488801.Spec := by
  sequence_tactic Tactics.unfold_references [A373368] [A373368.P18324368538564488801.f1, A373368.P18324368538564488801.f2, A373368.P18324368538564488801.a, A373368.P10076584005763956220.a] [A059975, A059975.P3594971538098503590.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a] {features := []}

end A373368

/-! ## A373368.P4100013784742238472

`gcd(xor(n, -1), A341865(n+1))`
-/

namespace A373368.P4100013784742238472
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.xor (n : ℤ) (-1)) (A341865 (n + 1))

end

end A373368.P4100013784742238472

namespace A373368

/-- `gcd(xor(n, -1), A341865(n+1))` -/
def P4100013784742238472.Spec : Prop :=
  ∀ n, (P4100013784742238472.a n : ℤ) = A373368 (n + 1)

end A373368

/-! ## A373368.P4553996091069550781

`gcd(A071262(n), A341865(n+1))`
-/

namespace A373368.P4553996091069550781
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071262 n) (A341865 (n + 1))

end

end A373368.P4553996091069550781

namespace A373368

/-- `gcd(A071262(n), A341865(n+1))` -/
def P4553996091069550781.Spec : Prop :=
  ∀ n, (P4553996091069550781.a n : ℤ) = A373368 (n + 1)

end A373368

/-! ## A373368.P12275855466318465570

`gcd(1-A275314(n+1), A000027(n+1))`
-/

namespace A373368.P12275855466318465570
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - A275314 (n + 1)) (A000027 (n + 1))

end

end A373368.P12275855466318465570

namespace A373368

/-- `gcd(1-A275314(n+1), A000027(n+1))` -/
def P12275855466318465570.Spec : Prop :=
  ∀ n, (P12275855466318465570.a n : ℤ) = A373368 (n + 1)

end A373368

/-! ## A373368.P2714279168077661825

`gcd(A000027(n+1), A023443(A275314(n+1)))`
-/

namespace A373368.P2714279168077661825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A023443 (A275314 (n + 1)).toNat)

end

end A373368.P2714279168077661825

namespace A373368

/-- `gcd(A000027(n+1), A023443(A275314(n+1)))` -/
def P2714279168077661825.Spec : Prop :=
  ∀ n, (P2714279168077661825.a n : ℤ) = A373368 (n + 1)

end A373368

/-! ## A373368.P5021388058104933784

`gcd(A059975(A131732(2*n)), A131732(2*n))`
-/

namespace A373368.P5021388058104933784
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A059975 (A131732 (2 * n)).toNat) (A131732 (2 * n))

end

end A373368.P5021388058104933784

namespace A373368

/-- `gcd(A059975(A131732(2*n)), A131732(2*n))` -/
def P5021388058104933784.Spec : Prop :=
  ∀ n, (P5021388058104933784.a n : ℤ) = A373368 (n + 1)

end A373368

/-!
# A373369: a(n) = gcd(A001414(n), A059975(n)), where A001414 and A059975 are fully additive with a(p) = p and a(p) = p-1, respectively.

The programs for A373369, the canonical program `A373369.P17143598669041720275` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373369 has offset 1).

The definition of A373369 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373369.P17143598669041720275

`gcd(A001414(n+1), A059975(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373369

/-- `gcd(A001414(n+1), A059975(n+1))` -/
def P17143598669041720275.Spec : Prop :=
  ∀ n, (P17143598669041720275.a n : ℤ) = A373369 (n + 1)

theorem P17143598669041720275.correct : P17143598669041720275.Spec := by
  intro n
  simp only [A373369, Nat.add_sub_cancel]

end A373369

/-! ## A373369.P2444946314161968280

`gcd(∑{p}[n+1, #*val(n+1, #)], ∑{e}[n+1, #])`
-/

namespace A373369.P2444946314161968280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p) (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A373369.P2444946314161968280

namespace A373369

/-- `gcd(∑{p}[n+1, #*val(n+1, #)], ∑{e}[n+1, #])` -/
def P2444946314161968280.Spec : Prop :=
  ∀ n, (P2444946314161968280.a n : ℤ) = A373369 (n + 1)

end A373369

/-! ## A373369.P8984319749911835224

`gcd(Δ[A025281(n)], ∑{e}[n+1, #])`
-/

namespace A373369.P8984319749911835224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025281 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ)

end

end A373369.P8984319749911835224

namespace A373369

/-- `gcd(Δ[A025281(n)], ∑{e}[n+1, #])` -/
def P8984319749911835224.Spec : Prop :=
  ∀ n, (P8984319749911835224.a n : ℤ) = A373369 (n + 1)

end A373369

/-! ## A373369.P2416438463532733228

`gcd(∑{p}[n+1, #*val(n+1, #)], A001222(n+1))`
-/

namespace A373369.P2416438463532733228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) (A001222 (n + 1))

end

end A373369.P2416438463532733228

namespace A373369

/-- `gcd(∑{p}[n+1, #*val(n+1, #)], A001222(n+1))` -/
def P2416438463532733228.Spec : Prop :=
  ∀ n, (P2416438463532733228.a n : ℤ) = A373369 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2416438463532733228.correct : P2416438463532733228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373369] [A373369.P2416438463532733228.f1, A373369.P2416438463532733228.a, A373369.P17143598669041720275.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A059975, A059975.P3594971538098503590.a]

end A373369

/-! ## A373369.P3013215122972011270

`gcd(A001222(n+1), A001414(n+1))`
-/

namespace A373369.P3013215122972011270
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 (n + 1)) (A001414 (n + 1))

end

end A373369.P3013215122972011270

namespace A373369

/-- `gcd(A001222(n+1), A001414(n+1))` -/
def P3013215122972011270.Spec : Prop :=
  ∀ n, (P3013215122972011270.a n : ℤ) = A373369 (n + 1)

end A373369

/-! ## A373369.P1226158917999804179

`A373381(A318885(n+1))`
-/

namespace A373369.P1226158917999804179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373381 (A318885 (n + 1)).toNat

end

end A373369.P1226158917999804179

namespace A373369

/-- `A373381(A318885(n+1))` -/
def P1226158917999804179.Spec : Prop :=
  ∀ n, P1226158917999804179.a n = A373369 (n + 1)

end A373369

/-! ## A373369.P16588499550048849748

`A373381(A290641(n+1))`
-/

namespace A373369.P16588499550048849748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373381 (A290641 (n + 1)).toNat

end

end A373369.P16588499550048849748

namespace A373369

/-- `A373381(A290641(n+1))` -/
def P16588499550048849748.Spec : Prop :=
  ∀ n, P16588499550048849748.a n = A373369 (n + 1)

end A373369

/-! ## A373369.P17794263569739875805

`A373381(A064988(n+1))`
-/

namespace A373369.P17794263569739875805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373381 (A064988 (n + 1)).toNat

end

end A373369.P17794263569739875805

namespace A373369

/-- `A373381(A064988(n+1))` -/
def P17794263569739875805.Spec : Prop :=
  ∀ n, P17794263569739875805.a n = A373369 (n + 1)

end A373369

/-! ## A373369.P18268534859200716099

`A373381(A064554(n+1)²)/2`
-/

namespace A373369.P18268534859200716099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A373381 (A064554 (n + 1) ^ 2).toNat : ℚ) / 2

end

end A373369.P18268534859200716099

namespace A373369

/-- `A373381(A064554(n+1)²)/2` -/
def P18268534859200716099.Spec : Prop :=
  ∀ n, P18268534859200716099.a n = (A373369 (n + 1) : ℚ)

end A373369

/-!
# A373370: a(n) = gcd(bigomega(n), A064097(n)), where bigomega is number of prime factors with repetition, and A064097 is a quasi-logarithm defined inductively by a(1) = 0 and a(p) = 1 + a(p-1) if p is prime and a(n*m) = a(n) + a(m) if m,n > 1.

The programs for A373370, the canonical program `A373370.P12452585226732295162` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373370 has offset 1).

The definition of A373370 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373370.P12452585226732295162

`gcd(A001222(n+1), A064097(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373370

/-- `gcd(A001222(n+1), A064097(n+1))` -/
def P12452585226732295162.Spec : Prop :=
  ∀ n, (P12452585226732295162.a n : ℤ) = A373370 (n + 1)

theorem P12452585226732295162.correct : P12452585226732295162.Spec := by
  intro n
  simp only [A373370, Nat.add_sub_cancel]

end A373370

/-! ## A373370.P5595469668717140310

`gcd(∑{e}[n+1, #], A064097(n+1))`
-/

namespace A373370.P5595469668717140310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) (A064097 (n + 1))

end

end A373370.P5595469668717140310

namespace A373370

/-- `gcd(∑{e}[n+1, #], A064097(n+1))` -/
def P5595469668717140310.Spec : Prop :=
  ∀ n, (P5595469668717140310.a n : ℤ) = A373370 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5595469668717140310.correct : P5595469668717140310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A373370] [A373370.P5595469668717140310.f1, A373370.P5595469668717140310.a, A373370.P12452585226732295162.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A064097, A064097.P7596357096388061613.a, A060681, A060681.P11747361826650309872.a, A032742, A032742.P14489579072839730134.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a]

end A373370

/-! ## A373370.P18268258435798039634

`and(A113860(n), A373381(n+1))`
-/

namespace A373370.P18268258435798039634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A113860 n) (A373381 (n + 1))

end

end A373370.P18268258435798039634

namespace A373370

/-- `and(A113860(n), A373381(n+1))` -/
def P18268258435798039634.Spec : Prop :=
  ∀ n, P18268258435798039634.a n = A373370 (n + 1)

end A373370

/-! ## A373370.P12000587143600599569

`and(A154824(n+1), A373381(n+1))`
-/

namespace A373370.P12000587143600599569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A154824 (n + 1)) (A373381 (n + 1))

end

end A373370.P12000587143600599569

namespace A373370

/-- `and(A154824(n+1), A373381(n+1))` -/
def P12000587143600599569.Spec : Prop :=
  ∀ n, P12000587143600599569.a n = A373370 (n + 1)

end A373370

/-! ## A373370.P8745582730921501786

`and(A168165(n+1), A373381(n+1))`
-/

namespace A373370.P8745582730921501786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A168165 (n + 1)) (A373381 (n + 1))

end

end A373370.P8745582730921501786

namespace A373370

/-- `and(A168165(n+1), A373381(n+1))` -/
def P8745582730921501786.Spec : Prop :=
  ∀ n, P8745582730921501786.a n = A373370 (n + 1)

end A373370

/-!
# A373371: a(n) = 1 if the sum of prime factors with repetition is a multiple of 3, otherwise 0.

The programs for A373371, the canonical program `A373371.P4434712578752274140` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373371 has offset 1).

The definition of A373371 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373371.P4434712578752274140

`A359430((n+1)/A038500(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373371

/-- `A359430((n+1)/A038500(n+1))` -/
def P4434712578752274140.Spec : Prop :=
  ∀ n, P4434712578752274140.a n = A373371 (n + 1)

theorem P4434712578752274140.correct : P4434712578752274140.Spec := by
  intro n
  simp only [A373371, Nat.add_sub_cancel]

end A373371

/-! ## A373371.P5037985782310238469

`A369658((n+1)/A038500(n+1))`
-/

namespace A373371.P5037985782310238469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369658 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A038500 (n + 1) : ℚ))).toNat

end

end A373371.P5037985782310238469

namespace A373371

/-- `A369658((n+1)/A038500(n+1))` -/
def P5037985782310238469.Spec : Prop :=
  ∀ n, P5037985782310238469.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P6915739866223079188

`col((∑{p}[n+1, #*val(n+1, #)]+2)%3)`
-/

namespace A373371.P6915739866223079188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol ((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p + 2) % 3)

end

end A373371.P6915739866223079188

namespace A373371

/-- `col((∑{p}[n+1, #*val(n+1, #)]+2)%3)` -/
def P6915739866223079188.Spec : Prop :=
  ∀ n, (P6915739866223079188.a n : ℤ) = A373371 (n + 1)

end A373371

/-! ## A373371.P10615860393817648475

`A373477(9*(n+1))`
-/

namespace A373371.P10615860393817648475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373477 (9 * (n + 1))

end

end A373371.P10615860393817648475

namespace A373371

/-- `A373477(9*(n+1))` -/
def P10615860393817648475.Spec : Prop :=
  ∀ n, P10615860393817648475.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P16805446472924720311

`Δ[fp[A289142(n+1)]]`
-/

namespace A373371.P16805446472924720311
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373371.P16805446472924720311

namespace A373371

/-- `Δ[fp[A289142(n+1)]]` -/
def P16805446472924720311.Spec : Prop :=
  ∀ n, P16805446472924720311.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P14390128973713110821

`C(gcd(3, Δ[A025281(n)]), 3)`
-/

namespace A373371.P14390128973713110821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025281 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.gcd 3 (f1 (n + 1) - f1 n)) 3

end

end A373371.P14390128973713110821

namespace A373371

/-- `C(gcd(3, Δ[A025281(n)]), 3)` -/
def P14390128973713110821.Spec : Prop :=
  ∀ n, (P14390128973713110821.a n : ℤ) = A373371 (n + 1)

end A373371

/-! ## A373371.P4053842686247506231

`(A074375(n+1)+1)%3`
-/

namespace A373371.P4053842686247506231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074375 (n + 1) + 1) 3

end

end A373371.P4053842686247506231

namespace A373371

/-- `(A074375(n+1)+1)%3` -/
def P4053842686247506231.Spec : Prop :=
  ∀ n, P4053842686247506231.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P8310190135386229422

`val(A074373(n+1)+3, 3)`
-/

namespace A373371.P8310190135386229422
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A074373 (n + 1) + 3).toNat 3

end

end A373371.P8310190135386229422

namespace A373371

/-- `val(A074373(n+1)+3, 3)` -/
def P8310190135386229422.Spec : Prop :=
  ∀ n, (P8310190135386229422.a n : ℤ) = A373371 (n + 1)

end A373371

/-! ## A373371.P7731047791605960281

`(A036288(n+1)%3)%2`
-/

namespace A373371.P7731047791605960281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A036288 (n + 1)) 3) 2

end

end A373371.P7731047791605960281

namespace A373371

/-- `(A036288(n+1)%3)%2` -/
def P7731047791605960281.Spec : Prop :=
  ∀ n, P7731047791605960281.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P13159531258081868527

`1-A001414(n+1)²%3`
-/

namespace A373371.P13159531258081868527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod (A001414 (n + 1) ^ 2) 3

end

end A373371.P13159531258081868527

namespace A373371

/-- `1-A001414(n+1)²%3` -/
def P13159531258081868527.Spec : Prop :=
  ∀ n, P13159531258081868527.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P4562399719564203710

`col(A001414(2*(n+1))%3)`
-/

namespace A373371.P4562399719564203710
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (A001414 (2 * (n + 1))) 3).toNat

end

end A373371.P4562399719564203710

namespace A373371

/-- `col(A001414(2*(n+1))%3)` -/
def P4562399719564203710.Spec : Prop :=
  ∀ n, (P4562399719564203710.a n : ℤ) = A373371 (n + 1)

end A373371

/-! ## A373371.P8971541744785258536

`C(A001414(3*(n+1))+2, 2)%3`
-/

namespace A373371.P8971541744785258536
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001414 (3 * (n + 1)) + 2).toNat 2 % 3

end

end A373371.P8971541744785258536

namespace A373371

/-- `C(A001414(3*(n+1))+2, 2)%3` -/
def P8971541744785258536.Spec : Prop :=
  ∀ n, (P8971541744785258536.a n : ℤ) = A373371 (n + 1)

end A373371

/-! ## A373371.P1832906581988484072

`A058331(∑{p}[n+1, #*val(n+1, #)])%3`
-/

namespace A373371.P1832906581988484072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058331 (∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p)) 3

end

end A373371.P1832906581988484072

namespace A373371

/-- `A058331(∑{p}[n+1, #*val(n+1, #)])%3` -/
def P1832906581988484072.Spec : Prop :=
  ∀ n, P1832906581988484072.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P9161482831544628868

`A079978(A001414(n+1))`
-/

namespace A373371.P9161482831544628868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A001414 (n + 1)).toNat

end

end A373371.P9161482831544628868

namespace A373371

/-- `A079978(A001414(n+1))` -/
def P9161482831544628868.Spec : Prop :=
  ∀ n, P9161482831544628868.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P15737287973819535081

`A369643(A038502(n+1))`
-/

namespace A373371.P15737287973819535081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369643 (A038502 (n + 1)).toNat

end

end A373371.P15737287973819535081

namespace A373371

/-- `A369643(A038502(n+1))` -/
def P15737287973819535081.Spec : Prop :=
  ∀ n, P15737287973819535081.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P13642196589782423304

`col(A118503(2*(n+1))%3)`
-/

namespace A373371.P13642196589782423304
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.tmod (A118503 (2 * (n + 1))) 3).toNat

end

end A373371.P13642196589782423304

namespace A373371

/-- `col(A118503(2*(n+1))%3)` -/
def P13642196589782423304.Spec : Prop :=
  ∀ n, (P13642196589782423304.a n : ℤ) = A373371 (n + 1)

end A373371

/-! ## A373371.P3185449733569644518

`A369658(A038502(2*(n+1))/2)`
-/

namespace A373371.P3185449733569644518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369658 (SequenceMachineLib.roundAway ((A038502 (2 * (n + 1)) : ℚ) / 2)).toNat

end

end A373371.P3185449733569644518

namespace A373371

/-- `A369658(A038502(2*(n+1))/2)` -/
def P3185449733569644518.Spec : Prop :=
  ∀ n, P3185449733569644518.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P12724689939114731280

`A369658(A038502(n+1)²)`
-/

namespace A373371.P12724689939114731280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369658 (A038502 (n + 1) ^ 2).toNat

end

end A373371.P12724689939114731280

namespace A373371

/-- `A369658(A038502(n+1)²)` -/
def P12724689939114731280.Spec : Prop :=
  ∀ n, P12724689939114731280.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P17686606045910291773

`A014018(A074375(n+1))`
-/

namespace A373371.P17686606045910291773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014018 (A074375 (n + 1)).toNat

end

end A373371.P17686606045910291773

namespace A373371

/-- `A014018(A074375(n+1))` -/
def P17686606045910291773.Spec : Prop :=
  ∀ n, P17686606045910291773.a n = A373371 (n + 1)

end A373371

/-! ## A373371.P17933986310929550424

`A131255(A074374(n+1))`
-/

namespace A373371.P17933986310929550424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131255 (A074374 (n + 1)).toNat

end

end A373371.P17933986310929550424

namespace A373371

/-- `A131255(A074374(n+1))` -/
def P17933986310929550424.Spec : Prop :=
  ∀ n, P17933986310929550424.a n = A373371 (n + 1)

end A373371

/-!
# A373372: a(n) = 1 if A001414(n) and A276085(n) are both multiples of 3, otherwise 0, where A001414 is the sum of prime factors with repetition and A276085 is the primorial base log-function.

The programs for A373372, the canonical program `A373372.P1234123365246061466` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373372 has offset 1).

The definition of A373372 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A372573, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373372.P1234123365246061466

`A373371(n+1)*A372573(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A373372

/-- `A373371(n+1)*A372573(n+1)` -/
def P1234123365246061466.Spec : Prop :=
  ∀ n, P1234123365246061466.a n = A373372 (n + 1)

theorem P1234123365246061466.correct : P1234123365246061466.Spec := by
  intro n
  simp only [A373372, Nat.add_sub_cancel]

end A373372

/-! ## A373372.P5740769601788350574

`Δ[fp[A373373(n+1)]]`
-/

namespace A373372.P5740769601788350574
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373373 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373372.P5740769601788350574

namespace A373372

/-- `Δ[fp[A373373(n+1)]]` -/
def P5740769601788350574.Spec : Prop :=
  ∀ n, P5740769601788350574.a n = A373372 (n + 1)

end A373372

/-! ## A373372.P7061188732845538098

`char[A373373(1+n)-1]`
-/

namespace A373372.P7061188732845538098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373373 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373372.P7061188732845538098

namespace A373372

/-- `char[A373373(1+n)-1]` -/
def P7061188732845538098.Spec : Prop :=
  ∀ n, (P7061188732845538098.a n : ℤ) = A373372 (n + 1)

end A373372

/-! ## A373372.P17477396511052881357

`A079978(A373362(1+n))`
-/

namespace A373372.P17477396511052881357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A373362 (1 + n)).toNat

end

end A373372.P17477396511052881357

namespace A373372

/-- `A079978(A373362(1+n))` -/
def P17477396511052881357.Spec : Prop :=
  ∀ n, P17477396511052881357.a n = A373372 (n + 1)

end A373372

/-! ## A373372.P11076902080757041423

`1-A011655(A373362(n+1))`
-/

namespace A373372.P11076902080757041423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A011655 (A373362 (n + 1)).toNat

end

end A373372.P11076902080757041423

namespace A373372

/-- `1-A011655(A373362(n+1))` -/
def P11076902080757041423.Spec : Prop :=
  ∀ n, P11076902080757041423.a n = A373372 (n + 1)

end A373372

/-! ## A373372.P10231986509016151511

`A000038(n)^A010872(A373362(n+1))`
-/

namespace A373372.P10231986509016151511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000038 n : ℚ) ^ (A010872 (A373362 (n + 1)).toNat : ℤ)

end

end A373372.P10231986509016151511

namespace A373372

/-- `A000038(n)^A010872(A373362(n+1))` -/
def P10231986509016151511.Spec : Prop :=
  ∀ n, P10231986509016151511.a n = (A373372 (n + 1) : ℚ)

end A373372

/-! ## A373372.P5533210462587115682

`A372573(A276086(A373362(n+1)))`
-/

namespace A373372.P5533210462587115682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372573 (A276086 (A373362 (n + 1)).toNat).toNat

end

end A373372.P5533210462587115682

namespace A373372

/-- `A372573(A276086(A373362(n+1)))` -/
def P5533210462587115682.Spec : Prop :=
  ∀ n, P5533210462587115682.a n = A373372 (n + 1)

end A373372

/-! ## A373372.P13201427301168459318

`1-A010872(A373362(n+1)²)`
-/

namespace A373372.P13201427301168459318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010872 (A373362 (n + 1) ^ 2).toNat

end

end A373372.P13201427301168459318

namespace A373372

/-- `1-A010872(A373362(n+1)²)` -/
def P13201427301168459318.Spec : Prop :=
  ∀ n, P13201427301168459318.a n = A373372 (n + 1)

end A373372

/-! ## A373372.P2582201246627307962

`A010892(2*A373362(n+1)²)`
-/

namespace A373372.P2582201246627307962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (2 * A373362 (n + 1) ^ 2).toNat

end

end A373372.P2582201246627307962

namespace A373372

/-- `A010892(2*A373362(n+1)²)` -/
def P2582201246627307962.Spec : Prop :=
  ∀ n, P2582201246627307962.a n = A373372 (n + 1)

end A373372

/-!
# A373373: Numbers k for which both A001414(k) and A276085(k) are multiples of 3, where A001414 is the sum of prime factors with repetition and A276085 is the primorial base log-function.

The programs for A373373, the canonical program `A373373.P12422209471877162310` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373373 has offset 1).

The definition of A373373 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373373.P12422209471877162310

`record[(n+1)*A373372(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A373373

/-- `record[(n+1)*A373372(n+1)]` -/
def P12422209471877162310.Spec : Prop :=
  ∀ n, P12422209471877162310.a n = A373373 (n + 1)

theorem P12422209471877162310.correct : P12422209471877162310.Spec := by
  intro n
  simp only [A373373, Nat.add_sub_cancel]

end A373373

/-! ## A373373.P2675622928030487693

`filter[A305800(n+1), A373372(#)]`
-/

namespace A373373.P2675622928030487693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P2675622928030487693

namespace A373373

/-- `filter[A305800(n+1), A373372(#)]` -/
def P2675622928030487693.Spec : Prop :=
  ∀ n, P2675622928030487693.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P12900476505733839354

`filter[A305801(n+1), A373372(#)]`
-/

namespace A373373.P12900476505733839354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P12900476505733839354

namespace A373373

/-- `filter[A305801(n+1), A373372(#)]` -/
def P12900476505733839354.Spec : Prop :=
  ∀ n, P12900476505733839354.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P11925874336397937071

`filter[A305890(n+1), A373372(#)]`
-/

namespace A373373.P11925874336397937071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P11925874336397937071

namespace A373373

/-- `filter[A305890(n+1), A373372(#)]` -/
def P11925874336397937071.Spec : Prop :=
  ∀ n, P11925874336397937071.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P14775124528983907690

`filter[A305900(n+1), A373372(#)]`
-/

namespace A373373.P14775124528983907690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P14775124528983907690

namespace A373373

/-- `filter[A305900(n+1), A373372(#)]` -/
def P14775124528983907690.Spec : Prop :=
  ∀ n, P14775124528983907690.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P15368332802276431403

`filter[A305901(n+1), A373372(#)]`
-/

namespace A373373.P15368332802276431403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P15368332802276431403

namespace A373373

/-- `filter[A305901(n+1), A373372(#)]` -/
def P15368332802276431403.Spec : Prop :=
  ∀ n, P15368332802276431403.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P17120464979286010174

`filter[A305903(n+1), A373372(#)]`
-/

namespace A373373.P17120464979286010174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P17120464979286010174

namespace A373373

/-- `filter[A305903(n+1), A373372(#)]` -/
def P17120464979286010174.Spec : Prop :=
  ∀ n, P17120464979286010174.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P5974386251202534189

`filter[A305975(n+1), A373372(#)]`
-/

namespace A373373.P5974386251202534189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P5974386251202534189

namespace A373373

/-- `filter[A305975(n+1), A373372(#)]` -/
def P5974386251202534189.Spec : Prop :=
  ∀ n, P5974386251202534189.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P3744025598341928307

`filter[A305976(n+1), A373372(#)]`
-/

namespace A373373.P3744025598341928307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P3744025598341928307

namespace A373373

/-- `filter[A305976(n+1), A373372(#)]` -/
def P3744025598341928307.Spec : Prop :=
  ∀ n, P3744025598341928307.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P15550574161537714036

`filter[A305979(n+1), A373372(#)]`
-/

namespace A373373.P15550574161537714036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P15550574161537714036

namespace A373373

/-- `filter[A305979(n+1), A373372(#)]` -/
def P15550574161537714036.Spec : Prop :=
  ∀ n, P15550574161537714036.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P987662742194553804

`filter[A319704(n+1), A373372(#)]`
-/

namespace A373373.P987662742194553804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P987662742194553804

namespace A373373

/-- `filter[A319704(n+1), A373372(#)]` -/
def P987662742194553804.Spec : Prop :=
  ∀ n, P987662742194553804.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P13359045183958944014

`filter[A319707(n+1), A373372(#)]`
-/

namespace A373373.P13359045183958944014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P13359045183958944014

namespace A373373

/-- `filter[A319707(n+1), A373372(#)]` -/
def P13359045183958944014.Spec : Prop :=
  ∀ n, P13359045183958944014.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P1964418322787269195

`filter[A331304(n+1), A373372(#)]`
-/

namespace A373373.P1964418322787269195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P1964418322787269195

namespace A373373

/-- `filter[A331304(n+1), A373372(#)]` -/
def P1964418322787269195.Spec : Prop :=
  ∀ n, P1964418322787269195.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P6600377584714471171

`filter[A379000(n+1), A373372(#)]`
-/

namespace A373373.P6600377584714471171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P6600377584714471171

namespace A373373

/-- `filter[A379000(n+1), A373372(#)]` -/
def P6600377584714471171.Spec : Prop :=
  ∀ n, P6600377584714471171.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P16100050021102284185

`filter[A300827(n+1), A373372(#)]`
-/

namespace A373373.P16100050021102284185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300827 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P16100050021102284185

namespace A373373

/-- `filter[A300827(n+1), A373372(#)]` -/
def P16100050021102284185.Spec : Prop :=
  ∀ n, P16100050021102284185.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P7230126044468103250

`filter[A324401(n+1), A373372(#)]`
-/

namespace A373373.P7230126044468103250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324401 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P7230126044468103250

namespace A373373

/-- `filter[A324401(n+1), A373372(#)]` -/
def P7230126044468103250.Spec : Prop :=
  ∀ n, P7230126044468103250.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P3402654895357712495

`filter[A305902(n+1), A373372(#)]`
-/

namespace A373373.P3402654895357712495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P3402654895357712495

namespace A373373

/-- `filter[A305902(n+1), A373372(#)]` -/
def P3402654895357712495.Spec : Prop :=
  ∀ n, P3402654895357712495.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P11977089281237164882

`eq[1, A373372(n+1)]+1`
-/

namespace A373373.P11977089281237164882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373372 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373373.P11977089281237164882

namespace A373373

/-- `eq[1, A373372(n+1)]+1` -/
def P11977089281237164882.Spec : Prop :=
  ∀ n, (P11977089281237164882.a n : ℤ) = A373373 (n + 1)

end A373373

/-! ## A373373.P14036449424826074346

`filter[A319701(n+1), A373372(#)]`
-/

namespace A373373.P14036449424826074346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P14036449424826074346

namespace A373373

/-- `filter[A319701(n+1), A373372(#)]` -/
def P14036449424826074346.Spec : Prop :=
  ∀ n, P14036449424826074346.a n = A373373 (n + 1)

end A373373

/-! ## A373373.P9918735106341261915

`filter[A319702(n+1), A373372(#)]`
-/

namespace A373373.P9918735106341261915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373372 (f1 j).toNat = 1) n)

end

end A373373.P9918735106341261915

namespace A373373

/-- `filter[A319702(n+1), A373372(#)]` -/
def P9918735106341261915.Spec : Prop :=
  ∀ n, P9918735106341261915.a n = A373373 (n + 1)

end A373373

/-!
# A373374: a(n) = 1 if both A001414(n) and A003415(n) are even, otherwise 0, where A001414 is the sum of prime factors with repetition, and A003415 is the arithmetic derivative.

The programs for A373374, the canonical program `A373374.P7659164950999126342` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373374 has offset 1).

The definition of A373374 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373374.P7659164950999126342

`A059841(A373364(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A373374

/-- `A059841(A373364(n+1))` -/
def P7659164950999126342.Spec : Prop :=
  ∀ n, P7659164950999126342.a n = A373374 (n + 1)

theorem P7659164950999126342.correct : P7659164950999126342.Spec := by
  intro n
  simp only [A373374, Nat.add_sub_cancel]

end A373374

/-! ## A373374.P14071996541365168440

`A356163(n+1)*A358680(n+1)`
-/

namespace A373374.P14071996541365168440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356163 (n + 1) * A358680 (n + 1)

end

end A373374.P14071996541365168440

namespace A373374

/-- `A356163(n+1)*A358680(n+1)` -/
def P14071996541365168440.Spec : Prop :=
  ∀ n, P14071996541365168440.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P12582102702205253354

`Δ[fp[A373375(n+1)]]`
-/

namespace A373374.P12582102702205253354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373375 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373374.P12582102702205253354

namespace A373374

/-- `Δ[fp[A373375(n+1)]]` -/
def P12582102702205253354.Spec : Prop :=
  ∀ n, P12582102702205253354.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P8869789782877196421

`log2(gcd(2, A373364(1+n)))`
-/

namespace A373374.P8869789782877196421
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A373364 (1 + n)) : ℝ)

end

end A373374.P8869789782877196421

namespace A373374

/-- `log2(gcd(2, A373364(1+n)))` -/
def P8869789782877196421.Spec : Prop :=
  ∀ n, P8869789782877196421.a n = (A373374 (n + 1) : ℝ)

end A373374

/-! ## A373374.P9535569262027044192

`(A373364(n+1)+1)%2`
-/

namespace A373374.P9535569262027044192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A373364 (n + 1) + 1) 2

end

end A373374.P9535569262027044192

namespace A373374

/-- `(A373364(n+1)+1)%2` -/
def P9535569262027044192.Spec : Prop :=
  ∀ n, P9535569262027044192.a n = A373374 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P9535569262027044192.correct : P9535569262027044192.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A373374] [A373374.P9535569262027044192.a, A373374.P7659164950999126342.a] [A059841, A059841.P7264174615531153985.a, A373364, A373364.P8547950682954605811.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a]

end A373374

/-! ## A373374.P5715148071290526562

`and(∑{p}[n+1, #*val(n+1, #)]+1, A359550(3*n+1))`
-/

namespace A373374.P5715148071290526562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p + 1 : ℕ) : ℤ) (A359550 (3 * n + 1))

end

end A373374.P5715148071290526562

namespace A373374

/-- `and(∑{p}[n+1, #*val(n+1, #)]+1, A359550(3*n+1))` -/
def P5715148071290526562.Spec : Prop :=
  ∀ n, P5715148071290526562.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P1864498023698990391

`A358680(2*A373364(n+1))`
-/

namespace A373374.P1864498023698990391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358680 (2 * A373364 (n + 1)).toNat

end

end A373374.P1864498023698990391

namespace A373374

/-- `A358680(2*A373364(n+1))` -/
def P1864498023698990391.Spec : Prop :=
  ∀ n, P1864498023698990391.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P12297590809183729486

`and(A005286(n), A356163(n+1))`
-/

namespace A373374.P12297590809183729486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005286 n) (A356163 (n + 1))

end

end A373374.P12297590809183729486

namespace A373374

/-- `and(A005286(n), A356163(n+1))` -/
def P12297590809183729486.Spec : Prop :=
  ∀ n, P12297590809183729486.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P5798093514573613520

`and(A019303(n), A356163(n+1))`
-/

namespace A373374.P5798093514573613520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A019303 n) (A356163 (n + 1))

end

end A373374.P5798093514573613520

namespace A373374

/-- `and(A019303(n), A356163(n+1))` -/
def P5798093514573613520.Spec : Prop :=
  ∀ n, P5798093514573613520.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P12475060881336728627

`and(A027378(n), A356163(n+1))`
-/

namespace A373374.P12475060881336728627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A027378 n) (A356163 (n + 1))

end

end A373374.P12475060881336728627

namespace A373374

/-- `and(A027378(n), A356163(n+1))` -/
def P12475060881336728627.Spec : Prop :=
  ∀ n, P12475060881336728627.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P16810858204319831007

`and(A035104(n), A356163(n+1))`
-/

namespace A373374.P16810858204319831007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A035104 n) (A356163 (n + 1))

end

end A373374.P16810858204319831007

namespace A373374

/-- `and(A035104(n), A356163(n+1))` -/
def P16810858204319831007.Spec : Prop :=
  ∀ n, P16810858204319831007.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P13853641252975880209

`and(A057979(n), A356163(n+1))`
-/

namespace A373374.P13853641252975880209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057979 n) (A356163 (n + 1))

end

end A373374.P13853641252975880209

namespace A373374

/-- `and(A057979(n), A356163(n+1))` -/
def P13853641252975880209.Spec : Prop :=
  ∀ n, P13853641252975880209.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P953851961328779309

`and(A100119(n), A356163(n+1))`
-/

namespace A373374.P953851961328779309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A100119 n) (A356163 (n + 1))

end

end A373374.P953851961328779309

namespace A373374

/-- `and(A100119(n), A356163(n+1))` -/
def P953851961328779309.Spec : Prop :=
  ∀ n, P953851961328779309.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P9127345786085654414

`and(A131379(n), A356163(n+1))`
-/

namespace A373374.P9127345786085654414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A131379 n) (A356163 (n + 1))

end

end A373374.P9127345786085654414

namespace A373374

/-- `and(A131379(n), A356163(n+1))` -/
def P9127345786085654414.Spec : Prop :=
  ∀ n, P9127345786085654414.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P501141912487390301

`and(A136395(n), A356163(n+1))`
-/

namespace A373374.P501141912487390301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A136395 n) (A356163 (n + 1))

end

end A373374.P501141912487390301

namespace A373374

/-- `and(A136395(n), A356163(n+1))` -/
def P501141912487390301.Spec : Prop :=
  ∀ n, P501141912487390301.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P14644220493786499329

`and(A160769(n), A356163(n+1))`
-/

namespace A373374.P14644220493786499329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A160769 n) (A356163 (n + 1))

end

end A373374.P14644220493786499329

namespace A373374

/-- `and(A160769(n), A356163(n+1))` -/
def P14644220493786499329.Spec : Prop :=
  ∀ n, P14644220493786499329.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P13620409008882427064

`and(A160841(n), A356163(n+1))`
-/

namespace A373374.P13620409008882427064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A160841 n) (A356163 (n + 1))

end

end A373374.P13620409008882427064

namespace A373374

/-- `and(A160841(n), A356163(n+1))` -/
def P13620409008882427064.Spec : Prop :=
  ∀ n, P13620409008882427064.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P15586691391322247145

`and(A160863(n), A356163(n+1))`
-/

namespace A373374.P15586691391322247145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A160863 n) (A356163 (n + 1))

end

end A373374.P15586691391322247145

namespace A373374

/-- `and(A160863(n), A356163(n+1))` -/
def P15586691391322247145.Spec : Prop :=
  ∀ n, P15586691391322247145.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P4357603626493047685

`and(A165355(n), A356163(n+1))`
-/

namespace A373374.P4357603626493047685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A165355 n) (A356163 (n + 1))

end

end A373374.P4357603626493047685

namespace A373374

/-- `and(A165355(n), A356163(n+1))` -/
def P4357603626493047685.Spec : Prop :=
  ∀ n, P4357603626493047685.a n = A373374 (n + 1)

end A373374

/-! ## A373374.P14951025557399093411

`and(A166445(n), A356163(n+1))`
-/

namespace A373374.P14951025557399093411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A166445 n) (A356163 (n + 1))

end

end A373374.P14951025557399093411

namespace A373374

/-- `and(A166445(n), A356163(n+1))` -/
def P14951025557399093411.Spec : Prop :=
  ∀ n, P14951025557399093411.a n = A373374 (n + 1)

end A373374

/-!
# A373375: Numbers whose sum of prime factors (with repetition, A001414) and arithmetic derivative (A003415) are both even.

The programs for A373375, the canonical program `A373375.P9836898267973793501` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373375 has offset 1).

The definition of A373375 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373375.P9836898267973793501

`lt[0, A373374(1+n)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373375

/-- `lt[0, A373374(1+n)]+1` -/
def P9836898267973793501.Spec : Prop :=
  ∀ n, (P9836898267973793501.a n : ℤ) = A373375 (n + 1)

theorem P9836898267973793501.correct : P9836898267973793501.Spec := by
  intro n
  simp only [A373375, Nat.add_sub_cancel]

end A373375

/-! ## A373375.P6779385892172365814

`eq[1, A373374(n+1)]+1`
-/

namespace A373375.P6779385892172365814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373374 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373375.P6779385892172365814

namespace A373375

/-- `eq[1, A373374(n+1)]+1` -/
def P6779385892172365814.Spec : Prop :=
  ∀ n, (P6779385892172365814.a n : ℤ) = A373375 (n + 1)

end A373375

/-! ## A373375.P6706830522578832676

`lt[1, gcd(2, A373364(n+1))]+1`
-/

namespace A373375.P6706830522578832676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A373364 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A373375.P6706830522578832676

namespace A373375

/-- `lt[1, gcd(2, A373364(n+1))]+1` -/
def P6706830522578832676.Spec : Prop :=
  ∀ n, (P6706830522578832676.a n : ℤ) = A373375 (n + 1)

end A373375

/-! ## A373375.P2741368758776595890

`filter[A036349(1+n), A152822(#)]`
-/

namespace A373375.P2741368758776595890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036349 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A373375.P2741368758776595890

namespace A373375

/-- `filter[A036349(1+n), A152822(#)]` -/
def P2741368758776595890.Spec : Prop :=
  ∀ n, P2741368758776595890.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P9820972943124444197

`filter[A036349(n+1), A358680(#)]`
-/

namespace A373375.P9820972943124444197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036349 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358680 (f1 j).toNat = 1) n)

end

end A373375.P9820972943124444197

namespace A373375

/-- `filter[A036349(n+1), A358680(#)]` -/
def P9820972943124444197.Spec : Prop :=
  ∀ n, P9820972943124444197.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P1129462784962320811

`filter[A036349(n+1), A373374(#)]`
-/

namespace A373375.P1129462784962320811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036349 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P1129462784962320811

namespace A373375

/-- `filter[A036349(n+1), A373374(#)]` -/
def P1129462784962320811.Spec : Prop :=
  ∀ n, P1129462784962320811.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P2479881563425855999

`filter[A235992(n+2), A356163(#)]`
-/

namespace A373375.P2479881563425855999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235992 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356163 (f1 j).toNat = 1) n)

end

end A373375.P2479881563425855999

namespace A373375

/-- `filter[A235992(n+2), A356163(#)]` -/
def P2479881563425855999.Spec : Prop :=
  ∀ n, P2479881563425855999.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P15653516563528185728

`filter[A235992(n+2), A373374(#)]`
-/

namespace A373375.P15653516563528185728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235992 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P15653516563528185728

namespace A373375

/-- `filter[A235992(n+2), A373374(#)]` -/
def P15653516563528185728.Spec : Prop :=
  ∀ n, P15653516563528185728.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P10790567853822207522

`∩[A036349(n+1), A235992(n+1)]`
-/

namespace A373375.P10790567853822207522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235992 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373375.P10790567853822207522

namespace A373375

/-- `∩[A036349(n+1), A235992(n+1)]` -/
def P10790567853822207522.Spec : Prop :=
  ∀ n, (P10790567853822207522.a n : ℤ) = A373375 (n + 1)

end A373375

/-! ## A373375.P10166826671539974953

`filter[A018252(n+1), A373374(#)]`
-/

namespace A373375.P10166826671539974953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P10166826671539974953

namespace A373375

/-- `filter[A018252(n+1), A373374(#)]` -/
def P10166826671539974953.Spec : Prop :=
  ∀ n, P10166826671539974953.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P7954690103371953439

`filter[A141468(n+2), A373374(#)]`
-/

namespace A373375.P7954690103371953439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P7954690103371953439

namespace A373375

/-- `filter[A141468(n+2), A373374(#)]` -/
def P7954690103371953439.Spec : Prop :=
  ∀ n, P7954690103371953439.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P14912959173615533778

`filter[A222307(2*n+1), A373374(#)]`
-/

namespace A373375.P14912959173615533778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P14912959173615533778

namespace A373375

/-- `filter[A222307(2*n+1), A373374(#)]` -/
def P14912959173615533778.Spec : Prop :=
  ∀ n, P14912959173615533778.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P3858031926593457335

`filter[A174891(n+1), A373374(#)]`
-/

namespace A373375.P3858031926593457335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P3858031926593457335

namespace A373375

/-- `filter[A174891(n+1), A373374(#)]` -/
def P3858031926593457335.Spec : Prop :=
  ∀ n, P3858031926593457335.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P9030977890520762978

`filter[A347202(n+1), A373374(#)]`
-/

namespace A373375.P9030977890520762978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347202 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P9030977890520762978

namespace A373375

/-- `filter[A347202(n+1), A373374(#)]` -/
def P9030977890520762978.Spec : Prop :=
  ∀ n, P9030977890520762978.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P12738060406663871129

`filter[A134376(n+1), A373374(#)]`
-/

namespace A373375.P12738060406663871129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134376 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P12738060406663871129

namespace A373375

/-- `filter[A134376(n+1), A373374(#)]` -/
def P12738060406663871129.Spec : Prop :=
  ∀ n, P12738060406663871129.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P606759998633817135

`filter[A107750(n+1), A373374(#)]`
-/

namespace A373375.P606759998633817135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P606759998633817135

namespace A373375

/-- `filter[A107750(n+1), A373374(#)]` -/
def P606759998633817135.Spec : Prop :=
  ∀ n, P606759998633817135.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P15541955710697148977

`filter[A042965(n+2), A356163(#)]`
-/

namespace A373375.P15541955710697148977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356163 (f1 j).toNat = 1) n)

end

end A373375.P15541955710697148977

namespace A373375

/-- `filter[A042965(n+2), A356163(#)]` -/
def P15541955710697148977.Spec : Prop :=
  ∀ n, P15541955710697148977.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P14219795980309307479

`filter[A042965(n+2), A373374(#)]`
-/

namespace A373375.P14219795980309307479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P14219795980309307479

namespace A373375

/-- `filter[A042965(n+2), A373374(#)]` -/
def P14219795980309307479.Spec : Prop :=
  ∀ n, P14219795980309307479.a n = A373375 (n + 1)

end A373375

/-! ## A373375.P7085039669964497538

`∩[A036349(n+1), A042965(n+1)]`
-/

namespace A373375.P7085039669964497538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373375.P7085039669964497538

namespace A373375

/-- `∩[A036349(n+1), A042965(n+1)]` -/
def P7085039669964497538.Spec : Prop :=
  ∀ n, (P7085039669964497538.a n : ℤ) = A373375 (n + 1)

end A373375

/-! ## A373375.P16743660851823320981

`filter[A065090(n+1), A373374(#)]`
-/

namespace A373375.P16743660851823320981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373374 (f1 j).toNat = 1) n)

end

end A373375.P16743660851823320981

namespace A373375

/-- `filter[A065090(n+1), A373374(#)]` -/
def P16743660851823320981.Spec : Prop :=
  ∀ n, P16743660851823320981.a n = A373375 (n + 1)

end A373375

/-!
# A373376: Numbers k such that gcd(A001414(k), A003415(k)) is odd, where A001414 is the sum of prime factors with repetition, and A003415 is the arithmetic derivative.

The programs for A373376, the canonical program `A373376.P8516979292291650049` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373376 has offset 1).

The definition of A373376 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373376.P8516979292291650049

`eq[0, A373374(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373376

/-- `eq[0, A373374(n+1)]+1` -/
def P8516979292291650049.Spec : Prop :=
  ∀ n, (P8516979292291650049.a n : ℤ) = A373376 (n + 1)

theorem P8516979292291650049.correct : P8516979292291650049.Spec := by
  intro n
  simp only [A373376, Nat.add_sub_cancel]

end A373376

/-! ## A373376.P9333097412607239830

`eq[1, A373364(1+n)%2]+1`
-/

namespace A373376.P9333097412607239830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A373364 (1 + n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A373376.P9333097412607239830

namespace A373376

/-- `eq[1, A373364(1+n)%2]+1` -/
def P9333097412607239830.Spec : Prop :=
  ∀ n, (P9333097412607239830.a n : ℤ) = A373376 (n + 1)

end A373376

/-! ## A373376.P5362542389087847226

`eq[1, gcd(2, A373364(n+1))]+1`
-/

namespace A373376.P5362542389087847226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A373364 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A373376.P5362542389087847226

namespace A373376

/-- `eq[1, gcd(2, A373364(n+1))]+1` -/
def P5362542389087847226.Spec : Prop :=
  ∀ n, (P5362542389087847226.a n : ℤ) = A373376 (n + 1)

end A373376

/-! ## A373376.P14786744838675494959

`∪[A335657(1+n), A016825(n)]`
-/

namespace A373376.P14786744838675494959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335657 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373376.P14786744838675494959

namespace A373376

/-- `∪[A335657(1+n), A016825(n)]` -/
def P14786744838675494959.Spec : Prop :=
  ∀ n, (P14786744838675494959.a n : ℤ) = A373376 (n + 1)

end A373376

/-! ## A373376.P4818793907770306799

`∪[A036348(n+1), A235991(n+1)]`
-/

namespace A373376.P4818793907770306799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373376.P4818793907770306799

namespace A373376

/-- `∪[A036348(n+1), A235991(n+1)]` -/
def P4818793907770306799.Spec : Prop :=
  ∀ n, (P4818793907770306799.a n : ℤ) = A373376 (n + 1)

end A373376

/-! ## A373376.P5741705323630202846

`∪[A036350(n+1), A235991(n+1)]`
-/

namespace A373376.P5741705323630202846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036350 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235991 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373376.P5741705323630202846

namespace A373376

/-- `∪[A036350(n+1), A235991(n+1)]` -/
def P5741705323630202846.Spec : Prop :=
  ∀ n, (P5741705323630202846.a n : ℤ) = A373376 (n + 1)

end A373376

/-! ## A373376.P3736142213764817150

`∪[A036348(n+1), A359373(n+1)]`
-/

namespace A373376.P3736142213764817150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036348 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359373 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373376.P3736142213764817150

namespace A373376

/-- `∪[A036348(n+1), A359373(n+1)]` -/
def P3736142213764817150.Spec : Prop :=
  ∀ n, (P3736142213764817150.a n : ℤ) = A373376 (n + 1)

end A373376

/-! ## A373376.P10300216636560756453

`∪[A036350(n+1), A359373(n+1)]`
-/

namespace A373376.P10300216636560756453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036350 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359373 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373376.P10300216636560756453

namespace A373376

/-- `∪[A036350(n+1), A359373(n+1)]` -/
def P10300216636560756453.Spec : Prop :=
  ∀ n, (P10300216636560756453.a n : ℤ) = A373376 (n + 1)

end A373376

/-! ## A373376.P10908107900107374705

`∪[A235991(n+1), A335657(n+1)]`
-/

namespace A373376.P10908107900107374705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335657 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373376.P10908107900107374705

namespace A373376

/-- `∪[A235991(n+1), A335657(n+1)]` -/
def P10908107900107374705.Spec : Prop :=
  ∀ n, (P10908107900107374705.a n : ℤ) = A373376 (n + 1)

end A373376

/-! ## A373376.P5177787531262791907

`∪[A335657(n+1), A359373(n+1)]`
-/

namespace A373376.P5177787531262791907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335657 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359373 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A373376.P5177787531262791907

namespace A373376

/-- `∪[A335657(n+1), A359373(n+1)]` -/
def P5177787531262791907.Spec : Prop :=
  ∀ n, (P5177787531262791907.a n : ℤ) = A373376 (n + 1)

end A373376

/-! ## A373376.P7384343216168535950

`lt[A373374(A028310(n)), 1]`
-/

namespace A373376.P7384343216168535950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373374 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A373376.P7384343216168535950

namespace A373376

/-- `lt[A373374(A028310(n)), 1]` -/
def P7384343216168535950.Spec : Prop :=
  ∀ n, (P7384343216168535950.a n : ℤ) = A373376 (n + 1)

end A373376

/-!
# A373377: a(n) = gcd(A059975(n), A083345(n)), where A059975 is fully additive with a(p) = p-1, and A083345 is the numerator of the fully additive function with a(p) = 1/p.

The programs for A373377, the canonical program `A373377.P8579628552957542061` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373377 has offset 1).

The definition of A373377 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373377.P8579628552957542061

`gcd(A059975(n+1), A083345(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A373377

/-- `gcd(A059975(n+1), A083345(n+1))` -/
def P8579628552957542061.Spec : Prop :=
  ∀ n, (P8579628552957542061.a n : ℤ) = A373377 (n + 1)

theorem P8579628552957542061.correct : P8579628552957542061.Spec := by
  intro n
  simp only [A373377, Nat.add_sub_cancel]

end A373377

/-! ## A373377.P15043113733419953680

`gcd(∑{d}[n+1, #*A369455((n+1)/#)], A373378(n+1))`
-/

namespace A373377.P15043113733419953680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A369455 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat) (A373378 (n + 1))

end

end A373377.P15043113733419953680

namespace A373377

/-- `gcd(∑{d}[n+1, #*A369455((n+1)/#)], A373378(n+1))` -/
def P15043113733419953680.Spec : Prop :=
  ∀ n, (P15043113733419953680.a n : ℤ) = A373377 (n + 1)

end A373377

/-! ## A373377.P15462639257183194302

`gcd(A367098(A346401(n+3)), A373378(n+1))`
-/

namespace A373377.P15462639257183194302
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A367098 (A346401 (n + 3)).toNat) (A373378 (n + 1))

end

end A373377.P15462639257183194302

namespace A373377

/-- `gcd(A367098(A346401(n+3)), A373378(n+1))` -/
def P15462639257183194302.Spec : Prop :=
  ∀ n, (P15462639257183194302.a n : ℤ) = A373377 (n + 1)

end A373377

/-! ## A373377.P2454932726955214505

`gcd(A007590(A106684(n)), A083345(n+1))`
-/

namespace A373377.P2454932726955214505
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007590 (A106684 n).toNat) (A083345 (n + 1))

end

end A373377.P2454932726955214505

namespace A373377

/-- `gcd(A007590(A106684(n)), A083345(n+1))` -/
def P2454932726955214505.Spec : Prop :=
  ∀ n, (P2454932726955214505.a n : ℤ) = A373377 (n + 1)

end A373377

/-!
# A373378: a(n) = gcd(A003415(n), A059975(n)), where A003415 is the arithmetic derivative and A059975 is fully additive with a(p) = p-1.

The programs for A373378, the canonical program `A373378.P10527804260792404236` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373378 has offset 1).

The definition of A373378 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373378.P10527804260792404236

`gcd(A003415(n+1), A059975(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373378

/-- `gcd(A003415(n+1), A059975(n+1))` -/
def P10527804260792404236.Spec : Prop :=
  ∀ n, (P10527804260792404236.a n : ℤ) = A373378 (n + 1)

theorem P10527804260792404236.correct : P10527804260792404236.Spec := by
  intro n
  simp only [A373378, Nat.add_sub_cancel]

end A373378

/-! ## A373378.P5952080996609516966

`(A373145(n+1)^A213276(3*n+1))%6`
-/

namespace A373378.P5952080996609516966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A373145 (n + 1) : ℚ) ^ (A213276 (3 * n + 1) : ℤ))) 6

end

end A373378.P5952080996609516966

namespace A373378

/-- `(A373145(n+1)^A213276(3*n+1))%6` -/
def P5952080996609516966.Spec : Prop :=
  ∀ n, P5952080996609516966.a n = A373378 (n + 1)

end A373378

/-! ## A373378.P15476017163685523221

`A326622(n+1)^A160467(A013616(n))`
-/

namespace A373378.P15476017163685523221
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326622 (n + 1) : ℚ) ^ (A160467 (A013616 n).toNat : ℤ)

end

end A373378.P15476017163685523221

namespace A373378

/-- `A326622(n+1)^A160467(A013616(n))` -/
def P15476017163685523221.Spec : Prop :=
  ∀ n, P15476017163685523221.a n = (A373378 (n + 1) : ℚ)

end A373378

/-! ## A373378.P11301202189562087236

`A326622(n+1)^A144303(A144303(n))`
-/

namespace A373378.P11301202189562087236
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326622 (n + 1) : ℚ) ^ (A144303 (A144303 n).toNat : ℤ)

end

end A373378.P11301202189562087236

namespace A373378

/-- `A326622(n+1)^A144303(A144303(n))` -/
def P11301202189562087236.Spec : Prop :=
  ∀ n, P11301202189562087236.a n = (A373378 (n + 1) : ℚ)

end A373378

/-! ## A373378.P3222421149196248502

`A326622(n+1)^A242153(A104548(n))`
-/

namespace A373378.P3222421149196248502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326622 (n + 1) : ℚ) ^ (A242153 (A104548 n).toNat : ℤ)

end

end A373378.P3222421149196248502

namespace A373378

/-- `A326622(n+1)^A242153(A104548(n))` -/
def P3222421149196248502.Spec : Prop :=
  ∀ n, P3222421149196248502.a n = (A373378 (n + 1) : ℚ)

end A373378

/-!
# A373380: Lexicographically earliest infinite sequence such that a(i) = a(j) => A373145(i) = A373145(j), A373362(i) = A373362(j), and A373364(i) = A373364(j), for all i, j >= 1.

The programs for A373380, there is no canonical definition to state claims against.
-/

/-! ## A373380.P8272932511506538774

`A130571(A300245(n+1))%A331228(3*n+5)`
-/

namespace A373380.P8272932511506538774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130571 (A300245 (n + 1)).toNat) (A331228 (3 * n + 5))

end

end A373380.P8272932511506538774

/-! ## A373380.P17812939344555301180

`A300232(n+1)%A144136(A000040(n+1))`
-/

namespace A373380.P17812939344555301180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A300232 (n + 1)) (A144136 (A000040 (n + 1)).toNat)

end

end A373380.P17812939344555301180

/-!
# A373381: a(n) = gcd(bigomega(n), A056239(n)), where bigomega is number of prime factors with repetition, and A056239 is fully additive with a(p) = primepi(p).

The programs for A373381, the canonical program `A373381.P16516790107511111237` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373381 has offset 1).

The definition of A373381 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373381.P16516790107511111237

`gcd(A001222(n+1), A056239(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A373381

/-- `gcd(A001222(n+1), A056239(n+1))` -/
def P16516790107511111237.Spec : Prop :=
  ∀ n, (P16516790107511111237.a n : ℤ) = A373381 (n + 1)

theorem P16516790107511111237.correct : P16516790107511111237.Spec := by
  intro n
  simp only [A373381, Nat.add_sub_cancel]

end A373381

/-! ## A373381.P5331472507529050940

`gcd(∑{e}[1+n, #], A056239(n+1))`
-/

namespace A373381.P5331472507529050940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) (A056239 (n + 1))

end

end A373381.P5331472507529050940

namespace A373381

/-- `gcd(∑{e}[1+n, #], A056239(n+1))` -/
def P5331472507529050940.Spec : Prop :=
  ∀ n, (P5331472507529050940.a n : ℤ) = A373381 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5331472507529050940.correct : P5331472507529050940.Spec := by
  sequence_tactic Tactics.unfold_references [A373381] [A373381.P5331472507529050940.f1, A373381.P5331472507529050940.a, A373381.P16516790107511111237.a] [A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A056239, A056239.P13287054745083951466.a, A108951, A108951.P1294613322156543690.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a] {features := ["choose"]}

end A373381

/-! ## A373381.P2305952536632431778

`gcd(log2(∏{e}[n+1, 2^#]), A318994(n+1))`
-/

namespace A373381.P2305952536632431778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway (Real.logb 2 ((∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p : ℕ) : ℝ))) (A318994 (n + 1))

end

end A373381.P2305952536632431778

namespace A373381

/-- `gcd(log2(∏{e}[n+1, 2^#]), A318994(n+1))` -/
def P2305952536632431778.Spec : Prop :=
  ∀ n, (P2305952536632431778.a n : ℤ) = A373381 (n + 1)

end A373381

/-! ## A373381.P13702012823567513733

`gcd(n+1-A178503(n+1), val(∏{e}[n+1, 2^#], 2))`
-/

namespace A373381.P13702012823567513733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n + 1 : ℤ) - A178503 (n + 1)) (SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p) 2 : ℤ)

end

end A373381.P13702012823567513733

namespace A373381

/-- `gcd(n+1-A178503(n+1), val(∏{e}[n+1, 2^#], 2))` -/
def P13702012823567513733.Spec : Prop :=
  ∀ n, (P13702012823567513733.a n : ℤ) = A373381 (n + 1)

end A373381

/-! ## A373381.P3739731467092753066

`gcd(Δ[A022559(n)], A056239(n+1))`
-/

namespace A373381.P3739731467092753066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A056239 (n + 1))

end

end A373381.P3739731467092753066

namespace A373381

/-- `gcd(Δ[A022559(n)], A056239(n+1))` -/
def P3739731467092753066.Spec : Prop :=
  ∀ n, (P3739731467092753066.a n : ℤ) = A373381 (n + 1)

end A373381

/-! ## A373381.P14914786826214990030

`gcd(A318995(n+1), A343938(n+1))`
-/

namespace A373381.P14914786826214990030
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A318995 (n + 1)) (A343938 (n + 1))

end

end A373381.P14914786826214990030

namespace A373381

/-- `gcd(A318995(n+1), A343938(n+1))` -/
def P14914786826214990030.Spec : Prop :=
  ∀ n, (P14914786826214990030.a n : ℤ) = A373381 (n + 1)

end A373381

/-! ## A373381.P6502690101025914254

`gcd(val(A165827(n+1), 2), A318994(n+1))`
-/

namespace A373381.P6502690101025914254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.valuation (A165827 (n + 1)).toNat 2 : ℤ) (A318994 (n + 1))

end

end A373381.P6502690101025914254

namespace A373381

/-- `gcd(val(A165827(n+1), 2), A318994(n+1))` -/
def P6502690101025914254.Spec : Prop :=
  ∀ n, (P6502690101025914254.a n : ℤ) = A373381 (n + 1)

end A373381

/-! ## A373381.P10227019184043461062

`gcd(A263297(A046523(n+1)), A359362(n+1))`
-/

namespace A373381.P10227019184043461062
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A263297 (A046523 (n + 1)).toNat) (A359362 (n + 1))

end

end A373381.P10227019184043461062

namespace A373381

/-- `gcd(A263297(A046523(n+1)), A359362(n+1))` -/
def P10227019184043461062.Spec : Prop :=
  ∀ n, (P10227019184043461062.a n : ℤ) = A373381 (n + 1)

end A373381

/-! ## A373381.P6812654404414199596

`A366785(A358137(n+1))`
-/

namespace A373381.P6812654404414199596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366785 (A358137 (n + 1)).toNat

end

end A373381.P6812654404414199596

namespace A373381

/-- `A366785(A358137(n+1))` -/
def P6812654404414199596.Spec : Prop :=
  ∀ n, P6812654404414199596.a n = A373381 (n + 1)

end A373381

/-! ## A373381.P3599999206926876894

`A366785(A181821(n+1))`
-/

namespace A373381.P3599999206926876894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366785 (A181821 (n + 1)).toNat

end

end A373381.P3599999206926876894

namespace A373381

/-- `A366785(A181821(n+1))` -/
def P3599999206926876894.Spec : Prop :=
  ∀ n, P3599999206926876894.a n = A373381 (n + 1)

end A373381

/-!
# A373382: a(n) = gcd(A329697(n), A331410(n)), where A329697, A331410 give the number of iterations needed to reach a power of 2, when using the map n -> n-(n/p), or respectively, n -> n+(n/p), where p is the largest prime factor of n.

The programs for A373382, the canonical program `A373382.P993258168282922167` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373382 has offset 1).

The definition of A373382 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A329697, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A373382.P993258168282922167

`gcd(A329697(n+1), A331410(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A373382

/-- `gcd(A329697(n+1), A331410(n+1))` -/
def P993258168282922167.Spec : Prop :=
  ∀ n, (P993258168282922167.a n : ℤ) = A373382 (n + 1)

theorem P993258168282922167.correct : P993258168282922167.Spec := by
  intro n
  simp only [A373382, Nat.add_sub_cancel]

end A373382

/-! ## A373382.P13202539499936292559

`gcd(A329697(n+1), A334861(n+1))`
-/

namespace A373382.P13202539499936292559
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A329697 (n + 1)) (A334861 (n + 1))

end

end A373382.P13202539499936292559

namespace A373382

/-- `gcd(A329697(n+1), A334861(n+1))` -/
def P13202539499936292559.Spec : Prop :=
  ∀ n, (P13202539499936292559.a n : ℤ) = A373382 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13202539499936292559.correct : P13202539499936292559.Spec := by
  sequence_tactic Tactics.window7_closers_references [A373382] [A373382.P13202539499936292559.a, A373382.P993258168282922167.a] [A329697, A329697.P2581860713454041978.a, A331410, A331410.P1765792121065572382.a, A334861, A334861.P8338568547344458298.a, A087436, A087436.P13287701826401831056.a, A336466, A336466.P16200719452775638290.a, A336467, A336467.P6879531493608964417.a, A000265, A000265.P16482698636471710744.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A007814, A007814.P13537437864234730737.a, A206787, A206787.P5835391057460083436.a, A336651, A336651.P16001873672567347965.a, A001511, A001511.P17146462531039486101.a, A010684, A010684.P11440423886746696901.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A204455, A204455.P9449319865665436464.a]

end A373382

/-! ## A373382.P5419559170120870292

`gcd(A329697(n+1), A335877(n+1))`
-/

namespace A373382.P5419559170120870292
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A329697 (n + 1)) (A335877 (n + 1))

end

end A373382.P5419559170120870292

namespace A373382

/-- `gcd(A329697(n+1), A335877(n+1))` -/
def P5419559170120870292.Spec : Prop :=
  ∀ n, (P5419559170120870292.a n : ℤ) = A373382 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5419559170120870292.correct : P5419559170120870292.Spec := by
  sequence_tactic Tactics.window7_closers_references [A373382] [A373382.P5419559170120870292.a, A373382.P993258168282922167.a] [A329697, A329697.P2581860713454041978.a, A331410, A331410.P1765792121065572382.a, A335877, A335877.P9922726367996187859.a, A087436, A087436.P13287701826401831056.a, A336466, A336466.P16200719452775638290.a, A336467, A336467.P6879531493608964417.a, A000265, A000265.P16482698636471710744.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A003958, A003958.P196685604458257440.a, A007814, A007814.P13537437864234730737.a, A206787, A206787.P5835391057460083436.a, A336651, A336651.P16001873672567347965.a, A001511, A001511.P17146462531039486101.a, A010684, A010684.P11440423886746696901.a, A048250, A048250.P17960441032552816313.f1, A048250.P17960441032552816313.a, A125131, A125131.P14592714030717739392.f1, A125131.P14592714030717739392.a, A204455, A204455.P9449319865665436464.a]

end A373382

/-! ## A373382.P17868367069822390209

`gcd(A331410(n+1), A334861(n+1))`
-/

namespace A373382.P17868367069822390209
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A331410 (n + 1)) (A334861 (n + 1))

end

end A373382.P17868367069822390209

namespace A373382

/-- `gcd(A331410(n+1), A334861(n+1))` -/
def P17868367069822390209.Spec : Prop :=
  ∀ n, (P17868367069822390209.a n : ℤ) = A373382 (n + 1)

end A373382

/-! ## A373382.P15119770474456366079

`gcd(A331410(n+1), A335877(n+1))`
-/

namespace A373382.P15119770474456366079
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A331410 (n + 1)) (A335877 (n + 1))

end

end A373382.P15119770474456366079

namespace A373382

/-- `gcd(A331410(n+1), A335877(n+1))` -/
def P15119770474456366079.Spec : Prop :=
  ∀ n, (P15119770474456366079.a n : ℤ) = A373382 (n + 1)

end A373382

/-!
# A373383: a(n) = 1 if n and A059975(n) are both multiples of 3, otherwise 0, where A059975 is fully additive with a(p) = p-1.

The programs for A373383, the canonical program `A373383.P5258421882776306990` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373383 has offset 1).

The definition of A373383 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373383.P2735982981532407841

`A373493(6*(n+1))`
-/

namespace A373383.P2735982981532407841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373493 (6 * (n + 1))

end

end A373383.P2735982981532407841

namespace A373383

/-- `A373493(6*(n+1))` -/
def P2735982981532407841.Spec : Prop :=
  ∀ n, P2735982981532407841.a n = A373383 (n + 1)

end A373383

/-! ## A373383.P8013555089611116147

`Δ[fp[A373384(n+1)]]`
-/

namespace A373383.P8013555089611116147
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373384 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A373383.P8013555089611116147

namespace A373383

/-- `Δ[fp[A373384(n+1)]]` -/
def P8013555089611116147.Spec : Prop :=
  ∀ n, P8013555089611116147.a n = A373383 (n + 1)

end A373383

/-! ## A373383.P2239607448959132771

`char[A373384(1+n)-1]`
-/

namespace A373383.P2239607448959132771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373384 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A373383.P2239607448959132771

namespace A373383

/-- `char[A373384(1+n)-1]` -/
def P2239607448959132771.Spec : Prop :=
  ∀ n, (P2239607448959132771.a n : ℤ) = A373383 (n + 1)

end A373383

/-! ## A373383.P5258421882776306990

`A079978(A373368(n+1))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A373383

/-- `A079978(A373368(n+1))` -/
def P5258421882776306990.Spec : Prop :=
  ∀ n, P5258421882776306990.a n = A373383 (n + 1)

theorem P5258421882776306990.correct : P5258421882776306990.Spec := by
  intro n
  simp only [A373383, Nat.add_sub_cancel]

end A373383

/-! ## A373383.P12220132875543079137

`A152618(A373368(1+n))%3`
-/

namespace A373383.P12220132875543079137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A152618 (A373368 (1 + n)).toNat) 3

end

end A373383.P12220132875543079137

namespace A373383

/-- `A152618(A373368(1+n))%3` -/
def P12220132875543079137.Spec : Prop :=
  ∀ n, P12220132875543079137.a n = A373383 (n + 1)

end A373383

/-! ## A373383.P18301924752722111137

`A087436(gcd(n-2, A373368(n+1)))`
-/

namespace A373383.P18301924752722111137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087436 (Int.gcd ((n : ℤ) - 2) (A373368 (n + 1)))

end

end A373383.P18301924752722111137

namespace A373383

/-- `A087436(gcd(n-2, A373368(n+1)))` -/
def P18301924752722111137.Spec : Prop :=
  ∀ n, P18301924752722111137.a n = A373383 (n + 1)

end A373383

/-! ## A373383.P8011078663034203126

`A001221(gcd(A033428(n), A373368(n+1)))`
-/

namespace A373383.P8011078663034203126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.gcd (A033428 n) (A373368 (n + 1)))

end

end A373383.P8011078663034203126

namespace A373383

/-- `A001221(gcd(A033428(n), A373368(n+1)))` -/
def P8011078663034203126.Spec : Prop :=
  ∀ n, P8011078663034203126.a n = A373383 (n + 1)

end A373383

/-!
# A373384: Numbers k that are multiples of 3 and also A059975(k) is a multiple of 3, where A059975 is fully additive with a(p) = p-1.

The programs for A373384, the canonical program `A373384.P6850270848834805582` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373384 has offset 1).

The definition of A373384 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373384.P6850270848834805582

`filter[3*(n+1), A373383(#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373384

/-- `filter[3*(n+1), A373383(#)]` -/
def P6850270848834805582.Spec : Prop :=
  ∀ n, (P6850270848834805582.a n : ℤ) = A373384 (n + 1)

theorem P6850270848834805582.correct : P6850270848834805582.Spec := by
  intro n
  simp only [A373384, Nat.add_sub_cancel]

end A373384

/-! ## A373384.P2949595608219319768

`comp[A373383(n+1)+n]+1`
-/

namespace A373384.P2949595608219319768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373383 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A373384.P2949595608219319768

namespace A373384

/-- `comp[A373383(n+1)+n]+1` -/
def P2949595608219319768.Spec : Prop :=
  ∀ n, (P2949595608219319768.a n : ℤ) = A373384 (n + 1)

end A373384

/-! ## A373384.P16708309663591883540

`∩[A008585(n), A373385(n+1)]`
-/

namespace A373384.P16708309663591883540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373384.P16708309663591883540

namespace A373384

/-- `∩[A008585(n), A373385(n+1)]` -/
def P16708309663591883540.Spec : Prop :=
  ∀ n, (P16708309663591883540.a n : ℤ) = A373384 (n + 1)

end A373384

/-! ## A373384.P9120355075941254588

`∩[A020725(3*n+2), A373385(n+1)]`
-/

namespace A373384.P9120355075941254588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373385 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A373384.P9120355075941254588

namespace A373384

/-- `∩[A020725(3*n+2), A373385(n+1)]` -/
def P9120355075941254588.Spec : Prop :=
  ∀ n, (P9120355075941254588.a n : ℤ) = A373384 (n + 1)

end A373384

/-! ## A373384.P11810414381788361997

`record[filter[A293223(n+2), A373383(#)]]`
-/

namespace A373384.P11810414381788361997
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293223 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A373383 (f2 j).toNat = 1) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A373384.P11810414381788361997

namespace A373384

/-- `record[filter[A293223(n+2), A373383(#)]]` -/
def P11810414381788361997.Spec : Prop :=
  ∀ n, P11810414381788361997.a n = A373384 (n + 1)

end A373384

/-!
# A373385: Numbers k for which A059975(k) is a multiple of 3, where A059975 is fully additive with a(p) = p-1.

The programs for A373385, the canonical program `A373385.P14610005791458805217` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373385 has offset 1).

The definition of A373385 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5406 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373385.P14610005791458805217

`eq[3, gcd(3, A059975(n+1))]+1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A373385

/-- `eq[3, gcd(3, A059975(n+1))]+1` -/
def P14610005791458805217.Spec : Prop :=
  ∀ n, (P14610005791458805217.a n : ℤ) = A373385 (n + 1)

theorem P14610005791458805217.correct : P14610005791458805217.Spec := by
  intro n
  simp only [A373385, Nat.add_sub_cancel]

end A373385

/-! ## A373385.P15944985904375493473

`lt[A032659(2*(n+2)), A100449(A032661(n))]`
-/

namespace A373385.P15944985904375493473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032659 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100449 (A032661 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A373385.P15944985904375493473

namespace A373385

/-- `lt[A032659(2*(n+2)), A100449(A032661(n))]` -/
def P15944985904375493473.Spec : Prop :=
  ∀ n, (P15944985904375493473.a n : ℤ) = A373385 (n + 1)

end A373385

/-!
# A373390: a(n) = n for n <= 3; for n > 3, a(n) is the smallest unused positive number that is coprime to a(n-1) but has a common factor with at least one of a(1)...a(n-2).

The programs for A373390, there is no canonical definition to state claims against.
-/

/-! ## A373390.P4922017902351345997

`fo[A372072(n+1)-1]+1`
-/

namespace A373390.P4922017902351345997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372072 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A373390.P4922017902351345997

/-! ## A373390.P16767861740676551805

`A247942(n+1)%A002764(n)`
-/

namespace A373390.P16767861740676551805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A247942 (n + 1)) (A002764 n)

end

end A373390.P16767861740676551805

/-! ## A373390.P16835156148526957839

`and(A247942(n+1), A359082(n+1))`
-/

namespace A373390.P16835156148526957839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A247942 (n + 1)) (A359082 (n + 1))

end

end A373390.P16835156148526957839

/-! ## A373390.P5779261582956024229

`and(A117060(n+1), A247942(n+1))`
-/

namespace A373390.P5779261582956024229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A117060 (n + 1)) (A247942 (n + 1))

end

end A373390.P5779261582956024229

/-! ## A373390.P10152173974359153176

`and(A145038(n+1), A247942(n+1))`
-/

namespace A373390.P10152173974359153176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A145038 (n + 1)) (A247942 (n + 1))

end

end A373390.P10152173974359153176

/-!
# A373392: Inverse binomial transform of A135318.

The programs for A373392, the canonical program `A373392.P16339312651600203283` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373392 has offset 0).

The definition of A373392 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A373392.P16339312651600203283

`ogf((1+4x+5x^2+3x^3)/(1+4x+5x^2+2x^3-2x^4))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A373392

/-- `ogf((1+4x+5x^2+3x^3)/(1+4x+5x^2+2x^3-2x^4))` -/
def P16339312651600203283.Spec : Prop :=
  ∀ n, P16339312651600203283.a n = A373392 n

theorem P16339312651600203283.correct : P16339312651600203283.Spec := by
  intro n
  simp only [A373392]

end A373392

/-! ## A373392.P485007907375866571

`∑{#}[n, (-1)^(n-#)*C(n, #)*A135318(#)]`
-/

namespace A373392.P485007907375866571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A135318 k : ℚ)

end

end A373392.P485007907375866571

namespace A373392

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A135318(#)]` -/
def P485007907375866571.Spec : Prop :=
  ∀ n, P485007907375866571.a n = (A373392 n : ℚ)

end A373392

/-!
# A373395: Number of minimum connected dominating sets in the n-triangular graph.

The programs for A373395, there is no canonical definition to state claims against.
-/

/-! ## A373395.P241591373692857149

`(n+1)^(n-1)*gcd(n+2, ∏[n+3])`
-/

namespace A373395.P241591373692857149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (Nat.gcd (n + 2) (∏ j ∈ Finset.range (n + 1), f1 j) : ℚ)

end

end A373395.P241591373692857149

/-! ## A373395.P12199580993961378455

`(n+2)*gcd(n+1, a(n-1))^(n-1)` with `a(0)=1`
-/

namespace A373395.P12199580993961378455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n + 2 : ℚ) * (Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway (a (n - 1))) : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A373395.P12199580993961378455

/-! ## A373395.P4254234527299859090

`A143911(∑[2+n])`
-/

namespace A373395.P4254234527299859090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143911 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373395.P4254234527299859090

/-! ## A373395.P16838303597078811434

`A158497(∑[n+3])`
-/

namespace A373395.P16838303597078811434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158497 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373395.P16838303597078811434

/-! ## A373395.P2259667371428425363

`A055864(∑[1+a(n-1)])` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A373395.P2259667371428425363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n f1 =>
  1 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055864 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A373395.P2259667371428425363

/-! ## A373395.P11776490578866426974

`(A028310(n)+1)^(n-1)*(n+2)`
-/

namespace A373395.P11776490578866426974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028310 n + 1 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n + 2 : ℚ)

end

end A373395.P11776490578866426974

/-! ## A373395.P17758992567392521328

`A055860(n)+A000272(n+1)`
-/

namespace A373395.P17758992567392521328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055860 n + A000272 (n + 1)

end

end A373395.P17758992567392521328

/-! ## A373395.P3306567199899522921

`A000272(n+1)*A181440(n+2)`
-/

namespace A373395.P3306567199899522921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000272 (n + 1) * A181440 (n + 2)

end

end A373395.P3306567199899522921

/-! ## A373395.P17781321521119637024

`A000169(n+1)+A000272(n+1)-A000007(n)`
-/

namespace A373395.P17781321521119637024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000169 (n + 1) + (A000272 (n + 1) - A000007 n)

end

end A373395.P17781321521119637024

/-!
# A373397: Expansion of Sum_{k>=0} x^(6^k) / (1 - x^(6^k))^2.

The programs for A373397, the canonical program `A373397.P14400357127221746357` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A373397 has offset 1).

The definition of A373397 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A373397.P13072739938209116763

`(n+1)/6^val(n+1, 6)*(6^(val(n+1, 6)+1)-1)/5`
-/

namespace A373397.P13072739938209116763
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (6 ^ SequenceMachineLib.valuation (n + 1) 6 : ℚ) * (((6 ^ (SequenceMachineLib.valuation (n + 1) 6 + 1) : ℤ) - 1 : ℚ) / 5)

end

end A373397.P13072739938209116763

namespace A373397

/-- `(n+1)/6^val(n+1, 6)*(6^(val(n+1, 6)+1)-1)/5` -/
def P13072739938209116763.Spec : Prop :=
  ∀ n, P13072739938209116763.a n = (A373397 (n + 1) : ℚ)

end A373397

/-! ## A373397.P6425013174043727699

`A244414(n+1)*A339748(n+1)`
-/

namespace A373397.P6425013174043727699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244414 (n + 1) * A339748 (n + 1)

end

end A373397.P6425013174043727699

namespace A373397

/-- `A244414(n+1)*A339748(n+1)` -/
def P6425013174043727699.Spec : Prop :=
  ∀ n, P6425013174043727699.a n = A373397 (n + 1)

end A373397

/-! ## A373397.P5424941163036161653

`∑{d}[n+1, A000010(#)*A373216((n+1)/#)]`
-/

namespace A373397.P5424941163036161653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A373216 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A373397.P5424941163036161653

namespace A373397

/-- `∑{d}[n+1, A000010(#)*A373216((n+1)/#)]` -/
def P5424941163036161653.Spec : Prop :=
  ∀ n, P5424941163036161653.a n = A373397 (n + 1)

end A373397

/-! ## A373397.P14400357127221746357

`∑{d}[n+1, A372671(#)*A373156((n+1)/#)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A373397

/-- `∑{d}[n+1, A372671(#)*A373156((n+1)/#)]` -/
def P14400357127221746357.Spec : Prop :=
  ∀ n, P14400357127221746357.a n = A373397 (n + 1)

theorem P14400357127221746357.correct : P14400357127221746357.Spec := by
  intro n
  simp only [A373397, Nat.add_sub_cancel]

end A373397

/-! ## A373397.P1930984199651613137

`A030105(A030105(n+1))*A047253(6^val(n+1, 6))`
-/

namespace A373397.P1930984199651613137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030105 (A030105 (n + 1)).toNat * A047253 (6 ^ SequenceMachineLib.valuation (n + 1) 6)

end

end A373397.P1930984199651613137

namespace A373397

/-- `A030105(A030105(n+1))*A047253(6^val(n+1, 6))` -/
def P1930984199651613137.Spec : Prop :=
  ∀ n, P1930984199651613137.a n = A373397 (n + 1)

end A373397

/-! ## A373397.P17937149678203678226

`(A004275(3*n+4)-A244414(n+1))/5`
-/

namespace A373397.P17937149678203678226
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004275 (3 * n + 4) - A244414 (n + 1) : ℚ) / 5

end

end A373397.P17937149678203678226

namespace A373397

/-- `(A004275(3*n+4)-A244414(n+1))/5` -/
def P17937149678203678226.Spec : Prop :=
  ∀ n, P17937149678203678226.a n = (A373397 (n + 1) : ℚ)

end A373397

/-!
# A373398: Triangle read by rows: T(n, k) = number of k-element subobjects of an n-element set in the category of relations, n >= 0, 0 <= k <= n.

The programs for A373398, there is no canonical definition to state claims against.
-/

/-! ## A373398.P3311328785723124398

`or(A072127(2*n+1)!, A143395(n))`
-/

namespace A373398.P3311328785723124398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.factorial (A072127 (2 * n + 1)).toNat : ℤ) (A143395 n)

end

end A373398.P3311328785723124398

/-! ## A373398.P13935620755644272801

`A143395(n)^A016366(∑[comp[3*n]])²`
-/

namespace A373398.P13935620755644272801
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143395 n : ℚ) ^ (A016366 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℤ)

end

end A373398.P13935620755644272801

/-! ## A373398.P12673748655738294835

`A143395(n)^A122418(A144207(n))`
-/

namespace A373398.P12673748655738294835
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143395 n : ℚ) ^ (A122418 (A144207 n).toNat : ℤ)

end

end A373398.P12673748655738294835

/-! ## A373398.P3389172607550316534

`A143395(n)^A030567(A303535(n))`
-/

namespace A373398.P3389172607550316534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143395 n : ℚ) ^ (A030567 (A303535 n).toNat : ℤ)

end

end A373398.P3389172607550316534

/-! ## A373398.P15162397573564624407

`A143395(n)^A228488(A289546(n))`
-/

namespace A373398.P15162397573564624407
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143395 n : ℚ) ^ (A228488 (A289546 n).toNat : ℤ)

end

end A373398.P15162397573564624407

