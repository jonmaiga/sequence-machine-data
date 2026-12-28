import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C003
import Seq.B000.C008
import Seq.B000.C011
import Seq.B000.C014
import Seq.B000.C023
import Seq.B000.C027
import Seq.B000.C034
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C003
import Seq.B001.C010
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B003.C006
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.Opaque.C000
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.Generated.keepers_merged_references
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A403300: Number of unordered pairs of distinct subsets of a set of 3*n labeled elements, n each of weights -1, 0 and 1, having equal cardinalities and equal sums of weights.

The programs for A403300, there is no canonical definition to state claims against.
-/

/-! ## A403300.P5731104150214824896

`(A403301(n)-8^n)/2`
-/

namespace A403300.P5731104150214824896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A403301 n - (8 ^ n : ℤ) : ℚ) / 2

end

end A403300.P5731104150214824896

/-!
# A403301: Number of ordered pairs of subsets of a set of 3*n labeled elements, n each of weights -1, 0 and 1, having equal cardinalities and equal sums of weights.

The programs for A403301, there is no canonical definition to state claims against.
-/

/-! ## A403301.P796481314877980460

`8^n+2*A403300(n)`
-/

namespace A403301.P796481314877980460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ n : ℤ) + 2 * A403300 n

end

end A403301.P796481314877980460

/-!
# A403307: Number of mountain-valley assignments of the creases of a 2 X n map that fold flat.

The programs for A403307, there is no canonical definition to state claims against.
-/

/-! ## A403307.P13032636342056317386

`A244479(A274750(n+1))`
-/

namespace A403307.P13032636342056317386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244479 (A274750 (n + 1)).toNat

end

end A403307.P13032636342056317386

/-! ## A403307.P1639491437110155107

`A119918(A008060(n))`
-/

namespace A403307.P1639491437110155107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119918 (A008060 n).toNat

end

end A403307.P1639491437110155107

/-!
# A403315: Signed delta sequence for 2-close Gray codes whose initial runs of 2^k words are Gray cycles.

The programs for A403315, there is no canonical definition to state claims against.
-/

/-! ## A403315.P613663520011448957

`A076453(A134761(n+1))`
-/

namespace A403315.P613663520011448957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076453 (A134761 (n + 1)).toNat

end

end A403315.P613663520011448957

/-! ## A403315.P10926767756895644890

`A117164(A276391(n+1))`
-/

namespace A403315.P10926767756895644890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117164 (A276391 (n + 1)).toNat

end

end A403315.P10926767756895644890

/-! ## A403315.P13402966255971247062

`A368647(A038713(n+1))`
-/

namespace A403315.P13402966255971247062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368647 (A038713 (n + 1)).toNat

end

end A403315.P13402966255971247062

/-! ## A403315.P4941420453507137141

`A228101(A379007(n+1))`
-/

namespace A403315.P4941420453507137141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228101 (A379007 (n + 1)).toNat

end

end A403315.P4941420453507137141

/-!
# A403325: a(n) is the maximum determinant of an n X n Hessenberg-Toeplitz matrix using the integers 1 to n + 1.

The programs for A403325, there is no canonical definition to state claims against.
-/

/-! ## A403325.P6970911307429810618

`A092695((n+1)^(n+1)+2)`
-/

namespace A403325.P6970911307429810618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092695 ((n + 1) ^ (n + 1) + 2)

end

end A403325.P6970911307429810618

/-!
# A403329: a(n) is the minimum permanent of an n X n Hessenberg-Toeplitz matrix using the integers 1 to n + 1.

The programs for A403329, there is no canonical definition to state claims against.
-/

/-! ## A403329.P5283783554389230836

`4*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=1, a(2)=7, a(3)=24`
-/

namespace A403329.P5283783554389230836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 7, 24] fun n a =>
  4 * a (n - 1) - 2 * a (n - 2)

end

end A403329.P5283783554389230836

/-! ## A403329.P14253864721592272074

`ogf((1-3x+5x^2-2x^3)/(1-4x+2x^2))`
-/

namespace A403329.P14253864721592272074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 5, -2] [1, -4, 2] n

end

end A403329.P14253864721592272074

/-! ## A403329.P1205495470051794843

`A003480(A199969(n+1))`
-/

namespace A403329.P1205495470051794843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003480 (A199969 (n + 1)).toNat

end

end A403329.P1205495470051794843

/-! ## A403329.P13864576522830189773

`A159075(n)+A003480(n)`
-/

namespace A403329.P13864576522830189773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159075 n + A003480 n

end

end A403329.P13864576522830189773

/-! ## A403329.P16598578209474088165

`A003480(n)-A033683(n)`
-/

namespace A403329.P16598578209474088165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003480 n - A033683 n

end

end A403329.P16598578209474088165

/-!
# A403330: Number of compositions of 2n into parts with multiplicity 2.

The programs for A403330, there is no canonical definition to state claims against.
-/

/-! ## A403330.P17554430214970599209

`A400483(C(2*n+1, 2)+2)`
-/

namespace A403330.P17554430214970599209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400483 (Nat.choose (2 * n + 1) 2 + 2)

end

end A403330.P17554430214970599209

/-! ## A403330.P1421796057696909841

`A137925(A344571(n))`
-/

namespace A403330.P1421796057696909841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137925 (A344571 n).toNat

end

end A403330.P1421796057696909841

/-!
# A403331: Number of exchange structures of simple digraphs with n unlabeled nodes.

The programs for A403331, there is no canonical definition to state claims against.
-/

/-! ## A403331.P16523120343695610687

`A099478(n^n+3)`
-/

namespace A403331.P16523120343695610687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099478 (n ^ n + 3)

end

end A403331.P16523120343695610687

/-!
# A403333: Sum over all spanning trees of the n-ladder graph P_n X K_2 of the total number of edges of the n tree paths joining the two ends of each rung.

The programs for A403333, the canonical program `A403333.P14902491280000825208` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403333 has offset 1).

The definition of A403333 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403333.P14902491280000825208

`ogf((1+4x-x^2)/(1-8x+18x^2-8x^3+x^4))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403333

/-- `ogf((1+4x-x^2)/(1-8x+18x^2-8x^3+x^4))` -/
def P14902491280000825208.Spec : Prop :=
  ∀ n, P14902491280000825208.a n = A403333 (n + 1)

theorem P14902491280000825208.correct : P14902491280000825208.Spec := by
  intro n
  simp only [A403333, Nat.add_sub_cancel]

end A403333

/-! ## A403333.P633560120028404005

`8*a(n-1)-18*a(n-2)+8*a(n-3)-a(n-4)` with `a(0)=1, a(1)=12, a(2)=77, a(3)=408`
-/

namespace A403333.P633560120028404005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12, 77, 408] fun n a =>
  8 * a (n - 1) - 18 * a (n - 2) + 8 * a (n - 3) - a (n - 4)

end

end A403333.P633560120028404005

namespace A403333

/-- `8*a(n-1)-18*a(n-2)+8*a(n-3)-a(n-4)` -/
def P633560120028404005.Spec : Prop :=
  ∀ n, P633560120028404005.a n = A403333 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P633560120028404005.correct : P633560120028404005.Spec := by
  sequence_tactic Tactics.generating_function [A403333] [A403333.P633560120028404005.a, A403333.P14902491280000825208.a] [] {numerator := [1, 4, -1], denominator := [1, -8, 18, -8, 1], expansion := "canonical", seeds := 4, shifts := [1, 2, 3, 4], features := []}

end A403333

/-! ## A403333.P7329516364240995230

`((n+1)*A001075(n+2)-4*A001353(n+1))/3`
-/

namespace A403333.P7329516364240995230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A001075 (n + 2) - 4 * A001353 (n + 1) : ℚ) / 3

end

end A403333.P7329516364240995230

namespace A403333

/-- `((n+1)*A001075(n+2)-4*A001353(n+1))/3` -/
def P7329516364240995230.Spec : Prop :=
  ∀ n, P7329516364240995230.a n = (A403333 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7329516364240995230.correct : P7329516364240995230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A403333] [A403333.P7329516364240995230.a, A403333.P14902491280000825208.a] [A001075, A001075.P11337327749206570882.a, A001353, A001353.P13512861713370832559.a]

end A403333

/-! ## A403333.P7542102924970244823

`((n+1)*(2*A001353(n+2)-A001353(n+1))-4*A001353(n+1))/3`
-/

namespace A403333.P7542102924970244823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (2 * A001353 (n + 2) - A001353 (n + 1)) - 4 * A001353 (n + 1) : ℚ) / 3

end

end A403333.P7542102924970244823

namespace A403333

/-- `((n+1)*(2*A001353(n+2)-A001353(n+1))-4*A001353(n+1))/3` -/
def P7542102924970244823.Spec : Prop :=
  ∀ n, P7542102924970244823.a n = (A403333 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7542102924970244823.correct : P7542102924970244823.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A403333] [A403333.P7542102924970244823.a, A403333.P14902491280000825208.a] [A001353, A001353.P13512861713370832559.a]

end A403333

/-! ## A403333.P5616815951312414370

`A317451(n+1)-A001353(n+1)`
-/

namespace A403333.P5616815951312414370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317451 (n + 1) - A001353 (n + 1)

end

end A403333.P5616815951312414370

namespace A403333

/-- `A317451(n+1)-A001353(n+1)` -/
def P5616815951312414370.Spec : Prop :=
  ∀ n, P5616815951312414370.a n = A403333 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5616815951312414370.correct : P5616815951312414370.Spec := by
  sequence_tactic Tactics.common_recurrence [A403333] [A403333.P5616815951312414370.a, A403333.P14902491280000825208.a] [A001353, A001353.P13512861713370832559.a, A317451, A317451.P2996331735550068026.a] {expansion := "canonical", numerator := [1, 4, -1], denominator := [1, -8, 18, -8, 1], common := [1, -8, 18, -8, 1], part := [1, -8, 18, -8, 1], cofactor := [1], base := 4, partial_sum := 0, terms := [[[0, 0], [1, -4, 1], [1, -4, 1], 1, 0, [2, 1, 2]], [[0, 0, 0, 0], [1, -8, 18, -8, 1], [1], 1, 0, [4, 1, 2, 3, 4]]]}

end A403333

/-!
# A403336: Primes p >= 5, p != 7, for which the iteration of K_6(u) = (u^3 - 43*u)/42 on GF(p) collapses every element into {-1, 0, 1}.

The programs for A403336, there is no canonical definition to state claims against.
-/

/-! ## A403336.P1895642318558928102

`∩[A078129(n+1), A155030(n+1)]`
-/

namespace A403336.P1895642318558928102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078129 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155030 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403336.P1895642318558928102

/-! ## A403336.P9717270656444689429

`∩[A095392(n+1), A155030(n+1)]`
-/

namespace A403336.P9717270656444689429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095392 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155030 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403336.P9717270656444689429

/-! ## A403336.P3779149302847989039

`∩[A155030(n+1), A247424(n+1)]`
-/

namespace A403336.P3779149302847989039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155030 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247424 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403336.P3779149302847989039

/-!
# A403339: Least positive integer k such that its product with the n-th practical number is no longer practical.

The programs for A403339, there is no canonical definition to state claims against.
-/

/-! ## A403339.P3923531571681454665

`A066168(A005153(n+1))`
-/

namespace A403339.P3923531571681454665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066168 (A005153 (n + 1)).toNat

end

end A403339.P3923531571681454665

/-!
# A403344: Sum over necklaces with 2n red and 2n blue beads and exactly one fair diameter of the number of unordered pairs of distinct adjacent bead swaps that each create a second fair diameter when performed alone.

The programs for A403344, the canonical program `A403344.P16540024254695229494` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403344 has offset 1).

The definition of A403344 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403344.P16540024254695229494

`(5*(n+1)-4)*A000108(n)²`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A403344

/-- `(5*(n+1)-4)*A000108(n)²` -/
def P16540024254695229494.Spec : Prop :=
  ∀ n, P16540024254695229494.a n = A403344 (n + 1)

theorem P16540024254695229494.correct : P16540024254695229494.Spec := by
  intro n
  simp only [A403344, Nat.add_sub_cancel]

end A403344

/-! ## A403344.P1011373602437085048

`(5*(n+1)-4)*C(2*(n+1)-2, n)²/(n+1)²`
-/

namespace A403344.P1011373602437085048
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((5 * (n + 1) : ℤ) - 4) * (Nat.choose ((2 * (n + 1) : ℤ) - 2).toNat n ^ 2 : ℤ) : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A403344.P1011373602437085048

namespace A403344

/-- `(5*(n+1)-4)*C(2*(n+1)-2, n)²/(n+1)²` -/
def P1011373602437085048.Spec : Prop :=
  ∀ n, P1011373602437085048.a n = (A403344 (n + 1) : ℚ)

end A403344

/-! ## A403344.P13309013428685529912

`A000108(n)*A051945(n)`
-/

namespace A403344.P13309013428685529912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * A051945 n

end

end A403344.P13309013428685529912

namespace A403344

/-- `A000108(n)*A051945(n)` -/
def P13309013428685529912.Spec : Prop :=
  ∀ n, P13309013428685529912.a n = A403344 (n + 1)

end A403344

/-! ## A403344.P12523139368096202275

`A000108(n)²*A016861(n)`
-/

namespace A403344.P12523139368096202275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n ^ 2 * A016861 n

end

end A403344.P12523139368096202275

namespace A403344

/-- `A000108(n)²*A016861(n)` -/
def P12523139368096202275.Spec : Prop :=
  ∀ n, P12523139368096202275.a n = A403344 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12523139368096202275.correct : P12523139368096202275.Spec := by
  sequence_tactic Tactics.unfold_references [A403344] [A403344.P12523139368096202275.a, A403344.P16540024254695229494.a] [A000108, A000108.P17551949696095299361.a, A016861, A016861.P12760207785627616280.a] {features := []}

end A403344

/-! ## A403344.P12311204678792327857

`(A051944(n)+A001791(n))*A000108(n)`
-/

namespace A403344.P12311204678792327857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A051944 n + A001791 n) * A000108 n

end

end A403344.P12311204678792327857

namespace A403344

/-- `(A051944(n)+A001791(n))*A000108(n)` -/
def P12311204678792327857.Spec : Prop :=
  ∀ n, P12311204678792327857.a n = A403344 (n + 1)

end A403344

/-! ## A403344.P13975215029130866884

`(A050476(n)-A001791(n))*A000108(n)`
-/

namespace A403344.P13975215029130866884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A050476 n - A001791 n) * A000108 n

end

end A403344.P13975215029130866884

namespace A403344

/-- `(A050476(n)-A001791(n))*A000108(n)` -/
def P13975215029130866884.Spec : Prop :=
  ∀ n, P13975215029130866884.a n = A403344 (n + 1)

end A403344

/-! ## A403344.P5863290862756161955

`(A053368(n)-A000108(n))*A000108(n)`
-/

namespace A403344.P5863290862756161955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A053368 n - A000108 n) * A000108 n

end

end A403344.P5863290862756161955

namespace A403344

/-- `(A053368(n)-A000108(n))*A000108(n)` -/
def P5863290862756161955.Spec : Prop :=
  ∀ n, P5863290862756161955.a n = A403344 (n + 1)

end A403344

/-! ## A403344.P15067043943225560670

`(A000984(n)-A001791(n))*A051945(n)`
-/

namespace A403344.P15067043943225560670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000984 n - A001791 n) * A051945 n

end

end A403344.P15067043943225560670

namespace A403344

/-- `(A000984(n)-A001791(n))*A051945(n)` -/
def P15067043943225560670.Spec : Prop :=
  ∀ n, P15067043943225560670.a n = A403344 (n + 1)

end A403344

/-! ## A403344.P13575333116211846639

`A051945(n)²/A016861(n)`
-/

namespace A403344.P13575333116211846639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051945 n ^ 2 : ℚ) / (A016861 n : ℚ)

end

end A403344.P13575333116211846639

namespace A403344

/-- `A051945(n)²/A016861(n)` -/
def P13575333116211846639.Spec : Prop :=
  ∀ n, P13575333116211846639.a n = (A403344 (n + 1) : ℚ)

end A403344

/-!
# A403348: Triangle read by rows: T(n,k) = [x^n*y^k] x*y*c(x)*c(x*y*c(x)), 1 <= k <= n, where c(x) is the g.f. of the Catalan numbers A000108.

The programs for A403348, the canonical program `A403348.P16365131822947571013` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403348 has offset 1).

The definition of A403348 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A106566, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A403348.P16365131822947571013

`A106566(C(row(n)+2, 2)+col(n)+1)*A000108(col(n))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A403348

/-- `A106566(C(row(n)+2, 2)+col(n)+1)*A000108(col(n))` -/
def P16365131822947571013.Spec : Prop :=
  ∀ n, P16365131822947571013.a n = A403348 (n + 1)

theorem P16365131822947571013.correct : P16365131822947571013.Spec := by
  intro n
  simp only [A403348, Nat.add_sub_cancel]

end A403348

/-!
# A403388: Intersection of A080259 and A364702.

The programs for A403388, there is no canonical definition to state claims against.
-/

/-! ## A403388.P538502621180955949

`∩[A361098(n+1), A386294(n+1)]`
-/

namespace A403388.P538502621180955949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386294 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403388.P538502621180955949

/-! ## A403388.P6267827338928430264

`∩[A364702(n+1), A386294(n+1)]`
-/

namespace A403388.P6267827338928430264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364702 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386294 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403388.P6267827338928430264

/-! ## A403388.P17419830731141820955

`∩[A364702(n+1), A368089(n+1)]`
-/

namespace A403388.P17419830731141820955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364702 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368089 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403388.P17419830731141820955

/-! ## A403388.P15023678958124381087

`∩[A080259(n+1), A364702(n+1)]`
-/

namespace A403388.P15023678958124381087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080259 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364702 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403388.P15023678958124381087

/-!
# A403395: Number of sets of vertex-disjoint subgraphs of K_n, where each subgraph is connected and has one, two or three edges.

The programs for A403395, there is no canonical definition to state claims against.
-/

/-! ## A403395.P14815917375652653218

`A163823(A148360(n))`
-/

namespace A403395.P14815917375652653218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163823 (A148360 n).toNat

end

end A403395.P14815917375652653218

