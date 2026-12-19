import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C003
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B006.C000
import Seq.B007.C001
import Seq.Opaque.C000
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A198800: Number of closed paths of length n whose steps are 20th roots of unity, U_20(n).

The programs for A198800, there is no canonical definition to state claims against.
-/

/-! ## A198800.P2682860521234377714

`C(A251179(n), (6*and(1, n))!)`
-/

namespace A198800.P2682860521234377714
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A251179 n).toNat (Nat.factorial (6 * Nat.land 1 n))

end

end A198800.P2682860521234377714

/-!
# A198802: Number of closed paths of length n whose steps are 18th roots of unity, U_18(n).

The programs for A198802, there is no canonical definition to state claims against.
-/

/-! ## A198802.P9091961014728853681

`(1-n)²*A134571((n+1)²)`
-/

namespace A198802.P9091961014728853681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2 * A134571 ((n + 1) ^ 2)

end

end A198802.P9091961014728853681

/-!
# A198803: Number of closed paths of length 17n whose steps are 17th roots of unity.

The programs for A198803, there is no canonical definition to state claims against.
-/

/-! ## A198803.P3916938152956257999

`(17*n)!/n!^17`
-/

namespace A198803.P3916938152956257999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (17 * n) : ℚ) / (Nat.factorial n ^ 17 : ℚ)

end

end A198803.P3916938152956257999

/-!
# A198804: Number of closed paths of length n whose steps are 16th roots of unity, U_16(n).

The programs for A198804, there is no canonical definition to state claims against.
-/

/-! ## A198804.P12277812312180152608

`(6+a(n-1))!` with `a(0)=1, a(1)=0, a(2)=16, a(3)=0`
-/

namespace A198804.P12277812312180152608
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 16, 0] fun n a =>
  Nat.factorial (6 + a (n - 1))

end

end A198804.P12277812312180152608

/-!
# A198805: Number of closed paths of length n whose steps are 15th roots of unity, U_15(n).

The programs for A198805, there is no canonical definition to state claims against.
-/

/-! ## A198805.P873385449546541748

`A007431(A015163(n))`
-/

namespace A198805.P873385449546541748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007431 (A015163 n).toNat

end

end A198805.P873385449546541748

/-! ## A198805.P16313517467672928445

`A299195(lt[A299195(n+4), 1])`
-/

namespace A198805.P16313517467672928445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299195 (n + 4)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299195 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A198805.P16313517467672928445

/-!
# A198806: Number of closed paths of length n whose steps are 14th roots of unity, U_14(n).

The programs for A198806, there is no canonical definition to state claims against.
-/

/-! ## A198806.P4836579016944204064

`A352366(A271842(n+2))`
-/

namespace A198806.P4836579016944204064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352366 (A271842 (n + 2)).toNat

end

end A198806.P4836579016944204064

/-!
# A198807: Number of closed paths of length 13n whose steps are 13th roots of unity.

The programs for A198807, there is no canonical definition to state claims against.
-/

/-! ## A198807.P594757393125027943

`(13*n)!/n!^13`
-/

namespace A198807.P594757393125027943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (13 * n) : ℚ) / (Nat.factorial n ^ 13 : ℚ)

end

end A198807.P594757393125027943

/-!
# A198808: Number of closed paths of length n whose steps are 12th roots of unity, U_12(n).

The programs for A198808, there is no canonical definition to state claims against.
-/

/-! ## A198808.P12614753498751991280

`A182126(or(n, a(n-1))²)` with `a(0)=1, a(1)=0`
-/

namespace A198808.P12614753498751991280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A182126 (Int.lor (n : ℤ) (a (n - 1)) ^ 2).toNat

end

end A198808.P12614753498751991280

/-!
# A198809: Number of closed paths of length 11n whose steps are 11th roots of unity.

The programs for A198809, there is no canonical definition to state claims against.
-/

/-! ## A198809.P14103397073378310604

`A141906(n+66)`
-/

namespace A198809.P14103397073378310604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141906 (n + 66)

end

end A198809.P14103397073378310604

/-! ## A198809.P12438592906138326791

`(11*n)!/n!^11`
-/

namespace A198809.P12438592906138326791
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (11 * n) : ℚ) / (Nat.factorial n ^ 11 : ℚ)

end

end A198809.P12438592906138326791

/-!
# A198810: Number of closed paths of length n whose steps are 9th roots of unity, U_9(n).

The programs for A198810, there is no canonical definition to state claims against.
-/

/-! ## A198810.P4494238018037556455

`A025856(n)*A214361(A226877(n))`
-/

namespace A198810.P4494238018037556455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025856 n * A214361 (A226877 n).toNat

end

end A198810.P4494238018037556455

/-! ## A198810.P5071164373449282294

`A025192(n)*A322076(A134041(n))`
-/

namespace A198810.P5071164373449282294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n * A322076 (A134041 n).toNat

end

end A198810.P5071164373449282294

/-! ## A198810.P11360602738396288190

`A079978(n)*A214361(A226877(n))`
-/

namespace A198810.P11360602738396288190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 n * A214361 (A226877 n).toNat

end

end A198810.P11360602738396288190

/-!
# A198831: Successive records in maximal positive distance d = x^3 - y^2.

The programs for A198831, there is no canonical definition to state claims against.
-/

/-! ## A198831.P8552495287409169506

`record[n^3-floor(sqrt(n^3))²]`
-/

namespace A198831.P8552495287409169506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) - (Nat.sqrt (n ^ 3) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198831.P8552495287409169506

/-! ## A198831.P4207999489533102960

`sqrt(record[A077116(n)²])`
-/

namespace A198831.P4207999489533102960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077116 n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℝ)

end

end A198831.P4207999489533102960

/-! ## A198831.P7286163466816545295

`record[A077116(n+3)]%C(n+9, 9)`
-/

namespace A198831.P7286163466816545295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077116 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (Nat.choose (n + 9) 9 : ℤ)

end

end A198831.P7286163466816545295

/-! ## A198831.P1694476302047277285

`A077116(A198832(n+1))`
-/

namespace A198831.P1694476302047277285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077116 (A198832 (n + 1)).toNat

end

end A198831.P1694476302047277285

/-!
# A198833: The number of inequivalent ways to color the vertices of a regular octahedron using at most n colors.

The programs for A198833, the canonical program `A198833.P8275915602463433651` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198833 has offset 1).

The definition of A198833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A198833.P10004915067095440773

`ogf((1+3x+7x^2+3x^3+x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A198833.P10004915067095440773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 7, 3, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A198833.P10004915067095440773

namespace A198833

/-- `ogf((1+3x+7x^2+3x^3+x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P10004915067095440773.Spec : Prop :=
  ∀ n, P10004915067095440773.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P9557934465192563616

`(n+1)*(n+2)*((n+1)²+n+1+2)*((n+1)²+n+1+4)/48`
-/

namespace A198833.P9557934465192563616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) * ((n + 1) ^ 2 + (n + 1) + 2) * ((n + 1) ^ 2 + (n + 1) + 4) : ℚ) / 48

end

end A198833.P9557934465192563616

namespace A198833

/-- `(n+1)*(n+2)*((n+1)²+n+1+2)*((n+1)²+n+1+4)/48` -/
def P9557934465192563616.Spec : Prop :=
  ∀ n, P9557934465192563616.a n = (A198833 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9557934465192563616.correct : P9557934465192563616.Spec := by
  intro n
  simp only [A198833, Nat.add_sub_cancel, A198833.P9557934465192563616.a, A198833.P8275915602463433651.a, A047780, A047780.P242356902050001316.a, A093566, A093566.P17843622386652552832.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A198833

/-! ## A198833.P17882181984352545578

`A093566(n+2)+A337898(n+1)`
-/

namespace A198833.P17882181984352545578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093566 (n + 2) + A337898 (n + 1)

end

end A198833.P17882181984352545578

namespace A198833

/-- `A093566(n+2)+A337898(n+1)` -/
def P17882181984352545578.Spec : Prop :=
  ∀ n, P17882181984352545578.a n = A198833 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17882181984352545578.correct : P17882181984352545578.Spec := by
  intro n
  simp only [A198833, Nat.add_sub_cancel, A198833.P17882181984352545578.a, A198833.P8275915602463433651.a, A047780, A047780.P242356902050001316.a, A093566, A093566.P17843622386652552832.a, A337898, A337898.P7349803077682463069.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A198833

/-! ## A198833.P8275915602463433651

`A047780(n+1)-A093566(n+2)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A198833

/-- `A047780(n+1)-A093566(n+2)` -/
def P8275915602463433651.Spec : Prop :=
  ∀ n, P8275915602463433651.a n = A198833 (n + 1)

theorem P8275915602463433651.correct : P8275915602463433651.Spec := by
  intro n
  simp only [A198833, Nat.add_sub_cancel]

end A198833

/-! ## A198833.P8174462054740855151

`∑{#}[A000217(n+1)-1, A000217(#+1)]`
-/

namespace A198833.P8174462054740855151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A000217 (k + 1)

end

end A198833.P8174462054740855151

namespace A198833

/-- `∑{#}[A000217(n+1)-1, A000217(#+1)]` -/
def P8174462054740855151.Spec : Prop :=
  ∀ n, P8174462054740855151.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P15027217711131655578

`C(∑[n+1]+2, 3)`
-/

namespace A198833.P15027217711131655578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j + 2) 3

end

end A198833.P15027217711131655578

namespace A198833

/-- `C(∑[n+1]+2, 3)` -/
def P15027217711131655578.Spec : Prop :=
  ∀ n, (P15027217711131655578.a n : ℤ) = A198833 (n + 1)

end A198833

/-! ## A198833.P13159968266622648279

`∑[A260513(n+1)]`
-/

namespace A198833.P13159968266622648279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198833.P13159968266622648279

namespace A198833

/-- `∑[A260513(n+1)]` -/
def P13159968266622648279.Spec : Prop :=
  ∀ n, P13159968266622648279.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P8929373997039408885

`A063842(n)-a(n-1)` with `a(0)=1`
-/

namespace A198833.P8929373997039408885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A063842 n - a (n - 1)

end

end A198833.P8929373997039408885

namespace A198833

/-- `A063842(n)-a(n-1)` -/
def P8929373997039408885.Spec : Prop :=
  ∀ n, P8929373997039408885.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P10293167541340412824

`A054563(n)+A006542(n+4)`
-/

namespace A198833.P10293167541340412824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054563 n + A006542 (n + 4)

end

end A198833.P10293167541340412824

namespace A198833

/-- `A054563(n)+A006542(n+4)` -/
def P10293167541340412824.Spec : Prop :=
  ∀ n, P10293167541340412824.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P11889052293581243927

`∑[∑[A003215(n)+∑[A063522(n)]]]`
-/

namespace A198833.P11889052293581243927
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063522 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 n + ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198833.P11889052293581243927

namespace A198833

/-- `∑[∑[A003215(n)+∑[A063522(n)]]]` -/
def P11889052293581243927.Spec : Prop :=
  ∀ n, P11889052293581243927.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P14514094778309357359

`A240440(n+1)+A006323(n+1)`
-/

namespace A198833.P14514094778309357359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240440 (n + 1) + A006323 (n + 1)

end

end A198833.P14514094778309357359

namespace A198833

/-- `A240440(n+1)+A006323(n+1)` -/
def P14514094778309357359.Spec : Prop :=
  ∀ n, P14514094778309357359.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P8554436074666118786

`∑[A060446(n+1)+∑[A002817(n)]]`
-/

namespace A198833.P8554436074666118786
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002817 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060446 (n + 1) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198833.P8554436074666118786

namespace A198833

/-- `∑[A060446(n+1)+∑[A002817(n)]]` -/
def P8554436074666118786.Spec : Prop :=
  ∀ n, P8554436074666118786.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P3454832632126098485

`A282816(n+2)-A093566(n+3)`
-/

namespace A198833.P3454832632126098485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282816 (n + 2) - A093566 (n + 3)

end

end A198833.P3454832632126098485

namespace A198833

/-- `A282816(n+2)-A093566(n+3)` -/
def P3454832632126098485.Spec : Prop :=
  ∀ n, P3454832632126098485.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P7126401994661692448

`record[C(A000217(A025581(n)+1)+2, 3)]`
-/

namespace A198833.P7126401994661692448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000217 (A025581 n + 1).toNat + 2).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198833.P7126401994661692448

namespace A198833

/-- `record[C(A000217(A025581(n)+1)+2, 3)]` -/
def P7126401994661692448.Spec : Prop :=
  ∀ n, (P7126401994661692448.a n : ℤ) = A198833 (n + 1)

end A198833

/-! ## A198833.P18305951883890954718

`A000292(∑[n+1])`
-/

namespace A198833.P18305951883890954718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A198833.P18305951883890954718

namespace A198833

/-- `A000292(∑[n+1])` -/
def P18305951883890954718.Spec : Prop :=
  ∀ n, P18305951883890954718.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P16902886594436545990

`sqrt(A001249(∑[n]+n))`
-/

namespace A198833.P16902886594436545990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001249 (∑ j ∈ Finset.range (n + 1), f1 j + n) : ℝ)

end

end A198833.P16902886594436545990

namespace A198833

/-- `sqrt(A001249(∑[n]+n))` -/
def P16902886594436545990.Spec : Prop :=
  ∀ n, P16902886594436545990.a n = (A198833 (n + 1) : ℝ)

end A198833

/-! ## A198833.P6203907496883468513

`∑{d}[A000217(n+1), A117108(#)]`
-/

namespace A198833.P6203907496883468513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A117108 d

end

end A198833.P6203907496883468513

namespace A198833

/-- `∑{d}[A000217(n+1), A117108(#)]` -/
def P6203907496883468513.Spec : Prop :=
  ∀ n, P6203907496883468513.a n = A198833 (n + 1)

end A198833

/-! ## A198833.P12929730485158634863

`record[gcd(A000292(n+1), A051933(n))]`
-/

namespace A198833.P12929730485158634863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000292 (n + 1)) (A051933 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198833.P12929730485158634863

namespace A198833

/-- `record[gcd(A000292(n+1), A051933(n))]` -/
def P12929730485158634863.Spec : Prop :=
  ∀ n, (P12929730485158634863.a n : ℤ) = A198833 (n + 1)

end A198833

/-! ## A198833.P10397820122464120333

`A004006(A000124(n+1))-A000124(n+1)`
-/

namespace A198833.P10397820122464120333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004006 (A000124 (n + 1)).toNat - A000124 (n + 1)

end

end A198833.P10397820122464120333

namespace A198833

/-- `A004006(A000124(n+1))-A000124(n+1)` -/
def P10397820122464120333.Spec : Prop :=
  ∀ n, P10397820122464120333.a n = A198833 (n + 1)

end A198833

/-!
# A198834: Number of sequences of n coin flips that win on the last flip, if the sequence of flips ends with (0,1,1) or (1,1,1).

The programs for A198834, the canonical program `A198834.P293684814417992349` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198834 has offset 1).

The definition of A198834 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A198834.P1759548205613845479

`ogf(2x^2/(1-x-x^2))`
-/

namespace A198834.P1759548205613845479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2] [1, -1, -1] n

end

end A198834.P1759548205613845479

namespace A198834

/-- `ogf(2x^2/(1-x-x^2))` -/
def P1759548205613845479.Spec : Prop :=
  ∀ n, P1759548205613845479.a n = A198834 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1759548205613845479.correct : P1759548205613845479.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198834, Nat.add_sub_cancel, A198834.P1759548205613845479.a, A198834.P293684814417992349.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198834

/-! ## A198834.P293684814417992349

`a(n-1)+a(n-2)` with `a(0)=0, a(1)=0, a(2)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198834

/-- `a(n-1)+a(n-2)` -/
def P293684814417992349.Spec : Prop :=
  ∀ n, (P293684814417992349.a n : ℤ) = A198834 (n + 1)

theorem P293684814417992349.correct : P293684814417992349.Spec := by
  intro n
  simp only [A198834, Nat.add_sub_cancel]

end A198834

/-! ## A198834.P3789339357174727321

`a(n-1)-floor(-a(n-2))` with `a(0)=0, a(1)=0, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A198834.P3789339357174727321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A198834.P3789339357174727321

namespace A198834

/-- `a(n-1)-floor(-a(n-2))` -/
def P3789339357174727321.Spec : Prop :=
  ∀ n, P3789339357174727321.a n = A198834 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3789339357174727321.correct : P3789339357174727321.Spec := by
  sequence_tactic Tactics.keepers_merged [A198834] [A198834.P3789339357174727321.a, A198834.P293684814417992349.a] []

end A198834

/-! ## A198834.P6498102583668601877

`a(n-1)-ceil(-a(n-2))` with `a(0)=0, a(1)=0, a(2)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A198834.P6498102583668601877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A198834.P6498102583668601877

namespace A198834

/-- `a(n-1)-ceil(-a(n-2))` -/
def P6498102583668601877.Spec : Prop :=
  ∀ n, P6498102583668601877.a n = A198834 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6498102583668601877.correct : P6498102583668601877.Spec := by
  sequence_tactic Tactics.keepers_merged [A198834] [A198834.P6498102583668601877.a, A198834.P293684814417992349.a] []

end A198834

/-! ## A198834.P8776225539572724131

`a(n-1)-round(-a(n-2))` with `a(0)=0, a(1)=0, a(2)=2`

`round` is left out, it is the identity on integers.
-/

namespace A198834.P8776225539572724131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A198834.P8776225539572724131

namespace A198834

/-- `a(n-1)-round(-a(n-2))` -/
def P8776225539572724131.Spec : Prop :=
  ∀ n, P8776225539572724131.a n = A198834 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8776225539572724131.correct : P8776225539572724131.Spec := by
  sequence_tactic Tactics.keepers_merged [A198834] [A198834.P8776225539572724131.a, A198834.P293684814417992349.a] []

end A198834

/-! ## A198834.P10824877335319671420

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A198834.P10824877335319671420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 2] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A198834.P10824877335319671420

namespace A198834

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P10824877335319671420.Spec : Prop :=
  ∀ n, P10824877335319671420.a n = A198834 (n + 1)

end A198834

/-! ## A198834.P4270058415946898886

`2*a(n-1)-a(n-3)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=2`
-/

namespace A198834.P4270058415946898886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2, 2] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A198834.P4270058415946898886

namespace A198834

/-- `2*a(n-1)-a(n-3)` -/
def P4270058415946898886.Spec : Prop :=
  ∀ n, P4270058415946898886.a n = A198834 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4270058415946898886.correct : P4270058415946898886.Spec := by
  sequence_tactic Tactics.keepers_merged [A198834] [A198834.P4270058415946898886.a, A198834.P293684814417992349.a] []

end A198834

/-! ## A198834.P337133839776969795

`a(n-1)-(char[1]-a(n-2))` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A198834.P337133839776969795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A198834.P337133839776969795

namespace A198834

/-- `a(n-1)-(char[1]-a(n-2))` -/
def P337133839776969795.Spec : Prop :=
  ∀ n, P337133839776969795.a n = A198834 (n + 1)

end A198834

/-! ## A198834.P9265656118728375843

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=0, a(1)=0, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A198834.P9265656118728375843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A198834.P9265656118728375843

namespace A198834

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P9265656118728375843.Spec : Prop :=
  ∀ n, P9265656118728375843.a n = A198834 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9265656118728375843.correct : P9265656118728375843.Spec := by
  sequence_tactic Tactics.keepers_merged [A198834] [A198834.P9265656118728375843.a, A198834.P293684814417992349.a] []

end A198834

/-! ## A198834.P3295189389650346046

`2-(2%n-a(n-1)-a(n-2))` with `a(0)=0, a(1)=0`
-/

namespace A198834.P3295189389650346046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  2 - (((2 % n : ℕ) : ℤ) - a (n - 1) - a (n - 2))

end

end A198834.P3295189389650346046

namespace A198834

/-- `2-(2%n-a(n-1)-a(n-2))` -/
def P3295189389650346046.Spec : Prop :=
  ∀ n, P3295189389650346046.a n = A198834 (n + 1)

end A198834

/-! ## A198834.P11677571420921979516

`A214927(Δ[n²])`
-/

namespace A198834.P11677571420921979516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214927 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A198834.P11677571420921979516

namespace A198834

/-- `A214927(Δ[n²])` -/
def P11677571420921979516.Spec : Prop :=
  ∀ n, P11677571420921979516.a n = A198834 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11677571420921979516.correct : P11677571420921979516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198834] [A198834.P11677571420921979516.f1, A198834.P11677571420921979516.a, A198834.P293684814417992349.a] [A214927, A214927.P9563668064815521514.a]

end A198834

/-! ## A198834.P878758404004347574

`and(-2, A006355(n))`
-/

namespace A198834.P878758404004347574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A006355 n)

end

end A198834.P878758404004347574

namespace A198834

/-- `and(-2, A006355(n))` -/
def P878758404004347574.Spec : Prop :=
  ∀ n, P878758404004347574.a n = A198834 (n + 1)

end A198834

/-! ## A198834.P8263207609076271685

`A118658(floor(acot(n)+n))`
-/

namespace A198834.P8263207609076271685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat

end

end A198834.P8263207609076271685

namespace A198834

/-- `A118658(floor(acot(n)+n))` -/
def P8263207609076271685.Spec : Prop :=
  ∀ n, P8263207609076271685.a n = A198834 (n + 1)

end A198834

/-! ## A198834.P9570804077426808900

`2*Δ[A324969(n+1)]`
-/

namespace A198834.P9570804077426808900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A198834.P9570804077426808900

namespace A198834

/-- `2*Δ[A324969(n+1)]` -/
def P9570804077426808900.Spec : Prop :=
  ∀ n, P9570804077426808900.a n = A198834 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9570804077426808900.correct : P9570804077426808900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198834] [A198834.P9570804077426808900.f1, A198834.P9570804077426808900.a, A198834.P293684814417992349.a] [A324969, A324969.P8796886275033153302.a]

end A198834

/-! ## A198834.P16914275739796058483

`A118658(n)-floor(acot(n)²)`
-/

namespace A198834.P16914275739796058483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n - ⌊SequenceMachineLib.acot (n : ℝ) ^ 2⌋

end

end A198834.P16914275739796058483

namespace A198834

/-- `A118658(n)-floor(acot(n)²)` -/
def P16914275739796058483.Spec : Prop :=
  ∀ n, P16914275739796058483.a n = A198834 (n + 1)

end A198834

/-! ## A198834.P6742020743477134637

`or(1, A163733(n+1))-1`
-/

namespace A198834.P6742020743477134637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A163733 (n + 1)) - 1

end

end A198834.P6742020743477134637

namespace A198834

/-- `or(1, A163733(n+1))-1` -/
def P6742020743477134637.Spec : Prop :=
  ∀ n, P6742020743477134637.a n = A198834 (n + 1)

end A198834

/-! ## A198834.P1740132479201441221

`2*Δ[gcd(C(2, n), A000045(n))]`
-/

namespace A198834.P1740132479201441221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.choose 2 n : ℤ) (A000045 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A198834.P1740132479201441221

namespace A198834

/-- `2*Δ[gcd(C(2, n), A000045(n))]` -/
def P1740132479201441221.Spec : Prop :=
  ∀ n, P1740132479201441221.a n = A198834 (n + 1)

end A198834

/-! ## A198834.P14497530327764635211

`2*A000045((n-1)%(n+1))`
-/

namespace A198834.P14497530327764635211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A198834.P14497530327764635211

namespace A198834

/-- `2*A000045((n-1)%(n+1))` -/
def P14497530327764635211.Spec : Prop :=
  ∀ n, P14497530327764635211.a n = A198834 (n + 1)

end A198834

/-! ## A198834.P5209911882622064464

`2*A000045(floor(n²/(n+1)))`
-/

namespace A198834.P5209911882622064464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 ⌊(n ^ 2 : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A198834.P5209911882622064464

namespace A198834

/-- `2*A000045(floor(n²/(n+1)))` -/
def P5209911882622064464.Spec : Prop :=
  ∀ n, P5209911882622064464.a n = A198834 (n + 1)

end A198834

/-! ## A198834.P2024932192594805843

`A006355(A028310(n))`
-/

namespace A198834.P2024932192594805843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (A028310 n).toNat

end

end A198834.P2024932192594805843

namespace A198834

/-- `A006355(A028310(n))` -/
def P2024932192594805843.Spec : Prop :=
  ∀ n, P2024932192594805843.a n = A198834 (n + 1)

end A198834

/-!
# A198845: a(n) = 8*6^n - 1.

The programs for A198845, the canonical program `A198845.P5204720810611960801` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198845 has offset 0).

The definition of A198845 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*6^n-1` (program `A198845.P5204720810611960801`, by `A198845.P5204720810611960801.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198845.P5204720810611960801

`8*6^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198845

/-- `8*6^n-1` -/
def P5204720810611960801.Spec : Prop :=
  ∀ n, P5204720810611960801.a n = A198845 n

theorem P5204720810611960801.correct : P5204720810611960801.Spec := by
  intro n
  simp only [A198845]

end A198845

/-! ## A198845.P763678184308302248

`ogf((7-2x)/(1-7x+6x^2))`
-/

namespace A198845.P763678184308302248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -2] [1, -7, 6] n

end

end A198845.P763678184308302248

namespace A198845

/-- `ogf((7-2x)/(1-7x+6x^2))` -/
def P763678184308302248.Spec : Prop :=
  ∀ n, P763678184308302248.a n = A198845 n

/-- Found by the tactic `generating_function`. -/
theorem P763678184308302248.correct : P763678184308302248.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198845, Nat.add_sub_cancel, A198845.P763678184308302248.a, A198845.P5204720810611960801.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198845

/-! ## A198845.P4912660538911808232

`6*a(n-1)+5` with `a(0)=7`
-/

namespace A198845.P4912660538911808232
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  6 * a (n - 1) + 5

end

end A198845.P4912660538911808232

namespace A198845

/-- `6*a(n-1)+5` -/
def P4912660538911808232.Spec : Prop :=
  ∀ n, (P4912660538911808232.a n : ℤ) = A198845 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4912660538911808232.correct : P4912660538911808232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198845, Nat.add_sub_cancel, A198845.P4912660538911808232.a, A198845.P5204720810611960801.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198845, Nat.add_sub_cancel, A198845.P4912660538911808232.a, A198845.P5204720810611960801.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198845

/-! ## A198845.P11849891388224960442

`record[6*T(n-1,k)+5]` with `a(0)=7`
-/

namespace A198845.P11849891388224960442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7] fun n f1 =>
  6 * SequenceMachineLib.triUp f1 n + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198845.P11849891388224960442

namespace A198845

/-- `record[6*T(n-1,k)+5]` -/
def P11849891388224960442.Spec : Prop :=
  ∀ n, (P11849891388224960442.a n : ℤ) = A198845 n

end A198845

/-! ## A198845.P4649648247974513001

`lcm(6, a(n-1))+5` with `a(0)=7`
-/

namespace A198845.P4649648247974513001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  Nat.lcm 6 (a (n - 1)) + 5

end

end A198845.P4649648247974513001

namespace A198845

/-- `lcm(6, a(n-1))+5` -/
def P4649648247974513001.Spec : Prop :=
  ∀ n, (P4649648247974513001.a n : ℤ) = A198845 n

end A198845

/-! ## A198845.P7709472462653309876

`or(5, 6*a(n-1))` with `a(0)=7`
-/

namespace A198845.P7709472462653309876
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  Nat.lor 5 (6 * a (n - 1))

end

end A198845.P7709472462653309876

namespace A198845

/-- `or(5, 6*a(n-1))` -/
def P7709472462653309876.Spec : Prop :=
  ∀ n, (P7709472462653309876.a n : ℤ) = A198845 n

end A198845

/-! ## A198845.P6285535744161224829

`xor(5, 6*a(n-1))` with `a(0)=7`
-/

namespace A198845.P6285535744161224829
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7] fun n a =>
  Nat.xor 5 (6 * a (n - 1))

end

end A198845.P6285535744161224829

namespace A198845

/-- `xor(5, 6*a(n-1))` -/
def P6285535744161224829.Spec : Prop :=
  ∀ n, (P6285535744161224829.a n : ℤ) = A198845 n

end A198845

/-! ## A198845.P8349283797874177554

`∑[6*a(n-1)]` with `a(0)=7, a(1)=40`
-/

namespace A198845.P8349283797874177554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 40] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198845.P8349283797874177554

namespace A198845

/-- `∑[6*a(n-1)]` -/
def P8349283797874177554.Spec : Prop :=
  ∀ n, (P8349283797874177554.a n : ℤ) = A198845 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8349283797874177554.correct : P8349283797874177554.Spec := by
  sequence_tactic Tactics.keepers_merged [A198845] [A198845.P8349283797874177554.f1, A198845.P8349283797874177554.a, A198845.P5204720810611960801.a] []

end A198845

/-! ## A198845.P10930643611068563057

`5-(a(n-1)-7*a(n-1))` with `a(0)=7`
-/

namespace A198845.P10930643611068563057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  5 - (a (n - 1) - 7 * a (n - 1))

end

end A198845.P10930643611068563057

namespace A198845

/-- `5-(a(n-1)-7*a(n-1))` -/
def P10930643611068563057.Spec : Prop :=
  ∀ n, P10930643611068563057.a n = A198845 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10930643611068563057.correct : P10930643611068563057.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198845, Nat.add_sub_cancel, A198845.P10930643611068563057.a, A198845.P5204720810611960801.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198845, Nat.add_sub_cancel, A198845.P10930643611068563057.a, A198845.P5204720810611960801.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198845

/-! ## A198845.P1414320893038906218

`floor(A164559(n+3)/9)`
-/

namespace A198845.P1414320893038906218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A164559 (n + 3) : ℚ) / 9⌋

end

end A198845.P1414320893038906218

namespace A198845

/-- `floor(A164559(n+3)/9)` -/
def P1414320893038906218.Spec : Prop :=
  ∀ n, P1414320893038906218.a n = A198845 n

end A198845

/-!
# A198846: a(n) = 9*6^n - 1.

The programs for A198846, the canonical program `A198846.P11610134080789533205` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198846 has offset 0).

The definition of A198846 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*6^n-1` (program `A198846.P11610134080789533205`, by `A198846.P11610134080789533205.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198846.P11610134080789533205

`9*6^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198846

/-- `9*6^n-1` -/
def P11610134080789533205.Spec : Prop :=
  ∀ n, P11610134080789533205.a n = A198846 n

theorem P11610134080789533205.correct : P11610134080789533205.Spec := by
  intro n
  simp only [A198846]

end A198846

/-! ## A198846.P7886329236685553559

`ogf((8-3x)/(1-7x+6x^2))`
-/

namespace A198846.P7886329236685553559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -3] [1, -7, 6] n

end

end A198846.P7886329236685553559

namespace A198846

/-- `ogf((8-3x)/(1-7x+6x^2))` -/
def P7886329236685553559.Spec : Prop :=
  ∀ n, P7886329236685553559.a n = A198846 n

/-- Found by the tactic `generating_function`. -/
theorem P7886329236685553559.correct : P7886329236685553559.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198846, Nat.add_sub_cancel, A198846.P7886329236685553559.a, A198846.P11610134080789533205.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198846

/-! ## A198846.P2561133176679774426

`6*a(n-1)+5` with `a(0)=8`
-/

namespace A198846.P2561133176679774426
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [8] fun n a =>
  6 * a (n - 1) + 5

end

end A198846.P2561133176679774426

namespace A198846

/-- `6*a(n-1)+5` -/
def P2561133176679774426.Spec : Prop :=
  ∀ n, (P2561133176679774426.a n : ℤ) = A198846 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2561133176679774426.correct : P2561133176679774426.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198846, Nat.add_sub_cancel, A198846.P2561133176679774426.a, A198846.P11610134080789533205.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198846, Nat.add_sub_cancel, A198846.P2561133176679774426.a, A198846.P11610134080789533205.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198846

/-! ## A198846.P1523737315712759429

`∑[6*a(n-1)]` with `a(0)=8, a(1)=45`
-/

namespace A198846.P1523737315712759429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 45] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198846.P1523737315712759429

namespace A198846

/-- `∑[6*a(n-1)]` -/
def P1523737315712759429.Spec : Prop :=
  ∀ n, (P1523737315712759429.a n : ℤ) = A198846 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1523737315712759429.correct : P1523737315712759429.Spec := by
  sequence_tactic Tactics.keepers_merged [A198846] [A198846.P1523737315712759429.f1, A198846.P1523737315712759429.a, A198846.P11610134080789533205.a] []

end A198846

/-! ## A198846.P8056316320770020279

`5-(a(n-1)-7*a(n-1))` with `a(0)=8`
-/

namespace A198846.P8056316320770020279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  5 - (a (n - 1) - 7 * a (n - 1))

end

end A198846.P8056316320770020279

namespace A198846

/-- `5-(a(n-1)-7*a(n-1))` -/
def P8056316320770020279.Spec : Prop :=
  ∀ n, P8056316320770020279.a n = A198846 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8056316320770020279.correct : P8056316320770020279.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198846, Nat.add_sub_cancel, A198846.P8056316320770020279.a, A198846.P11610134080789533205.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198846, Nat.add_sub_cancel, A198846.P8056316320770020279.a, A198846.P11610134080789533205.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198846

/-! ## A198846.P8232952160904215867

`abs(2-A199413(n))`
-/

namespace A198846.P8232952160904215867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A199413 n|

end

end A198846.P8232952160904215867

namespace A198846

/-- `abs(2-A199413(n))` -/
def P8232952160904215867.Spec : Prop :=
  ∀ n, P8232952160904215867.a n = A198846 n

end A198846

/-! ## A198846.P3441897432451557176

`Δ[A199412(n)-n]`
-/

namespace A198846.P3441897432451557176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199412 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198846.P3441897432451557176

namespace A198846

/-- `Δ[A199412(n)-n]` -/
def P3441897432451557176.Spec : Prop :=
  ∀ n, P3441897432451557176.a n = A198846 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3441897432451557176.correct : P3441897432451557176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198846] [A198846.P3441897432451557176.f1, A198846.P3441897432451557176.a, A198846.P11610134080789533205.a] [A199412, A199412.P9193519974234596610.a]

end A198846

/-! ## A198846.P17551463666621616152

`or(A000225(n), A016129(n+1))`
-/

namespace A198846.P17551463666621616152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000225 n) (A016129 (n + 1))

end

end A198846.P17551463666621616152

namespace A198846

/-- `or(A000225(n), A016129(n+1))` -/
def P17551463666621616152.Spec : Prop :=
  ∀ n, P17551463666621616152.a n = A198846 n

end A198846

/-! ## A198846.P14646922109300582653

`(A198796(n+1)-1)/2`
-/

namespace A198846.P14646922109300582653
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198796 (n + 1) - 1 : ℚ) / 2

end

end A198846.P14646922109300582653

namespace A198846

/-- `(A198796(n+1)-1)/2` -/
def P14646922109300582653.Spec : Prop :=
  ∀ n, P14646922109300582653.a n = (A198846 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14646922109300582653.correct : P14646922109300582653.Spec := by
  intro n
  simp only [A198846, Nat.add_sub_cancel, A198846.P14646922109300582653.a, A198846.P11610134080789533205.a, A198796, A198796.P13875279915819405921.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198846

/-! ## A198846.P11097504203453646958

`(A199318(n+1)-3)/2`
-/

namespace A198846.P11097504203453646958
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199318 (n + 1) - 3 : ℚ) / 2

end

end A198846.P11097504203453646958

namespace A198846

/-- `(A199318(n+1)-3)/2` -/
def P11097504203453646958.Spec : Prop :=
  ∀ n, P11097504203453646958.a n = (A198846 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11097504203453646958.correct : P11097504203453646958.Spec := by
  intro n
  simp only [A198846, Nat.add_sub_cancel, A198846.P11097504203453646958.a, A198846.P11610134080789533205.a, A199318, A199318.P17752477068625558702.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198846

/-! ## A198846.P5450777622250784402

`ceil((∑[5*A000400(n+1)]+1)/4)`
-/

namespace A198846.P5450777622250784402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000400 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 4⌉

end

end A198846.P5450777622250784402

namespace A198846

/-- `ceil((∑[5*A000400(n+1)]+1)/4)` -/
def P5450777622250784402.Spec : Prop :=
  ∀ n, P5450777622250784402.a n = A198846 n

end A198846

/-! ## A198846.P7464748297714081034

`(A164559(n+2)+A024062(n+1))/2`
-/

namespace A198846.P7464748297714081034
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164559 (n + 2) + A024062 (n + 1) : ℚ) / 2

end

end A198846.P7464748297714081034

namespace A198846

/-- `(A164559(n+2)+A024062(n+1))/2` -/
def P7464748297714081034.Spec : Prop :=
  ∀ n, P7464748297714081034.a n = (A198846 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7464748297714081034.correct : P7464748297714081034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198846] [A198846.P7464748297714081034.a, A198846.P11610134080789533205.a] [A024062, A024062.P10607984613619163046.a, A164559, A164559.P1184583066081684961.a]

end A198846

/-!
# A198847: a(n) = 10*6^n - 1.

The programs for A198847, the canonical program `A198847.P17463573303499178923` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198847 has offset 0).

The definition of A198847 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*6^n-1` (program `A198847.P17463573303499178923`, by `A198847.P17463573303499178923.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198847.P17463573303499178923

`10*6^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198847

/-- `10*6^n-1` -/
def P17463573303499178923.Spec : Prop :=
  ∀ n, P17463573303499178923.a n = A198847 n

theorem P17463573303499178923.correct : P17463573303499178923.Spec := by
  intro n
  simp only [A198847]

end A198847

/-! ## A198847.P11184266669161389225

`ogf((9-4x)/(1-7x+6x^2))`
-/

namespace A198847.P11184266669161389225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -4] [1, -7, 6] n

end

end A198847.P11184266669161389225

namespace A198847

/-- `ogf((9-4x)/(1-7x+6x^2))` -/
def P11184266669161389225.Spec : Prop :=
  ∀ n, P11184266669161389225.a n = A198847 n

/-- Found by the tactic `generating_function`. -/
theorem P11184266669161389225.correct : P11184266669161389225.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198847, Nat.add_sub_cancel, A198847.P11184266669161389225.a, A198847.P17463573303499178923.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198847

/-! ## A198847.P782723474495218326

`6*a(n-1)+5` with `a(0)=9`
-/

namespace A198847.P782723474495218326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [9] fun n a =>
  6 * a (n - 1) + 5

end

end A198847.P782723474495218326

namespace A198847

/-- `6*a(n-1)+5` -/
def P782723474495218326.Spec : Prop :=
  ∀ n, (P782723474495218326.a n : ℤ) = A198847 n

/-- Found by the tactic `recursion_induction`. -/
theorem P782723474495218326.correct : P782723474495218326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198847, Nat.add_sub_cancel, A198847.P782723474495218326.a, A198847.P17463573303499178923.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198847, Nat.add_sub_cancel, A198847.P782723474495218326.a, A198847.P17463573303499178923.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198847

/-! ## A198847.P16642872976229348950

`∑[6*a(n-1)]` with `a(0)=9, a(1)=50`
-/

namespace A198847.P16642872976229348950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [9, 50] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198847.P16642872976229348950

namespace A198847

/-- `∑[6*a(n-1)]` -/
def P16642872976229348950.Spec : Prop :=
  ∀ n, (P16642872976229348950.a n : ℤ) = A198847 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16642872976229348950.correct : P16642872976229348950.Spec := by
  sequence_tactic Tactics.keepers_merged [A198847] [A198847.P16642872976229348950.f1, A198847.P16642872976229348950.a, A198847.P17463573303499178923.a] []

end A198847

/-! ## A198847.P15966210607367920090

`record[5+6*T(n-1,k)]` with `a(0)=9, a(1)=9, a(2)=1`
-/

namespace A198847.P15966210607367920090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [9, 9, 1] fun n f1 =>
  5 + 6 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198847.P15966210607367920090

namespace A198847

/-- `record[5+6*T(n-1,k)]` -/
def P15966210607367920090.Spec : Prop :=
  ∀ n, (P15966210607367920090.a n : ℤ) = A198847 n

end A198847

/-! ## A198847.P416686231755891999

`Δ[6*a(n-1)]-1` with `a(0)=2`
-/

namespace A198847.P416686231755891999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A198847.P416686231755891999

namespace A198847

/-- `Δ[6*a(n-1)]-1` -/
def P416686231755891999.Spec : Prop :=
  ∀ n, P416686231755891999.a n = A198847 n

/-- Found by the tactic `keepers_merged`. -/
theorem P416686231755891999.correct : P416686231755891999.Spec := by
  sequence_tactic Tactics.keepers_merged [A198847] [A198847.P416686231755891999.f1, A198847.P416686231755891999.a, A198847.P17463573303499178923.a] []

end A198847

/-! ## A198847.P15981471267940876437

`abs(2-A199414(n))`
-/

namespace A198847.P15981471267940876437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A199414 n|

end

end A198847.P15981471267940876437

namespace A198847

/-- `abs(2-A199414(n))` -/
def P15981471267940876437.Spec : Prop :=
  ∀ n, P15981471267940876437.a n = A198847 n

end A198847

/-! ## A198847.P5392776968026080818

`Δ[A199317(n)-n]`
-/

namespace A198847.P5392776968026080818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199317 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198847.P5392776968026080818

namespace A198847

/-- `Δ[A199317(n)-n]` -/
def P5392776968026080818.Spec : Prop :=
  ∀ n, P5392776968026080818.a n = A198847 n

/-- Found by the tactic `unfold_references`. -/
theorem P5392776968026080818.correct : P5392776968026080818.Spec := by
  intro n
  simp only [A198847, Nat.add_sub_cancel, A198847.P5392776968026080818.f1, A198847.P5392776968026080818.a, A198847.P17463573303499178923.a, A199317, A199317.P340006666861304313.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198847

/-! ## A198847.P7661760287055135345

`Δ[A164559(n+1)-n]`
-/

namespace A198847.P7661760287055135345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164559 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198847.P7661760287055135345

namespace A198847

/-- `Δ[A164559(n+1)-n]` -/
def P7661760287055135345.Spec : Prop :=
  ∀ n, P7661760287055135345.a n = A198847 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7661760287055135345.correct : P7661760287055135345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198847] [A198847.P7661760287055135345.f1, A198847.P7661760287055135345.a, A198847.P17463573303499178923.a] [A164559, A164559.P1184583066081684961.a]

end A198847

/-! ## A198847.P15716882421659279752

`Δ[A167747(n+1)-n]`
-/

namespace A198847.P15716882421659279752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167747 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198847.P15716882421659279752

namespace A198847

/-- `Δ[A167747(n+1)-n]` -/
def P15716882421659279752.Spec : Prop :=
  ∀ n, P15716882421659279752.a n = A198847 n

end A198847

/-! ## A198847.P204274985400767557

`Δ[2*A000400(n)-n]`
-/

namespace A198847.P204274985400767557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000400 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198847.P204274985400767557

namespace A198847

/-- `Δ[2*A000400(n)-n]` -/
def P204274985400767557.Spec : Prop :=
  ∀ n, P204274985400767557.a n = A198847 n

/-- Found by the tactic `unfold_references`. -/
theorem P204274985400767557.correct : P204274985400767557.Spec := by
  intro n
  simp only [A198847, Nat.add_sub_cancel, A198847.P204274985400767557.f1, A198847.P204274985400767557.a, A198847.P17463573303499178923.a, A000400, A000400.P10889281521385558416.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198847

/-! ## A198847.P12466814873847370261

`Δ[Δ[2*A003464(n)]-n]`
-/

namespace A198847.P12466814873847370261
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003464 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198847.P12466814873847370261

namespace A198847

/-- `Δ[Δ[2*A003464(n)]-n]` -/
def P12466814873847370261.Spec : Prop :=
  ∀ n, P12466814873847370261.a n = A198847 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12466814873847370261.correct : P12466814873847370261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198847] [A198847.P12466814873847370261.f2, A198847.P12466814873847370261.f1, A198847.P12466814873847370261.a, A198847.P17463573303499178923.a] [A003464, A003464.P5796604965084250752.a]

end A198847

/-! ## A198847.P14307699392117883387

`Δ[A026549(2*n+1)-n]`
-/

namespace A198847.P14307699392117883387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026549 (2 * n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198847.P14307699392117883387

namespace A198847

/-- `Δ[A026549(2*n+1)-n]` -/
def P14307699392117883387.Spec : Prop :=
  ∀ n, P14307699392117883387.a n = A198847 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14307699392117883387.correct : P14307699392117883387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198847] [A198847.P14307699392117883387.f1, A198847.P14307699392117883387.a, A198847.P17463573303499178923.a] [A026549, A026549.P5486993898927830943.a]

end A198847

/-! ## A198847.P5004407519921549278

`Δ[A001489(n)+2*6^n]`
-/

namespace A198847.P5004407519921549278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 n + (2 * 6 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198847.P5004407519921549278

namespace A198847

/-- `Δ[A001489(n)+2*6^n]` -/
def P5004407519921549278.Spec : Prop :=
  ∀ n, P5004407519921549278.a n = A198847 n

/-- Found by the tactic `unfold_references`. -/
theorem P5004407519921549278.correct : P5004407519921549278.Spec := by
  intro n
  simp only [A198847, Nat.add_sub_cancel, A198847.P5004407519921549278.f1, A198847.P5004407519921549278.a, A198847.P17463573303499178923.a, A001489, A001489.P15233530513763566776.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198847

/-! ## A198847.P98805599336374299

`Δ[A024063(n)+A024062(n)]`
-/

namespace A198847.P98805599336374299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024063 n + A024062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198847.P98805599336374299

namespace A198847

/-- `Δ[A024063(n)+A024062(n)]` -/
def P98805599336374299.Spec : Prop :=
  ∀ n, P98805599336374299.a n = A198847 n

/-- Found by the tactic `unfold_references`. -/
theorem P98805599336374299.correct : P98805599336374299.Spec := by
  intro n
  simp only [A198847, Nat.add_sub_cancel, A198847.P98805599336374299.f1, A198847.P98805599336374299.a, A198847.P17463573303499178923.a, A024062, A024062.P10607984613619163046.a, A024063, A024063.P17550921909940400575.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198847

/-! ## A198847.P8642031484095530677

`(A198794(n+1)-2)/3`
-/

namespace A198847.P8642031484095530677
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198794 (n + 1) - 2 : ℚ) / 3

end

end A198847.P8642031484095530677

namespace A198847

/-- `(A198794(n+1)-2)/3` -/
def P8642031484095530677.Spec : Prop :=
  ∀ n, P8642031484095530677.a n = (A198847 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8642031484095530677.correct : P8642031484095530677.Spec := by
  intro n
  simp only [A198847, Nat.add_sub_cancel, A198847.P8642031484095530677.a, A198847.P17463573303499178923.a, A198794, A198794.P5923066282258741531.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198847

/-!
# A198848: a(n) = 11*6^n - 1.

The programs for A198848, the canonical program `A198848.P14111867029697117179` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198848 has offset 0).

The definition of A198848 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `11*6^n-1` (program `A198848.P14111867029697117179`, by `A198848.P14111867029697117179.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198848.P14111867029697117179

`11*6^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198848

/-- `11*6^n-1` -/
def P14111867029697117179.Spec : Prop :=
  ∀ n, P14111867029697117179.a n = A198848 n

theorem P14111867029697117179.correct : P14111867029697117179.Spec := by
  intro n
  simp only [A198848]

end A198848

/-! ## A198848.P4623828596704013606

`ogf((10-5x)/(1-7x+6x^2))`
-/

namespace A198848.P4623828596704013606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -5] [1, -7, 6] n

end

end A198848.P4623828596704013606

namespace A198848

/-- `ogf((10-5x)/(1-7x+6x^2))` -/
def P4623828596704013606.Spec : Prop :=
  ∀ n, P4623828596704013606.a n = A198848 n

/-- Found by the tactic `generating_function`. -/
theorem P4623828596704013606.correct : P4623828596704013606.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198848, Nat.add_sub_cancel, A198848.P4623828596704013606.a, A198848.P14111867029697117179.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198848

/-! ## A198848.P4775198672412639109

`6*a(n-1)+5` with `a(0)=10`
-/

namespace A198848.P4775198672412639109
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [10] fun n a =>
  6 * a (n - 1) + 5

end

end A198848.P4775198672412639109

namespace A198848

/-- `6*a(n-1)+5` -/
def P4775198672412639109.Spec : Prop :=
  ∀ n, (P4775198672412639109.a n : ℤ) = A198848 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4775198672412639109.correct : P4775198672412639109.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198848, Nat.add_sub_cancel, A198848.P4775198672412639109.a, A198848.P14111867029697117179.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198848, Nat.add_sub_cancel, A198848.P4775198672412639109.a, A198848.P14111867029697117179.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198848

/-! ## A198848.P2739901325269948879

`∑[6*a(n-1)]` with `a(0)=10, a(1)=55`
-/

namespace A198848.P2739901325269948879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [10, 55] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198848.P2739901325269948879

namespace A198848

/-- `∑[6*a(n-1)]` -/
def P2739901325269948879.Spec : Prop :=
  ∀ n, (P2739901325269948879.a n : ℤ) = A198848 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2739901325269948879.correct : P2739901325269948879.Spec := by
  sequence_tactic Tactics.keepers_merged [A198848] [A198848.P2739901325269948879.f1, A198848.P2739901325269948879.a, A198848.P14111867029697117179.a] []

end A198848

/-! ## A198848.P16301796762961042026

`record[5+3*2*T(n-1,k)]` with `a(0)=10`
-/

namespace A198848.P16301796762961042026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [10] fun n f1 =>
  5 + 3 * (2 * SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198848.P16301796762961042026

namespace A198848

/-- `record[5+3*2*T(n-1,k)]` -/
def P16301796762961042026.Spec : Prop :=
  ∀ n, (P16301796762961042026.a n : ℤ) = A198848 n

end A198848

/-! ## A198848.P10719222780893274264

`5*A198849(n)`
-/

namespace A198848.P10719222780893274264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A198849 n

end

end A198848.P10719222780893274264

namespace A198848

/-- `5*A198849(n)` -/
def P10719222780893274264.Spec : Prop :=
  ∀ n, P10719222780893274264.a n = A198848 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10719222780893274264.correct : P10719222780893274264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198848] [A198848.P10719222780893274264.a, A198848.P14111867029697117179.a] [A198849, A198849.P972436854107100533.a]

end A198848

/-! ## A198848.P12931287561160920869

`Δ[A198849(n)+A001489(n)]`
-/

namespace A198848.P12931287561160920869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198849 n + A001489 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198848.P12931287561160920869

namespace A198848

/-- `Δ[A198849(n)+A001489(n)]` -/
def P12931287561160920869.Spec : Prop :=
  ∀ n, P12931287561160920869.a n = A198848 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12931287561160920869.correct : P12931287561160920869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198848] [A198848.P12931287561160920869.f1, A198848.P12931287561160920869.a, A198848.P14111867029697117179.a] [A001489, A001489.P15233530513763566776.a, A198849, A198849.P972436854107100533.a]

end A198848

/-! ## A198848.P11663758347304153862

`Δ[A024062(n)+∑[A024062(n)]]`
-/

namespace A198848.P11663758347304153862
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024062 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024062 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198848.P11663758347304153862

namespace A198848

/-- `Δ[A024062(n)+∑[A024062(n)]]` -/
def P11663758347304153862.Spec : Prop :=
  ∀ n, P11663758347304153862.a n = A198848 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11663758347304153862.correct : P11663758347304153862.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198848] [A198848.P11663758347304153862.f2, A198848.P11663758347304153862.f1, A198848.P11663758347304153862.a, A198848.P14111867029697117179.a] [A024062, A024062.P10607984613619163046.a]

end A198848

/-! ## A198848.P646579360329256011

`Δ[A062394(n)+∑[A062394(n)]-2*n]`
-/

namespace A198848.P646579360329256011
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062394 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062394 n + ∑ j ∈ Finset.range (n + 1), f2 j - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198848.P646579360329256011

namespace A198848

/-- `Δ[A062394(n)+∑[A062394(n)]-2*n]` -/
def P646579360329256011.Spec : Prop :=
  ∀ n, P646579360329256011.a n = A198848 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P646579360329256011.correct : P646579360329256011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198848] [A198848.P646579360329256011.f2, A198848.P646579360329256011.f1, A198848.P646579360329256011.a, A198848.P14111867029697117179.a] [A062394, A062394.P9863555022327054882.a]

end A198848

/-! ## A198848.P14781608083267383879

`(A196731(n+1)-A000079(n))/A000079(n)`
-/

namespace A198848.P14781608083267383879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A196731 (n + 1) - A000079 n : ℚ) / (A000079 n : ℚ)

end

end A198848.P14781608083267383879

namespace A198848

/-- `(A196731(n+1)-A000079(n))/A000079(n)` -/
def P14781608083267383879.Spec : Prop :=
  ∀ n, P14781608083267383879.a n = (A198848 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14781608083267383879.correct : P14781608083267383879.Spec := by
  sequence_tactic Tactics.window7_closers_references [A198848] [A198848.P14781608083267383879.a, A198848.P14111867029697117179.a] [A000079, A000079.P10855139691139572931.a, A196731, A196731.P3109153784564114331.a]

end A198848

/-!
# A198849: a(n) = (11*6^n - 1)/5.

The programs for A198849, the canonical program `A198849.P972436854107100533` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198849 has offset 0).

The definition of A198849 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(11*6^n-1)/5` (program `A198849.P16176345709505864608`, by `A198849.P16176345709505864608.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198849.P12296705125802045564

`ogf((2-x)/(1-7x+6x^2))`
-/

namespace A198849.P12296705125802045564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1] [1, -7, 6] n

end

end A198849.P12296705125802045564

namespace A198849

/-- `ogf((2-x)/(1-7x+6x^2))` -/
def P12296705125802045564.Spec : Prop :=
  ∀ n, P12296705125802045564.a n = A198849 n

/-- Found by the tactic `generating_function`. -/
theorem P12296705125802045564.correct : P12296705125802045564.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198849, Nat.add_sub_cancel, A198849.P12296705125802045564.a, A198849.P972436854107100533.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198849

/-! ## A198849.P972436854107100533

`6*a(n-1)+1` with `a(0)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198849

/-- `6*a(n-1)+1` -/
def P972436854107100533.Spec : Prop :=
  ∀ n, (P972436854107100533.a n : ℤ) = A198849 n

theorem P972436854107100533.correct : P972436854107100533.Spec := by
  intro n
  simp only [A198849]

end A198849

/-! ## A198849.P16176345709505864608

`(11*6^n-1)/5`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A198849.P16176345709505864608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 * 6 ^ n : ℤ) - 1 : ℚ) / 5

end

end A198849.P16176345709505864608

namespace A198849

/-- `(11*6^n-1)/5` -/
def P16176345709505864608.Spec : Prop :=
  ∀ n, P16176345709505864608.a n = (A198849 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16176345709505864608.correct : P16176345709505864608.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198849, Nat.add_sub_cancel, A198849.P16176345709505864608.a, A198849.P972436854107100533.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198849, Nat.add_sub_cancel, A198849.P16176345709505864608.a, A198849.P972436854107100533.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198849

/-! ## A198849.P17757345097937709755

`record[1+6*T(n-1,k)]` with `a(0)=2`
-/

namespace A198849.P17757345097937709755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  1 + 6 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198849.P17757345097937709755

namespace A198849

/-- `record[1+6*T(n-1,k)]` -/
def P17757345097937709755.Spec : Prop :=
  ∀ n, (P17757345097937709755.a n : ℤ) = A198849 n

end A198849

/-! ## A198849.P8085006057433494139

`record[1+6*T(n-1,k-1)]` with `a(0)=2`
-/

namespace A198849.P8085006057433494139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  1 + 6 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198849.P8085006057433494139

namespace A198849

/-- `record[1+6*T(n-1,k-1)]` -/
def P8085006057433494139.Spec : Prop :=
  ∀ n, (P8085006057433494139.a n : ℤ) = A198849 n

end A198849

/-! ## A198849.P4095994659656565288

`or(1, 6*a(n-1))` with `a(0)=2`
-/

namespace A198849.P4095994659656565288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Nat.lor 1 (6 * a (n - 1))

end

end A198849.P4095994659656565288

namespace A198849

/-- `or(1, 6*a(n-1))` -/
def P4095994659656565288.Spec : Prop :=
  ∀ n, (P4095994659656565288.a n : ℤ) = A198849 n

end A198849

/-! ## A198849.P6100277820461847436

`xor(1, 6*a(n-1))` with `a(0)=2`
-/

namespace A198849.P6100277820461847436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Nat.xor 1 (6 * a (n - 1))

end

end A198849.P6100277820461847436

namespace A198849

/-- `xor(1, 6*a(n-1))` -/
def P6100277820461847436.Spec : Prop :=
  ∀ n, (P6100277820461847436.a n : ℤ) = A198849 n

end A198849

/-! ## A198849.P14652889665016095722

`∑[6*a(n-1)]` with `a(0)=2, a(1)=11`
-/

namespace A198849.P14652889665016095722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 11] fun n f1 =>
  6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198849.P14652889665016095722

namespace A198849

/-- `∑[6*a(n-1)]` -/
def P14652889665016095722.Spec : Prop :=
  ∀ n, (P14652889665016095722.a n : ℤ) = A198849 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14652889665016095722.correct : P14652889665016095722.Spec := by
  sequence_tactic Tactics.keepers_merged [A198849] [A198849.P14652889665016095722.f1, A198849.P14652889665016095722.a, A198849.P972436854107100533.a] []

end A198849

/-! ## A198849.P6588836737234969645

`7-6*(1-a(n-1))` with `a(0)=2`
-/

namespace A198849.P6588836737234969645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  7 - 6 * (1 - a (n - 1))

end

end A198849.P6588836737234969645

namespace A198849

/-- `7-6*(1-a(n-1))` -/
def P6588836737234969645.Spec : Prop :=
  ∀ n, P6588836737234969645.a n = A198849 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6588836737234969645.correct : P6588836737234969645.Spec := by
  sequence_tactic Tactics.keepers_merged [A198849] [A198849.P6588836737234969645.a, A198849.P972436854107100533.a] []

end A198849

/-! ## A198849.P5355677705324194129

`A000400(n)+∑[A000400(n)]`
-/

namespace A198849.P5355677705324194129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198849.P5355677705324194129

namespace A198849

/-- `A000400(n)+∑[A000400(n)]` -/
def P5355677705324194129.Spec : Prop :=
  ∀ n, P5355677705324194129.a n = A198849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5355677705324194129.correct : P5355677705324194129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198849] [A198849.P5355677705324194129.f1, A198849.P5355677705324194129.a, A198849.P972436854107100533.a] [A000400, A000400.P10889281521385558416.a]

end A198849

/-! ## A198849.P3904203981180846486

`A003464(n+1)+A000400(n)`
-/

namespace A198849.P3904203981180846486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003464 (n + 1) + A000400 n

end

end A198849.P3904203981180846486

namespace A198849

/-- `A003464(n+1)+A000400(n)` -/
def P3904203981180846486.Spec : Prop :=
  ∀ n, P3904203981180846486.a n = A198849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3904203981180846486.correct : P3904203981180846486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198849] [A198849.P3904203981180846486.a, A198849.P972436854107100533.a] [A000400, A000400.P10889281521385558416.a, A003464, A003464.P5796604965084250752.a]

end A198849

/-! ## A198849.P3826183830169834383

`∑[A052934(n)+∑[A052934(n)]]`
-/

namespace A198849.P3826183830169834383
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052934 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052934 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198849.P3826183830169834383

namespace A198849

/-- `∑[A052934(n)+∑[A052934(n)]]` -/
def P3826183830169834383.Spec : Prop :=
  ∀ n, P3826183830169834383.a n = A198849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3826183830169834383.correct : P3826183830169834383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198849] [A198849.P3826183830169834383.f2, A198849.P3826183830169834383.f1, A198849.P3826183830169834383.a, A198849.P972436854107100533.a] [A052934, A052934.P6438643668590336558.a]

end A198849

/-! ## A198849.P3562697237827110632

`A003464(n+1)+Δ[A003464(n)]`
-/

namespace A198849.P3562697237827110632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003464 (n + 1) + (f1 (n + 1) - f1 n)

end

end A198849.P3562697237827110632

namespace A198849

/-- `A003464(n+1)+Δ[A003464(n)]` -/
def P3562697237827110632.Spec : Prop :=
  ∀ n, P3562697237827110632.a n = A198849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3562697237827110632.correct : P3562697237827110632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198849] [A198849.P3562697237827110632.f1, A198849.P3562697237827110632.a, A198849.P972436854107100533.a] [A003464, A003464.P5796604965084250752.a]

end A198849

/-! ## A198849.P8167833187371161230

`A026549(2*n)+∑[A026549(2*n)]`
-/

namespace A198849.P8167833187371161230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026549 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026549 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198849.P8167833187371161230

namespace A198849

/-- `A026549(2*n)+∑[A026549(2*n)]` -/
def P8167833187371161230.Spec : Prop :=
  ∀ n, P8167833187371161230.a n = A198849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8167833187371161230.correct : P8167833187371161230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198849] [A198849.P8167833187371161230.f1, A198849.P8167833187371161230.a, A198849.P972436854107100533.a] [A026549, A026549.P5486993898927830943.a]

end A198849

/-! ## A198849.P12658891081330498736

`A056452(2*n)+∑[A056452(2*n)]`
-/

namespace A198849.P12658891081330498736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056452 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056452 (2 * n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198849.P12658891081330498736

namespace A198849

/-- `A056452(2*n)+∑[A056452(2*n)]` -/
def P12658891081330498736.Spec : Prop :=
  ∀ n, P12658891081330498736.a n = A198849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12658891081330498736.correct : P12658891081330498736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198849] [A198849.P12658891081330498736.f1, A198849.P12658891081330498736.a, A198849.P972436854107100533.a] [A056452, A056452.P11000333368806549846.a]

end A198849

/-! ## A198849.P1184151295803609644

`A329114(2*n+1)+A026549(2*n+1)`
-/

namespace A198849.P1184151295803609644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329114 (2 * n + 1) + A026549 (2 * n + 1)

end

end A198849.P1184151295803609644

namespace A198849

/-- `A329114(2*n+1)+A026549(2*n+1)` -/
def P1184151295803609644.Spec : Prop :=
  ∀ n, P1184151295803609644.a n = A198849 n

end A198849

/-! ## A198849.P2336752167162377410

`A329115(2*n+1)+A026549(2*n+1)`
-/

namespace A198849.P2336752167162377410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329115 (2 * n + 1) + A026549 (2 * n + 1)

end

end A198849.P2336752167162377410

namespace A198849

/-- `A329115(2*n+1)+A026549(2*n+1)` -/
def P2336752167162377410.Spec : Prop :=
  ∀ n, P2336752167162377410.a n = A198849 n

end A198849

/-! ## A198849.P1890202841942381370

`A026532(2*n+1)+∑[A026532(2*n+1)]`
-/

namespace A198849.P1890202841942381370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026532 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026532 (2 * n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198849.P1890202841942381370

namespace A198849

/-- `A026532(2*n+1)+∑[A026532(2*n+1)]` -/
def P1890202841942381370.Spec : Prop :=
  ∀ n, P1890202841942381370.a n = A198849 n

end A198849

/-! ## A198849.P10126805624403125607

`A164532(2*n+1)+∑[A164532(2*n+1)]`
-/

namespace A198849.P10126805624403125607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164532 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164532 (2 * n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198849.P10126805624403125607

namespace A198849

/-- `A164532(2*n+1)+∑[A164532(2*n+1)]` -/
def P10126805624403125607.Spec : Prop :=
  ∀ n, P10126805624403125607.a n = A198849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10126805624403125607.correct : P10126805624403125607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198849] [A198849.P10126805624403125607.f1, A198849.P10126805624403125607.a, A198849.P972436854107100533.a] [A164532, A164532.P17557103870540829807.a]

end A198849

/-!
# A198850: a(n) = 2*8^n - 1.

The programs for A198850, the canonical program `A198850.P12263170785724297492` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198850 has offset 0).

The definition of A198850 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*8^n-1` (program `A198850.P12263170785724297492`, by `A198850.P12263170785724297492.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198850.P12263170785724297492

`2*8^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198850

/-- `2*8^n-1` -/
def P12263170785724297492.Spec : Prop :=
  ∀ n, P12263170785724297492.a n = A198850 n

theorem P12263170785724297492.correct : P12263170785724297492.Spec := by
  intro n
  simp only [A198850]

end A198850

/-! ## A198850.P6436684266575306770

`ogf((1+6x)/(1-9x+8x^2))`
-/

namespace A198850.P6436684266575306770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6] [1, -9, 8] n

end

end A198850.P6436684266575306770

namespace A198850

/-- `ogf((1+6x)/(1-9x+8x^2))` -/
def P6436684266575306770.Spec : Prop :=
  ∀ n, P6436684266575306770.a n = A198850 n

/-- Found by the tactic `generating_function`. -/
theorem P6436684266575306770.correct : P6436684266575306770.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198850, Nat.add_sub_cancel, A198850.P6436684266575306770.a, A198850.P12263170785724297492.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198850

/-! ## A198850.P2728637116970720135

`8*a(n-1)+7` with `a(0)=1`
-/

namespace A198850.P2728637116970720135
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  8 * a (n - 1) + 7

end

end A198850.P2728637116970720135

namespace A198850

/-- `8*a(n-1)+7` -/
def P2728637116970720135.Spec : Prop :=
  ∀ n, (P2728637116970720135.a n : ℤ) = A198850 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2728637116970720135.correct : P2728637116970720135.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198850, Nat.add_sub_cancel, A198850.P2728637116970720135.a, A198850.P12263170785724297492.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198850, Nat.add_sub_cancel, A198850.P2728637116970720135.a, A198850.P12263170785724297492.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198850

/-! ## A198850.P376464626969587487

`record[7+8*T(n-1,k)]` with `a(0)=1`
-/

namespace A198850.P376464626969587487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  7 + 8 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198850.P376464626969587487

namespace A198850

/-- `record[7+8*T(n-1,k)]` -/
def P376464626969587487.Spec : Prop :=
  ∀ n, (P376464626969587487.a n : ℤ) = A198850 n

end A198850

/-! ## A198850.P8871119502356593636

`∑{#}[3*n, 2^#]`
-/

namespace A198850.P8871119502356593636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ k

end

end A198850.P8871119502356593636

namespace A198850

/-- `∑{#}[3*n, 2^#]` -/
def P8871119502356593636.Spec : Prop :=
  ∀ n, (P8871119502356593636.a n : ℤ) = A198850 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8871119502356593636.correct : P8871119502356593636.Spec := by
  sequence_tactic Tactics.keepers_merged [A198850] [A198850.P8871119502356593636.f1, A198850.P8871119502356593636.a, A198850.P12263170785724297492.a] []

end A198850

/-! ## A198850.P9630545549035794527

`record[7+8*T(n-1,k-1)]` with `a(0)=1, a(1)=1`
-/

namespace A198850.P9630545549035794527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  7 + 8 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198850.P9630545549035794527

namespace A198850

/-- `record[7+8*T(n-1,k-1)]` -/
def P9630545549035794527.Spec : Prop :=
  ∀ n, (P9630545549035794527.a n : ℤ) = A198850 n

end A198850

/-! ## A198850.P17212020113708068496

`xor(-(2*8^n), -1)`
-/

namespace A198850.P17212020113708068496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(2 * 8 ^ n : ℤ)) (-1)

end

end A198850.P17212020113708068496

namespace A198850

/-- `xor(-(2*8^n), -1)` -/
def P17212020113708068496.Spec : Prop :=
  ∀ n, P17212020113708068496.a n = A198850 n

end A198850

/-! ## A198850.P13238519651340115915

`lcm(8, a(n-1))+7` with `a(0)=1`
-/

namespace A198850.P13238519651340115915
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 8 (a (n - 1)) + 7

end

end A198850.P13238519651340115915

namespace A198850

/-- `lcm(8, a(n-1))+7` -/
def P13238519651340115915.Spec : Prop :=
  ∀ n, (P13238519651340115915.a n : ℤ) = A198850 n

end A198850

/-! ## A198850.P10657242753801498039

`or(7, 8*a(n-1))` with `a(0)=1`
-/

namespace A198850.P10657242753801498039
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 7 (8 * a (n - 1))

end

end A198850.P10657242753801498039

namespace A198850

/-- `or(7, 8*a(n-1))` -/
def P10657242753801498039.Spec : Prop :=
  ∀ n, (P10657242753801498039.a n : ℤ) = A198850 n

end A198850

/-! ## A198850.P5766261197478500898

`∑[8*a(n-1)]` with `a(0)=1, a(1)=14`
-/

namespace A198850.P5766261197478500898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 14] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198850.P5766261197478500898

namespace A198850

/-- `∑[8*a(n-1)]` -/
def P5766261197478500898.Spec : Prop :=
  ∀ n, (P5766261197478500898.a n : ℤ) = A198850 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5766261197478500898.correct : P5766261197478500898.Spec := by
  sequence_tactic Tactics.keepers_merged [A198850] [A198850.P5766261197478500898.f1, A198850.P5766261197478500898.a, A198850.P12263170785724297492.a] []

end A198850

/-! ## A198850.P18034666879198198056

`or(8^n-1, 8^n)`
-/

namespace A198850.P18034666879198198056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((8 ^ n : ℤ) - 1) (8 ^ n : ℤ)

end

end A198850.P18034666879198198056

namespace A198850

/-- `or(8^n-1, 8^n)` -/
def P18034666879198198056.Spec : Prop :=
  ∀ n, P18034666879198198056.a n = A198850 n

end A198850

/-! ## A198850.P1467754095226991046

`A126646(3*n)`
-/

namespace A198850.P1467754095226991046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 (3 * n)

end

end A198850.P1467754095226991046

namespace A198850

/-- `A126646(3*n)` -/
def P1467754095226991046.Spec : Prop :=
  ∀ n, P1467754095226991046.a n = A198850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1467754095226991046.correct : P1467754095226991046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198850] [A198850.P1467754095226991046.a, A198850.P12263170785724297492.a] [A126646, A126646.P3746310572697910447.a]

end A198850

/-! ## A198850.P7613711098070438490

`A186575(3*n)`
-/

namespace A198850.P7613711098070438490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186575 (3 * n)

end

end A198850.P7613711098070438490

namespace A198850

/-- `A186575(3*n)` -/
def P7613711098070438490.Spec : Prop :=
  ∀ n, P7613711098070438490.a n = A198850 n

end A198850

/-! ## A198850.P14646329443364593234

`A286521(3*n)`
-/

namespace A198850.P14646329443364593234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286521 (3 * n)

end

end A198850.P14646329443364593234

namespace A198850

/-- `A286521(3*n)` -/
def P14646329443364593234.Spec : Prop :=
  ∀ n, P14646329443364593234.a n = A198850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14646329443364593234.correct : P14646329443364593234.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198850] [A198850.P14646329443364593234.a, A198850.P12263170785724297492.a] [A286521, A286521.P126994347414957647.a]

end A198850

/-! ## A198850.P6462455640139453482

`A290836(3*n)`
-/

namespace A198850.P6462455640139453482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290836 (3 * n)

end

end A198850.P6462455640139453482

namespace A198850

/-- `A290836(3*n)` -/
def P6462455640139453482.Spec : Prop :=
  ∀ n, P6462455640139453482.a n = A198850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6462455640139453482.correct : P6462455640139453482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198850] [A198850.P6462455640139453482.a, A198850.P12263170785724297492.a] [A290836, A290836.P6285221992389236939.a]

end A198850

/-! ## A198850.P131483144684654644

`A290837(3*n)`
-/

namespace A198850.P131483144684654644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290837 (3 * n)

end

end A198850.P131483144684654644

namespace A198850

/-- `A290837(3*n)` -/
def P131483144684654644.Spec : Prop :=
  ∀ n, P131483144684654644.a n = A198850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P131483144684654644.correct : P131483144684654644.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198850] [A198850.P131483144684654644.a, A198850.P12263170785724297492.a] [A290837, A290837.P9845072503493149575.a]

end A198850

/-! ## A198850.P1770255649439799227

`A052551(6*n)`
-/

namespace A198850.P1770255649439799227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 (6 * n)

end

end A198850.P1770255649439799227

namespace A198850

/-- `A052551(6*n)` -/
def P1770255649439799227.Spec : Prop :=
  ∀ n, P1770255649439799227.a n = A198850 n

end A198850

/-! ## A198850.P6326936516053575717

`A052955(6*n)`
-/

namespace A198850.P6326936516053575717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (6 * n)

end

end A198850.P6326936516053575717

namespace A198850

/-- `A052955(6*n)` -/
def P6326936516053575717.Spec : Prop :=
  ∀ n, P6326936516053575717.a n = A198850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6326936516053575717.correct : P6326936516053575717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198850] [A198850.P6326936516053575717.a, A198850.P12263170785724297492.a] [A052955, A052955.P5313474801376957548.a]

end A198850

/-! ## A198850.P3377588411388839106

`A056007(6*n)`
-/

namespace A198850.P3377588411388839106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056007 (6 * n)

end

end A198850.P3377588411388839106

namespace A198850

/-- `A056007(6*n)` -/
def P3377588411388839106.Spec : Prop :=
  ∀ n, P3377588411388839106.a n = A198850 n

end A198850

/-! ## A198850.P11398714914624805394

`A075427(6*n)`
-/

namespace A198850.P11398714914624805394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075427 (6 * n)

end

end A198850.P11398714914624805394

namespace A198850

/-- `A075427(6*n)` -/
def P11398714914624805394.Spec : Prop :=
  ∀ n, P11398714914624805394.a n = A198850 n

end A198850

/-!
# A198851: a(n) = 3*8^n-1.

The programs for A198851, the canonical program `A198851.P14219506504025626034` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198851 has offset 0).

The definition of A198851 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*8^n-1` (program `A198851.P14219506504025626034`, by `A198851.P14219506504025626034.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198851.P14219506504025626034

`3*8^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198851

/-- `3*8^n-1` -/
def P14219506504025626034.Spec : Prop :=
  ∀ n, P14219506504025626034.a n = A198851 n

theorem P14219506504025626034.correct : P14219506504025626034.Spec := by
  intro n
  simp only [A198851]

end A198851

/-! ## A198851.P784973598714661899

`ogf((2+5x)/(1-9x+8x^2))`
-/

namespace A198851.P784973598714661899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 5] [1, -9, 8] n

end

end A198851.P784973598714661899

namespace A198851

/-- `ogf((2+5x)/(1-9x+8x^2))` -/
def P784973598714661899.Spec : Prop :=
  ∀ n, P784973598714661899.a n = A198851 n

/-- Found by the tactic `generating_function`. -/
theorem P784973598714661899.correct : P784973598714661899.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198851, Nat.add_sub_cancel, A198851.P784973598714661899.a, A198851.P14219506504025626034.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198851

/-! ## A198851.P2947083215456962339

`8*a(n-1)+7` with `a(0)=2`
-/

namespace A198851.P2947083215456962339
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  8 * a (n - 1) + 7

end

end A198851.P2947083215456962339

namespace A198851

/-- `8*a(n-1)+7` -/
def P2947083215456962339.Spec : Prop :=
  ∀ n, (P2947083215456962339.a n : ℤ) = A198851 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2947083215456962339.correct : P2947083215456962339.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198851, Nat.add_sub_cancel, A198851.P2947083215456962339.a, A198851.P14219506504025626034.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198851, Nat.add_sub_cancel, A198851.P2947083215456962339.a, A198851.P14219506504025626034.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198851

/-! ## A198851.P9807037553338486291

`record[7+8*T(n-1,k)]` with `a(0)=2`
-/

namespace A198851.P9807037553338486291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  7 + 8 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198851.P9807037553338486291

namespace A198851

/-- `record[7+8*T(n-1,k)]` -/
def P9807037553338486291.Spec : Prop :=
  ∀ n, (P9807037553338486291.a n : ℤ) = A198851 n

end A198851

/-! ## A198851.P73045270028670941

`xor(-(3*8^n), -1)`
-/

namespace A198851.P73045270028670941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(3 * 8 ^ n : ℤ)) (-1)

end

end A198851.P73045270028670941

namespace A198851

/-- `xor(-(3*8^n), -1)` -/
def P73045270028670941.Spec : Prop :=
  ∀ n, P73045270028670941.a n = A198851 n

end A198851

/-! ## A198851.P3709633572738558264

`or(7, 8*a(n-1))` with `a(0)=2`
-/

namespace A198851.P3709633572738558264
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Nat.lor 7 (8 * a (n - 1))

end

end A198851.P3709633572738558264

namespace A198851

/-- `or(7, 8*a(n-1))` -/
def P3709633572738558264.Spec : Prop :=
  ∀ n, (P3709633572738558264.a n : ℤ) = A198851 n

end A198851

/-! ## A198851.P12968962851158065220

`∑[8*a(n-1)]` with `a(0)=2, a(1)=21`
-/

namespace A198851.P12968962851158065220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 21] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198851.P12968962851158065220

namespace A198851

/-- `∑[8*a(n-1)]` -/
def P12968962851158065220.Spec : Prop :=
  ∀ n, (P12968962851158065220.a n : ℤ) = A198851 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12968962851158065220.correct : P12968962851158065220.Spec := by
  sequence_tactic Tactics.keepers_merged [A198851] [A198851.P12968962851158065220.f1, A198851.P12968962851158065220.a, A198851.P14219506504025626034.a] []

end A198851

/-! ## A198851.P5272589554412055700

`A153893(3*n)`
-/

namespace A198851.P5272589554412055700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153893 (3 * n)

end

end A198851.P5272589554412055700

namespace A198851

/-- `A153893(3*n)` -/
def P5272589554412055700.Spec : Prop :=
  ∀ n, P5272589554412055700.a n = A198851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5272589554412055700.correct : P5272589554412055700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198851] [A198851.P5272589554412055700.a, A198851.P14219506504025626034.a] [A153893, A153893.P14487975062432883580.a]

end A198851

/-! ## A198851.P18031039826572777205

`A055010(3*n+1)`
-/

namespace A198851.P18031039826572777205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055010 (3 * n + 1)

end

end A198851.P18031039826572777205

namespace A198851

/-- `A055010(3*n+1)` -/
def P18031039826572777205.Spec : Prop :=
  ∀ n, P18031039826572777205.a n = A198851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18031039826572777205.correct : P18031039826572777205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198851] [A198851.P18031039826572777205.a, A198851.P14219506504025626034.a] [A055010, A055010.P5809687151668349460.a]

end A198851

/-! ## A198851.P9018974704425187728

`A083329(3*n+1)`
-/

namespace A198851.P9018974704425187728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083329 (3 * n + 1)

end

end A198851.P9018974704425187728

namespace A198851

/-- `A083329(3*n+1)` -/
def P9018974704425187728.Spec : Prop :=
  ∀ n, P9018974704425187728.a n = A198851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9018974704425187728.correct : P9018974704425187728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198851] [A198851.P9018974704425187728.a, A198851.P14219506504025626034.a] [A083329, A083329.P4694049377414067129.a]

end A198851

/-! ## A198851.P17568908234111781044

`A266550(3*(n+1))`
-/

namespace A198851.P17568908234111781044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266550 (3 * (n + 1))

end

end A198851.P17568908234111781044

namespace A198851

/-- `A266550(3*(n+1))` -/
def P17568908234111781044.Spec : Prop :=
  ∀ n, P17568908234111781044.a n = A198851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17568908234111781044.correct : P17568908234111781044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198851] [A198851.P17568908234111781044.a, A198851.P14219506504025626034.a] [A266550, A266550.P14581450661997540046.a]

end A198851

/-! ## A198851.P12572159205923649535

`A052955(6*n+1)`
-/

namespace A198851.P12572159205923649535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (6 * n + 1)

end

end A198851.P12572159205923649535

namespace A198851

/-- `A052955(6*n+1)` -/
def P12572159205923649535.Spec : Prop :=
  ∀ n, P12572159205923649535.a n = A198851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12572159205923649535.correct : P12572159205923649535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198851] [A198851.P12572159205923649535.a, A198851.P14219506504025626034.a] [A052955, A052955.P5313474801376957548.a]

end A198851

/-! ## A198851.P5255997497685025578

`abs(1-A007283(3*n))`
-/

namespace A198851.P5255997497685025578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A007283 (3 * n)|

end

end A198851.P5255997497685025578

namespace A198851

/-- `abs(1-A007283(3*n))` -/
def P5255997497685025578.Spec : Prop :=
  ∀ n, P5255997497685025578.a n = A198851 n

end A198851

/-! ## A198851.P1329417447050031695

`A097581(4*n+1+2*n)`
-/

namespace A198851.P1329417447050031695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097581 (4 * n + 1 + 2 * n)

end

end A198851.P1329417447050031695

namespace A198851

/-- `A097581(4*n+1+2*n)` -/
def P1329417447050031695.Spec : Prop :=
  ∀ n, P1329417447050031695.a n = A198851 n

end A198851

/-! ## A198851.P4927081197773548767

`A003073(A017197(n))`
-/

namespace A198851.P4927081197773548767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003073 (A017197 n).toNat

end

end A198851.P4927081197773548767

namespace A198851

/-- `A003073(A017197(n))` -/
def P4927081197773548767.Spec : Prop :=
  ∀ n, P4927081197773548767.a n = A198851 n

end A198851

/-! ## A198851.P8019412477240852330

`A081026(A016933(n))`
-/

namespace A198851.P8019412477240852330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081026 (A016933 n).toNat

end

end A198851.P8019412477240852330

namespace A198851

/-- `A081026(A016933(n))` -/
def P8019412477240852330.Spec : Prop :=
  ∀ n, P8019412477240852330.a n = A198851 n

end A198851

/-! ## A198851.P7963196585629866421

`A165804(A017017(n))`
-/

namespace A198851.P7963196585629866421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165804 (A017017 n).toNat

end

end A198851.P7963196585629866421

namespace A198851

/-- `A165804(A017017(n))` -/
def P7963196585629866421.Spec : Prop :=
  ∀ n, P7963196585629866421.a n = A198851 n

end A198851

/-! ## A198851.P11675794258583148928

`A385396(A063098(n+1))`
-/

namespace A198851.P11675794258583148928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385396 (A063098 (n + 1)).toNat

end

end A198851.P11675794258583148928

namespace A198851

/-- `A385396(A063098(n+1))` -/
def P11675794258583148928.Spec : Prop :=
  ∀ n, P11675794258583148928.a n = A198851 n

end A198851

/-! ## A198851.P14833728550107758641

`A083416(A016957(n)-2)`
-/

namespace A198851.P14833728550107758641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083416 (A016957 n - 2).toNat

end

end A198851.P14833728550107758641

namespace A198851

/-- `A083416(A016957(n)-2)` -/
def P14833728550107758641.Spec : Prop :=
  ∀ n, P14833728550107758641.a n = A198851 n

end A198851

/-! ## A198851.P18252527813815104453

`(A198854(n)-1)/2`
-/

namespace A198851.P18252527813815104453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198854 n - 1 : ℚ) / 2

end

end A198851.P18252527813815104453

namespace A198851

/-- `(A198854(n)-1)/2` -/
def P18252527813815104453.Spec : Prop :=
  ∀ n, P18252527813815104453.a n = (A198851 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18252527813815104453.correct : P18252527813815104453.Spec := by
  intro n
  simp only [A198851, Nat.add_sub_cancel, A198851.P18252527813815104453.a, A198851.P14219506504025626034.a, A198854, A198854.P17957750961830901507.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198851

/-!
# A198852: a(n) = 4*8^n - 1.

The programs for A198852, the canonical program `A198852.P6026599190474071269` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198852 has offset 0).

The definition of A198852 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*8^n-1` (program `A198852.P6026599190474071269`, by `A198852.P6026599190474071269.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198852.P6026599190474071269

`4*8^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198852

/-- `4*8^n-1` -/
def P6026599190474071269.Spec : Prop :=
  ∀ n, P6026599190474071269.a n = A198852 n

theorem P6026599190474071269.correct : P6026599190474071269.Spec := by
  intro n
  simp only [A198852]

end A198852

/-! ## A198852.P7982765762023530131

`ogf((3+4x)/(1-9x+8x^2))`
-/

namespace A198852.P7982765762023530131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 4] [1, -9, 8] n

end

end A198852.P7982765762023530131

namespace A198852

/-- `ogf((3+4x)/(1-9x+8x^2))` -/
def P7982765762023530131.Spec : Prop :=
  ∀ n, P7982765762023530131.a n = A198852 n

/-- Found by the tactic `generating_function`. -/
theorem P7982765762023530131.correct : P7982765762023530131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198852, Nat.add_sub_cancel, A198852.P7982765762023530131.a, A198852.P6026599190474071269.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198852

/-! ## A198852.P10540617462243757819

`8*a(n-1)+7` with `a(0)=3`
-/

namespace A198852.P10540617462243757819
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  8 * a (n - 1) + 7

end

end A198852.P10540617462243757819

namespace A198852

/-- `8*a(n-1)+7` -/
def P10540617462243757819.Spec : Prop :=
  ∀ n, (P10540617462243757819.a n : ℤ) = A198852 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10540617462243757819.correct : P10540617462243757819.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198852, Nat.add_sub_cancel, A198852.P10540617462243757819.a, A198852.P6026599190474071269.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198852, Nat.add_sub_cancel, A198852.P10540617462243757819.a, A198852.P6026599190474071269.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198852

/-! ## A198852.P11656506226415580860

`record[7+8*T(n-1,k)]` with `a(0)=3`
-/

namespace A198852.P11656506226415580860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  7 + 8 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198852.P11656506226415580860

namespace A198852

/-- `record[7+8*T(n-1,k)]` -/
def P11656506226415580860.Spec : Prop :=
  ∀ n, (P11656506226415580860.a n : ℤ) = A198852 n

end A198852

/-! ## A198852.P3121959098095390957

`lcm(8, a(n-1))+7` with `a(0)=3`
-/

namespace A198852.P3121959098095390957
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.lcm 8 (a (n - 1)) + 7

end

end A198852.P3121959098095390957

namespace A198852

/-- `lcm(8, a(n-1))+7` -/
def P3121959098095390957.Spec : Prop :=
  ∀ n, (P3121959098095390957.a n : ℤ) = A198852 n

end A198852

/-! ## A198852.P8784690086965715162

`or(7, 8*a(n-1))` with `a(0)=3`
-/

namespace A198852.P8784690086965715162
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.lor 7 (8 * a (n - 1))

end

end A198852.P8784690086965715162

namespace A198852

/-- `or(7, 8*a(n-1))` -/
def P8784690086965715162.Spec : Prop :=
  ∀ n, (P8784690086965715162.a n : ℤ) = A198852 n

end A198852

/-! ## A198852.P5954748476588371205

`xor(7, 8*a(n-1))` with `a(0)=3`
-/

namespace A198852.P5954748476588371205
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.xor 7 (8 * a (n - 1))

end

end A198852.P5954748476588371205

namespace A198852

/-- `xor(7, 8*a(n-1))` -/
def P5954748476588371205.Spec : Prop :=
  ∀ n, (P5954748476588371205.a n : ℤ) = A198852 n

end A198852

/-! ## A198852.P12080839751607587847

`∑[8*a(n-1)]` with `a(0)=3, a(1)=28`
-/

namespace A198852.P12080839751607587847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 28] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198852.P12080839751607587847

namespace A198852

/-- `∑[8*a(n-1)]` -/
def P12080839751607587847.Spec : Prop :=
  ∀ n, (P12080839751607587847.a n : ℤ) = A198852 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12080839751607587847.correct : P12080839751607587847.Spec := by
  sequence_tactic Tactics.keepers_merged [A198852] [A198852.P12080839751607587847.f1, A198852.P12080839751607587847.a, A198852.P6026599190474071269.a] []

end A198852

/-! ## A198852.P11845045109587964474

`A126646(3*n+1)`
-/

namespace A198852.P11845045109587964474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 (3 * n + 1)

end

end A198852.P11845045109587964474

namespace A198852

/-- `A126646(3*n+1)` -/
def P11845045109587964474.Spec : Prop :=
  ∀ n, P11845045109587964474.a n = A198852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11845045109587964474.correct : P11845045109587964474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198852] [A198852.P11845045109587964474.a, A198852.P6026599190474071269.a] [A126646, A126646.P3746310572697910447.a]

end A198852

/-! ## A198852.P10062112719477395695

`A186575(3*n+1)`
-/

namespace A198852.P10062112719477395695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186575 (3 * n + 1)

end

end A198852.P10062112719477395695

namespace A198852

/-- `A186575(3*n+1)` -/
def P10062112719477395695.Spec : Prop :=
  ∀ n, P10062112719477395695.a n = A198852 n

end A198852

/-! ## A198852.P12351422865843464487

`A286521(3*n+1)`
-/

namespace A198852.P12351422865843464487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286521 (3 * n + 1)

end

end A198852.P12351422865843464487

namespace A198852

/-- `A286521(3*n+1)` -/
def P12351422865843464487.Spec : Prop :=
  ∀ n, P12351422865843464487.a n = A198852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12351422865843464487.correct : P12351422865843464487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198852] [A198852.P12351422865843464487.a, A198852.P6026599190474071269.a] [A286521, A286521.P126994347414957647.a]

end A198852

/-! ## A198852.P18343295201889415494

`A000225(3*n+2)`
-/

namespace A198852.P18343295201889415494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (3 * n + 2)

end

end A198852.P18343295201889415494

namespace A198852

/-- `A000225(3*n+2)` -/
def P18343295201889415494.Spec : Prop :=
  ∀ n, P18343295201889415494.a n = A198852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18343295201889415494.correct : P18343295201889415494.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198852] [A198852.P18343295201889415494.a, A198852.P6026599190474071269.a] [A000225, A000225.P6535533121115206393.a]

end A198852

/-! ## A198852.P13091990934311404950

`A213245(3*n+2)`
-/

namespace A198852.P13091990934311404950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213245 (3 * n + 2)

end

end A198852.P13091990934311404950

namespace A198852

/-- `A213245(3*n+2)` -/
def P13091990934311404950.Spec : Prop :=
  ∀ n, P13091990934311404950.a n = A198852 n

end A198852

/-! ## A198852.P7284367957351822426

`A213248(3*n+2)`
-/

namespace A198852.P7284367957351822426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213248 (3 * n + 2)

end

end A198852.P7284367957351822426

namespace A198852

/-- `A213248(3*n+2)` -/
def P7284367957351822426.Spec : Prop :=
  ∀ n, P7284367957351822426.a n = A198852 n

end A198852

/-! ## A198852.P16081360633223513180

`A255047(3*n+2)`
-/

namespace A198852.P16081360633223513180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 (3 * n + 2)

end

end A198852.P16081360633223513180

namespace A198852

/-- `A255047(3*n+2)` -/
def P16081360633223513180.Spec : Prop :=
  ∀ n, P16081360633223513180.a n = A198852 n

end A198852

/-! ## A198852.P3638982820512633020

`A116601(6*(n+1))`
-/

namespace A198852.P3638982820512633020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116601 (6 * (n + 1))

end

end A198852.P3638982820512633020

namespace A198852

/-- `A116601(6*(n+1))` -/
def P3638982820512633020.Spec : Prop :=
  ∀ n, P3638982820512633020.a n = A198852 n

end A198852

/-! ## A198852.P10520384653116736545

`A239678(3*n+4)`
-/

namespace A198852.P10520384653116736545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239678 (3 * n + 4)

end

end A198852.P10520384653116736545

namespace A198852

/-- `A239678(3*n+4)` -/
def P10520384653116736545.Spec : Prop :=
  ∀ n, P10520384653116736545.a n = A198852 n

end A198852

/-! ## A198852.P17861372670990032235

`A052551(6*n+2)`
-/

namespace A198852.P17861372670990032235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 (6 * n + 2)

end

end A198852.P17861372670990032235

namespace A198852

/-- `A052551(6*n+2)` -/
def P17861372670990032235.Spec : Prop :=
  ∀ n, P17861372670990032235.a n = A198852 n

end A198852

/-! ## A198852.P11001751044872303489

`A075427(6*n+2)`
-/

namespace A198852.P11001751044872303489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075427 (6 * n + 2)

end

end A198852.P11001751044872303489

namespace A198852

/-- `A075427(6*n+2)` -/
def P11001751044872303489.Spec : Prop :=
  ∀ n, P11001751044872303489.a n = A198852 n

end A198852

/-! ## A198852.P6791331600116473342

`A087100(6*n+3)`
-/

namespace A198852.P6791331600116473342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087100 (6 * n + 3)

end

end A198852.P6791331600116473342

namespace A198852

/-- `A087100(6*n+3)` -/
def P6791331600116473342.Spec : Prop :=
  ∀ n, P6791331600116473342.a n = A198852 n

end A198852

/-!
# A198853: a(n) = 5*8^n - 1.

The programs for A198853, the canonical program `A198853.P18265129350458378544` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198853 has offset 0).

The definition of A198853 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*8^n-1` (program `A198853.P18265129350458378544`, by `A198853.P18265129350458378544.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198853.P18265129350458378544

`5*8^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198853

/-- `5*8^n-1` -/
def P18265129350458378544.Spec : Prop :=
  ∀ n, P18265129350458378544.a n = A198853 n

theorem P18265129350458378544.correct : P18265129350458378544.Spec := by
  intro n
  simp only [A198853]

end A198853

/-! ## A198853.P2482668870391442050

`ogf((4+3x)/(1-9x+8x^2))`
-/

namespace A198853.P2482668870391442050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 3] [1, -9, 8] n

end

end A198853.P2482668870391442050

namespace A198853

/-- `ogf((4+3x)/(1-9x+8x^2))` -/
def P2482668870391442050.Spec : Prop :=
  ∀ n, P2482668870391442050.a n = A198853 n

/-- Found by the tactic `generating_function`. -/
theorem P2482668870391442050.correct : P2482668870391442050.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198853, Nat.add_sub_cancel, A198853.P2482668870391442050.a, A198853.P18265129350458378544.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198853

/-! ## A198853.P586518387557029754

`8*a(n-1)+7` with `a(0)=4`
-/

namespace A198853.P586518387557029754
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  8 * a (n - 1) + 7

end

end A198853.P586518387557029754

namespace A198853

/-- `8*a(n-1)+7` -/
def P586518387557029754.Spec : Prop :=
  ∀ n, (P586518387557029754.a n : ℤ) = A198853 n

/-- Found by the tactic `recursion_induction`. -/
theorem P586518387557029754.correct : P586518387557029754.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198853, Nat.add_sub_cancel, A198853.P586518387557029754.a, A198853.P18265129350458378544.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198853, Nat.add_sub_cancel, A198853.P586518387557029754.a, A198853.P18265129350458378544.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198853

/-! ## A198853.P13366161239952071144

`xor(-(5*8^n), -1)`
-/

namespace A198853.P13366161239952071144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(5 * 8 ^ n : ℤ)) (-1)

end

end A198853.P13366161239952071144

namespace A198853

/-- `xor(-(5*8^n), -1)` -/
def P13366161239952071144.Spec : Prop :=
  ∀ n, P13366161239952071144.a n = A198853 n

end A198853

/-! ## A198853.P2208413815781342317

`or(7, 8*a(n-1))` with `a(0)=4`
-/

namespace A198853.P2208413815781342317
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  Nat.lor 7 (8 * a (n - 1))

end

end A198853.P2208413815781342317

namespace A198853

/-- `or(7, 8*a(n-1))` -/
def P2208413815781342317.Spec : Prop :=
  ∀ n, (P2208413815781342317.a n : ℤ) = A198853 n

end A198853

/-! ## A198853.P5749112281918027163

`∑[8*a(n-1)]` with `a(0)=4, a(1)=35`
-/

namespace A198853.P5749112281918027163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 35] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198853.P5749112281918027163

namespace A198853

/-- `∑[8*a(n-1)]` -/
def P5749112281918027163.Spec : Prop :=
  ∀ n, (P5749112281918027163.a n : ℤ) = A198853 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5749112281918027163.correct : P5749112281918027163.Spec := by
  sequence_tactic Tactics.keepers_merged [A198853] [A198853.P5749112281918027163.f1, A198853.P5749112281918027163.a, A198853.P18265129350458378544.a] []

end A198853

/-! ## A198853.P12733856566895372795

`A153894(3*n)`
-/

namespace A198853.P12733856566895372795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153894 (3 * n)

end

end A198853.P12733856566895372795

namespace A198853

/-- `A153894(3*n)` -/
def P12733856566895372795.Spec : Prop :=
  ∀ n, P12733856566895372795.a n = A198853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12733856566895372795.correct : P12733856566895372795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198853] [A198853.P12733856566895372795.a, A198853.P18265129350458378544.a] [A153894, A153894.P17894482557759526959.a]

end A198853

/-! ## A198853.P10511424220056891863

`A010737(6*n)`
-/

namespace A198853.P10511424220056891863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010737 (6 * n)

end

end A198853.P10511424220056891863

namespace A198853

/-- `A010737(6*n)` -/
def P10511424220056891863.Spec : Prop :=
  ∀ n, P10511424220056891863.a n = A198853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10511424220056891863.correct : P10511424220056891863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198853] [A198853.P10511424220056891863.a, A198853.P18265129350458378544.a] [A010737, A010737.P13777477745647551937.a]

end A198853

/-! ## A198853.P7939994623564774209

`A052549(3*n+1)`
-/

namespace A198853.P7939994623564774209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052549 (3 * n + 1)

end

end A198853.P7939994623564774209

namespace A198853

/-- `A052549(3*n+1)` -/
def P7939994623564774209.Spec : Prop :=
  ∀ n, P7939994623564774209.a n = A198853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7939994623564774209.correct : P7939994623564774209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198853] [A198853.P7939994623564774209.a, A198853.P18265129350458378544.a] [A052549, A052549.P17972618579142578720.a]

end A198853

/-! ## A198853.P15192895876526099630

`A054135(3*n+2)`
-/

namespace A198853.P15192895876526099630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054135 (3 * n + 2)

end

end A198853.P15192895876526099630

namespace A198853

/-- `A054135(3*n+2)` -/
def P15192895876526099630.Spec : Prop :=
  ∀ n, P15192895876526099630.a n = A198853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15192895876526099630.correct : P15192895876526099630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198853] [A198853.P15192895876526099630.a, A198853.P18265129350458378544.a] [A054135, A054135.P16289248508672803890.a]

end A198853

/-! ## A198853.P1852519747048799758

`(A198857(n)-1)/2`
-/

namespace A198853.P1852519747048799758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198857 n - 1 : ℚ) / 2

end

end A198853.P1852519747048799758

namespace A198853

/-- `(A198857(n)-1)/2` -/
def P1852519747048799758.Spec : Prop :=
  ∀ n, P1852519747048799758.a n = (A198853 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1852519747048799758.correct : P1852519747048799758.Spec := by
  intro n
  simp only [A198853, Nat.add_sub_cancel, A198853.P1852519747048799758.a, A198853.P18265129350458378544.a, A198857, A198857.P4050123858771107401.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198853

/-! ## A198853.P14632168926621877731

`(A199557(n)-3)/2`
-/

namespace A198853.P14632168926621877731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199557 n - 3 : ℚ) / 2

end

end A198853.P14632168926621877731

namespace A198853

/-- `(A199557(n)-3)/2` -/
def P14632168926621877731.Spec : Prop :=
  ∀ n, P14632168926621877731.a n = (A198853 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14632168926621877731.correct : P14632168926621877731.Spec := by
  intro n
  simp only [A198853, Nat.add_sub_cancel, A198853.P14632168926621877731.a, A198853.P18265129350458378544.a, A199557, A199557.P16269042401603288826.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198853

/-! ## A198853.P15731857163179929291

`A131051(3*(n+1))/2`
-/

namespace A198853.P15731857163179929291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131051 (3 * (n + 1)) : ℚ) / 2

end

end A198853.P15731857163179929291

namespace A198853

/-- `A131051(3*(n+1))/2` -/
def P15731857163179929291.Spec : Prop :=
  ∀ n, P15731857163179929291.a n = (A198853 n : ℚ)

end A198853

/-! ## A198853.P5294325023248702245

`A134062(3*n+1)/2`
-/

namespace A198853.P5294325023248702245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134062 (3 * n + 1) : ℚ) / 2

end

end A198853.P5294325023248702245

namespace A198853

/-- `A134062(3*n+1)/2` -/
def P5294325023248702245.Spec : Prop :=
  ∀ n, P5294325023248702245.a n = (A198853 n : ℚ)

end A198853

/-! ## A198853.P13475497015132225628

`A270810(3*n+4)/4`
-/

namespace A198853.P13475497015132225628
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A270810 (3 * n + 4) : ℚ) / 4

end

end A198853.P13475497015132225628

namespace A198853

/-- `A270810(3*n+4)/4` -/
def P13475497015132225628.Spec : Prop :=
  ∀ n, P13475497015132225628.a n = (A198853 n : ℚ)

end A198853

/-! ## A198853.P2099736532835136372

`A165804(A017041(n))`
-/

namespace A198853.P2099736532835136372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165804 (A017041 n).toNat

end

end A198853.P2099736532835136372

namespace A198853

/-- `A165804(A017041(n))` -/
def P2099736532835136372.Spec : Prop :=
  ∀ n, P2099736532835136372.a n = A198853 n

end A198853

/-! ## A198853.P1228510413836335889

`A385396(A017581(n))`
-/

namespace A198853.P1228510413836335889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385396 (A017581 n).toNat

end

end A198853.P1228510413836335889

namespace A198853

/-- `A385396(A017581(n))` -/
def P1228510413836335889.Spec : Prop :=
  ∀ n, P1228510413836335889.a n = A198853 n

end A198853

/-! ## A198853.P17243346246937872252

`∩[A153894(n), A165804(n+1)]`
-/

namespace A198853.P17243346246937872252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153894 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165804 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A198853.P17243346246937872252

namespace A198853

/-- `∩[A153894(n), A165804(n+1)]` -/
def P17243346246937872252.Spec : Prop :=
  ∀ n, (P17243346246937872252.a n : ℤ) = A198853 n

end A198853

/-!
# A198854: a(n) = 6*8^n-1.

The programs for A198854, the canonical program `A198854.P17957750961830901507` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198854 has offset 0).

The definition of A198854 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*8^n-1` (program `A198854.P17957750961830901507`, by `A198854.P17957750961830901507.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198854.P17957750961830901507

`6*8^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198854

/-- `6*8^n-1` -/
def P17957750961830901507.Spec : Prop :=
  ∀ n, P17957750961830901507.a n = A198854 n

theorem P17957750961830901507.correct : P17957750961830901507.Spec := by
  intro n
  simp only [A198854]

end A198854

/-! ## A198854.P16352007512257174709

`ogf((5+2x)/(1-9x+8x^2))`
-/

namespace A198854.P16352007512257174709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 2] [1, -9, 8] n

end

end A198854.P16352007512257174709

namespace A198854

/-- `ogf((5+2x)/(1-9x+8x^2))` -/
def P16352007512257174709.Spec : Prop :=
  ∀ n, P16352007512257174709.a n = A198854 n

/-- Found by the tactic `generating_function`. -/
theorem P16352007512257174709.correct : P16352007512257174709.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198854, Nat.add_sub_cancel, A198854.P16352007512257174709.a, A198854.P17957750961830901507.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198854

/-! ## A198854.P17074291614011071136

`8*a(n-1)+7` with `a(0)=5`
-/

namespace A198854.P17074291614011071136
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  8 * a (n - 1) + 7

end

end A198854.P17074291614011071136

namespace A198854

/-- `8*a(n-1)+7` -/
def P17074291614011071136.Spec : Prop :=
  ∀ n, (P17074291614011071136.a n : ℤ) = A198854 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17074291614011071136.correct : P17074291614011071136.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198854, Nat.add_sub_cancel, A198854.P17074291614011071136.a, A198854.P17957750961830901507.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198854, Nat.add_sub_cancel, A198854.P17074291614011071136.a, A198854.P17957750961830901507.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198854

/-! ## A198854.P15886965778117276956

`record[7+8*T(n-1,k)]` with `a(0)=5`
-/

namespace A198854.P15886965778117276956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5] fun n f1 =>
  7 + 8 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198854.P15886965778117276956

namespace A198854

/-- `record[7+8*T(n-1,k)]` -/
def P15886965778117276956.Spec : Prop :=
  ∀ n, (P15886965778117276956.a n : ℤ) = A198854 n

end A198854

/-! ## A198854.P5667474787032048649

`xor(-(6*8^n), -1)`
-/

namespace A198854.P5667474787032048649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(6 * 8 ^ n : ℤ)) (-1)

end

end A198854.P5667474787032048649

namespace A198854

/-- `xor(-(6*8^n), -1)` -/
def P5667474787032048649.Spec : Prop :=
  ∀ n, P5667474787032048649.a n = A198854 n

end A198854

/-! ## A198854.P271480061612641991

`lcm(8, a(n-1))+7` with `a(0)=5`
-/

namespace A198854.P271480061612641991
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  Nat.lcm 8 (a (n - 1)) + 7

end

end A198854.P271480061612641991

namespace A198854

/-- `lcm(8, a(n-1))+7` -/
def P271480061612641991.Spec : Prop :=
  ∀ n, (P271480061612641991.a n : ℤ) = A198854 n

end A198854

/-! ## A198854.P6731214007517627892

`or(7, 8*a(n-1))` with `a(0)=5`
-/

namespace A198854.P6731214007517627892
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  Nat.lor 7 (8 * a (n - 1))

end

end A198854.P6731214007517627892

namespace A198854

/-- `or(7, 8*a(n-1))` -/
def P6731214007517627892.Spec : Prop :=
  ∀ n, (P6731214007517627892.a n : ℤ) = A198854 n

end A198854

/-! ## A198854.P4787803403696268651

`∑[8*a(n-1)]` with `a(0)=5, a(1)=42`
-/

namespace A198854.P4787803403696268651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 42] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198854.P4787803403696268651

namespace A198854

/-- `∑[8*a(n-1)]` -/
def P4787803403696268651.Spec : Prop :=
  ∀ n, (P4787803403696268651.a n : ℤ) = A198854 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4787803403696268651.correct : P4787803403696268651.Spec := by
  sequence_tactic Tactics.keepers_merged [A198854] [A198854.P4787803403696268651.f1, A198854.P4787803403696268651.a, A198854.P17957750961830901507.a] []

end A198854

/-! ## A198854.P816283400997886757

`A052940(3*n+1)`
-/

namespace A198854.P816283400997886757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052940 (3 * n + 1)

end

end A198854.P816283400997886757

namespace A198854

/-- `A052940(3*n+1)` -/
def P816283400997886757.Spec : Prop :=
  ∀ n, P816283400997886757.a n = A198854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P816283400997886757.correct : P816283400997886757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198854] [A198854.P816283400997886757.a, A198854.P17957750961830901507.a] [A052940, A052940.P7058618808239715527.a]

end A198854

/-! ## A198854.P6190963830262237926

`A153893(3*n+1)`
-/

namespace A198854.P6190963830262237926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153893 (3 * n + 1)

end

end A198854.P6190963830262237926

namespace A198854

/-- `A153893(3*n+1)` -/
def P6190963830262237926.Spec : Prop :=
  ∀ n, P6190963830262237926.a n = A198854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6190963830262237926.correct : P6190963830262237926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198854] [A198854.P6190963830262237926.a, A198854.P17957750961830901507.a] [A153893, A153893.P14487975062432883580.a]

end A198854

/-! ## A198854.P11360189860400102847

`A055010(3*n+2)`
-/

namespace A198854.P11360189860400102847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055010 (3 * n + 2)

end

end A198854.P11360189860400102847

namespace A198854

/-- `A055010(3*n+2)` -/
def P11360189860400102847.Spec : Prop :=
  ∀ n, P11360189860400102847.a n = A198854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11360189860400102847.correct : P11360189860400102847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198854] [A198854.P11360189860400102847.a, A198854.P17957750961830901507.a] [A055010, A055010.P5809687151668349460.a]

end A198854

/-! ## A198854.P13540693430999692592

`A083329(3*n+2)`
-/

namespace A198854.P13540693430999692592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083329 (3 * n + 2)

end

end A198854.P13540693430999692592

namespace A198854

/-- `A083329(3*n+2)` -/
def P13540693430999692592.Spec : Prop :=
  ∀ n, P13540693430999692592.a n = A198854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13540693430999692592.correct : P13540693430999692592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198854] [A198854.P13540693430999692592.a, A198854.P17957750961830901507.a] [A083329, A083329.P4694049377414067129.a]

end A198854

/-! ## A198854.P1416876656941763048

`A290114(3*n+2)`
-/

namespace A198854.P1416876656941763048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290114 (3 * n + 2)

end

end A198854.P1416876656941763048

namespace A198854

/-- `A290114(3*n+2)` -/
def P1416876656941763048.Spec : Prop :=
  ∀ n, P1416876656941763048.a n = A198854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1416876656941763048.correct : P1416876656941763048.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198854] [A198854.P1416876656941763048.a, A198854.P17957750961830901507.a] [A290114, A290114.P18261043994628863072.a]

end A198854

/-! ## A198854.P3793854447724441840

`A052955(6*n+3)`
-/

namespace A198854.P3793854447724441840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (6 * n + 3)

end

end A198854.P3793854447724441840

namespace A198854

/-- `A052955(6*n+3)` -/
def P3793854447724441840.Spec : Prop :=
  ∀ n, P3793854447724441840.a n = A198854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3793854447724441840.correct : P3793854447724441840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198854] [A198854.P3793854447724441840.a, A198854.P17957750961830901507.a] [A052955, A052955.P5313474801376957548.a]

end A198854

/-! ## A198854.P9263756000314273887

`A097581(6*n+3)`
-/

namespace A198854.P9263756000314273887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097581 (6 * n + 3)

end

end A198854.P9263756000314273887

namespace A198854

/-- `A097581(6*n+3)` -/
def P9263756000314273887.Spec : Prop :=
  ∀ n, P9263756000314273887.a n = A198854 n

end A198854

/-! ## A198854.P14825587163794802305

`A266550(3*(n+1)+1)`
-/

namespace A198854.P14825587163794802305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266550 (3 * (n + 1) + 1)

end

end A198854.P14825587163794802305

namespace A198854

/-- `A266550(3*(n+1)+1)` -/
def P14825587163794802305.Spec : Prop :=
  ∀ n, P14825587163794802305.a n = A198854 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P14825587163794802305.correct : P14825587163794802305.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A198854] [A198854.P14825587163794802305.a, A198854.P17957750961830901507.a] [A266550, A266550.P14581450661997540046.a]

end A198854

/-! ## A198854.P6885478422569114418

`A296953(3*(n+1))/2`
-/

namespace A198854.P6885478422569114418
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A296953 (3 * (n + 1)) : ℚ) / 2

end

end A198854.P6885478422569114418

namespace A198854

/-- `A296953(3*(n+1))/2` -/
def P6885478422569114418.Spec : Prop :=
  ∀ n, P6885478422569114418.a n = (A198854 n : ℚ)

end A198854

/-! ## A198854.P2184703410539786602

`A369491(3*(n+1))/2`
-/

namespace A198854.P2184703410539786602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A369491 (3 * (n + 1)) : ℚ) / 2

end

end A198854.P2184703410539786602

namespace A198854

/-- `A369491(3*(n+1))/2` -/
def P2184703410539786602.Spec : Prop :=
  ∀ n, P2184703410539786602.a n = (A198854 n : ℚ)

end A198854

/-! ## A198854.P1725449047274913410

`A385396(6*(2*n+1))`
-/

namespace A198854.P1725449047274913410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385396 (6 * (2 * n + 1))

end

end A198854.P1725449047274913410

namespace A198854

/-- `A385396(6*(2*n+1))` -/
def P1725449047274913410.Spec : Prop :=
  ∀ n, P1725449047274913410.a n = A198854 n

end A198854

/-! ## A198854.P14260093539318609097

`A003073(A017233(n))`
-/

namespace A198854.P14260093539318609097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003073 (A017233 n).toNat

end

end A198854.P14260093539318609097

namespace A198854

/-- `A003073(A017233(n))` -/
def P14260093539318609097.Spec : Prop :=
  ∀ n, P14260093539318609097.a n = A198854 n

end A198854

/-!
# A198855: a(n) = 7*8^n - 1.

The programs for A198855, the canonical program `A198855.P2327602423510526595` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198855 has offset 0).

The definition of A198855 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*8^n-1` (program `A198855.P2327602423510526595`, by `A198855.P2327602423510526595.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198855.P2327602423510526595

`7*8^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198855

/-- `7*8^n-1` -/
def P2327602423510526595.Spec : Prop :=
  ∀ n, P2327602423510526595.a n = A198855 n

theorem P2327602423510526595.correct : P2327602423510526595.Spec := by
  intro n
  simp only [A198855]

end A198855

/-! ## A198855.P215114689882883489

`ogf((6+x)/(1-9x+8x^2))`
-/

namespace A198855.P215114689882883489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 1] [1, -9, 8] n

end

end A198855.P215114689882883489

namespace A198855

/-- `ogf((6+x)/(1-9x+8x^2))` -/
def P215114689882883489.Spec : Prop :=
  ∀ n, P215114689882883489.a n = A198855 n

/-- Found by the tactic `generating_function`. -/
theorem P215114689882883489.correct : P215114689882883489.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198855, Nat.add_sub_cancel, A198855.P215114689882883489.a, A198855.P2327602423510526595.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198855

/-! ## A198855.P11519174283267862849

`8*a(n-1)+7` with `a(0)=6`
-/

namespace A198855.P11519174283267862849
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  8 * a (n - 1) + 7

end

end A198855.P11519174283267862849

namespace A198855

/-- `8*a(n-1)+7` -/
def P11519174283267862849.Spec : Prop :=
  ∀ n, (P11519174283267862849.a n : ℤ) = A198855 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11519174283267862849.correct : P11519174283267862849.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198855, Nat.add_sub_cancel, A198855.P11519174283267862849.a, A198855.P2327602423510526595.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198855, Nat.add_sub_cancel, A198855.P11519174283267862849.a, A198855.P2327602423510526595.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198855

/-! ## A198855.P13256327666845749445

`or(Δ[8^n]-1, n)`
-/

namespace A198855.P13256327666845749445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1) (n : ℤ)

end

end A198855.P13256327666845749445

namespace A198855

/-- `or(Δ[8^n]-1, n)` -/
def P13256327666845749445.Spec : Prop :=
  ∀ n, P13256327666845749445.a n = A198855 n

end A198855

/-! ## A198855.P15792167588971291124

`Δ[xor(4, 8^n)-n]`
-/

namespace A198855.P15792167588971291124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 4 (8 ^ n) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198855.P15792167588971291124

namespace A198855

/-- `Δ[xor(4, 8^n)-n]` -/
def P15792167588971291124.Spec : Prop :=
  ∀ n, P15792167588971291124.a n = A198855 n

end A198855

/-! ## A198855.P7296861489324979230

`Δ[8^n-gcd(n, n)]`
-/

namespace A198855.P7296861489324979230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ n : ℤ) - (Nat.gcd n n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198855.P7296861489324979230

namespace A198855

/-- `Δ[8^n-gcd(n, n)]` -/
def P7296861489324979230.Spec : Prop :=
  ∀ n, P7296861489324979230.a n = A198855 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P7296861489324979230.correct : P7296861489324979230.Spec := by
  intro n
  simp only [A198855, Nat.add_sub_cancel, A198855.P7296861489324979230.f1, A198855.P7296861489324979230.a, A198855.P2327602423510526595.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A198855

/-! ## A198855.P14254206901001623016

`xor(-(7*8^n), -1)`
-/

namespace A198855.P14254206901001623016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-(7 * 8 ^ n : ℤ)) (-1)

end

end A198855.P14254206901001623016

namespace A198855

/-- `xor(-(7*8^n), -1)` -/
def P14254206901001623016.Spec : Prop :=
  ∀ n, P14254206901001623016.a n = A198855 n

end A198855

/-! ## A198855.P2789529059995671551

`∑[8*a(n-1)]` with `a(0)=6, a(1)=49`
-/

namespace A198855.P2789529059995671551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 49] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198855.P2789529059995671551

namespace A198855

/-- `∑[8*a(n-1)]` -/
def P2789529059995671551.Spec : Prop :=
  ∀ n, (P2789529059995671551.a n : ℤ) = A198855 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2789529059995671551.correct : P2789529059995671551.Spec := by
  sequence_tactic Tactics.keepers_merged [A198855] [A198855.P2789529059995671551.f1, A198855.P2789529059995671551.a, A198855.P2327602423510526595.a] []

end A198855

/-! ## A198855.P13661244446291242334

`Δ[8*a(n-1)]-1` with `a(0)=1`
-/

namespace A198855.P13661244446291242334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1

end

end A198855.P13661244446291242334

namespace A198855

/-- `Δ[8*a(n-1)]-1` -/
def P13661244446291242334.Spec : Prop :=
  ∀ n, P13661244446291242334.a n = A198855 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13661244446291242334.correct : P13661244446291242334.Spec := by
  sequence_tactic Tactics.keepers_merged [A198855] [A198855.P13661244446291242334.f1, A198855.P13661244446291242334.a, A198855.P2327602423510526595.a] []

end A198855

/-! ## A198855.P11703102489642187785

`Δ[A024089(n)]`
-/

namespace A198855.P11703102489642187785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024089 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198855.P11703102489642187785

namespace A198855

/-- `Δ[A024089(n)]` -/
def P11703102489642187785.Spec : Prop :=
  ∀ n, P11703102489642187785.a n = A198855 n

/-- Found by the tactic `unfold_references`. -/
theorem P11703102489642187785.correct : P11703102489642187785.Spec := by
  intro n
  simp only [A198855, Nat.add_sub_cancel, A198855.P11703102489642187785.f1, A198855.P11703102489642187785.a, A198855.P2327602423510526595.a, A024089, A024089.P6271714123966524924.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A198855

/-! ## A198855.P16084671182909683156

`A086224(3*n)`
-/

namespace A198855.P16084671182909683156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086224 (3 * n)

end

end A198855.P16084671182909683156

namespace A198855

/-- `A086224(3*n)` -/
def P16084671182909683156.Spec : Prop :=
  ∀ n, P16084671182909683156.a n = A198855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16084671182909683156.correct : P16084671182909683156.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198855] [A198855.P16084671182909683156.a, A198855.P2327602423510526595.a] [A086224, A086224.P17314597759689141407.a]

end A198855

/-! ## A198855.P10016684672479559865

`∑[A055847(n+1)]`
-/

namespace A198855.P10016684672479559865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055847 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198855.P10016684672479559865

namespace A198855

/-- `∑[A055847(n+1)]` -/
def P10016684672479559865.Spec : Prop :=
  ∀ n, P10016684672479559865.a n = A198855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10016684672479559865.correct : P10016684672479559865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198855] [A198855.P10016684672479559865.f1, A198855.P10016684672479559865.a, A198855.P2327602423510526595.a] [A055847, A055847.P7468228781556491487.a]

end A198855

/-! ## A198855.P16636392441081665473

`∑[abs(Δ[A055274(n)])]`
-/

namespace A198855.P16636392441081665473
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055274 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198855.P16636392441081665473

namespace A198855

/-- `∑[abs(Δ[A055274(n)])]` -/
def P16636392441081665473.Spec : Prop :=
  ∀ n, P16636392441081665473.a n = A198855 n

end A198855

/-! ## A198855.P7004763241225122999

`A267604(3*n+2)`
-/

namespace A198855.P7004763241225122999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267604 (3 * n + 2)

end

end A198855.P7004763241225122999

namespace A198855

/-- `A267604(3*n+2)` -/
def P7004763241225122999.Spec : Prop :=
  ∀ n, P7004763241225122999.a n = A198855 n

end A198855

/-! ## A198855.P7394195744542487238

`A010737(6*n+1)`
-/

namespace A198855.P7394195744542487238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010737 (6 * n + 1)

end

end A198855.P7394195744542487238

namespace A198855

/-- `A010737(6*n+1)` -/
def P7394195744542487238.Spec : Prop :=
  ∀ n, P7394195744542487238.a n = A198855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7394195744542487238.correct : P7394195744542487238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198855] [A198855.P7394195744542487238.a, A198855.P2327602423510526595.a] [A010737, A010737.P13777477745647551937.a]

end A198855

/-! ## A198855.P709159976940550340

`A165804(7*(n+1))`
-/

namespace A198855.P709159976940550340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165804 (7 * (n + 1))

end

end A198855.P709159976940550340

namespace A198855

/-- `A165804(7*(n+1))` -/
def P709159976940550340.Spec : Prop :=
  ∀ n, P709159976940550340.a n = A198855 n

end A198855

/-! ## A198855.P8032201572683383826

`A026622(3*(n+1))/2`
-/

namespace A198855.P8032201572683383826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026622 (3 * (n + 1)) : ℚ) / 2

end

end A198855.P8032201572683383826

namespace A198855

/-- `A026622(3*(n+1))/2` -/
def P8032201572683383826.Spec : Prop :=
  ∀ n, P8032201572683383826.a n = (A198855 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8032201572683383826.correct : P8032201572683383826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198855] [A198855.P8032201572683383826.a, A198855.P2327602423510526595.a] [A026622, A026622.P7535639641386584913.a]

end A198855

/-! ## A198855.P8923191098316332836

`A385396(A017605(n))`
-/

namespace A198855.P8923191098316332836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385396 (A017605 n).toNat

end

end A198855.P8923191098316332836

namespace A198855

/-- `A385396(A017605(n))` -/
def P8923191098316332836.Spec : Prop :=
  ∀ n, P8923191098316332836.a n = A198855 n

end A198855

/-! ## A198855.P5763716800681928455

`∩[A086224(n), A165804(n+1)]`
-/

namespace A198855.P5763716800681928455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086224 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165804 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A198855.P5763716800681928455

namespace A198855

/-- `∩[A086224(n), A165804(n+1)]` -/
def P5763716800681928455.Spec : Prop :=
  ∀ n, (P5763716800681928455.a n : ℤ) = A198855 n

end A198855

/-!
# A198856: a(n) = 9*8^n - 1.

The programs for A198856, the canonical program `A198856.P9243904641892117803` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198856 has offset 0).

The definition of A198856 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*8^n-1` (program `A198856.P9243904641892117803`, by `A198856.P9243904641892117803.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198856.P9243904641892117803

`9*8^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198856

/-- `9*8^n-1` -/
def P9243904641892117803.Spec : Prop :=
  ∀ n, P9243904641892117803.a n = A198856 n

theorem P9243904641892117803.correct : P9243904641892117803.Spec := by
  intro n
  simp only [A198856]

end A198856

/-! ## A198856.P4517332043868238554

`ogf((8-x)/(1-9x+8x^2))`
-/

namespace A198856.P4517332043868238554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -1] [1, -9, 8] n

end

end A198856.P4517332043868238554

namespace A198856

/-- `ogf((8-x)/(1-9x+8x^2))` -/
def P4517332043868238554.Spec : Prop :=
  ∀ n, P4517332043868238554.a n = A198856 n

/-- Found by the tactic `generating_function`. -/
theorem P4517332043868238554.correct : P4517332043868238554.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198856, Nat.add_sub_cancel, A198856.P4517332043868238554.a, A198856.P9243904641892117803.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198856

/-! ## A198856.P6634312023392005122

`8*a(n-1)+7` with `a(0)=8`
-/

namespace A198856.P6634312023392005122
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [8] fun n a =>
  8 * a (n - 1) + 7

end

end A198856.P6634312023392005122

namespace A198856

/-- `8*a(n-1)+7` -/
def P6634312023392005122.Spec : Prop :=
  ∀ n, (P6634312023392005122.a n : ℤ) = A198856 n

/-- Found by the tactic `recursion_induction`. -/
theorem P6634312023392005122.correct : P6634312023392005122.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198856, Nat.add_sub_cancel, A198856.P6634312023392005122.a, A198856.P9243904641892117803.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198856, Nat.add_sub_cancel, A198856.P6634312023392005122.a, A198856.P9243904641892117803.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198856

/-! ## A198856.P14633989978837308073

`or(7, 8*a(n-1))` with `a(0)=8`
-/

namespace A198856.P14633989978837308073
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [8] fun n a =>
  Nat.lor 7 (8 * a (n - 1))

end

end A198856.P14633989978837308073

namespace A198856

/-- `or(7, 8*a(n-1))` -/
def P14633989978837308073.Spec : Prop :=
  ∀ n, (P14633989978837308073.a n : ℤ) = A198856 n

end A198856

/-! ## A198856.P3823111381475451588

`xor(7, 8*a(n-1))` with `a(0)=8`
-/

namespace A198856.P3823111381475451588
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [8] fun n a =>
  Nat.xor 7 (8 * a (n - 1))

end

end A198856.P3823111381475451588

namespace A198856

/-- `xor(7, 8*a(n-1))` -/
def P3823111381475451588.Spec : Prop :=
  ∀ n, (P3823111381475451588.a n : ℤ) = A198856 n

end A198856

/-! ## A198856.P3310171702887057459

`∑[8*a(n-1)]` with `a(0)=8, a(1)=63`
-/

namespace A198856.P3310171702887057459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 63] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198856.P3310171702887057459

namespace A198856

/-- `∑[8*a(n-1)]` -/
def P3310171702887057459.Spec : Prop :=
  ∀ n, (P3310171702887057459.a n : ℤ) = A198856 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3310171702887057459.correct : P3310171702887057459.Spec := by
  sequence_tactic Tactics.keepers_merged [A198856] [A198856.P3310171702887057459.f1, A198856.P3310171702887057459.a, A198856.P9243904641892117803.a] []

end A198856

/-! ## A198856.P3139003867643375139

`abs(2-A199556(n))`
-/

namespace A198856.P3139003867643375139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A199556 n|

end

end A198856.P3139003867643375139

namespace A198856

/-- `abs(2-A199556(n))` -/
def P3139003867643375139.Spec : Prop :=
  ∀ n, P3139003867643375139.a n = A198856 n

end A198856

/-! ## A198856.P7050761648267697730

`Δ[A238276(n)-n]`
-/

namespace A198856.P7050761648267697730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238276 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198856.P7050761648267697730

namespace A198856

/-- `Δ[A238276(n)-n]` -/
def P7050761648267697730.Spec : Prop :=
  ∀ n, P7050761648267697730.a n = A198856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7050761648267697730.correct : P7050761648267697730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198856] [A198856.P7050761648267697730.f1, A198856.P7050761648267697730.a, A198856.P9243904641892117803.a] [A238276, A238276.P918627816755112348.a]

end A198856

/-! ## A198856.P1881676707629229775

`∑[abs(Δ[A003951(n)])]`
-/

namespace A198856.P1881676707629229775
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003951 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198856.P1881676707629229775

namespace A198856

/-- `∑[abs(Δ[A003951(n)])]` -/
def P1881676707629229775.Spec : Prop :=
  ∀ n, P1881676707629229775.a n = A198856 n

end A198856

/-! ## A198856.P732930107797225884

`A052996(3*n+2)`
-/

namespace A198856.P732930107797225884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052996 (3 * n + 2)

end

end A198856.P732930107797225884

namespace A198856

/-- `A052996(3*n+2)` -/
def P732930107797225884.Spec : Prop :=
  ∀ n, P732930107797225884.a n = A198856 n

end A198856

/-! ## A198856.P9391589214658408152

`Δ[1-n-A165760(n)]`
-/

namespace A198856.P9391589214658408152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ) - A165760 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198856.P9391589214658408152

namespace A198856

/-- `Δ[1-n-A165760(n)]` -/
def P9391589214658408152.Spec : Prop :=
  ∀ n, P9391589214658408152.a n = A198856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9391589214658408152.correct : P9391589214658408152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198856] [A198856.P9391589214658408152.f1, A198856.P9391589214658408152.a, A198856.P9243904641892117803.a] [A165760, A165760.P7576848393789180957.a]

end A198856

/-! ## A198856.P7330880648244545679

`∑[A055274(n+1)+A055274(n)]`
-/

namespace A198856.P7330880648244545679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055274 (n + 1) + A055274 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198856.P7330880648244545679

namespace A198856

/-- `∑[A055274(n+1)+A055274(n)]` -/
def P7330880648244545679.Spec : Prop :=
  ∀ n, P7330880648244545679.a n = A198856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7330880648244545679.correct : P7330880648244545679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198856] [A198856.P7330880648244545679.f1, A198856.P7330880648244545679.a, A198856.P9243904641892117803.a] [A055274, A055274.P9513520460679774015.a]

end A198856

/-! ## A198856.P18089406519827043167

`xor(Δ[A000079(3*n)], A000225(3*n+4))`
-/

namespace A198856.P18089406519827043167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (f1 (n + 1) - f1 n) (A000225 (3 * n + 4))

end

end A198856.P18089406519827043167

namespace A198856

/-- `xor(Δ[A000079(3*n)], A000225(3*n+4))` -/
def P18089406519827043167.Spec : Prop :=
  ∀ n, P18089406519827043167.a n = A198856 n

end A198856

/-!
# A198857: a(n) = 10*8^n - 1.

The programs for A198857, the canonical program `A198857.P4050123858771107401` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198857 has offset 0).

The definition of A198857 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*8^n-1` (program `A198857.P4050123858771107401`, by `A198857.P4050123858771107401.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198857.P4050123858771107401

`10*8^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198857

/-- `10*8^n-1` -/
def P4050123858771107401.Spec : Prop :=
  ∀ n, P4050123858771107401.a n = A198857 n

theorem P4050123858771107401.correct : P4050123858771107401.Spec := by
  intro n
  simp only [A198857]

end A198857

/-! ## A198857.P18088764218280948862

`ogf((9-2x)/(1-9x+8x^2))`
-/

namespace A198857.P18088764218280948862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -2] [1, -9, 8] n

end

end A198857.P18088764218280948862

namespace A198857

/-- `ogf((9-2x)/(1-9x+8x^2))` -/
def P18088764218280948862.Spec : Prop :=
  ∀ n, P18088764218280948862.a n = A198857 n

/-- Found by the tactic `generating_function`. -/
theorem P18088764218280948862.correct : P18088764218280948862.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198857, Nat.add_sub_cancel, A198857.P18088764218280948862.a, A198857.P4050123858771107401.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198857

/-! ## A198857.P3400632290905740593

`8*a(n-1)+7` with `a(0)=9`
-/

namespace A198857.P3400632290905740593
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [9] fun n a =>
  8 * a (n - 1) + 7

end

end A198857.P3400632290905740593

namespace A198857

/-- `8*a(n-1)+7` -/
def P3400632290905740593.Spec : Prop :=
  ∀ n, (P3400632290905740593.a n : ℤ) = A198857 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3400632290905740593.correct : P3400632290905740593.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198857, Nat.add_sub_cancel, A198857.P3400632290905740593.a, A198857.P4050123858771107401.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198857, Nat.add_sub_cancel, A198857.P3400632290905740593.a, A198857.P4050123858771107401.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198857

/-! ## A198857.P11117951745288724583

`lcm(8, a(n-1))+7` with `a(0)=9`
-/

namespace A198857.P11117951745288724583
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [9] fun n a =>
  Nat.lcm 8 (a (n - 1)) + 7

end

end A198857.P11117951745288724583

namespace A198857

/-- `lcm(8, a(n-1))+7` -/
def P11117951745288724583.Spec : Prop :=
  ∀ n, (P11117951745288724583.a n : ℤ) = A198857 n

end A198857

/-! ## A198857.P7214816394633235827

`or(7, 8*a(n-1))` with `a(0)=9`
-/

namespace A198857.P7214816394633235827
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [9] fun n a =>
  Nat.lor 7 (8 * a (n - 1))

end

end A198857.P7214816394633235827

namespace A198857

/-- `or(7, 8*a(n-1))` -/
def P7214816394633235827.Spec : Prop :=
  ∀ n, (P7214816394633235827.a n : ℤ) = A198857 n

end A198857

/-! ## A198857.P17517738763121859235

`xor(7, 8*a(n-1))` with `a(0)=9`
-/

namespace A198857.P17517738763121859235
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [9] fun n a =>
  Nat.xor 7 (8 * a (n - 1))

end

end A198857.P17517738763121859235

namespace A198857

/-- `xor(7, 8*a(n-1))` -/
def P17517738763121859235.Spec : Prop :=
  ∀ n, (P17517738763121859235.a n : ℤ) = A198857 n

end A198857

/-! ## A198857.P16026333002689691342

`abs(2-A199557(n))`
-/

namespace A198857.P16026333002689691342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A199557 n|

end

end A198857.P16026333002689691342

namespace A198857

/-- `abs(2-A199557(n))` -/
def P16026333002689691342.Spec : Prop :=
  ∀ n, P16026333002689691342.a n = A198857 n

end A198857

/-! ## A198857.P4095577843783821398

`A054135(3*(n+1))`
-/

namespace A198857.P4095577843783821398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054135 (3 * (n + 1))

end

end A198857.P4095577843783821398

namespace A198857

/-- `A054135(3*(n+1))` -/
def P4095577843783821398.Spec : Prop :=
  ∀ n, P4095577843783821398.a n = A198857 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4095577843783821398.correct : P4095577843783821398.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A198857] [A198857.P4095577843783821398.a, A198857.P4050123858771107401.a] [A054135, A054135.P16289248508672803890.a]

end A198857

/-! ## A198857.P18357268658195380860

`A153894(3*n+1)`
-/

namespace A198857.P18357268658195380860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153894 (3 * n + 1)

end

end A198857.P18357268658195380860

namespace A198857

/-- `A153894(3*n+1)` -/
def P18357268658195380860.Spec : Prop :=
  ∀ n, P18357268658195380860.a n = A198857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18357268658195380860.correct : P18357268658195380860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198857] [A198857.P18357268658195380860.a, A198857.P4050123858771107401.a] [A153894, A153894.P17894482557759526959.a]

end A198857

/-! ## A198857.P14669733969457846054

`A052549(3*n+2)`
-/

namespace A198857.P14669733969457846054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052549 (3 * n + 2)

end

end A198857.P14669733969457846054

namespace A198857

/-- `A052549(3*n+2)` -/
def P14669733969457846054.Spec : Prop :=
  ∀ n, P14669733969457846054.a n = A198857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14669733969457846054.correct : P14669733969457846054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198857] [A198857.P14669733969457846054.a, A198857.P4050123858771107401.a] [A052549, A052549.P17972618579142578720.a]

end A198857

/-! ## A198857.P3403125700153380082

`record[Δ[A094014(n+1)]-1]`
-/

namespace A198857.P3403125700153380082
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094014 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198857.P3403125700153380082

namespace A198857

/-- `record[Δ[A094014(n+1)]-1]` -/
def P3403125700153380082.Spec : Prop :=
  ∀ n, P3403125700153380082.a n = A198857 n

end A198857

/-! ## A198857.P9635694802893283183

`A010737(A016933(n))`
-/

namespace A198857.P9635694802893283183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010737 (A016933 n).toNat

end

end A198857.P9635694802893283183

namespace A198857

/-- `A010737(A016933(n))` -/
def P9635694802893283183.Spec : Prop :=
  ∀ n, P9635694802893283183.a n = A198857 n

end A198857

/-! ## A198857.P5895053615675688413

`A385396(A017629(n))`
-/

namespace A198857.P5895053615675688413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385396 (A017629 n).toNat

end

end A198857.P5895053615675688413

namespace A198857

/-- `A385396(A017629(n))` -/
def P5895053615675688413.Spec : Prop :=
  ∀ n, P5895053615675688413.a n = A198857 n

end A198857

/-! ## A198857.P2095072137387933890

`or(A003951(n+1)-1, A003951(n+1))`
-/

namespace A198857.P2095072137387933890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A003951 (n + 1) - 1) (A003951 (n + 1))

end

end A198857.P2095072137387933890

namespace A198857

/-- `or(A003951(n+1)-1, A003951(n+1))` -/
def P2095072137387933890.Spec : Prop :=
  ∀ n, P2095072137387933890.a n = A198857 n

end A198857

/-!
# A198858: a(n) = 11*8^n-1.

The programs for A198858, the canonical program `A198858.P11944271141894877970` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198858 has offset 0).

The definition of A198858 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `11*8^n-1` (program `A198858.P11944271141894877970`, by `A198858.P11944271141894877970.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198858.P11944271141894877970

`11*8^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198858

/-- `11*8^n-1` -/
def P11944271141894877970.Spec : Prop :=
  ∀ n, P11944271141894877970.a n = A198858 n

theorem P11944271141894877970.correct : P11944271141894877970.Spec := by
  intro n
  simp only [A198858]

end A198858

/-! ## A198858.P6355681884182883486

`ogf((10-3x)/(1-9x+8x^2))`
-/

namespace A198858.P6355681884182883486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -3] [1, -9, 8] n

end

end A198858.P6355681884182883486

namespace A198858

/-- `ogf((10-3x)/(1-9x+8x^2))` -/
def P6355681884182883486.Spec : Prop :=
  ∀ n, P6355681884182883486.a n = A198858 n

/-- Found by the tactic `generating_function`. -/
theorem P6355681884182883486.correct : P6355681884182883486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198858, Nat.add_sub_cancel, A198858.P6355681884182883486.a, A198858.P11944271141894877970.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198858

/-! ## A198858.P10488270890746060177

`8*a(n-1)+7` with `a(0)=10`
-/

namespace A198858.P10488270890746060177
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [10] fun n a =>
  8 * a (n - 1) + 7

end

end A198858.P10488270890746060177

namespace A198858

/-- `8*a(n-1)+7` -/
def P10488270890746060177.Spec : Prop :=
  ∀ n, (P10488270890746060177.a n : ℤ) = A198858 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10488270890746060177.correct : P10488270890746060177.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198858, Nat.add_sub_cancel, A198858.P10488270890746060177.a, A198858.P11944271141894877970.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198858, Nat.add_sub_cancel, A198858.P10488270890746060177.a, A198858.P11944271141894877970.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198858

/-! ## A198858.P17789138870100112418

`or(7, 8*a(n-1))` with `a(0)=10`
-/

namespace A198858.P17789138870100112418
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [10] fun n a =>
  Nat.lor 7 (8 * a (n - 1))

end

end A198858.P17789138870100112418

namespace A198858

/-- `or(7, 8*a(n-1))` -/
def P17789138870100112418.Spec : Prop :=
  ∀ n, (P17789138870100112418.a n : ℤ) = A198858 n

end A198858

/-! ## A198858.P12109422069974369648

`xor(7, 8*a(n-1))` with `a(0)=10`
-/

namespace A198858.P12109422069974369648
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [10] fun n a =>
  Nat.xor 7 (8 * a (n - 1))

end

end A198858.P12109422069974369648

namespace A198858

/-- `xor(7, 8*a(n-1))` -/
def P12109422069974369648.Spec : Prop :=
  ∀ n, (P12109422069974369648.a n : ℤ) = A198858 n

end A198858

/-! ## A198858.P13498187980738790236

`∑[8*a(n-1)]` with `a(0)=10, a(1)=77`
-/

namespace A198858.P13498187980738790236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [10, 77] fun n f1 =>
  8 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198858.P13498187980738790236

namespace A198858

/-- `∑[8*a(n-1)]` -/
def P13498187980738790236.Spec : Prop :=
  ∀ n, (P13498187980738790236.a n : ℤ) = A198858 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13498187980738790236.correct : P13498187980738790236.Spec := by
  sequence_tactic Tactics.keepers_merged [A198858] [A198858.P13498187980738790236.f1, A198858.P13498187980738790236.a, A198858.P11944271141894877970.a] []

end A198858

/-! ## A198858.P7127269119274129964

`A086225(3*n)`
-/

namespace A198858.P7127269119274129964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086225 (3 * n)

end

end A198858.P7127269119274129964

namespace A198858

/-- `A086225(3*n)` -/
def P7127269119274129964.Spec : Prop :=
  ∀ n, P7127269119274129964.a n = A198858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7127269119274129964.correct : P7127269119274129964.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198858] [A198858.P7127269119274129964.a, A198858.P11944271141894877970.a] [A086225, A086225.P10155150668756747458.a]

end A198858

/-! ## A198858.P17025676674568037727

`A267880(3*(n+1))`
-/

namespace A198858.P17025676674568037727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267880 (3 * (n + 1))

end

end A198858.P17025676674568037727

namespace A198858

/-- `A267880(3*(n+1))` -/
def P17025676674568037727.Spec : Prop :=
  ∀ n, P17025676674568037727.a n = A198858 n

end A198858

/-! ## A198858.P4248548961971108120

`abs(1-A005015(3*n))`
-/

namespace A198858.P4248548961971108120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A005015 (3 * n)|

end

end A198858.P4248548961971108120

namespace A198858

/-- `abs(1-A005015(3*n))` -/
def P4248548961971108120.Spec : Prop :=
  ∀ n, P4248548961971108120.a n = A198858 n

end A198858

/-! ## A198858.P1101268433364936506

`or(A132397(n+1), A132805(n))`
-/

namespace A198858.P1101268433364936506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A132397 (n + 1)) (A132805 n)

end

end A198858.P1101268433364936506

namespace A198858

/-- `or(A132397(n+1), A132805(n))` -/
def P1101268433364936506.Spec : Prop :=
  ∀ n, P1101268433364936506.a n = A198858 n

end A198858

/-!
# A198859: a(n) = 2*9^n-1.

The programs for A198859, the canonical program `A198859.P14920814124430107193` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198859 has offset 0).

The definition of A198859 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*9^n-1` (program `A198859.P14920814124430107193`, by `A198859.P14920814124430107193.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A198859.P14920814124430107193

`2*9^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198859

/-- `2*9^n-1` -/
def P14920814124430107193.Spec : Prop :=
  ∀ n, P14920814124430107193.a n = A198859 n

theorem P14920814124430107193.correct : P14920814124430107193.Spec := by
  intro n
  simp only [A198859]

end A198859

/-! ## A198859.P16316052000880025728

`ogf((1+7x)/(1-10x+9x^2))`
-/

namespace A198859.P16316052000880025728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7] [1, -10, 9] n

end

end A198859.P16316052000880025728

namespace A198859

/-- `ogf((1+7x)/(1-10x+9x^2))` -/
def P16316052000880025728.Spec : Prop :=
  ∀ n, P16316052000880025728.a n = A198859 n

/-- Found by the tactic `generating_function`. -/
theorem P16316052000880025728.correct : P16316052000880025728.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198859, Nat.add_sub_cancel, A198859.P16316052000880025728.a, A198859.P14920814124430107193.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198859

/-! ## A198859.P9503449875803036582

`9*a(n-1)+8` with `a(0)=1`
-/

namespace A198859.P9503449875803036582
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  9 * a (n - 1) + 8

end

end A198859.P9503449875803036582

namespace A198859

/-- `9*a(n-1)+8` -/
def P9503449875803036582.Spec : Prop :=
  ∀ n, (P9503449875803036582.a n : ℤ) = A198859 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9503449875803036582.correct : P9503449875803036582.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198859, Nat.add_sub_cancel, A198859.P9503449875803036582.a, A198859.P14920814124430107193.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198859, Nat.add_sub_cancel, A198859.P9503449875803036582.a, A198859.P14920814124430107193.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198859

/-! ## A198859.P17925999059677681256

`xor(3, 2*9^n)`
-/

namespace A198859.P17925999059677681256
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (2 * 9 ^ n)

end

end A198859.P17925999059677681256

namespace A198859

/-- `xor(3, 2*9^n)` -/
def P17925999059677681256.Spec : Prop :=
  ∀ n, (P17925999059677681256.a n : ℤ) = A198859 n

end A198859

/-! ## A198859.P15466384830898508221

`∑{#}[1, 9^n-#]`
-/

namespace A198859.P15466384830898508221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((9 ^ n : ℤ) - (k : ℤ))

end

end A198859.P15466384830898508221

namespace A198859

/-- `∑{#}[1, 9^n-#]` -/
def P15466384830898508221.Spec : Prop :=
  ∀ n, P15466384830898508221.a n = A198859 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P15466384830898508221.correct : P15466384830898508221.Spec := by
  intro n
  simp only [A198859, Nat.add_sub_cancel, A198859.P15466384830898508221.f1, A198859.P15466384830898508221.a, A198859.P14920814124430107193.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A198859

/-! ## A198859.P14564665844801115273

`abs(1-lcm(2, 9^n))`
-/

namespace A198859.P14564665844801115273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (Nat.lcm 2 (9 ^ n) : ℤ)|

end

end A198859.P14564665844801115273

namespace A198859

/-- `abs(1-lcm(2, 9^n))` -/
def P14564665844801115273.Spec : Prop :=
  ∀ n, P14564665844801115273.a n = A198859 n

end A198859

/-! ## A198859.P13060909737918100018

`abs(1-record[9*T(n-1,k-1)])` with `a(0)=2`
-/

namespace A198859.P13060909737918100018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  9 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ)|

end

end A198859.P13060909737918100018

namespace A198859

/-- `abs(1-record[9*T(n-1,k-1)])` -/
def P13060909737918100018.Spec : Prop :=
  ∀ n, P13060909737918100018.a n = A198859 n

end A198859

/-! ## A198859.P2323065344848251958

`record[8+9*T(n-1,k-1)]` with `a(0)=1, a(1)=-1`
-/

namespace A198859.P2323065344848251958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n f1 =>
  8 + 9 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A198859.P2323065344848251958

namespace A198859

/-- `record[8+9*T(n-1,k-1)]` -/
def P2323065344848251958.Spec : Prop :=
  ∀ n, P2323065344848251958.a n = A198859 n

end A198859

/-! ## A198859.P9602342231248348516

`lcm(9, a(n-1))+8` with `a(0)=1`
-/

namespace A198859.P9602342231248348516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 9 (a (n - 1)) + 8

end

end A198859.P9602342231248348516

namespace A198859

/-- `lcm(9, a(n-1))+8` -/
def P9602342231248348516.Spec : Prop :=
  ∀ n, (P9602342231248348516.a n : ℤ) = A198859 n

end A198859

/-! ## A198859.P1400136624672422741

`∑[9*a(n-1)]` with `a(0)=1, a(1)=16`
-/

namespace A198859.P1400136624672422741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 16] fun n f1 =>
  9 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198859.P1400136624672422741

namespace A198859

/-- `∑[9*a(n-1)]` -/
def P1400136624672422741.Spec : Prop :=
  ∀ n, (P1400136624672422741.a n : ℤ) = A198859 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1400136624672422741.correct : P1400136624672422741.Spec := by
  sequence_tactic Tactics.keepers_merged [A198859] [A198859.P1400136624672422741.f1, A198859.P1400136624672422741.a, A198859.P14920814124430107193.a] []

end A198859

/-! ## A198859.P16764497348826099064

`record[-(3*a(n-1))]-1` with `a(0)=2`
-/

namespace A198859.P16764497348826099064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  -(3 * f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 1

end

end A198859.P16764497348826099064

namespace A198859

/-- `record[-(3*a(n-1))]-1` -/
def P16764497348826099064.Spec : Prop :=
  ∀ n, P16764497348826099064.a n = A198859 n

end A198859

/-! ## A198859.P9595629710067483676

`a(n-1)/(1/3)²+8` with `a(0)=1`
-/

namespace A198859.P9595629710067483676
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 + 8

end

end A198859.P9595629710067483676

namespace A198859

/-- `a(n-1)/(1/3)²+8` -/
def P9595629710067483676.Spec : Prop :=
  ∀ n, P9595629710067483676.a n = (A198859 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9595629710067483676.correct : P9595629710067483676.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A198859, Nat.add_sub_cancel, A198859.P9595629710067483676.a, A198859.P14920814124430107193.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A198859, Nat.add_sub_cancel, A198859.P9595629710067483676.a, A198859.P14920814124430107193.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A198859

/-! ## A198859.P6378960570850273034

`A048473(2*n)`
-/

namespace A198859.P6378960570850273034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048473 (2 * n)

end

end A198859.P6378960570850273034

namespace A198859

/-- `A048473(2*n)` -/
def P6378960570850273034.Spec : Prop :=
  ∀ n, P6378960570850273034.a n = A198859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6378960570850273034.correct : P6378960570850273034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198859] [A198859.P6378960570850273034.a, A198859.P14920814124430107193.a] [A048473, A048473.P18137977496735268190.a]

end A198859

/-! ## A198859.P8658964216455325945

`A081632(2*n)`
-/

namespace A198859.P8658964216455325945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081632 (2 * n)

end

end A198859.P8658964216455325945

namespace A198859

/-- `A081632(2*n)` -/
def P8658964216455325945.Spec : Prop :=
  ∀ n, P8658964216455325945.a n = A198859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8658964216455325945.correct : P8658964216455325945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198859] [A198859.P8658964216455325945.a, A198859.P14920814124430107193.a] [A081632, A081632.P10890117824861279305.a]

end A198859

/-! ## A198859.P9260314308267321082

`A060647(4*n)`
-/

namespace A198859.P9260314308267321082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060647 (4 * n)

end

end A198859.P9260314308267321082

namespace A198859

/-- `A060647(4*n)` -/
def P9260314308267321082.Spec : Prop :=
  ∀ n, P9260314308267321082.a n = A198859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9260314308267321082.correct : P9260314308267321082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198859] [A198859.P9260314308267321082.a, A198859.P14920814124430107193.a] [A060647, A060647.P3350534032327216351.a]

end A198859

/-! ## A198859.P5056756570842377529

`A062547(4*n)`
-/

namespace A198859.P5056756570842377529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062547 (4 * n)

end

end A198859.P5056756570842377529

namespace A198859

/-- `A062547(4*n)` -/
def P5056756570842377529.Spec : Prop :=
  ∀ n, P5056756570842377529.a n = A198859 n

end A198859

/-! ## A198859.P6565165601049759918

`∑[A003946(n)²]`
-/

namespace A198859.P6565165601049759918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198859.P6565165601049759918

namespace A198859

/-- `∑[A003946(n)²]` -/
def P6565165601049759918.Spec : Prop :=
  ∀ n, P6565165601049759918.a n = A198859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6565165601049759918.correct : P6565165601049759918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198859] [A198859.P6565165601049759918.f1, A198859.P6565165601049759918.a, A198859.P14920814124430107193.a] [A003946, A003946.P16906267465822723131.a]

end A198859

/-! ## A198859.P694174242755289575

`floor(A198961(n)/2)`
-/

namespace A198859.P694174242755289575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A198961 n : ℚ) / 2⌋

end

end A198859.P694174242755289575

namespace A198859

/-- `floor(A198961(n)/2)` -/
def P694174242755289575.Spec : Prop :=
  ∀ n, P694174242755289575.a n = A198859 n

end A198859

/-! ## A198859.P9077044106967531934

`Δ[A111277(2*n)]`
-/

namespace A198859.P9077044106967531934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111277 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A198859.P9077044106967531934

namespace A198859

/-- `Δ[A111277(2*n)]` -/
def P9077044106967531934.Spec : Prop :=
  ∀ n, P9077044106967531934.a n = A198859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9077044106967531934.correct : P9077044106967531934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198859] [A198859.P9077044106967531934.f1, A198859.P9077044106967531934.a, A198859.P14920814124430107193.a] [A111277, A111277.P12980364291347629386.a]

end A198859

/-! ## A198859.P15126850230073455631

`∑[∑[A080923(n)]²]`
-/

namespace A198859.P15126850230073455631
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080923 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A198859.P15126850230073455631

namespace A198859

/-- `∑[∑[A080923(n)]²]` -/
def P15126850230073455631.Spec : Prop :=
  ∀ n, P15126850230073455631.a n = A198859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15126850230073455631.correct : P15126850230073455631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A198859] [A198859.P15126850230073455631.f2, A198859.P15126850230073455631.f1, A198859.P15126850230073455631.a, A198859.P14920814124430107193.a] [A080923, A080923.P12954978958879900802.a]

end A198859

/-!
# A198860: E.g.f. satisfies A(x) = 1/(1 - log(1 + x*A(x))).

The programs for A198860, there is no canonical definition to state claims against.
-/

/-! ## A198860.P15406898415796548558

`A227457(n+1)/(n+1)`
-/

namespace A198860.P15406898415796548558
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A227457 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A198860.P15406898415796548558

/-! ## A198860.P6623893525164625092

`A133310(A060912(n))-1`
-/

namespace A198860.P6623893525164625092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133310 (A060912 n).toNat - 1

end

end A198860.P6623893525164625092

/-!
# A198862: Sum of the n-th antidiagonal in the triangle A192011.

The programs for A198862, the canonical program `A198862.P11463678617823951516` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198862 has offset 0).

The definition of A198862 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A198862.P6801527895781011844

`ogf((-1+3x)/(1-x+x^4))`
-/

namespace A198862.P6801527895781011844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 3] [1, -1, 0, 0, 1] n

end

end A198862.P6801527895781011844

namespace A198862

/-- `ogf((-1+3x)/(1-x+x^4))` -/
def P6801527895781011844.Spec : Prop :=
  ∀ n, P6801527895781011844.a n = A198862 n

/-- Found by the tactic `generating_function`. -/
theorem P6801527895781011844.correct : P6801527895781011844.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A198862, Nat.add_sub_cancel, A198862.P6801527895781011844.a, A198862.P11463678617823951516.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A198862

/-! ## A198862.P11463678617823951516

`a(n-1)-a(n-4)` with `a(0)=-1, a(1)=2, a(2)=2, a(3)=2`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198862

/-- `a(n-1)-a(n-4)` -/
def P11463678617823951516.Spec : Prop :=
  ∀ n, P11463678617823951516.a n = A198862 n

theorem P11463678617823951516.correct : P11463678617823951516.Spec := by
  intro n
  simp only [A198862]

end A198862

/-! ## A198862.P10985677376805178629

`∑{#}[floor(n/2), A192011(C(n-#+1, 2)+#)]`
-/

namespace A198862.P10985677376805178629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A192011 (Nat.choose ((n : ℤ) - (k : ℤ) + 1).toNat 2 + k)

end

end A198862.P10985677376805178629

namespace A198862

/-- `∑{#}[floor(n/2), A192011(C(n-#+1, 2)+#)]` -/
def P10985677376805178629.Spec : Prop :=
  ∀ n, P10985677376805178629.a n = A198862 n

end A198862

/-!
# A198864: a(0) = 1; a(n) = n + product_{i=0..n-1} a(i), n >= 1.

The programs for A198864, there is no canonical definition to state claims against.
-/

/-! ## A198864.P10796806292218366076

`n+(1+a(n-1)-n)*a(n-1)` with `a(0)=1`
-/

namespace A198864.P10796806292218366076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) + (1 + a (n - 1) - (n : ℤ)) * a (n - 1)

end

end A198864.P10796806292218366076

/-! ## A198864.P12022770100887885206

`n-(n-1-a(n-1))*a(n-1)` with `a(0)=1`
-/

namespace A198864.P12022770100887885206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) - ((n : ℤ) - 1 - a (n - 1)) * a (n - 1)

end

end A198864.P12022770100887885206

/-! ## A198864.P15568410601814832371

`A110384(round(sqrt(n²+1)))+n`
-/

namespace A198864.P15568410601814832371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110384 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + (n : ℤ)

end

end A198864.P15568410601814832371

/-! ## A198864.P727727427038129697

`ratio[A110384(A028310(n))]`
-/

namespace A198864.P727727427038129697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110384 (A028310 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A198864.P727727427038129697

/-! ## A198864.P17564209490612244786

`A110384(n+1)/A110384(A028310(n))`
-/

namespace A198864.P17564209490612244786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110384 (n + 1) : ℚ) / (A110384 (A028310 n).toNat : ℚ)

end

end A198864.P17564209490612244786

/-!
# A198865: E.g.f. satisfies: A(x) = 1 + sinh(x*A(x)^2).

The programs for A198865, there is no canonical definition to state claims against.
-/

/-! ## A198865.P9297983501744239114

`A261585((n+1)^(n+1)+1)`
-/

namespace A198865.P9297983501744239114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261585 ((n + 1) ^ (n + 1) + 1)

end

end A198865.P9297983501744239114

/-!
# A198888: G.f. A(x) satisfies A(x) = (1 + x*A(x))*(1 + x^3*A(x)^4).

The programs for A198888, there is no canonical definition to state claims against.
-/

/-! ## A198888.P9253310978720986001

`A380059(A002998(n+1))`
-/

namespace A198888.P9253310978720986001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380059 (A002998 (n + 1)).toNat

end

end A198888.P9253310978720986001

/-!
# A198889: Square array in A071223 read by antidiagonals.

The programs for A198889, there is no canonical definition to state claims against.
-/

/-! ## A198889.P18410715253563452820

`A163109((2*A067402(n))²)`
-/

namespace A198889.P18410715253563452820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163109 ((2 * A067402 n) ^ 2).toNat

end

end A198889.P18410715253563452820

/-! ## A198889.P15458487381279612679

`A002378(A193592(n))*A225640(A276974(n))`
-/

namespace A198889.P15458487381279612679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (A193592 n).toNat * A225640 (A276974 n).toNat

end

end A198889.P15458487381279612679

/-!
# A198890: Irregular triangle read by rows: row n gives expansion of g.f. for descending plane partitions of order n with no special parts and weight equal to sum of the parts.

The programs for A198890, there is no canonical definition to state claims against.
-/

/-! ## A198890.P253966021008253450

`A035185(gcd(A038627(2*n+5), A115350(n+1)))`
-/

namespace A198890.P253966021008253450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035185 (Int.gcd (A038627 (2 * n + 5)) (A115350 (n + 1)))

end

end A198890.P253966021008253450

/-! ## A198890.P2021975633293999065

`A087116(A007306(n)-A171882(A171882(n)))`
-/

namespace A198890.P2021975633293999065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087116 (A007306 n - A171882 (A171882 n).toNat).toNat

end

end A198890.P2021975633293999065

/-! ## A198890.P12992014357360153344

`A099544(n+1)^A099544(A054272(3*(n+1)))`
-/

namespace A198890.P12992014357360153344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099544 (n + 1) : ℚ) ^ (A099544 (A054272 (3 * (n + 1))).toNat : ℤ)

end

end A198890.P12992014357360153344

/-! ## A198890.P6197432865138906553

`A353392(gcd(A171435(2*(n+1)), A265484(n+1)))`
-/

namespace A198890.P6197432865138906553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353392 (Int.gcd (A171435 (2 * (n + 1))) (A265484 (n + 1)))

end

end A198890.P6197432865138906553

/-! ## A198890.P4600926344989358741

`A383434(gcd(A326700(n+4), A389711(3*n+4)))`
-/

namespace A198890.P4600926344989358741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383434 (Int.gcd (A326700 (n + 4)) (A389711 (3 * n + 4)))

end

end A198890.P4600926344989358741

/-!
# A198891: Expansion of e.g.f. 1 / [ Sum_{n>=0} (-x)^(n*(n+1)/2) / (n*(n+1)/2)! ].

The programs for A198891, there is no canonical definition to state claims against.
-/

/-! ## A198891.P1840157428418569599

`A060143(∑[(n+1)*a(n-1)])+1` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A198891.P1840157428418569599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  (n + 1) * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A198891.P1840157428418569599

/-! ## A198891.P348665722520402270

`A060143(A056199(n+1))+1`
-/

namespace A198891.P348665722520402270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 (A056199 (n + 1)).toNat + 1

end

end A198891.P348665722520402270

/-! ## A198891.P9449494047980164458

`A101803(A056199(n+1)+1)`
-/

namespace A198891.P9449494047980164458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101803 (A056199 (n + 1) + 1).toNat

end

end A198891.P9449494047980164458

/-!
# A198892: E.g.f.: 1/[ Sum_{n>=0} (-x)^(n*(n+1)/2) / A000178(n) ] where A000178(n) = Product_{k=1..n} k!.

The programs for A198892, there is no canonical definition to state claims against.
-/

/-! ## A198892.P1151245630031912077

`A093390(A000670(n))+A000142(n)`
-/

namespace A198892.P1151245630031912077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093390 (A000670 n).toNat + A000142 n

end

end A198892.P1151245630031912077

/-! ## A198892.P306607292805561866

`A093390(A000670(n))+A061602(n)`
-/

namespace A198892.P306607292805561866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093390 (A000670 n).toNat + A061602 n

end

end A198892.P306607292805561866

/-! ## A198892.P17888467174617548061

`A263273(A001405(n)*A066304(n))`
-/

namespace A198892.P17888467174617548061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263273 (A001405 n * A066304 n).toNat

end

end A198892.P17888467174617548061

/-!
# A198895: Triangle of coefficients arising in expansion of n-th derivative of tan(x) + sec(x).

The programs for A198895, the canonical program `A198895.P12487375414271446149` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A198895 has offset 0).

The definition of A198895 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A198895.P12487375414271446149

`(col(n)+1)*T(n-1,k)+(row(n)-col(n)+1)*T(row(n)-1, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A198895

/-- `(col(n)+1)*T(n-1,k)+(row(n)-col(n)+1)*T(row(n)-1, col(n)-2)` -/
def P12487375414271446149.Spec : Prop :=
  ∀ n, P12487375414271446149.a n = A198895 n

theorem P12487375414271446149.correct : P12487375414271446149.Spec := by
  intro n
  simp only [A198895]

end A198895

/-!
# A198896: Number of Cohen-Macaulay modules (see Clark et al. for precise definition).

The programs for A198896, there is no canonical definition to state claims against.
-/

/-! ## A198896.P727400935606420221

`∑{#}[n, A007323(#)*A007323(n-#)]`
-/

namespace A198896.P727400935606420221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A007323 k * A007323 (n - k)

end

end A198896.P727400935606420221

/-! ## A198896.P6638475993457108337

`A226557(A018147(n))+A026622(n)`
-/

namespace A198896.P6638475993457108337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226557 (A018147 n).toNat + A026622 n

end

end A198896.P6638475993457108337

/-! ## A198896.P2424155849632443834

`A297618(n+1)+A183152(A350826(n+1))`
-/

namespace A198896.P2424155849632443834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297618 (n + 1) + A183152 (A350826 (n + 1)).toNat

end

end A198896.P2424155849632443834

/-! ## A198896.P12779018139417908759

`A317137(A291886(n+1))+A280292(A299277(n))`
-/

namespace A198896.P12779018139417908759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317137 (A291886 (n + 1)).toNat + A280292 (A299277 n).toNat

end

end A198896.P12779018139417908759

/-!
# A198898: Rank of elliptic curve y^2 = x^3 - A179386(n).

The programs for A198898, there is no canonical definition to state claims against.
-/

/-! ## A198898.P13570448449289926178

`A361498(n+1)+A003647(n+1)`
-/

namespace A198898.P13570448449289926178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361498 (n + 1) + A003647 (n + 1)

end

end A198898.P13570448449289926178

/-! ## A198898.P10498757209684976639

`A005378(A334204(p?[A072516(n+1)]))`
-/

namespace A198898.P10498757209684976639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072516 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005378 (A334204 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat

end

end A198898.P10498757209684976639

/-! ## A198898.P16824762781413893334

`A048619(A008612(2*n)+A001468(n+3))`
-/

namespace A198898.P16824762781413893334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048619 (A008612 (2 * n) + A001468 (n + 3)).toNat

end

end A198898.P16824762781413893334

/-! ## A198898.P854230659857449659

`A124767(A045778(2*n+3)*A324895(n+2))`
-/

namespace A198898.P854230659857449659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124767 (A045778 (2 * n + 3) * A324895 (n + 2)).toNat

end

end A198898.P854230659857449659

/-! ## A198898.P7635907664549784367

`A204260(A000203(2*(n+1))-A007895(2*(n+1)))`
-/

namespace A198898.P7635907664549784367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204260 (A000203 (2 * (n + 1)) - A007895 (2 * (n + 1))).toNat

end

end A198898.P7635907664549784367

/-!
# A198899: Number of n X n 0..4 arrays with values 0..4 introduced in row major order and no element equal to any horizontal or vertical neighbor.

The programs for A198899, there is no canonical definition to state claims against.
-/

/-! ## A198899.P5297655819767765326

`A198906(2*(n+1)²-2*(n+1)+1)`
-/

namespace A198899.P5297655819767765326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198906 ((2 * (n + 1) ^ 2 : ℤ) - (2 * (n + 1) : ℤ) + 1).toNat

end

end A198899.P5297655819767765326

