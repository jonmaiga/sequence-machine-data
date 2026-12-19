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
import Seq.B000.C021
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C009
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
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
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
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A339100: a(n) = GCD({(2*n-k)*T(n,k)+(k+1)*T(n,k+1), k=0..n}), where T(n,k) stands for A214406 (the second-order Eulerian numbers of type B).

The programs for A339100, there is no canonical definition to state claims against.
-/

/-! ## A339100.P4612383598734097371

`gcd(A081251(n+1), A344918(n))`
-/

namespace A339100.P4612383598734097371
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A081251 (n + 1)) (A344918 n)

end

end A339100.P4612383598734097371

/-! ## A339100.P15237087284682174613

`ceil(A344918(n)/A038500(n+1))`
-/

namespace A339100.P15237087284682174613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A344918 n : ℚ) / (A038500 (n + 1) : ℚ)⌉

end

end A339100.P15237087284682174613

/-! ## A339100.P11951009053692991595

`A344918(n)/A038500(A302034(n+1))`
-/

namespace A339100.P11951009053692991595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344918 n : ℚ) / (A038500 (A302034 (n + 1)).toNat : ℚ)

end

end A339100.P11951009053692991595

/-! ## A339100.P13511106409840661126

`A344918(n)/gcd(A014681(n), A038500(n+1))`
-/

namespace A339100.P13511106409840661126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344918 n : ℚ) / (Int.gcd (A014681 n) (A038500 (n + 1)) : ℚ)

end

end A339100.P13511106409840661126

/-! ## A339100.P15842079829022352248

`(A344918(n)/A038500(n+1))^log2(A000034(n))`
-/

namespace A339100.P15842079829022352248
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A344918 n : ℚ) / (A038500 (n + 1) : ℚ) : ℝ) ^ (Real.logb 2 (A000034 n : ℝ))

end

end A339100.P15842079829022352248

/-! ## A339100.P14204545543717065026

`(A344918(n)/A038500(n+1))^Δ[A004526(n)]`
-/

namespace A339100.P14204545543717065026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A344918 n : ℚ) / (A038500 (n + 1) : ℚ)) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A339100.P14204545543717065026

/-! ## A339100.P5007334408666057570

`(A344918(n)/A038500(n+1))^Δ[A008619(n)]`
-/

namespace A339100.P5007334408666057570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A344918 n : ℚ) / (A038500 (n + 1) : ℚ)) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A339100.P5007334408666057570

/-! ## A339100.P13106793711267926930

`A344918(n)/A038500(n+1)%A027760(n+1)`
-/

namespace A339100.P13106793711267926930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344918 n : ℚ) / (Int.tmod (A038500 (n + 1)) (A027760 (n + 1)) : ℚ)

end

end A339100.P13106793711267926930

/-! ## A339100.P17348092749915926638

`(A344918(n)/A038500(n+1))^(1-A109613(n)+n)`
-/

namespace A339100.P17348092749915926638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A344918 n : ℚ) / (A038500 (n + 1) : ℚ)) ^ (1 - A109613 n + (n : ℤ) : ℤ)

end

end A339100.P17348092749915926638

/-!
# A339101: Number of compositions (ordered partitions) of n into distinct parts >= 3.

The programs for A339101, there is no canonical definition to state claims against.
-/

/-! ## A339101.P16711113490417947655

`A339164(n)+A339102(n)`
-/

namespace A339101.P16711113490417947655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339164 n + A339102 n

end

end A339101.P16711113490417947655

/-! ## A339101.P13607397906869646701

`A032022(n)-A339163(n)`
-/

namespace A339101.P13607397906869646701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032022 n - A339163 n

end

end A339101.P13607397906869646701

/-! ## A339101.P13643560675066339211

`A032020(n)-(A339163(n)+A339162(n))`
-/

namespace A339101.P13643560675066339211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 n - (A339163 n + A339162 n)

end

end A339101.P13643560675066339211

/-! ## A339101.P719323628772464896

`2*A032020(n)-A032006(n)-A339163(n)`
-/

namespace A339101.P719323628772464896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032020 n - A032006 n - A339163 n

end

end A339101.P719323628772464896

/-! ## A339101.P10001760945457960022

`A339103(n)+A339165(n)+A339164(n)`
-/

namespace A339101.P10001760945457960022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339103 n + (A339165 n + A339164 n)

end

end A339101.P10001760945457960022

/-! ## A339101.P8035482190815735987

`A339164(n)+A339104(n)+A339166(n)+A339165(n)`
-/

namespace A339101.P8035482190815735987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339164 n + (A339104 n + (A339166 n + A339165 n))

end

end A339101.P8035482190815735987

/-!
# A339102: Number of compositions (ordered partitions) of n into distinct parts >= 4.

The programs for A339102, there is no canonical definition to state claims against.
-/

/-! ## A339102.P2724220691849410459

`A339101(n)-A339164(n)`
-/

namespace A339102.P2724220691849410459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339101 n - A339164 n

end

end A339102.P2724220691849410459

/-! ## A339102.P2525642817999048

`A032022(n)-(A339164(n)+A339163(n))`
-/

namespace A339102.P2525642817999048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032022 n - (A339164 n + A339163 n)

end

end A339102.P2525642817999048

/-! ## A339102.P7252823821162376307

`A339101(n)+A057428(n)*A339164(n)`
-/

namespace A339102.P7252823821162376307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339101 n + A057428 n * A339164 n

end

end A339102.P7252823821162376307

/-! ## A339102.P11924547157085741366

`A339165(n)+A339103(n)`
-/

namespace A339102.P11924547157085741366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339165 n + A339103 n

end

end A339102.P11924547157085741366

/-! ## A339102.P10865566047181454033

`A339104(n)+A339166(n)+A339165(n)`
-/

namespace A339102.P10865566047181454033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339104 n + (A339166 n + A339165 n)

end

end A339102.P10865566047181454033

/-! ## A339102.P11385490051376259141

`A339165(n)+A339108(n)+A339169(n)+A339166(n)`
-/

namespace A339102.P11385490051376259141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339165 n + (A339108 n + (A339169 n + A339166 n))

end

end A339102.P11385490051376259141

/-!
# A339103: Number of compositions (ordered partitions) of n into distinct parts >= 5.

The programs for A339103, there is no canonical definition to state claims against.
-/

/-! ## A339103.P16871661834431113587

`A339166(n)+A339104(n)`
-/

namespace A339103.P16871661834431113587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339166 n + A339104 n

end

end A339103.P16871661834431113587

/-! ## A339103.P6736068332447604780

`A339108(n)+A339169(n)+A339166(n)`
-/

namespace A339103.P6736068332447604780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339108 n + (A339169 n + A339166 n)

end

end A339103.P6736068332447604780

/-! ## A339103.P8700713692596946808

`A339166(n)+A339109(n)+A339170(n)+A339169(n)`
-/

namespace A339103.P8700713692596946808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339166 n + (A339109 n + (A339170 n + A339169 n))

end

end A339103.P8700713692596946808

/-! ## A339103.P4038076851922185431

`A339102(n)-A339165(n)`
-/

namespace A339103.P4038076851922185431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339102 n - A339165 n

end

end A339103.P4038076851922185431

/-! ## A339103.P3252980730210685723

`A339101(n)-(A339165(n)+A339164(n))`
-/

namespace A339103.P3252980730210685723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339101 n - (A339165 n + A339164 n)

end

end A339103.P3252980730210685723

/-!
# A339104: Number of compositions (ordered partitions) of n into distinct parts >= 6.

The programs for A339104, there is no canonical definition to state claims against.
-/

/-! ## A339104.P15377585723790862022

`A339169(n)+A339108(n)`
-/

namespace A339104.P15377585723790862022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339169 n + A339108 n

end

end A339104.P15377585723790862022

/-! ## A339104.P16998703985793766336

`A339109(n)+A339170(n)+A339169(n)`
-/

namespace A339104.P16998703985793766336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339109 n + (A339170 n + A339169 n)

end

end A339104.P16998703985793766336

/-! ## A339104.P12407284821876123314

`A339169(n)+A339110(n)+A339171(n)+A339170(n)`
-/

namespace A339104.P12407284821876123314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339169 n + (A339110 n + (A339171 n + A339170 n))

end

end A339104.P12407284821876123314

/-! ## A339104.P12907482304922478891

`A339103(n)-A339166(n)`
-/

namespace A339104.P12907482304922478891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339103 n - A339166 n

end

end A339104.P12907482304922478891

/-! ## A339104.P14414579644983496804

`A339102(n)-(A339166(n)+A339165(n))`
-/

namespace A339104.P14414579644983496804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339102 n - (A339166 n + A339165 n)

end

end A339104.P14414579644983496804

/-!
# A339106: Triangle read by rows: T(n,k) = A000203(n-k+1)*A000041(k-1), n >= 1, 1 <= k <= n.

The programs for A339106, the canonical program `A339106.P10688560526521607024` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339106 has offset 1).

The definition of A339106 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A339106.P7469794772468830365

`A000203(row(n)-col(n)+1)*A000041(col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A339106.P7469794772468830365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat * A000041 (SequenceMachineLib.triCol n)

end

end A339106.P7469794772468830365

namespace A339106

/-- `A000203(row(n)-col(n)+1)*A000041(col(n))` -/
def P7469794772468830365.Spec : Prop :=
  ∀ n, P7469794772468830365.a n = A339106 (n + 1)

end A339106

/-! ## A339106.P10958400131354086793

`A000203(row(n)+1-(col(n)+1)+1)*A000041(col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A339106.P10958400131354086793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n + 1 : ℤ) + 1).toNat * A000041 (SequenceMachineLib.triCol n)

end

end A339106.P10958400131354086793

namespace A339106

/-- `A000203(row(n)+1-(col(n)+1)+1)*A000041(col(n))` -/
def P10958400131354086793.Spec : Prop :=
  ∀ n, P10958400131354086793.a n = A339106 (n + 1)

end A339106

/-! ## A339106.P12992994242335976624

`A221529(∑[char[∑[n]]]²-n)`
-/

namespace A339106.P12992994242335976624
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221529 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A339106.P12992994242335976624

namespace A339106

/-- `A221529(∑[char[∑[n]]]²-n)` -/
def P12992994242335976624.Spec : Prop :=
  ∀ n, P12992994242335976624.a n = A339106 (n + 1)

end A339106

/-! ## A339106.P10688560526521607024

`A140207(n)*A272172(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A339106

/-- `A140207(n)*A272172(n+1)` -/
def P10688560526521607024.Spec : Prop :=
  ∀ n, P10688560526521607024.a n = A339106 (n + 1)

theorem P10688560526521607024.correct : P10688560526521607024.Spec := by
  intro n
  simp only [A339106, Nat.add_sub_cancel]

end A339106

/-! ## A339106.P6636380036909616932

`A000203(A004736(n+1))*A140207(n)`
-/

namespace A339106.P6636380036909616932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A004736 (n + 1)).toNat * A140207 n

end

end A339106.P6636380036909616932

namespace A339106

/-- `A000203(A004736(n+1))*A140207(n)` -/
def P6636380036909616932.Spec : Prop :=
  ∀ n, P6636380036909616932.a n = A339106 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6636380036909616932.correct : P6636380036909616932.Spec := by
  intro n
  simp only [A339106, Nat.add_sub_cancel, A339106.P6636380036909616932.a, A339106.P10688560526521607024.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A004736, A004736.P10337537277358081527.a, A140207, A140207.P198389636265459892.a, A272172, A272172.P12139415757426446480.a, A000217, A000217.P10269402890581615239.a, A002024, A002024.P11700297927830783882.a, A027293, A027293.P8138595053917358580.a, A038722, A038722.P244822054879230948.a, A182700, A182700.P17709659711656394955.a, A182701, A182701.P581122798349774531.a, A182702, A182702.P3768176420058058655.f1, A182702.P3768176420058058655.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A339106

/-! ## A339106.P2447970469458474529

`A000203(A025581(n)+1)*A140207(n)`
-/

namespace A339106.P2447970469458474529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A025581 n + 1).toNat * A140207 n

end

end A339106.P2447970469458474529

namespace A339106

/-- `A000203(A025581(n)+1)*A140207(n)` -/
def P2447970469458474529.Spec : Prop :=
  ∀ n, P2447970469458474529.a n = A339106 (n + 1)

end A339106

/-! ## A339106.P3027004034875860212

`A000041(A002262(n))*A272172(n+1)`
-/

namespace A339106.P3027004034875860212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A002262 n).toNat * A272172 (n + 1)

end

end A339106.P3027004034875860212

namespace A339106

/-- `A000041(A002262(n))*A272172(n+1)` -/
def P3027004034875860212.Spec : Prop :=
  ∀ n, P3027004034875860212.a n = A339106 (n + 1)

end A339106

/-! ## A339106.P17380923300721156069

`A000203(A004736(n+1))*A000041(A002262(n))`
-/

namespace A339106.P17380923300721156069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A004736 (n + 1)).toNat * A000041 (A002262 n).toNat

end

end A339106.P17380923300721156069

namespace A339106

/-- `A000203(A004736(n+1))*A000041(A002262(n))` -/
def P17380923300721156069.Spec : Prop :=
  ∀ n, P17380923300721156069.a n = A339106 (n + 1)

end A339106

/-! ## A339106.P13278749162267100117

`A000041(A144328(n+1))*A000203(A025581(n)+1)`
-/

namespace A339106.P13278749162267100117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A144328 (n + 1)).toNat * A000203 (A025581 n + 1).toNat

end

end A339106.P13278749162267100117

namespace A339106

/-- `A000041(A144328(n+1))*A000203(A025581(n)+1)` -/
def P13278749162267100117.Spec : Prop :=
  ∀ n, P13278749162267100117.a n = A339106 (n + 1)

end A339106

/-! ## A339106.P5564870318488503103

`A340527(n+1)+A340424(n+2)-A340527(n+2)`
-/

namespace A339106.P5564870318488503103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340527 (n + 1) + (A340424 (n + 2) - A340527 (n + 2))

end

end A339106.P5564870318488503103

namespace A339106

/-- `A340527(n+1)+A340424(n+2)-A340527(n+2)` -/
def P5564870318488503103.Spec : Prop :=
  ∀ n, P5564870318488503103.a n = A339106 (n + 1)

end A339106

/-!
# A339108: Number of compositions (ordered partitions) of n into distinct parts >= 7.

The programs for A339108, there is no canonical definition to state claims against.
-/

/-! ## A339108.P3239208942433680063

`A339170(n)+A339109(n)`
-/

namespace A339108.P3239208942433680063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339170 n + A339109 n

end

end A339108.P3239208942433680063

/-! ## A339108.P12061689470735341643

`A339110(n)+A339171(n)+A339170(n)`
-/

namespace A339108.P12061689470735341643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339110 n + (A339171 n + A339170 n)

end

end A339108.P12061689470735341643

/-! ## A339108.P10699379228135109840

`A339104(n)-A339169(n)`
-/

namespace A339108.P10699379228135109840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339104 n - A339169 n

end

end A339108.P10699379228135109840

/-! ## A339108.P1747458900711225900

`A339104(n)+A057428(n)*A339169(n)`
-/

namespace A339108.P1747458900711225900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339104 n + A057428 n * A339169 n

end

end A339108.P1747458900711225900

/-! ## A339108.P6539646569199213150

`A339103(n)-(A339169(n)+A339166(n))`
-/

namespace A339108.P6539646569199213150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339103 n - (A339169 n + A339166 n)

end

end A339108.P6539646569199213150

/-!
# A339109: Number of compositions (ordered partitions) of n into distinct parts >= 8.

The programs for A339109, there is no canonical definition to state claims against.
-/

/-! ## A339109.P8531300891993028057

`A339171(n)+A339110(n)`
-/

namespace A339109.P8531300891993028057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339171 n + A339110 n

end

end A339109.P8531300891993028057

/-! ## A339109.P2845262274134872736

`A339108(n)-A339170(n)`
-/

namespace A339109.P2845262274134872736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339108 n - A339170 n

end

end A339109.P2845262274134872736

/-! ## A339109.P4749269551768227018

`A339104(n)-(A339170(n)+A339169(n))`
-/

namespace A339109.P4749269551768227018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339104 n - (A339170 n + A339169 n)

end

end A339109.P4749269551768227018

/-! ## A339109.P11252918342085038232

`A339104(n)-A339169(n)-A339170(A028310(n))`
-/

namespace A339109.P11252918342085038232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339104 n - A339169 n - A339170 (A028310 n).toNat

end

end A339109.P11252918342085038232

/-! ## A339109.P1630298337746248833

`A339103(n)-(A339169(n)+A339166(n))-A339170(n)`
-/

namespace A339109.P1630298337746248833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339103 n - (A339169 n + A339166 n) - A339170 n

end

end A339109.P1630298337746248833

/-!
# A339110: Number of compositions (ordered partitions) of n into distinct parts >= 9.

The programs for A339110, there is no canonical definition to state claims against.
-/

/-! ## A339110.P6259842857287341373

`A339109(n)-A339171(n)`
-/

namespace A339110.P6259842857287341373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339109 n - A339171 n

end

end A339110.P6259842857287341373

/-! ## A339110.P15491587078645155444

`A339108(n)-(A339171(n)+A339170(n))`
-/

namespace A339110.P15491587078645155444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339108 n - (A339171 n + A339170 n)

end

end A339110.P15491587078645155444

/-! ## A339110.P12028842187493791618

`A339108(n)-A339170(n)-A339171(A028310(n))`
-/

namespace A339110.P12028842187493791618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339108 n - A339170 n - A339171 (A028310 n).toNat

end

end A339110.P12028842187493791618

/-! ## A339110.P9937416441785967259

`A339104(n)-(A339170(n)+A339169(n))-A339171(n)`
-/

namespace A339110.P9937416441785967259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339104 n - (A339170 n + A339169 n) - A339171 n

end

end A339110.P9937416441785967259

/-! ## A339110.P10069930676855903967

`A339109(n)-A339172(record[A348553(n)-A026830(n)])`
-/

namespace A339110.P10069930676855903967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348553 n - A026830 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339109 n - A339172 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A339110.P10069930676855903967

/-!
# A339111: Seeds not producing -1 under the A339091 protocol. The complement of A339093.

The programs for A339111, there is no canonical definition to state claims against.
-/

/-! ## A339111.P14713505250094223389

`lt[0, A339092(n+1)]+1`
-/

namespace A339111.P14713505250094223389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339092 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A339111.P14713505250094223389

/-! ## A339111.P5242600065902095384

`record[(n+1)%A200962(abs(A339092(n+1)))]`
-/

namespace A339111.P5242600065902095384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A200962 |A339092 (n + 1)|.toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A339111.P5242600065902095384

/-! ## A339111.P14644386950750367061

`eq[char[A339093(n+1)], A000007(n)]`
-/

namespace A339111.P14644386950750367061
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339093 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A339111.P14644386950750367061

/-! ## A339111.P15738277809303043640

`eq[char[A339093(n+1)], A000038(n)]`
-/

namespace A339111.P15738277809303043640
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339093 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A339111.P15738277809303043640

/-! ## A339111.P17706770225675814084

`eq[char[A339093(n+1)], A036987(2*n)]`
-/

namespace A339111.P17706770225675814084
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339093 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A339111.P17706770225675814084

/-! ## A339111.P15797634464794643601

`eq[char[A339093(n+1)], A302244(2*n)]`
-/

namespace A339111.P15797634464794643601
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339093 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302244 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A339111.P15797634464794643601

/-!
# A339112: Products of primes of semiprime index (A106349).

The programs for A339112, there is no canonical definition to state claims against.
-/

/-! ## A339112.P15444486446902551875

`∩[A320628(n+1), A368729(n+1)]`
-/

namespace A339112.P15444486446902551875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320628 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368729 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A339112.P15444486446902551875

/-! ## A339112.P6927482610959976506

`∩[A320629(n+1), A368729(n+1)]`
-/

namespace A339112.P6927482610959976506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368729 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A339112.P6927482610959976506

/-! ## A339112.P16076171366405369657

`∩[A292050(n+1), A320629(n+1)]`
-/

namespace A339112.P16076171366405369657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320629 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A339112.P16076171366405369657

/-! ## A339112.P893297292465817317

`eq[A108920(n+1), A302242(n+1)]+1`
-/

namespace A339112.P893297292465817317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108920 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302242 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A339112.P893297292465817317

/-! ## A339112.P2273841815251853212

`∩[A320629(n+1), A368728(n+1)]`
-/

namespace A339112.P2273841815251853212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320629 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A339112.P2273841815251853212

/-!
# A339113: Products of primes of squarefree semiprime index (A322551).

The programs for A339113, there is no canonical definition to state claims against.
-/

/-! ## A339113.P5025517775369303109

`∩[A302478(n+1), A339112(n+1)]`
-/

namespace A339113.P5025517775369303109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302478 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A339113.P5025517775369303109

/-! ## A339113.P14369144666451406867

`∪[A309356(n+1), A309356(n+1)²]`
-/

namespace A339113.P14369144666451406867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309356 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309356 (n + 1) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A339113.P14369144666451406867

/-! ## A339113.P13454255195807621537

`∪[A309356(n+1)^2, A309356(n+2)]`
-/

namespace A339113.P13454255195807621537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309356 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309356 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A339113.P13454255195807621537

/-! ## A339113.P13359300199627031426

`∩[A302497(n+1), A339112(n+1)]`
-/

namespace A339113.P13359300199627031426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302497 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A339113.P13359300199627031426

/-! ## A339113.P16079339367422782691

`∩[A339112(n+1), A382304(n+1)]`
-/

namespace A339113.P16079339367422782691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339112 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382304 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A339113.P16079339367422782691

/-!
# A339114: Least semiprime whose prime indices sum to n.

The programs for A339114, there is no canonical definition to state claims against.
-/

/-! ## A339114.P8286579572523419305

`fp[A390363(n+1)-1]+1`
-/

namespace A339114.P8286579572523419305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390363 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A339114.P8286579572523419305

/-! ## A339114.P12058297404045530616

`A100484(n+1)-(char[2]+char[4])`
-/

namespace A339114.P12058297404045530616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) - (((if ∃ j, f1 j = n then 1 else 0) + (if ∃ j, f2 j = n then 1 else 0) : ℕ) : ℤ)

end

end A339114.P12058297404045530616

/-! ## A339114.P12806386909391974977

`A001747(n+2)-(char[2]+char[4])`
-/

namespace A339114.P12806386909391974977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (n + 2) - (((if ∃ j, f1 j = n then 1 else 0) + (if ∃ j, f2 j = n then 1 else 0) : ℕ) : ℤ)

end

end A339114.P12806386909391974977

/-! ## A339114.P15799216827047980790

`2*A000040(n+1)-(char[2]+char[4])`
-/

namespace A339114.P15799216827047980790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000040 (n + 1) - (((if ∃ j, f1 j = n then 1 else 0) + (if ∃ j, f2 j = n then 1 else 0) : ℕ) : ℤ)

end

end A339114.P15799216827047980790

/-! ## A339114.P14642917766564666120

`2*eq[2, A007012(n)]-(char[2]+char[4])`
-/

namespace A339114.P14642917766564666120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007012 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - (((if ∃ j, f3 j = n then 1 else 0) + (if ∃ j, f4 j = n then 1 else 0) : ℕ) : ℤ)

end

end A339114.P14642917766564666120

/-! ## A339114.P849577671974092971

`record[2*A014963(n+2)]-(char[2]+char[4])`
-/

namespace A339114.P849577671974092971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014963 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (((if ∃ j, f2 j = n then 1 else 0) + (if ∃ j, f3 j = n then 1 else 0) : ℕ) : ℤ)

end

end A339114.P849577671974092971

/-! ## A339114.P15144431565697527561

`A004277(A000040(n+1))-(char[2]+char[4])`
-/

namespace A339114.P15144431565697527561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A000040 (n + 1)).toNat - (((if ∃ j, f1 j = n then 1 else 0) + (if ∃ j, f2 j = n then 1 else 0) : ℕ) : ℤ)

end

end A339114.P15144431565697527561

/-! ## A339114.P15374818107989773414

`xor(A051903(a(n-2)), A072055(n+1))` with `a(0)=4, a(1)=6`
-/

namespace A339114.P15374818107989773414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 6] fun n a =>
  Int.xor (A051903 (a (n - 2)).toNat) (A072055 (n + 1))

end

end A339114.P15374818107989773414

/-! ## A339114.P3354595579578592828

`record[2*A020639(n+2)]-val(A063539(n+1), n+2)`
-/

namespace A339114.P3354595579578592828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (SequenceMachineLib.valuation (A063539 (n + 1)).toNat (n + 2) : ℤ)

end

end A339114.P3354595579578592828

/-!
# A339115: Greatest semiprime whose prime indices sum to n.

The programs for A339115, there is no canonical definition to state claims against.
-/

/-! ## A339115.P3586750781120674932

`A098350(A187829(n+1)+A104563(n))`
-/

namespace A339115.P3586750781120674932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098350 (A187829 (n + 1) + A104563 n).toNat

end

end A339115.P3586750781120674932

/-! ## A339115.P79690809271051607

`A338904(floor((n/2)²+n)+2)`
-/

namespace A339115.P79690809271051607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338904 (⌊((n : ℚ) / 2) ^ 2 + (n : ℚ)⌋ + 2).toNat

end

end A339115.P79690809271051607

/-! ## A339115.P29375530563679754

`A274607(∑[n+1]+2)`
-/

namespace A339115.P29375530563679754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274607 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A339115.P29375530563679754

/-! ## A339115.P10312164835151998188

`record[A098350(A227925(n))]`
-/

namespace A339115.P10312164835151998188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098350 (A227925 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A339115.P10312164835151998188

/-! ## A339115.P2086185034059140412

`filter[A242455(n+1), A064911(#)]`
-/

namespace A339115.P2086185034059140412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A339115.P2086185034059140412

/-!
# A339116: Triangle of all squarefree semiprimes grouped by greater prime factor, read by rows.

The programs for A339116, the canonical program `A339116.P16320538012076833664` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339116 has offset 2).

The definition of A339116 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A339116.P5641835755785272731

`A087112(comp[∑[n]])`
-/

namespace A339116.P5641835755785272731
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A339116.P5641835755785272731

namespace A339116

/-- `A087112(comp[∑[n]])` -/
def P5641835755785272731.Spec : Prop :=
  ∀ n, P5641835755785272731.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P17470743279998131968

`filter[A087112(n+1), A008683(#)]`
-/

namespace A339116.P17470743279998131968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008683 (f1 j).toNat = 1) n)

end

end A339116.P17470743279998131968

namespace A339116

/-- `filter[A087112(n+1), A008683(#)]` -/
def P17470743279998131968.Spec : Prop :=
  ∀ n, P17470743279998131968.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P4079206306162368874

`filter[A087112(1+n), A008966(#)]`
-/

namespace A339116.P4079206306162368874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A339116.P4079206306162368874

namespace A339116

/-- `filter[A087112(1+n), A008966(#)]` -/
def P4079206306162368874.Spec : Prop :=
  ∀ n, P4079206306162368874.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P16320538012076833664

`filter[A087112(n+1), A049240(#)]`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A339116

/-- `filter[A087112(n+1), A049240(#)]` -/
def P16320538012076833664.Spec : Prop :=
  ∀ n, P16320538012076833664.a n = A339116 (n + 2)

theorem P16320538012076833664.correct : P16320538012076833664.Spec := by
  intro n
  simp only [A339116, Nat.add_sub_cancel]

end A339116

/-! ## A339116.P12660243945923861947

`filter[A087112(n+1), A181183(#)]`
-/

namespace A339116.P12660243945923861947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A181183 (f1 j).toNat = 1) n)

end

end A339116.P12660243945923861947

namespace A339116

/-- `filter[A087112(n+1), A181183(#)]` -/
def P12660243945923861947.Spec : Prop :=
  ∀ n, P12660243945923861947.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P11348094199932248397

`filter[A087112(n+1), A262684(#)]`
-/

namespace A339116.P11348094199932248397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262684 (f1 j).toNat = 1) n)

end

end A339116.P11348094199932248397

namespace A339116

/-- `filter[A087112(n+1), A262684(#)]` -/
def P11348094199932248397.Spec : Prop :=
  ∀ n, P11348094199932248397.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P7421447413540379167

`filter[A087112(n+1), A280710(#)]`
-/

namespace A339116.P7421447413540379167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A339116.P7421447413540379167

namespace A339116

/-- `filter[A087112(n+1), A280710(#)]` -/
def P7421447413540379167.Spec : Prop :=
  ∀ n, P7421447413540379167.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P7554286770527428630

`filter[A087112(n+1), A295316(#)]`
-/

namespace A339116.P7554286770527428630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295316 (f1 j).toNat = 1) n)

end

end A339116.P7554286770527428630

namespace A339116

/-- `filter[A087112(n+1), A295316(#)]` -/
def P7554286770527428630.Spec : Prop :=
  ∀ n, P7554286770527428630.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P11483306974591709484

`filter[A087112(n+1), A323154(#)]`
-/

namespace A339116.P11483306974591709484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323154 (f1 j).toNat = 1) n)

end

end A339116.P11483306974591709484

namespace A339116

/-- `filter[A087112(n+1), A323154(#)]` -/
def P11483306974591709484.Spec : Prop :=
  ∀ n, P11483306974591709484.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P8960805159190096734

`filter[A087112(n+1), A343219(#)]`
-/

namespace A339116.P8960805159190096734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A343219 (f1 j).toNat = 1) n)

end

end A339116.P8960805159190096734

namespace A339116

/-- `filter[A087112(n+1), A343219(#)]` -/
def P8960805159190096734.Spec : Prop :=
  ∀ n, P8960805159190096734.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P14469568978677074344

`filter[A087112(n+1), A353471(#)]`
-/

namespace A339116.P14469568978677074344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353471 (f1 j).toNat = 1) n)

end

end A339116.P14469568978677074344

namespace A339116

/-- `filter[A087112(n+1), A353471(#)]` -/
def P14469568978677074344.Spec : Prop :=
  ∀ n, P14469568978677074344.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P6908118431975450079

`filter[A087112(n+1), A353519(#)]`
-/

namespace A339116.P6908118431975450079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353519 (f1 j).toNat = 1) n)

end

end A339116.P6908118431975450079

namespace A339116

/-- `filter[A087112(n+1), A353519(#)]` -/
def P6908118431975450079.Spec : Prop :=
  ∀ n, P6908118431975450079.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P15922428656176803608

`filter[A087112(n+1), A353559(#)]`
-/

namespace A339116.P15922428656176803608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353559 (f1 j).toNat = 1) n)

end

end A339116.P15922428656176803608

namespace A339116

/-- `filter[A087112(n+1), A353559(#)]` -/
def P15922428656176803608.Spec : Prop :=
  ∀ n, P15922428656176803608.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P12818821509521249109

`filter[A087112(n+1), A353629(#)]`
-/

namespace A339116.P12818821509521249109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353629 (f1 j).toNat = 1) n)

end

end A339116.P12818821509521249109

namespace A339116

/-- `filter[A087112(n+1), A353629(#)]` -/
def P12818821509521249109.Spec : Prop :=
  ∀ n, P12818821509521249109.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P17995592662398398668

`filter[A087112(n+1), A353669(#)]`
-/

namespace A339116.P17995592662398398668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353669 (f1 j).toNat = 1) n)

end

end A339116.P17995592662398398668

namespace A339116

/-- `filter[A087112(n+1), A353669(#)]` -/
def P17995592662398398668.Spec : Prop :=
  ∀ n, P17995592662398398668.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P16364519410229649419

`filter[A087112(n+2), A353627(#)]`
-/

namespace A339116.P16364519410229649419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353627 (f1 j).toNat = 1) n)

end

end A339116.P16364519410229649419

namespace A339116

/-- `filter[A087112(n+2), A353627(#)]` -/
def P16364519410229649419.Spec : Prop :=
  ∀ n, P16364519410229649419.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P5688984118236907660

`filter[A087112(n+2), A353628(#)]`
-/

namespace A339116.P5688984118236907660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087112 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353628 (f1 j).toNat = 1) n)

end

end A339116.P5688984118236907660

namespace A339116

/-- `filter[A087112(n+2), A353628(#)]` -/
def P5688984118236907660.Spec : Prop :=
  ∀ n, P5688984118236907660.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P11138824490200769754

`A389809(n+1)+A173706(n+1)`
-/

namespace A339116.P11138824490200769754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389809 (n + 1) + A173706 (n + 1)

end

end A339116.P11138824490200769754

namespace A339116

/-- `A389809(n+1)+A173706(n+1)` -/
def P11138824490200769754.Spec : Prop :=
  ∀ n, P11138824490200769754.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P4109036268661372241

`A037126(n+1)*A389809(n+1)`
-/

namespace A339116.P4109036268661372241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037126 (n + 1) * A389809 (n + 1)

end

end A339116.P4109036268661372241

namespace A339116

/-- `A037126(n+1)*A389809(n+1)` -/
def P4109036268661372241.Spec : Prop :=
  ∀ n, P4109036268661372241.a n = A339116 (n + 2)

end A339116

/-! ## A339116.P13951603668080280350

`A173706(n+1)+A000040(comp[∑[n]]-n)`
-/

namespace A339116.P13951603668080280350
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173706 (n + 1) + A000040 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n - n)

end

end A339116.P13951603668080280350

namespace A339116

/-- `A173706(n+1)+A000040(comp[∑[n]]-n)` -/
def P13951603668080280350.Spec : Prop :=
  ∀ n, P13951603668080280350.a n = A339116 (n + 2)

end A339116

/-!
# A339117: Number of cycles in the grid graph P_5 X P_n.

The programs for A339117, the canonical program `A339117.P12793517385671074858` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339117 has offset 2).

The definition of A339117 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A339117.P12793517385671074858

`ogf((10-42x+149x^2-300x^3-393x^4+693x^5+230x^6-473x^7-72x^8+202x^9+84x^10)/(1-15x+72x^2-169x^3+194x^4+109x^5-552x^6+371x^7+241x^8-316x^9-34x^10+120x^11+6x^12-28x^13))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A339117

/-- `ogf((10-42x+149x^2-300x^3-393x^4+693x^5+230x^6-473x^7-72x^8+202x^9+84x^10)/(1-15x+72x^2-169x^3+194x^4+109x^5-552x^6+371x^7+241x^8-316x^9-34x^10+120x^11+6x^12-28x^13))` -/
def P12793517385671074858.Spec : Prop :=
  ∀ n, P12793517385671074858.a n = A339117 (n + 2)

theorem P12793517385671074858.correct : P12793517385671074858.Spec := by
  intro n
  simp only [A339117, Nat.add_sub_cancel]

end A339117

/-! ## A339117.P5543462231862512210

`A231829(A141214(n+1))`
-/

namespace A339117.P5543462231862512210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231829 (A141214 (n + 1)).toNat

end

end A339117.P5543462231862512210

namespace A339117

/-- `A231829(A141214(n+1))` -/
def P5543462231862512210.Spec : Prop :=
  ∀ n, P5543462231862512210.a n = A339117 (n + 2)

end A339117

/-!
# A339118: Number of cycles in the grid graph P_6 X P_n.

The programs for A339118, there is no canonical definition to state claims against.
-/

/-! ## A339118.P3961529895128410514

`A231829(A374005(n+1))`
-/

namespace A339118.P3961529895128410514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231829 (A374005 (n + 1)).toNat

end

end A339118.P3961529895128410514

/-!
# A339119: Number of cycles in the grid graph P_7 X P_n.

The programs for A339119, there is no canonical definition to state claims against.
-/

/-! ## A339119.P11838055960067202365

`A231829(A374007(n+1))`
-/

namespace A339119.P11838055960067202365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231829 (A374007 (n + 1)).toNat

end

end A339119.P11838055960067202365

/-!
# A339120: Number of cycles in the grid graph P_8 X P_n.

The programs for A339120, there is no canonical definition to state claims against.
-/

/-! ## A339120.P5374055602139707845

`A231829(C(n+7, 2)+n+1)`
-/

namespace A339120.P5374055602139707845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231829 (Nat.choose (n + 7) 2 + (n + 1))

end

end A339120.P5374055602139707845

/-!
# A339121: Number of cycles in the grid graph P_9 X P_n.

The programs for A339121, there is no canonical definition to state claims against.
-/

/-! ## A339121.P6062306889651461749

`A231829(A374009(n+1))`
-/

namespace A339121.P6062306889651461749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231829 (A374009 (n + 1)).toNat

end

end A339121.P6062306889651461749

/-!
# A339123: Number of 2-connected multigraphs with n edges and rooted at two indistinguishable vertices and have no decomposition into parallel components rooted at the two distinguished vertices.

The programs for A339123, there is no canonical definition to state claims against.
-/

/-! ## A339123.P205939736740321094

`floor(A323788(n)/83)`
-/

namespace A339123.P205939736740321094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A323788 n : ℚ) / 83⌋

end

end A339123.P205939736740321094

/-! ## A339123.P3013784717026659850

`A088931(A341532(n))`
-/

namespace A339123.P3013784717026659850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088931 (A341532 n).toNat

end

end A339123.P3013784717026659850

/-! ## A339123.P18063945519500836040

`A230493(∏[A230725(n)])`
-/

namespace A339123.P18063945519500836040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230725 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230493 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A339123.P18063945519500836040

/-! ## A339123.P9719243499082978768

`A221956(∏[A153691(n+1)])`
-/

namespace A339123.P9719243499082978768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153691 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221956 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A339123.P9719243499082978768

/-!
# A339124: a(n) is the number of squares at distance n from the central square of a golden square fractal.

The programs for A339124, the canonical program `A339124.P11922231893244906762` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339124 has offset 0).

The definition of A339124 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A339124.P17684537256803856210

`ogf((1+x+2x^2-2x^4)/(1-3x+2x^2-2x^4))`
-/

namespace A339124.P17684537256803856210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 0, -2] [1, -3, 2, 0, -2] n

end

end A339124.P17684537256803856210

namespace A339124

/-- `ogf((1+x+2x^2-2x^4)/(1-3x+2x^2-2x^4))` -/
def P17684537256803856210.Spec : Prop :=
  ∀ n, P17684537256803856210.a n = A339124 n

/-- Found by the tactic `generating_function`. -/
theorem P17684537256803856210.correct : P17684537256803856210.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A339124, Nat.add_sub_cancel, A339124.P17684537256803856210.a, A339124.P11922231893244906762.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A339124

/-! ## A339124.P11922231893244906762

`3*a(n-1)-2*a(n-2)+2*a(n-4)` with `a(0)=1, a(1)=4, a(2)=12, a(3)=28, a(4)=60`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A339124

/-- `3*a(n-1)-2*a(n-2)+2*a(n-4)` -/
def P11922231893244906762.Spec : Prop :=
  ∀ n, P11922231893244906762.a n = A339124 n

theorem P11922231893244906762.correct : P11922231893244906762.Spec := by
  intro n
  simp only [A339124]

end A339124

/-! ## A339124.P17167577620409908442

`A000007(n)+Δ[A269962(A028310(n))]`
-/

namespace A339124.P17167577620409908442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269962 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A339124.P17167577620409908442

namespace A339124

/-- `A000007(n)+Δ[A269962(A028310(n))]` -/
def P17167577620409908442.Spec : Prop :=
  ∀ n, P17167577620409908442.a n = A339124 n

end A339124

/-! ## A339124.P5469439740909508933

`Δ[A269962(A028310(n))+A040000(n)]`
-/

namespace A339124.P5469439740909508933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269962 (A028310 n).toNat + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339124.P5469439740909508933

namespace A339124

/-- `Δ[A269962(A028310(n))+A040000(n)]` -/
def P5469439740909508933.Spec : Prop :=
  ∀ n, P5469439740909508933.a n = A339124 n

end A339124

/-! ## A339124.P12638890093790528129

`Δ[A269962(A028310(n))-A054977(n)]`
-/

namespace A339124.P12638890093790528129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269962 (A028310 n).toNat - A054977 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339124.P12638890093790528129

namespace A339124

/-- `Δ[A269962(A028310(n))-A054977(n)]` -/
def P12638890093790528129.Spec : Prop :=
  ∀ n, P12638890093790528129.a n = A339124 n

end A339124

/-! ## A339124.P17887742115621385109

`Δ[A269962(A028310(n))-A057428(n)]`
-/

namespace A339124.P17887742115621385109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269962 (A028310 n).toNat - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339124.P17887742115621385109

namespace A339124

/-- `Δ[A269962(A028310(n))-A057428(n)]` -/
def P17887742115621385109.Spec : Prop :=
  ∀ n, P17887742115621385109.a n = A339124 n

end A339124

/-! ## A339124.P6271427484349207545

`Δ[A269962(A028310(n))+A036453(n+1)]`
-/

namespace A339124.P6271427484349207545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269962 (A028310 n).toNat + A036453 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339124.P6271427484349207545

namespace A339124

/-- `Δ[A269962(A028310(n))+A036453(n+1)]` -/
def P6271427484349207545.Spec : Prop :=
  ∀ n, P6271427484349207545.a n = A339124 n

end A339124

/-! ## A339124.P1376870444788809355

`A269962(n+1)+A000007(n)-A269962(A028310(n))`
-/

namespace A339124.P1376870444788809355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269962 (n + 1) + (A000007 n - A269962 (A028310 n).toNat)

end

end A339124.P1376870444788809355

namespace A339124

/-- `A269962(n+1)+A000007(n)-A269962(A028310(n))` -/
def P1376870444788809355.Spec : Prop :=
  ∀ n, P1376870444788809355.a n = A339124 n

end A339124

/-! ## A339124.P3640825451615994944

`A269962(n+1)+A057428(n)*A269962(A028310(n))`
-/

namespace A339124.P3640825451615994944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269962 (n + 1) + A057428 n * A269962 (A028310 n).toNat

end

end A339124.P3640825451615994944

namespace A339124

/-- `A269962(n+1)+A057428(n)*A269962(A028310(n))` -/
def P3640825451615994944.Spec : Prop :=
  ∀ n, P3640825451615994944.a n = A339124 n

end A339124

/-! ## A339124.P9009938133119145881

`A054977(n)*A269962(n+1)-A269962(A028310(n))`
-/

namespace A339124.P9009938133119145881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A269962 (n + 1) - A269962 (A028310 n).toNat

end

end A339124.P9009938133119145881

namespace A339124

/-- `A054977(n)*A269962(n+1)-A269962(A028310(n))` -/
def P9009938133119145881.Spec : Prop :=
  ∀ n, P9009938133119145881.a n = A339124 n

end A339124

/-! ## A339124.P11293730030125059911

`Δ[A269962(A028310(n))%A103453(n)]`
-/

namespace A339124.P11293730030125059911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A269962 (A028310 n).toNat) (A103453 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339124.P11293730030125059911

namespace A339124

/-- `Δ[A269962(A028310(n))%A103453(n)]` -/
def P11293730030125059911.Spec : Prop :=
  ∀ n, P11293730030125059911.a n = A339124 n

end A339124

/-! ## A339124.P12613273261899218052

`A105523(2*n)+Δ[A269962(A028310(n))]`
-/

namespace A339124.P12613273261899218052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269962 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105523 (2 * n) + (f1 (n + 1) - f1 n)

end

end A339124.P12613273261899218052

namespace A339124

/-- `A105523(2*n)+Δ[A269962(A028310(n))]` -/
def P12613273261899218052.Spec : Prop :=
  ∀ n, P12613273261899218052.a n = A339124 n

end A339124

/-!
# A339125: Odd composite integers m such that A000032(m-J(m,5)) == 2*J(m,5) (mod m), where J(m,5) is the Jacobi symbol.

The programs for A339125, there is no canonical definition to state claims against.
-/

/-! ## A339125.P13981919254792267713

`∩[A320323(n+1), A339129(n+1)]`
-/

namespace A339125.P13981919254792267713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320323 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339129 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A339125.P13981919254792267713

/-! ## A339125.P1797842408447262288

`p?[A279336(2*n+1)]²`
-/

namespace A339125.P1797842408447262288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279336 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2

end

end A339125.P1797842408447262288

/-! ## A339125.P16135978143341441883

`A300516(A086339(n+2))`
-/

namespace A339125.P16135978143341441883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300516 (A086339 (n + 2)).toNat

end

end A339125.P16135978143341441883

/-! ## A339125.P14337311602780012895

`record[A358786(A358793(n+2))]`
-/

namespace A339125.P14337311602780012895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358786 (A358793 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A339125.P14337311602780012895

/-! ## A339125.P3611292982244315843

`filter[A090260(n+1), A302048(#)]`
-/

namespace A339125.P3611292982244315843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A302048 (f1 j).toNat = 1) n)

end

end A339125.P3611292982244315843

/-!
# A339126: Odd composite integers m such that A006497(m-J(m,13)) == 2*J(m,13) (mod m), where J(m,13) is the Jacobi symbol.

The programs for A339126, there is no canonical definition to state claims against.
-/

/-! ## A339126.P11188331602090363976

`A060821(A001710(n))+A001248(n+2)`
-/

namespace A339126.P11188331602090363976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060821 (A001710 n).toNat + A001248 (n + 2)

end

end A339126.P11188331602090363976

/-!
# A339127: Odd composite integers m such that A087130(m-J(m,29)) == 2*J(m,29) (mod m), where J(m,29) is the Jacobi symbol.

The programs for A339127, there is no canonical definition to state claims against.
-/

/-! ## A339127.P17105036386402617660

`∩[A272266(n+1), A333854(n+1)]`
-/

namespace A339127.P17105036386402617660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272266 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333854 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A339127.P17105036386402617660

/-! ## A339127.P13167798411388327458

`∪[A000290(2*n+3), A014612(A120804(2*n+3))]`
-/

namespace A339127.P13167798411388327458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (2 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (A120804 (2 * n + 3)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A339127.P13167798411388327458

/-! ## A339127.P16056853580937660055

`A319152(A029964(n+2))`
-/

namespace A339127.P16056853580937660055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319152 (A029964 (n + 2)).toNat

end

end A339127.P16056853580937660055

/-!
# A339129: Odd composite integers m such that A005248(m-J(m,5)) == 2 (mod m), where J(m,5) is the Jacobi symbol.

The programs for A339129, there is no canonical definition to state claims against.
-/

/-! ## A339129.P16009425319518759393

`A339842(A101528(n+1))`
-/

namespace A339129.P16009425319518759393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339842 (A101528 (n + 1)).toNat

end

end A339129.P16009425319518759393

/-!
# A339130: Odd composite integers m such that A003501(m-J(m,21)) == 2 (mod m) and gcd(m,21)=1, where J(m,21) is the Jacobi symbol.

The programs for A339130, there is no canonical definition to state claims against.
-/

/-! ## A339130.P12027227984762986333

`A348754(lt[2^n, lcm(n, A246788(n))])`
-/

namespace A339130.P12027227984762986333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (A246788 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348754 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A339130.P12027227984762986333

/-!
# A339131: Odd composite integers m such that A056854(m-J(m,45)) == 2 (mod m) and gcd(m,45)=1, where J(m,45) is the Jacobi symbol.

The programs for A339131, there is no canonical definition to state claims against.
-/

/-! ## A339131.P12880280611471477753

`A109861(A372517(n+1)+1)`
-/

namespace A339131.P12880280611471477753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109861 (A372517 (n + 1) + 1).toNat

end

end A339131.P12880280611471477753

/-!
# A339132: Milk shuffle of the binary representation of n.

The programs for A339132, there is no canonical definition to state claims against.
-/

/-! ## A339132.P8101744704859766182

`∑{p}[A277933(n), A324293(#)]`
-/

namespace A339132.P8101744704859766182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277933 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A324293 p

end

end A339132.P8101744704859766182

/-! ## A339132.P17713304005538125907

`A053645(record[or(2, n)]%A352230(n+1))`
-/

namespace A339132.P17713304005538125907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) (A352230 (n + 1))).toNat

end

end A339132.P17713304005538125907

/-! ## A339132.P669770910457538466

`A007814(A010015(n))+A006257(n)`
-/

namespace A339132.P669770910457538466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A010015 n).toNat + A006257 n

end

end A339132.P669770910457538466

/-! ## A339132.P9112470979112377861

`A007814(A351018(n))+A006257(n)`
-/

namespace A339132.P9112470979112377861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A351018 n).toNat + A006257 n

end

end A339132.P9112470979112377861

/-! ## A339132.P8928544031155093553

`A072648(A094967(n))-A035327(n)`
-/

namespace A339132.P8928544031155093553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072648 (A094967 n).toNat - A035327 n

end

end A339132.P8928544031155093553

/-!
# A339133: a(n) = A339107(n)*A339107(n+1)/(A339107(n)+A339107(n+1)).

The programs for A339133, there is no canonical definition to state claims against.
-/

/-! ## A339133.P9174443297451125693

`A339107(n+1)*A339107(n+2)/(A339107(n+1)+A339107(n+2))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A339133.P9174443297451125693
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A339107 (n + 1) * A339107 (n + 2) : ℚ) / (A339107 (n + 1) + A339107 (n + 2) : ℚ)

end

end A339133.P9174443297451125693

/-!
# A339134: Indices in A338884 where records occur.

The programs for A339134, there is no canonical definition to state claims against.
-/

/-! ## A339134.P16252200899388841266

`A091879(A266465(n+1))`
-/

namespace A339134.P16252200899388841266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091879 (A266465 (n + 1)).toNat

end

end A339134.P16252200899388841266

/-!
# A339136: Number of (undirected) cycles in the graph C_3 X P_n.

The programs for A339136, the canonical program `A339136.P15022024842046345411` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339136 has offset 1).

The definition of A339136 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 208 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A339136.P4847893133581543883

`ogf((1+9x)/(1-5x+7x^2-3x^3))`
-/

namespace A339136.P4847893133581543883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 9] [1, -5, 7, -3] n

end

end A339136.P4847893133581543883

namespace A339136

/-- `ogf((1+9x)/(1-5x+7x^2-3x^3))` -/
def P4847893133581543883.Spec : Prop :=
  ∀ n, P4847893133581543883.a n = A339136 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4847893133581543883.correct : P4847893133581543883.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A339136, Nat.add_sub_cancel, A339136.P4847893133581543883.a, A339136.P15022024842046345411.f1, A339136.P15022024842046345411.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A339136

/-! ## A339136.P15022024842046345411

`∑[6*3^n-5]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A339136

/-- `∑[6*3^n-5]` -/
def P15022024842046345411.Spec : Prop :=
  ∀ n, P15022024842046345411.a n = A339136 (n + 1)

theorem P15022024842046345411.correct : P15022024842046345411.Spec := by
  intro n
  simp only [A339136, Nat.add_sub_cancel]

end A339136

/-! ## A339136.P16874898876976716415

`∑[3*a(n-1)+10]` with `a(0)=1`
-/

namespace A339136.P16874898876976716415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339136.P16874898876976716415

namespace A339136

/-- `∑[3*a(n-1)+10]` -/
def P16874898876976716415.Spec : Prop :=
  ∀ n, (P16874898876976716415.a n : ℤ) = A339136 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16874898876976716415.correct : P16874898876976716415.Spec := by
  sequence_tactic Tactics.keepers_merged [A339136] [A339136.P16874898876976716415.f1, A339136.P16874898876976716415.a, A339136.P15022024842046345411.f1, A339136.P15022024842046345411.a] []

end A339136

/-! ## A339136.P12294541315099998897

`∑[∑[3*a(n-1)]]` with `a(0)=1, a(1)=12`
-/

namespace A339136.P12294541315099998897
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 12] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339136.P12294541315099998897

namespace A339136

/-- `∑[∑[3*a(n-1)]]` -/
def P12294541315099998897.Spec : Prop :=
  ∀ n, (P12294541315099998897.a n : ℤ) = A339136 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12294541315099998897.correct : P12294541315099998897.Spec := by
  sequence_tactic Tactics.keepers_merged [A339136] [A339136.P12294541315099998897.f2, A339136.P12294541315099998897.f1, A339136.P12294541315099998897.a, A339136.P15022024842046345411.f1, A339136.P15022024842046345411.a] []

end A339136

/-! ## A339136.P14666627975567177111

`record[3^n-4*n]-n`
-/

namespace A339136.P14666627975567177111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - (4 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A339136.P14666627975567177111

namespace A339136

/-- `record[3^n-4*n]-n` -/
def P14666627975567177111.Spec : Prop :=
  ∀ n, P14666627975567177111.a n = A339136 (n + 1)

end A339136

/-! ## A339136.P855021061523635088

`3*a(n-1)+10*n+1` with `a(0)=1`
-/

namespace A339136.P855021061523635088
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (10 * n + 1)

end

end A339136.P855021061523635088

namespace A339136

/-- `3*a(n-1)+10*n+1` -/
def P855021061523635088.Spec : Prop :=
  ∀ n, (P855021061523635088.a n : ℤ) = A339136 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P855021061523635088.correct : P855021061523635088.Spec := by
  sequence_tactic Tactics.keepers_merged [A339136] [A339136.P855021061523635088.a, A339136.P15022024842046345411.f1, A339136.P15022024842046345411.a] []

end A339136

/-! ## A339136.P7634444126883269536

`A061982(n+2)+∑[n-2]`
-/

namespace A339136.P7634444126883269536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061982 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339136.P7634444126883269536

namespace A339136

/-- `A061982(n+2)+∑[n-2]` -/
def P7634444126883269536.Spec : Prop :=
  ∀ n, P7634444126883269536.a n = A339136 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7634444126883269536.correct : P7634444126883269536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A339136] [A339136.P7634444126883269536.f1, A339136.P7634444126883269536.a, A339136.P15022024842046345411.f1, A339136.P15022024842046345411.a] [A061982, A061982.P13631117991356415151.a]

end A339136

/-! ## A339136.P2702265839733186972

`3*A061981(n+1)+n+1`
-/

namespace A339136.P2702265839733186972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A061981 (n + 1) + (n + 1 : ℤ)

end

end A339136.P2702265839733186972

namespace A339136

/-- `3*A061981(n+1)+n+1` -/
def P2702265839733186972.Spec : Prop :=
  ∀ n, P2702265839733186972.a n = A339136 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2702265839733186972.correct : P2702265839733186972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A339136] [A339136.P2702265839733186972.a, A339136.P15022024842046345411.f1, A339136.P15022024842046345411.a] [A061981, A061981.P3646078623781529490.a]

end A339136

/-! ## A339136.P10138403578131685833

`A107583(n+2)-2*(n+1)`
-/

namespace A339136.P10138403578131685833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107583 (n + 2) - (2 * (n + 1) : ℤ)

end

end A339136.P10138403578131685833

namespace A339136

/-- `A107583(n+2)-2*(n+1)` -/
def P10138403578131685833.Spec : Prop :=
  ∀ n, P10138403578131685833.a n = A339136 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10138403578131685833.correct : P10138403578131685833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A339136] [A339136.P10138403578131685833.a, A339136.P15022024842046345411.f1, A339136.P15022024842046345411.a] [A107583, A107583.P8707585772826993051.a]

end A339136

/-! ## A339136.P18410928196513244328

`3*A186948(n+1)+n-2`
-/

namespace A339136.P18410928196513244328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A186948 (n + 1) + ((n : ℤ) - 2)

end

end A339136.P18410928196513244328

namespace A339136

/-- `3*A186948(n+1)+n-2` -/
def P18410928196513244328.Spec : Prop :=
  ∀ n, P18410928196513244328.a n = A339136 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18410928196513244328.correct : P18410928196513244328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A339136] [A339136.P18410928196513244328.a, A339136.P15022024842046345411.f1, A339136.P15022024842046345411.a] [A186948, A186948.P6848014094409711045.a]

end A339136

/-! ## A339136.P3103210588781744436

`3^(n+2)-A016885(n+1)`
-/

namespace A339136.P3103210588781744436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 2) : ℤ) - A016885 (n + 1)

end

end A339136.P3103210588781744436

namespace A339136

/-- `3^(n+2)-A016885(n+1)` -/
def P3103210588781744436.Spec : Prop :=
  ∀ n, P3103210588781744436.a n = A339136 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3103210588781744436.correct : P3103210588781744436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A339136] [A339136.P3103210588781744436.a, A339136.P15022024842046345411.f1, A339136.P15022024842046345411.a] [A016885, A016885.P12442016633976001399.a]

end A339136

/-! ## A339136.P8503124277980624304

`A061981(n+1)+A061981(n+1)+A060188(n+2)`
-/

namespace A339136.P8503124277980624304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061981 (n + 1) + (A061981 (n + 1) + A060188 (n + 2))

end

end A339136.P8503124277980624304

namespace A339136

/-- `A061981(n+1)+A061981(n+1)+A060188(n+2)` -/
def P8503124277980624304.Spec : Prop :=
  ∀ n, P8503124277980624304.a n = A339136 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8503124277980624304.correct : P8503124277980624304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A339136] [A339136.P8503124277980624304.a, A339136.P15022024842046345411.f1, A339136.P15022024842046345411.a] [A060188, A060188.P11107692300150342190.a, A061981, A061981.P3646078623781529490.a]

end A339136

/-! ## A339136.P11680817022821887143

`A151583(n+2)/(n+2)-n`
-/

namespace A339136.P11680817022821887143
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A151583 (n + 2) : ℚ) / (n + 2 : ℚ) - (n : ℚ)

end

end A339136.P11680817022821887143

namespace A339136

/-- `A151583(n+2)/(n+2)-n` -/
def P11680817022821887143.Spec : Prop :=
  ∀ n, P11680817022821887143.a n = (A339136 (n + 1) : ℚ)

end A339136

/-!
# A339137: Number of (undirected) cycles in the graph C_4 X P_n.

The programs for A339137, the canonical program `A339137.P12189930020924276339` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339137 has offset 1).

The definition of A339137 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 122 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A339137.P12189930020924276339

`ogf((1+18x-29x^2-6x^3)/(1-10x+26x^2-24x^3+5x^4+2x^5))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A339137

/-- `ogf((1+18x-29x^2-6x^3)/(1-10x+26x^2-24x^3+5x^4+2x^5))` -/
def P12189930020924276339.Spec : Prop :=
  ∀ n, P12189930020924276339.a n = A339137 (n + 1)

theorem P12189930020924276339.correct : P12189930020924276339.Spec := by
  intro n
  simp only [A339137, Nat.add_sub_cancel]

end A339137

/-!
# A339138: Lexicographically earliest sequence of distinct nonnegative terms such that the first digit d of a(n), for n > 1, is the sum of the two closest digits of d (they are the rightmost digit of a(n-1) and the next digit on the right of d).

The programs for A339138, there is no canonical definition to state claims against.
-/

/-! ## A339138.P2479690126149503611

`(∑[11-a(n-1)]-a(n-1))%A069324(n+1)` with `a(0)=0, a(1)=1`
-/

namespace A339138.P2479690126149503611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  11 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)) (A069324 (n + 1))

end

end A339138.P2479690126149503611

/-! ## A339138.P17423753877451218882

`ceil(n/2*A010132(A117642(n)))`
-/

namespace A339138.P17423753877451218882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2 * (A010132 (A117642 n).toNat : ℚ)⌉

end

end A339138.P17423753877451218882

/-! ## A339138.P1556519760244629483

`A036188(A258439(n+1))`
-/

namespace A339138.P1556519760244629483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036188 (A258439 (n + 1)).toNat

end

end A339138.P1556519760244629483

/-!
# A339145: a(n) is 1 if A196202(n) is a local maximum, -1 if A196202(n) is a local minimum and 0 otherwise.

The programs for A339145, there is no canonical definition to state claims against.
-/

/-! ## A339145.P1299606093506584662

`Δ[ceil(Δ[1/A196202(1+n)])]`
-/

namespace A339145.P1299606093506584662
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A196202 (1 + n) : ℚ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f2 (n + 1) - f2 n⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339145.P1299606093506584662

/-! ## A339145.P4693488228313323618

`Δ[A141743(A032634(A000217(n)))]`
-/

namespace A339145.P4693488228313323618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141743 (A032634 (A000217 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339145.P4693488228313323618

/-! ## A339145.P1981256112075432238

`Δ[A346447(3*n+1)%A040000(n)]`
-/

namespace A339145.P1981256112075432238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A346447 (3 * n + 1)) (A040000 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339145.P1981256112075432238

/-! ## A339145.P6756103847189815141

`Δ[and(A057427(n), A346447(3*n+1))]`
-/

namespace A339145.P6756103847189815141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057427 n) (A346447 (3 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339145.P6756103847189815141

/-! ## A339145.P4815650814699250117

`Δ[A179527(A000005(3*n+4)*A005895(n+1))]`
-/

namespace A339145.P4815650814699250117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179527 (A000005 (3 * n + 4) * A005895 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339145.P4815650814699250117

/-!
# A339146: a(n) = a(floor(n / 5)) * (n mod 5 + 1); initial terms are 1.

The programs for A339146, the canonical program `A339146.P7652010620480162329` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339146 has offset 0).

The definition of A339146 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(floor(n/5))*(n%5+1)` (program `A339146.P7652010620480162329`, by `A339146.P7652010620480162329.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A339146.P7652010620480162329

`a(floor(n/5))*(n%5+1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A339146

/-- `a(floor(n/5))*(n%5+1)` -/
def P7652010620480162329.Spec : Prop :=
  ∀ n, (P7652010620480162329.a n : ℤ) = A339146 n

theorem P7652010620480162329.correct : P7652010620480162329.Spec := by
  intro n
  simp only [A339146]

end A339146

/-! ## A339146.P7127131423131064538

`(a(floor(n/5))*(n%5+1))%n` with `a(0)=1, a(1)=1`
-/

namespace A339146.P7127131423131064538
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a ⌊(n : ℚ) / 5⌋.toNat * (n % 5 + 1) % n

end

end A339146.P7127131423131064538

namespace A339146

/-- `(a(floor(n/5))*(n%5+1))%n` -/
def P7127131423131064538.Spec : Prop :=
  ∀ n, (P7127131423131064538.a n : ℤ) = A339146 n

end A339146

/-! ## A339146.P1261511033460988154

`A273733(n)/A028310(Δ[A273733(n)])`
-/

namespace A339146.P1261511033460988154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273733 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A273733 n : ℚ) / (A028310 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A339146.P1261511033460988154

namespace A339146

/-- `A273733(n)/A028310(Δ[A273733(n)])` -/
def P1261511033460988154.Spec : Prop :=
  ∀ n, P1261511033460988154.a n = (A339146 n : ℚ)

end A339146

/-! ## A339146.P3692661336654000638

`A010884(n)^∑[A249856(3*n+2)]`
-/

namespace A339146.P3692661336654000638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249856 (3 * n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010884 n : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A339146.P3692661336654000638

namespace A339146

/-- `A010884(n)^∑[A249856(3*n+2)]` -/
def P3692661336654000638.Spec : Prop :=
  ∀ n, P3692661336654000638.a n = (A339146 n : ℚ)

end A339146

/-!
# A339147: a(1) = 1; a(n) = max (A000005(n-1) , A000005(a(n-1))) , for n > 1.

The programs for A339147, the canonical program `A339147.P63624700847838448` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339147 has offset 1).

The definition of A339147 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `max(A000005(n), A000005(a(n-1)))` (program `A339147.P63624700847838448`, by `A339147.P63624700847838448.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A339147.P63624700847838448

`max(A000005(n), A000005(a(n-1)))` with `a(0)=1`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A339147

/-- `max(A000005(n), A000005(a(n-1)))` -/
def P63624700847838448.Spec : Prop :=
  ∀ n, P63624700847838448.a n = A339147 (n + 1)

theorem P63624700847838448.correct : P63624700847838448.Spec := by
  intro n
  simp only [A339147, Nat.add_sub_cancel]

end A339147

/-! ## A339147.P712882683355335192

`gcd(A062821(n+1), A279327(A328575(n)))`
-/

namespace A339147.P712882683355335192
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A062821 (n + 1)) (A279327 (A328575 n).toNat)

end

end A339147.P712882683355335192

namespace A339147

/-- `gcd(A062821(n+1), A279327(A328575(n)))` -/
def P712882683355335192.Spec : Prop :=
  ∀ n, (P712882683355335192.a n : ℤ) = A339147 (n + 1)

end A339147

/-! ## A339147.P1208494977645093748

`A062821(n+1)/A063435(A047089(n)²)`
-/

namespace A339147.P1208494977645093748
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062821 (n + 1) : ℚ) / (A063435 (A047089 n ^ 2).toNat : ℚ)

end

end A339147.P1208494977645093748

namespace A339147

/-- `A062821(n+1)/A063435(A047089(n)²)` -/
def P1208494977645093748.Spec : Prop :=
  ∀ n, P1208494977645093748.a n = (A339147 (n + 1) : ℚ)

end A339147

/-! ## A339147.P1547458916099156945

`A062821(n+1)-A098854(A063428(n+2))`
-/

namespace A339147.P1547458916099156945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062821 (n + 1) - A098854 (A063428 (n + 2)).toNat

end

end A339147.P1547458916099156945

namespace A339147

/-- `A062821(n+1)-A098854(A063428(n+2))` -/
def P1547458916099156945.Spec : Prop :=
  ∀ n, P1547458916099156945.a n = A339147 (n + 1)

end A339147

/-! ## A339147.P6095713879568645538

`A000005(A185284(2*n+3)+A000010(n+1))`
-/

namespace A339147.P6095713879568645538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A185284 (2 * n + 3) + A000010 (n + 1)).toNat

end

end A339147.P6095713879568645538

namespace A339147

/-- `A000005(A185284(2*n+3)+A000010(n+1))` -/
def P6095713879568645538.Spec : Prop :=
  ∀ n, P6095713879568645538.a n = A339147 (n + 1)

end A339147

/-!
# A339148: Insulated primes (see Comments for definition).

The programs for A339148, there is no canonical definition to state claims against.
-/

/-! ## A339148.P10198657150942122466

`record[A258030(A321804(n)²*A129129(n)+1)]`
-/

namespace A339148.P10198657150942122466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258030 (A321804 n ^ 2 * A129129 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A339148.P10198657150942122466

/-! ## A339148.P15357376366708042361

`A107257(A163059(n+1))`
-/

namespace A339148.P15357376366708042361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107257 (A163059 (n + 1)).toNat

end

end A339148.P15357376366708042361

/-! ## A339148.P204108975294855497

`A020484(floor(log2(A216464(n+1))))`
-/

namespace A339148.P204108975294855497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020484 (Nat.log 2 (A216464 (n + 1)).toNat)

end

end A339148.P204108975294855497

/-!
# A339149: Sum of the lengths of degree of suffix compression achieved for all binary strings of length n.

The programs for A339149, there is no canonical definition to state claims against.
-/

/-! ## A339149.P8822411783995535666

`record[lcm(2, eq[0, (99-n)%(n+1)])]`
-/

namespace A339149.P8822411783995535666
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (99 - (n : ℤ)) (n + 1 : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A339149.P8822411783995535666

/-! ## A339149.P9673799556633861146

`record[lcm(2, A178784(n+1))]`
-/

namespace A339149.P9673799556633861146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A178784 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A339149.P9673799556633861146

/-! ## A339149.P2980588682865361151

`A063655(A005053(n))-2`
-/

namespace A339149.P2980588682865361151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063655 (A005053 n).toNat - 2

end

end A339149.P2980588682865361151

/-!
# A339150: a(n) = Sum_{k=1..n} floor(k/2)! * floor((n - k)/2)! binomial((n-floor(k/2)-1), n-k).

The programs for A339150, there is no canonical definition to state claims against.
-/

/-! ## A339150.P7975644559050408080

`A001462(A149044(n)+n)`
-/

namespace A339150.P7975644559050408080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A149044 n + (n : ℤ)).toNat

end

end A339150.P7975644559050408080

/-! ## A339150.P14619093311685638389

`A057142(∑[A000162(n+1)])`
-/

namespace A339150.P14619093311685638389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000162 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057142 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A339150.P14619093311685638389

/-! ## A339150.P9807687056521262234

`A055086(A238548(∑[round((n+3)²/12)])+n)`
-/

namespace A339150.P9807687056521262234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n + 3) ^ 2 : ℚ) / 12)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A238548 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + (n : ℤ)).toNat

end

end A339150.P9807687056521262234

/-!
# A339151: Number of essentially series nonequivalent series-parallel networks with n elements and without unit elements in parallel.

The programs for A339151, there is no canonical definition to state claims against.
-/

/-! ## A339151.P17399675089648547136

`A339153(n+1)-A339152(n+1)`
-/

namespace A339151.P17399675089648547136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339153 (n + 1) - A339152 (n + 1)

end

end A339151.P17399675089648547136

/-! ## A339151.P12144590603875243605

`A008618(A029879(n)+A004086(n))`
-/

namespace A339151.P12144590603875243605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (A029879 n + A004086 n).toNat

end

end A339151.P12144590603875243605

/-! ## A339151.P457574192368880852

`floor(sqrt(A002216(n)%A209113(n+1)))`
-/

namespace A339151.P457574192368880852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (Int.tmod (A002216 n) (A209113 (n + 1)))

end

end A339151.P457574192368880852

/-! ## A339151.P13637780909901150982

`A000196(A002216(n))`
-/

namespace A339151.P13637780909901150982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A002216 n).toNat

end

end A339151.P13637780909901150982

/-! ## A339151.P14852755365323819604

`A320840(A007059(n))`
-/

namespace A339151.P14852755365323819604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320840 (A007059 n).toNat

end

end A339151.P14852755365323819604

/-!
# A339152: Number of essentially parallel nonequivalent series-parallel networks with n elements and without unit elements in parallel.

The programs for A339152, there is no canonical definition to state claims against.
-/

/-! ## A339152.P14280959795700761193

`A339153(n+1)-A339151(n+1)`
-/

namespace A339152.P14280959795700761193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339153 (n + 1) - A339151 (n + 1)

end

end A339152.P14280959795700761193

/-! ## A339152.P5997705991263977613

`A339153(n+1)-A008618(A029879(n)+A004086(n))`
-/

namespace A339152.P5997705991263977613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339153 (n + 1) - A008618 (A029879 n + A004086 n).toNat

end

end A339152.P5997705991263977613

/-! ## A339152.P1790804519325671844

`A339153(n+1)-A008618(A029879(n)+A004396(n))`
-/

namespace A339152.P1790804519325671844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339153 (n + 1) - A008618 (A029879 n + A004396 n).toNat

end

end A339152.P1790804519325671844

/-! ## A339152.P12760855469488801976

`A339153(n+1)-A008618(A055652(n)+A029879(n))`
-/

namespace A339152.P12760855469488801976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339153 (n + 1) - A008618 (A055652 n + A029879 n).toNat

end

end A339152.P12760855469488801976

/-! ## A339152.P16644801683133499976

`A339153(n+1)-A000196(A002216(n))`
-/

namespace A339152.P16644801683133499976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339153 (n + 1) - A000196 (A002216 n).toNat

end

end A339152.P16644801683133499976

/-!
# A339153: Number of nonequivalent series-parallel networks with n elements and without unit elements in parallel.

The programs for A339153, there is no canonical definition to state claims against.
-/

/-! ## A339153.P17643082880064668866

`A339151(n+1)+A339152(n+1)`
-/

namespace A339153.P17643082880064668866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339151 (n + 1) + A339152 (n + 1)

end

end A339153.P17643082880064668866

/-! ## A339153.P6393992092593812858

`A339152(n+1)+A008618(A029879(n)+A004086(n))`
-/

namespace A339153.P6393992092593812858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339152 (n + 1) + A008618 (A029879 n + A004086 n).toNat

end

end A339153.P6393992092593812858

/-! ## A339153.P7868238584907478616

`A339152(n+1)+A008618(A029879(n)+A004396(n))`
-/

namespace A339153.P7868238584907478616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339152 (n + 1) + A008618 (A029879 n + A004396 n).toNat

end

end A339153.P7868238584907478616

/-! ## A339153.P13184298208099775652

`A339152(n+1)+A008618(A055652(n)+A029879(n))`
-/

namespace A339153.P13184298208099775652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339152 (n + 1) + A008618 (A055652 n + A029879 n).toNat

end

end A339153.P13184298208099775652

/-! ## A339153.P3350734106405207288

`A054071(A321408(n)+A100953(n))`
-/

namespace A339153.P3350734106405207288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054071 (A321408 n + A100953 n).toNat

end

end A339153.P3350734106405207288

/-!
# A339154: Number of essentially series oriented series-parallel networks with n elements and without unit elements in parallel.

The programs for A339154, there is no canonical definition to state claims against.
-/

/-! ## A339154.P14370235817515954414

`A339156(n+1)-A339155(n+1)`
-/

namespace A339154.P14370235817515954414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339156 (n + 1) - A339155 (n + 1)

end

end A339154.P14370235817515954414

/-! ## A339154.P16864989092490506847

`A033183(A321838(n+2)+A048655(n))`
-/

namespace A339154.P16864989092490506847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (A321838 (n + 2) + A048655 n).toNat

end

end A339154.P16864989092490506847

/-! ## A339154.P301071894995642993

`A157271(A222379(n)+A193530(n))-A339155(n+1)`
-/

namespace A339154.P301071894995642993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A222379 n + A193530 n).toNat - A339155 (n + 1)

end

end A339154.P301071894995642993

/-! ## A339154.P1472305333178452983

`Δ[A026834(∑[A199409(n)])]`
-/

namespace A339154.P1472305333178452983
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199409 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026834 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339154.P1472305333178452983

/-! ## A339154.P14837537376274496163

`Δ[A026834(A110334(n+2))]`
-/

namespace A339154.P14837537376274496163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026834 (A110334 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339154.P14837537376274496163

/-!
# A339155: Number of essentially parallel oriented series-parallel networks with n elements and without unit elements in parallel.

The programs for A339155, there is no canonical definition to state claims against.
-/

/-! ## A339155.P10012390785980018497

`A339156(n+1)-A339154(n+1)`
-/

namespace A339155.P10012390785980018497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339156 (n + 1) - A339154 (n + 1)

end

end A339155.P10012390785980018497

/-! ## A339155.P10670323480194325024

`A243555(n+1)-A339104(A356185(n))`
-/

namespace A339155.P10670323480194325024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243555 (n + 1) - A339104 (A356185 n).toNat

end

end A339155.P10670323480194325024

/-! ## A339155.P11510039359843394078

`A002024(A010551(n))-A008483(n+2)`
-/

namespace A339155.P11510039359843394078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A010551 n).toNat - A008483 (n + 2)

end

end A339155.P11510039359843394078

/-! ## A339155.P10707977490332695607

`A157271(A222379(n)+A193530(n))-A339154(n+1)`
-/

namespace A339155.P10707977490332695607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A222379 n + A193530 n).toNat - A339154 (n + 1)

end

end A339155.P10707977490332695607

/-!
# A339156: Number of oriented series-parallel networks with n elements and without unit elements in parallel.

The programs for A339156, there is no canonical definition to state claims against.
-/

/-! ## A339156.P16283191675212946460

`A339154(n+1)+A339155(n+1)`
-/

namespace A339156.P16283191675212946460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339154 (n + 1) + A339155 (n + 1)

end

end A339156.P16283191675212946460

/-! ## A339156.P12724963023449420905

`A087817(A099950(n+1))`
-/

namespace A339156.P12724963023449420905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087817 (A099950 (n + 1)).toNat

end

end A339156.P12724963023449420905

/-! ## A339156.P3671411924827698161

`A157271(A222379(n)+A193530(n))`
-/

namespace A339156.P3671411924827698161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A222379 n + A193530 n).toNat

end

end A339156.P3671411924827698161

/-! ## A339156.P7581778293523798108

`floor((A126383(n)+A008343(A115098(n)))/(3*n+1)²)`
-/

namespace A339156.P7581778293523798108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A126383 n + A008343 (A115098 n).toNat : ℚ) / ((3 * n + 1) ^ 2 : ℚ)⌋

end

end A339156.P7581778293523798108

/-! ## A339156.P861624619750373050

`A000196(A306023(n))`
-/

namespace A339156.P861624619750373050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A306023 n).toNat

end

end A339156.P861624619750373050

/-!
# A339157: Number of essentially series achiral series-parallel networks with n elements.

The programs for A339157, there is no canonical definition to state claims against.
-/

/-! ## A339157.P3777870629933748239

`A339159(n+1)+A000007(n)-A339158(n+1)`
-/

namespace A339157.P3777870629933748239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339159 (n + 1) + (A000007 n - A339158 (n + 1))

end

end A339157.P3777870629933748239

/-! ## A339157.P1036440536113774419

`A084099(2*n)+A339159(n+1)-A339158(n+1)`
-/

namespace A339157.P1036440536113774419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084099 (2 * n) + (A339159 (n + 1) - A339158 (n + 1))

end

end A339157.P1036440536113774419

/-! ## A339157.P1063081390176458094

`A339159(n+1)-A339158(n+1)%A005425(n)`
-/

namespace A339157.P1063081390176458094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339159 (n + 1) - Int.tmod (A339158 (n + 1)) (A005425 n)

end

end A339157.P1063081390176458094

/-! ## A339157.P3836900247400906588

`2*A339223(n+1)-A007453(n+1)`
-/

namespace A339157.P3836900247400906588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A339223 (n + 1) - A007453 (n + 1)

end

end A339157.P3836900247400906588

/-!
# A339158: Number of essentially parallel achiral series-parallel networks with n elements.

The programs for A339158, there is no canonical definition to state claims against.
-/

/-! ## A339158.P14771201430892888667

`2*A339224(n+1)-A007454(n+1)`
-/

namespace A339158.P14771201430892888667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A339224 (n + 1) - A007454 (n + 1)

end

end A339158.P14771201430892888667

/-! ## A339158.P9477744747615772401

`A339159(A254667(n+1))-(2*A339223(n+1)-A007453(n+1))`
-/

namespace A339158.P9477744747615772401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339159 (A254667 (n + 1)).toNat - (2 * A339223 (n + 1) - A007453 (n + 1))

end

end A339158.P9477744747615772401

/-!
# A339159: Number of achiral series-parallel networks with n elements.

The programs for A339159, there is no canonical definition to state claims against.
-/

/-! ## A339159.P1220938217067680048

`A339157(n+1)+A339158(n+1)-A000007(n)`
-/

namespace A339159.P1220938217067680048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339157 (n + 1) + (A339158 (n + 1) - A000007 n)

end

end A339159.P1220938217067680048

/-! ## A339159.P10468573806308541379

`A339157(n+1)+A339158(n+1)-Δ[A006995(n+1)]%2`
-/

namespace A339159.P10468573806308541379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339157 (n + 1) + (A339158 (n + 1) - Int.tmod (f1 (n + 1) - f1 n) 2)

end

end A339159.P10468573806308541379

/-! ## A339159.P15772472775558348246

`A339157(n+1)+A339158(n+1)%A005425(n)`
-/

namespace A339159.P15772472775558348246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339157 (n + 1) + Int.tmod (A339158 (n + 1)) (A005425 n)

end

end A339159.P15772472775558348246

/-! ## A339159.P17066913869926287180

`A339225(n+1)+A339225(n+1)-A003430(n+1)`
-/

namespace A339159.P17066913869926287180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339225 (n + 1) + A339225 (n + 1) - A003430 (n + 1)

end

end A339159.P17066913869926287180

/-!
# A339160: Triangle read by rows: T(n,k) is the number of unlabeled nonseparable (or 2-connected) loopless multigraphs with n edges and k nodes (n >= 1, 2 <= k <= n + 1).

The programs for A339160, there is no canonical definition to state claims against.
-/

/-! ## A339160.P17275276697323921137

`A294882(2^A167763(n))`
-/

namespace A339160.P17275276697323921137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294882 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A167763 n : ℤ))).toNat

end

end A339160.P17275276697323921137

/-! ## A339160.P3970689696900310775

`A057526(or(1, A000079(A167763(n))))`
-/

namespace A339160.P3970689696900310775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057526 (Int.lor 1 (A000079 (A167763 n).toNat)).toNat

end

end A339160.P3970689696900310775

/-! ## A339160.P7315250470009235889

`A167763(n)+A105812(A089759(n))`
-/

namespace A339160.P7315250470009235889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167763 n + A105812 (A089759 n).toNat

end

end A339160.P7315250470009235889

/-! ## A339160.P5182264630921617242

`A167763(n)+A105812(A227655(n))`
-/

namespace A339160.P5182264630921617242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167763 n + A105812 (A227655 n).toNat

end

end A339160.P5182264630921617242

/-!
# A339162: Number of compositions (ordered partitions) of n into distinct parts, the least being 1.

The programs for A339162, there is no canonical definition to state claims against.
-/

/-! ## A339162.P4650463189802876409

`A032006(n)-A032020(n)`
-/

namespace A339162.P4650463189802876409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032006 n - A032020 n

end

end A339162.P4650463189802876409

/-! ## A339162.P14455157749372100672

`A032020(n)-A032022(n)`
-/

namespace A339162.P14455157749372100672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032020 n - A032022 n

end

end A339162.P14455157749372100672

/-! ## A339162.P2367863305300054395

`A032006(n)-(A216695(n)+1)`
-/

namespace A339162.P2367863305300054395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032006 n - (A216695 n + 1)

end

end A339162.P2367863305300054395

/-! ## A339162.P9942400116156378314

`A216695(n)+1-A032022(n)`
-/

namespace A339162.P9942400116156378314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216695 n + (1 - A032022 n)

end

end A339162.P9942400116156378314

/-! ## A339162.P7087918796584097330

`(A032006(n)-A032022(n))/2`
-/

namespace A339162.P7087918796584097330
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032006 n - A032022 n : ℚ) / 2

end

end A339162.P7087918796584097330

/-!
# A339163: Number of compositions (ordered partitions) of n into distinct parts, the least being 2.

The programs for A339163, there is no canonical definition to state claims against.
-/

/-! ## A339163.P9832481956696247450

`A032022(n)-A339101(n)`
-/

namespace A339163.P9832481956696247450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032022 n - A339101 n

end

end A339163.P9832481956696247450

/-! ## A339163.P8044688928302149309

`A032022(n)-(A339164(n)+A339102(n))`
-/

namespace A339163.P8044688928302149309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032022 n - (A339164 n + A339102 n)

end

end A339163.P8044688928302149309

/-! ## A339163.P11633727935644125841

`2*A032020(n)-A032006(n)-A339101(n)`
-/

namespace A339163.P11633727935644125841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A032020 n - A032006 n - A339101 n

end

end A339163.P11633727935644125841

/-! ## A339163.P923030383176850522

`A032140(n+1)-A032153(n+1)-A339101(n)`
-/

namespace A339163.P923030383176850522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032140 (n + 1) - A032153 (n + 1) - A339101 n

end

end A339163.P923030383176850522

/-! ## A339163.P11198600252494055136

`A032153(n+1)-A032155(n+1)-A339101(n)`
-/

namespace A339163.P11198600252494055136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032153 (n + 1) - A032155 (n + 1) - A339101 n

end

end A339163.P11198600252494055136

/-!
# A339164: Number of compositions (ordered partitions) of n into distinct parts, the least being 3.

The programs for A339164, there is no canonical definition to state claims against.
-/

/-! ## A339164.P10518949280969305069

`A339101(n)-A339102(n)`
-/

namespace A339164.P10518949280969305069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339101 n - A339102 n

end

end A339164.P10518949280969305069

/-! ## A339164.P848433489277142542

`A032022(n)-(A339163(n)+A339102(n))`
-/

namespace A339164.P848433489277142542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032022 n - (A339163 n + A339102 n)

end

end A339164.P848433489277142542

/-! ## A339164.P3785312930855776528

`A339101(n)-(A339165(n)+A339103(n))`
-/

namespace A339164.P3785312930855776528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339101 n - (A339165 n + A339103 n)

end

end A339164.P3785312930855776528

/-! ## A339164.P1279866647817566197

`A339101(n)-(A339104(n)+A339166(n)+A339165(n))`
-/

namespace A339164.P1279866647817566197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339101 n - (A339104 n + (A339166 n + A339165 n))

end

end A339164.P1279866647817566197

/-! ## A339164.P17963436522637389994

`A032022(n)-A339163(n)-(A339165(n)+A339103(n))`
-/

namespace A339164.P17963436522637389994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032022 n - A339163 n - (A339165 n + A339103 n)

end

end A339164.P17963436522637389994

/-!
# A339165: Number of compositions (ordered partitions) of n into distinct parts, the least being 4.

The programs for A339165, there is no canonical definition to state claims against.
-/

/-! ## A339165.P8712856080812342339

`A339102(n)-A339103(n)`
-/

namespace A339165.P8712856080812342339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339102 n - A339103 n

end

end A339165.P8712856080812342339

/-! ## A339165.P12651291953846968510

`A339101(n)-(A339164(n)+A339103(n))`
-/

namespace A339165.P12651291953846968510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339101 n - (A339164 n + A339103 n)

end

end A339165.P12651291953846968510

/-!
# A339166: Number of compositions (ordered partitions) of n into distinct parts, the least being 5.

The programs for A339166, there is no canonical definition to state claims against.
-/

/-! ## A339166.P13329964774409393270

`A339103(n)-A339104(n)`
-/

namespace A339166.P13329964774409393270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339103 n - A339104 n

end

end A339166.P13329964774409393270

/-! ## A339166.P1259677358154008154

`A339103(n)-(A339169(n)+A339108(n))`
-/

namespace A339166.P1259677358154008154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339103 n - (A339169 n + A339108 n)

end

end A339166.P1259677358154008154

/-! ## A339166.P6671324912524277399

`A339103(n)-(A339109(n)+A339170(n)+A339169(n))`
-/

namespace A339166.P6671324912524277399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339103 n - (A339109 n + (A339170 n + A339169 n))

end

end A339166.P6671324912524277399

/-! ## A339166.P4495325317970654170

`A339102(n)-(A339165(n)+A339104(n))`
-/

namespace A339166.P4495325317970654170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339102 n - (A339165 n + A339104 n)

end

end A339166.P4495325317970654170

/-! ## A339166.P12157785947804545022

`A339101(n)-(A339165(n)+A339164(n))-A339104(n)`
-/

namespace A339166.P12157785947804545022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339101 n - (A339165 n + A339164 n) - A339104 n

end

end A339166.P12157785947804545022

/-!
# A339169: Number of compositions (ordered partitions) of n into distinct parts, the least being 6.

The programs for A339169, there is no canonical definition to state claims against.
-/

/-! ## A339169.P1860020172952760577

`A339104(n)-A339108(n)`
-/

namespace A339169.P1860020172952760577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339104 n - A339108 n

end

end A339169.P1860020172952760577

/-! ## A339169.P17492945437728973342

`A339103(n)-A339166(n)-(A339170(n)+A339109(n))`
-/

namespace A339169.P17492945437728973342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339103 n - A339166 n - (A339170 n + A339109 n)

end

end A339169.P17492945437728973342

/-!
# A339170: Number of compositions (ordered partitions) of n into distinct parts, the least being 7.

The programs for A339170, there is no canonical definition to state claims against.
-/

/-! ## A339170.P2380199114808858506

`A339108(n)-A339109(n)`
-/

namespace A339170.P2380199114808858506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339108 n - A339109 n

end

end A339170.P2380199114808858506

/-! ## A339170.P5957439970142961635

`A339108(n)-(A339171(n)+A339110(n))`
-/

namespace A339170.P5957439970142961635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339108 n - (A339171 n + A339110 n)

end

end A339170.P5957439970142961635

/-! ## A339170.P4876851304480295189

`A339104(n)-A339169(n)-(A339171(n)+A339110(n))`
-/

namespace A339170.P4876851304480295189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339104 n - A339169 n - (A339171 n + A339110 n)

end

end A339170.P4876851304480295189

/-! ## A339170.P17745823465856175153

`A339104(n)+A057428(n)*A339169(n)-A339109(n)`
-/

namespace A339170.P17745823465856175153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339104 n + A057428 n * A339169 n - A339109 n

end

end A339170.P17745823465856175153

/-! ## A339170.P17311515772843697178

`A339171(lt[A339210(n+4), A339176(n+1)])`
-/

namespace A339170.P17311515772843697178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339210 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339176 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339171 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A339170.P17311515772843697178

/-!
# A339171: Number of compositions (ordered partitions) of n into distinct parts, the least being 8.

The programs for A339171, there is no canonical definition to state claims against.
-/

/-! ## A339171.P13815118898231092919

`A339109(n)-A339110(n)`
-/

namespace A339171.P13815118898231092919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339109 n - A339110 n

end

end A339171.P13815118898231092919

/-! ## A339171.P12556778046759257079

`A339108(n)-(A339170(n)+A339110(n))`
-/

namespace A339171.P12556778046759257079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339108 n - (A339170 n + A339110 n)

end

end A339171.P12556778046759257079

/-! ## A339171.P1506701064987205725

`A339104(n)-(A339170(n)+A339169(n))-A339110(n)`
-/

namespace A339171.P1506701064987205725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339104 n - (A339170 n + A339169 n) - A339110 n

end

end A339171.P1506701064987205725

/-! ## A339171.P11180636671497468840

`A339172(lt[A308166(2*n+1), A029600(3*n+4)])`
-/

namespace A339171.P11180636671497468840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308166 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029600 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339172 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A339171.P11180636671497468840

/-!
# A339172: Number of compositions (ordered partitions) of n into distinct parts, the least being 9.

The programs for A339172, there is no canonical definition to state claims against.
-/

/-! ## A339172.P10834007958708305387

`A111891(C(n, A026830(n)²))`
-/

namespace A339172.P10834007958708305387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111891 (Nat.choose n (A026830 n ^ 2).toNat)

end

end A339172.P10834007958708305387

/-! ## A339172.P2831610512313585362

`A348717(A144845(n))%A135664(n+5)`
-/

namespace A339172.P2831610512313585362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A348717 (A144845 n).toNat) (A135664 (n + 5))

end

end A339172.P2831610512313585362

/-! ## A339172.P17945909983070848476

`A305832(A000010(n+1)^A026803(n+1))`
-/

namespace A339172.P17945909983070848476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305832 (SequenceMachineLib.roundAway ((A000010 (n + 1) : ℚ) ^ (A026803 (n + 1) : ℤ))).toNat

end

end A339172.P17945909983070848476

/-! ## A339172.P11891281186920087061

`A339170(A352241(2*(n+1))-A352241(n+2))`
-/

namespace A339172.P11891281186920087061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339170 (A352241 (2 * (n + 1)) - A352241 (n + 2)).toNat

end

end A339172.P11891281186920087061

/-! ## A339172.P9317055861187791534

`A023660(n+1)%A055642(A325855(2*(n+2)))`
-/

namespace A339172.P9317055861187791534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023660 (n + 1)) (A055642 (A325855 (2 * (n + 2))).toNat)

end

end A339172.P9317055861187791534

/-!
# A339173: Index of record values of A339082.

The programs for A339173, there is no canonical definition to state claims against.
-/

/-! ## A339173.P16975208646138353488

`A083668(1+n)-2`
-/

namespace A339173.P16975208646138353488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083668 (1 + n) - 2

end

end A339173.P16975208646138353488

/-! ## A339173.P17767092424314130341

`2*A117517(1+n)-1`
-/

namespace A339173.P17767092424314130341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A117517 (1 + n) - 1

end

end A339173.P17767092424314130341

/-! ## A339173.P5429802132097215079

`or(1, A069744(n+2))-2`
-/

namespace A339173.P5429802132097215079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A069744 (n + 2)) - 2

end

end A339173.P5429802132097215079

/-! ## A339173.P8695489293970725973

`or(1, A001605(2+n)-3)`
-/

namespace A339173.P8695489293970725973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A001605 (2 + n) - 3)

end

end A339173.P8695489293970725973

/-! ## A339173.P12043429543547716952

`A001605(ceil(cosh(sin(n))+n))-2`
-/

namespace A339173.P12043429543547716952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001605 ⌈Real.cosh (Real.sin (n : ℝ)) + (n : ℝ)⌉.toNat - 2

end

end A339173.P12043429543547716952

/-! ## A339173.P14208799894500868741

`A001605(gcd(6, 2^n)+n)-2`
-/

namespace A339173.P14208799894500868741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001605 (Nat.gcd 6 (2 ^ n) + n) - 2

end

end A339173.P14208799894500868741

/-! ## A339173.P9897390346576207052

`A001605((n+2)/ceil(acot(n)))-2`
-/

namespace A339173.P9897390346576207052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001605 (SequenceMachineLib.roundAway ((n + 2 : ℚ) / (⌈SequenceMachineLib.acot (n : ℝ)⌉ : ℚ))).toNat - 2

end

end A339173.P9897390346576207052

/-! ## A339173.P23603061901970534

`A001605(ceil(abs(sin(n)))+1+n)-2`
-/

namespace A339173.P23603061901970534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001605 (⌈|Real.sin (n : ℝ)|⌉ + 1 + (n : ℤ)).toNat - 2

end

end A339173.P23603061901970534

/-! ## A339173.P6711713614727270762

`A001605(A065475(n+1))-2`
-/

namespace A339173.P6711713614727270762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001605 (A065475 (n + 1)).toNat - 2

end

end A339173.P6711713614727270762

/-! ## A339173.P17210005400135273337

`A001605(n+2)-A020639(A000040(n+1)+1)`
-/

namespace A339173.P17210005400135273337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001605 (n + 2) - A020639 (A000040 (n + 1) + 1).toNat

end

end A339173.P17210005400135273337

/-!
# A339176: Square array read by rising antidiagonals. T(n, k) is the k-th root of the number of root sets modulo p the n-th prime.

The programs for A339176, there is no canonical definition to state claims against.
-/

/-! ## A339176.P7880458822840944827

`A001222(A203647(n+1)^A327618(n))*A005378(n)+2`
-/

namespace A339176.P7880458822840944827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A203647 (n + 1) : ℚ) ^ (A327618 n : ℤ))).toNat * A005378 n + 2

end

end A339176.P7880458822840944827

/-!
# A339178: Irregular triangle read by rows in which row n lists the compositions (ordered partitions) of n into distinct parts in reverse lexicographic order.

The programs for A339178, there is no canonical definition to state claims against.
-/

/-! ## A339178.P5863166059401501039

`A305079(A088178(n+1)+A000079(n))`
-/

namespace A339178.P5863166059401501039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305079 (A088178 (n + 1) + A000079 n).toNat

end

end A339178.P5863166059401501039

/-!
# A339180: Primes p such that p mod A001414(p-1) = p mod A001414(p+1).

The programs for A339180, there is no canonical definition to state claims against.
-/

/-! ## A339180.P6813488557428058969

`A378696(A072702(n+1))`
-/

namespace A339180.P6813488557428058969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378696 (A072702 (n + 1)).toNat

end

end A339180.P6813488557428058969

/-!
# A339183: Number of partitions of n into two parts such that the smaller part is a nonzero square.

The programs for A339183, the canonical program `A339183.P14330859921888403389` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339183 has offset 0).

The definition of A339183 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A339183.P14330859921888403389

`floor(sqrt(n/2))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A339183

/-- `floor(sqrt(n/2))` -/
def P14330859921888403389.Spec : Prop :=
  ∀ n, P14330859921888403389.a n = A339183 n

theorem P14330859921888403389.correct : P14330859921888403389.Spec := by
  intro n
  simp only [A339183]

end A339183

/-! ## A339183.P12626979591801992929

`A339186(n)-A339184(n)`
-/

namespace A339183.P12626979591801992929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339186 n - A339184 n

end

end A339183.P12626979591801992929

namespace A339183

/-- `A339186(n)-A339184(n)` -/
def P12626979591801992929.Spec : Prop :=
  ∀ n, P12626979591801992929.a n = A339183 n

/-- Found by the tactic `unfold_references`. -/
theorem P12626979591801992929.correct : P12626979591801992929.Spec := by
  intro n
  simp only [A339183, Nat.add_sub_cancel, A339183.P12626979591801992929.a, A339183.P14330859921888403389.a, A339184, A339184.P8605602739743868838.a, A339186, A339186.P3764610736503772523.a, A135034, A135034.P11734383480113232451.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A339183

/-! ## A339183.P13629991977538290277

`∑[abs(T(n-2,k-1))]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A339183.P13629991977538290277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P13629991977538290277

namespace A339183

/-- `∑[abs(T(n-2,k-1))]` -/
def P13629991977538290277.Spec : Prop :=
  ∀ n, (P13629991977538290277.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P8118042552901982526

`∑[T(n-2,k-1)²]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A339183.P8118042552901982526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  SequenceMachineLib.triUp2Left f1 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P8118042552901982526

namespace A339183

/-- `∑[T(n-2,k-1)²]` -/
def P8118042552901982526.Spec : Prop :=
  ∀ n, (P8118042552901982526.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P16622568710217757506

`∑[sqrt(T(n-2,k-1))]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A339183.P16622568710217757506
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  Real.sqrt (SequenceMachineLib.triUp2Left f1 n)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P16622568710217757506

namespace A339183

/-- `∑[sqrt(T(n-2,k-1))]` -/
def P16622568710217757506.Spec : Prop :=
  ∀ n, P16622568710217757506.a n = (A339183 n : ℝ)

end A339183

/-! ## A339183.P12197166256015744388

`∑[dr(T(n-2,k-1))]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A339183.P12197166256015744388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  SequenceMachineLib.digitalRoot ((SequenceMachineLib.triUp2Left f1 n : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P12197166256015744388

namespace A339183

/-- `∑[dr(T(n-2,k-1))]` -/
def P12197166256015744388.Spec : Prop :=
  ∀ n, (P12197166256015744388.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P18133646768505874218

`∑[floor(T(n-2,k-1))]` with `a(0)=0, a(1)=0, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A339183.P18133646768505874218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P18133646768505874218

namespace A339183

/-- `∑[floor(T(n-2,k-1))]` -/
def P18133646768505874218.Spec : Prop :=
  ∀ n, (P18133646768505874218.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P14667580463498883212

`∑[ceil(T(n-2,k-1))]` with `a(0)=0, a(1)=0, a(2)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A339183.P14667580463498883212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P14667580463498883212

namespace A339183

/-- `∑[ceil(T(n-2,k-1))]` -/
def P14667580463498883212.Spec : Prop :=
  ∀ n, (P14667580463498883212.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P11363210520501339601

`fp[2*(n+1)²]`
-/

namespace A339183.P11363210520501339601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A339183.P11363210520501339601

namespace A339183

/-- `fp[2*(n+1)²]` -/
def P11363210520501339601.Spec : Prop :=
  ∀ n, (P11363210520501339601.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P12922849049345897474

`fp[2*n²]-1`
-/

namespace A339183.P12922849049345897474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) - 1

end

end A339183.P12922849049345897474

namespace A339183

/-- `fp[2*n²]-1` -/
def P12922849049345897474.Spec : Prop :=
  ∀ n, P12922849049345897474.a n = A339183 n

end A339183

/-! ## A339183.P3790601411986070157

`∑[root(T(n-2,k-1), 3)]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A339183.P3790601411986070157
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  SequenceMachineLib.triUp2Left f1 n ^ (1 / (3 : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P3790601411986070157

namespace A339183

/-- `∑[root(T(n-2,k-1), 3)]` -/
def P3790601411986070157.Spec : Prop :=
  ∀ n, P3790601411986070157.a n = (A339183 n : ℝ)

end A339183

/-! ## A339183.P10213689634814529382

`∑[T(n-2,k-1)%2]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A339183.P10213689634814529382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  SequenceMachineLib.triUp2Left f1 n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P10213689634814529382

namespace A339183

/-- `∑[T(n-2,k-1)%2]` -/
def P10213689634814529382.Spec : Prop :=
  ∀ n, (P10213689634814529382.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P9701043791816809285

`∑[round(T(n-2,k-1))]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0`

`round` is left out, it is the identity on integers.
-/

namespace A339183.P9701043791816809285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 0] fun n f1 =>
  SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P9701043791816809285

namespace A339183

/-- `∑[round(T(n-2,k-1))]` -/
def P9701043791816809285.Spec : Prop :=
  ∀ n, (P9701043791816809285.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P11132313253403829118

`∑[T(n-2,k-1)^n]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A339183.P11132313253403829118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  SequenceMachineLib.triUp2Left f1 n ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P11132313253403829118

namespace A339183

/-- `∑[T(n-2,k-1)^n]` -/
def P11132313253403829118.Spec : Prop :=
  ∀ n, (P11132313253403829118.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P7245287721732012460

`round(n/(2+row(n)))`
-/

namespace A339183.P7245287721732012460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (2 + SequenceMachineLib.triRow n : ℚ))

end

end A339183.P7245287721732012460

namespace A339183

/-- `round(n/(2+row(n)))` -/
def P7245287721732012460.Spec : Prop :=
  ∀ n, P7245287721732012460.a n = A339183 n

end A339183

/-! ## A339183.P12979087710931527290

`∑[T(n-2,k-1)*T(n-2,k-1)]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A339183.P12979087710931527290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  SequenceMachineLib.triUp2Left f1 n * SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P12979087710931527290

namespace A339183

/-- `∑[T(n-2,k-1)*T(n-2,k-1)]` -/
def P12979087710931527290.Spec : Prop :=
  ∀ n, (P12979087710931527290.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P14321964834809566425

`∑[∑{d}[n, #+1]%2]`
-/

namespace A339183.P14321964834809566425
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f2 n), (d + 1)) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P14321964834809566425

namespace A339183

/-- `∑[∑{d}[n, #+1]%2]` -/
def P14321964834809566425.Spec : Prop :=
  ∀ n, (P14321964834809566425.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P8485010340820206740

`∑[and(1, ∑{d}[n, #+1])]`
-/

namespace A339183.P8485010340820206740
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (∑ d ∈ Nat.divisors (f2 n), (d + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P8485010340820206740

namespace A339183

/-- `∑[and(1, ∑{d}[n, #+1])]` -/
def P8485010340820206740.Spec : Prop :=
  ∀ n, (P8485010340820206740.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P2185115300736821726

`∑[char[∑[or(2, 4*n)]]]`
-/

namespace A339183.P2185115300736821726
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (4 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P2185115300736821726

namespace A339183

/-- `∑[char[∑[or(2, 4*n)]]]` -/
def P2185115300736821726.Spec : Prop :=
  ∀ n, (P2185115300736821726.a n : ℤ) = A339183 n

end A339183

/-! ## A339183.P15587559267549105869

`∑[char[∑[xor(2, 4*n)]]]`
-/

namespace A339183.P15587559267549105869
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (4 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339183.P15587559267549105869

namespace A339183

/-- `∑[char[∑[xor(2, 4*n)]]]` -/
def P15587559267549105869.Spec : Prop :=
  ∀ n, (P15587559267549105869.a n : ℤ) = A339183 n

end A339183

/-!
# A339184: Number of partitions of n into two parts such that the larger part is a nonzero square.

The programs for A339184, the canonical program `A339184.P8605602739743868838` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339184 has offset 0).

The definition of A339184 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A339184.P3434759210539096240

`A339186(n)-A339183(n)`
-/

namespace A339184.P3434759210539096240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339186 n - A339183 n

end

end A339184.P3434759210539096240

namespace A339184

/-- `A339186(n)-A339183(n)` -/
def P3434759210539096240.Spec : Prop :=
  ∀ n, P3434759210539096240.a n = A339184 n

/-- Found by the tactic `unfold_references`. -/
theorem P3434759210539096240.correct : P3434759210539096240.Spec := by
  intro n
  simp only [A339184, Nat.add_sub_cancel, A339184.P3434759210539096240.a, A339184.P8605602739743868838.a, A135034, A135034.P11734383480113232451.a, A339183, A339183.P14330859921888403389.a, A339186, A339186.P3764610736503772523.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A339184

/-! ## A339184.P161915528415735051

`floor(ceil(sqrt(n))-sqrt(n/2))`
-/

namespace A339184.P161915528415735051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌈Real.sqrt (n : ℝ)⌉ : ℝ) - Real.sqrt ((n : ℚ) / 2 : ℝ)⌋

end

end A339184.P161915528415735051

namespace A339184

/-- `floor(ceil(sqrt(n))-sqrt(n/2))` -/
def P161915528415735051.Spec : Prop :=
  ∀ n, P161915528415735051.a n = A339184 n

end A339184

/-! ## A339184.P8068789485174807305

`round(sqrt(floor((n+1)/2))-A273190(n))`
-/

namespace A339184.P8068789485174807305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (⌊(n + 1 : ℚ) / 2⌋ : ℝ) - (A273190 n : ℝ))

end

end A339184.P8068789485174807305

namespace A339184

/-- `round(sqrt(floor((n+1)/2))-A273190(n))` -/
def P8068789485174807305.Spec : Prop :=
  ∀ n, P8068789485174807305.a n = A339184 n

end A339184

/-! ## A339184.P8605602739743868838

`A135034(n)-A135034(ceil(n/2))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A339184

/-- `A135034(n)-A135034(ceil(n/2))` -/
def P8605602739743868838.Spec : Prop :=
  ∀ n, P8605602739743868838.a n = A339184 n

theorem P8605602739743868838.correct : P8605602739743868838.Spec := by
  intro n
  simp only [A339184]

end A339184

/-! ## A339184.P6161323153389709188

`floor(sqrt(2*n)-A273190(n))-A339183(n)`
-/

namespace A339184.P6161323153389709188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 * n : ℝ) - (A273190 n : ℝ)⌋ - A339183 n

end

end A339184.P6161323153389709188

namespace A339184

/-- `floor(sqrt(2*n)-A273190(n))-A339183(n)` -/
def P6161323153389709188.Spec : Prop :=
  ∀ n, P6161323153389709188.a n = A339184 n

end A339184

/-! ## A339184.P15859869051379501363

`A172471(n)-A273190(n)-floor(sqrt(n/2))`
-/

namespace A339184.P15859869051379501363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 n - A273190 n - ⌊Real.sqrt ((n : ℚ) / 2 : ℝ)⌋

end

end A339184.P15859869051379501363

namespace A339184

/-- `A172471(n)-A273190(n)-floor(sqrt(n/2))` -/
def P15859869051379501363.Spec : Prop :=
  ∀ n, P15859869051379501363.a n = A339184 n

end A339184

/-! ## A339184.P13662624575804608048

`floor(sqrt(2*n)-A273190(n))-∑[char[2*A007318(n)²]]`
-/

namespace A339184.P13662624575804608048
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007318 n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 * n : ℝ) - (A273190 n : ℝ)⌋ - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A339184.P13662624575804608048

namespace A339184

/-- `floor(sqrt(2*n)-A273190(n))-∑[char[2*A007318(n)²]]` -/
def P13662624575804608048.Spec : Prop :=
  ∀ n, P13662624575804608048.a n = A339184 n

end A339184

/-! ## A339184.P5465740910762520318

`∑[A265186(2*n)-A267621(n)]`
-/

namespace A339184.P5465740910762520318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265186 (2 * n) - A267621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339184.P5465740910762520318

namespace A339184

/-- `∑[A265186(2*n)-A267621(n)]` -/
def P5465740910762520318.Spec : Prop :=
  ∀ n, P5465740910762520318.a n = A339184 n

end A339184

/-! ## A339184.P11153762665801927512

`∑[A265186(2*n)-A265186(n+1)]`
-/

namespace A339184.P11153762665801927512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265186 (2 * n) - A265186 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339184.P11153762665801927512

namespace A339184

/-- `∑[A265186(2*n)-A265186(n+1)]` -/
def P11153762665801927512.Spec : Prop :=
  ∀ n, P11153762665801927512.a n = A339184 n

end A339184

/-! ## A339184.P13109287254852526307

`A000196(2*n)-A273190(n)-floor(sqrt(n/2))`
-/

namespace A339184.P13109287254852526307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (2 * n) - A273190 n - ⌊Real.sqrt ((n : ℚ) / 2 : ℝ)⌋

end

end A339184.P13109287254852526307

namespace A339184

/-- `A000196(2*n)-A273190(n)-floor(sqrt(n/2))` -/
def P13109287254852526307.Spec : Prop :=
  ∀ n, P13109287254852526307.a n = A339184 n

end A339184

/-! ## A339184.P10613575236212004960

`A371355(n+1)-A273190(n)`
-/

namespace A339184.P10613575236212004960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371355 (n + 1) - A273190 n

end

end A339184.P10613575236212004960

namespace A339184

/-- `A371355(n+1)-A273190(n)` -/
def P10613575236212004960.Spec : Prop :=
  ∀ n, P10613575236212004960.a n = A339184 n

end A339184

/-!
# A339186: Total number of nonzero squares in the partitions of n into 2 parts.

The programs for A339186, the canonical program `A339186.P3764610736503772523` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339186 has offset 0).

The definition of A339186 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A339184, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A339186.P3764610736503772523

`A339184(n)+A339183(n)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A339186

/-- `A339184(n)+A339183(n)` -/
def P3764610736503772523.Spec : Prop :=
  ∀ n, P3764610736503772523.a n = A339186 n

theorem P3764610736503772523.correct : P3764610736503772523.Spec := by
  intro n
  simp only [A339186]

end A339186

/-! ## A339186.P5134303698840216106

`ceil(sqrt(n))-char[comp[2*n²]]`
-/

namespace A339186.P5134303698840216106
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (n : ℝ)⌉ - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A339186.P5134303698840216106

namespace A339186

/-- `ceil(sqrt(n))-char[comp[2*n²]]` -/
def P5134303698840216106.Spec : Prop :=
  ∀ n, P5134303698840216106.a n = A339186 n

end A339186

/-! ## A339186.P518567980341471729

`floor(sqrt(2*n)-A273190(n))`
-/

namespace A339186.P518567980341471729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (2 * n : ℝ) - (A273190 n : ℝ)⌋

end

end A339186.P518567980341471729

namespace A339186

/-- `floor(sqrt(2*n)-A273190(n))` -/
def P518567980341471729.Spec : Prop :=
  ∀ n, P518567980341471729.a n = A339186 n

end A339186

/-!
# A339187: a(n) is the maximum of f(s) for all binary sequences s of length n where f(s) denote the duplication distance between s and its root.

The programs for A339187, there is no canonical definition to state claims against.
-/

/-! ## A339187.P7879584186557719053

`round((n/18-sqrt(n))²)`
-/

namespace A339187.P7879584186557719053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((((n : ℚ) / 18 : ℝ) - Real.sqrt (n : ℝ)) ^ 2)

end

end A339187.P7879584186557719053

/-! ## A339187.P7186334787381824697

`floor(log2(A342229(n+1)))`
-/

namespace A339187.P7186334787381824697
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A342229 (n + 1)).toNat

end

end A339187.P7186334787381824697

/-! ## A339187.P1895519584964564241

`floor(log2(∑[A045923(n+2)]))`
-/

namespace A339187.P1895519584964564241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045923 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A339187.P1895519584964564241

/-! ## A339187.P647851382781591538

`ceil(sqrt(∪[8*n, A099215(n)]))`
-/

namespace A339187.P647851382781591538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099215 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n : ℝ)⌉

end

end A339187.P647851382781591538

/-!
# A339188: Highly insulated primes (see Comments for definition).

The programs for A339188, there is no canonical definition to state claims against.
-/

/-! ## A339188.P13335198150189509019

`A063643(A076610(n+1)%A374425(n+1))`
-/

namespace A339188.P13335198150189509019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063643 (Int.tmod (A076610 (n + 1)) (A374425 (n + 1))).toNat

end

end A339188.P13335198150189509019

/-!
# A339190: Square array T(n,k), n >= 2, k >= 2, read by antidiagonals, where T(n,k) is the number of (undirected) Hamiltonian cycles on the n X k king graph.

The programs for A339190, there is no canonical definition to state claims against.
-/

/-! ## A339190.P8835708835764912381

`A071044(A038286(n))*A316183(n+1)`
-/

namespace A339190.P8835708835764912381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071044 (A038286 n).toNat * A316183 (n + 1)

end

end A339190.P8835708835764912381

/-! ## A339190.P13108538607318479918

`A071044(A038286(n))*A317118(n+1)`
-/

namespace A339190.P13108538607318479918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071044 (A038286 n).toNat * A317118 (n + 1)

end

end A339190.P13108538607318479918

/-! ## A339190.P4290484907880850263

`A020639(A235421(n+1))*A220967(n+1)`
-/

namespace A339190.P4290484907880850263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A235421 (n + 1)).toNat * A220967 (n + 1)

end

end A339190.P4290484907880850263

/-! ## A339190.P8063941960960766973

`A178815(n+1)*A334733(A316183(n+1))`
-/

namespace A339190.P8063941960960766973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178815 (n + 1) * A334733 (A316183 (n + 1)).toNat

end

end A339190.P8063941960960766973

/-! ## A339190.P9877497141012820722

`A178815(n+1)*A334733(A317118(n+1))`
-/

namespace A339190.P9877497141012820722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178815 (n + 1) * A334733 (A317118 (n + 1)).toNat

end

end A339190.P9877497141012820722

/-!
# A339191: Partial products of squarefree semiprimes (A006881).

The programs for A339191, there is no canonical definition to state claims against.
-/

/-! ## A339191.P10285830518227950165

`∏[eq[2, ∑{e}[n+1, #²]]+1]`
-/

namespace A339191.P10285830518227950165
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), Nat.factorization (f4 n) p ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A339191.P10285830518227950165

/-! ## A339191.P5715366270594834198

`(eq[2, ∑{e}[n+2, #²]]+2)*a(n-1)` with `a(0)=6`
-/

namespace A339191.P5715366270594834198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p ^ 2

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2) * a (n - 1)

end

end A339191.P5715366270594834198

/-! ## A339191.P14414437960694100153

`∏[A006881(1+n)]`
-/

namespace A339191.P14414437960694100153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006881 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A339191.P14414437960694100153

/-! ## A339191.P12888300786268983984

`∏[A030229(2+n)]`
-/

namespace A339191.P12888300786268983984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030229 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A339191.P12888300786268983984

/-! ## A339191.P5142045384507206635

`∏[A346014(n+2)]`
-/

namespace A339191.P5142045384507206635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346014 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A339191.P5142045384507206635

/-! ## A339191.P15337577825240372526

`∏[eq[2, A066882(n)]]`
-/

namespace A339191.P15337577825240372526
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066882 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A339191.P15337577825240372526

/-! ## A339191.P9143951719278368674

`∏[sqrt(A085986(n+1))]`
-/

namespace A339191.P9143951719278368674
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A085986 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A339191.P9143951719278368674

/-! ## A339191.P10535395502523066534

`∏[sqrt(A077448(n+2))]`
-/

namespace A339191.P10535395502523066534
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A077448 (n + 2) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A339191.P10535395502523066534

/-! ## A339191.P1784197161821295075

`∏[A081761(a(n-1))]` with `a(0)=6`
-/

namespace A339191.P1784197161821295075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  A081761 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A339191.P1784197161821295075

/-! ## A339191.P7233318607458335636

`∏[A085653(a(n-1))]` with `a(0)=6`
-/

namespace A339191.P7233318607458335636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  A085653 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A339191.P7233318607458335636

/-!
# A339193: Matula-Goebel numbers of unlabeled binary rooted semi-identity trees.

The programs for A339193, there is no canonical definition to state claims against.
-/

/-! ## A339193.P12853962382750443675

`A127302(∑[A246207(n)])`
-/

namespace A339193.P12853962382750443675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246207 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127302 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A339193.P12853962382750443675

/-! ## A339193.P2523000324657643303

`filter[A245824(n+1), A341603(#)]`
-/

namespace A339193.P2523000324657643303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245824 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A341603 (f1 j).toNat = 1) n)

end

end A339193.P2523000324657643303

/-!
# A339194: Sum of all squarefree semiprimes with greater prime factor prime(n).

The programs for A339194, the canonical program `A339194.P3840768483066506201` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339194 has offset 1).

The definition of A339194 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A034960, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A339194.P11511302223314798727

`A000040(n+1)*A007504(n)`
-/

namespace A339194.P11511302223314798727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A007504 n

end

end A339194.P11511302223314798727

namespace A339194

/-- `A000040(n+1)*A007504(n)` -/
def P11511302223314798727.Spec : Prop :=
  ∀ n, P11511302223314798727.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P3840768483066506201

`A034960(n+1)-A143215(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A339194

/-- `A034960(n+1)-A143215(n+1)` -/
def P3840768483066506201.Spec : Prop :=
  ∀ n, P3840768483066506201.a n = A339194 (n + 1)

theorem P3840768483066506201.correct : P3840768483066506201.Spec := by
  intro n
  simp only [A339194, Nat.add_sub_cancel]

end A339194

/-! ## A339194.P3075994051976880218

`Δ[A024447(n+C(2, n+2))]`
-/

namespace A339194.P3075994051976880218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024447 (n + Nat.choose 2 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A339194.P3075994051976880218

namespace A339194

/-- `Δ[A024447(n+C(2, n+2))]` -/
def P3075994051976880218.Spec : Prop :=
  ∀ n, P3075994051976880218.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P863443416240902116

`A007504(n)*Δ[A007504(n)]`
-/

namespace A339194.P863443416240902116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n * (f1 (n + 1) - f1 n)

end

end A339194.P863443416240902116

namespace A339194

/-- `A007504(n)*Δ[A007504(n)]` -/
def P863443416240902116.Spec : Prop :=
  ∀ n, P863443416240902116.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P14930535399743696396

`A006005(1+n)*A007504(n)`
-/

namespace A339194.P14930535399743696396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (1 + n) * A007504 n

end

end A339194.P14930535399743696396

namespace A339194

/-- `A006005(1+n)*A007504(n)` -/
def P14930535399743696396.Spec : Prop :=
  ∀ n, P14930535399743696396.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P4157358864716815103

`abs(A273960(n+1))*A007504(n)`
-/

namespace A339194.P4157358864716815103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A273960 (n + 1)| * A007504 n

end

end A339194.P4157358864716815103

namespace A339194

/-- `abs(A273960(n+1))*A007504(n)` -/
def P4157358864716815103.Spec : Prop :=
  ∀ n, P4157358864716815103.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P17050235754695397068

`sqrt(A001248(n+1))*A007504(n)`
-/

namespace A339194.P17050235754695397068
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001248 (n + 1) : ℝ) * (A007504 n : ℝ)

end

end A339194.P17050235754695397068

namespace A339194

/-- `sqrt(A001248(n+1))*A007504(n)` -/
def P17050235754695397068.Spec : Prop :=
  ∀ n, P17050235754695397068.a n = (A339194 (n + 1) : ℝ)

end A339194

/-! ## A339194.P13279723151829526173

`∑[A054541(n+1)]*A007504(n)`
-/

namespace A339194.P13279723151829526173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A007504 n

end

end A339194.P13279723151829526173

namespace A339194

/-- `∑[A054541(n+1)]*A007504(n)` -/
def P13279723151829526173.Spec : Prop :=
  ∀ n, P13279723151829526173.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P16089396671889784659

`A034957(n+1)-A008837(n+1)`
-/

namespace A339194.P16089396671889784659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034957 (n + 1) - A008837 (n + 1)

end

end A339194.P16089396671889784659

namespace A339194

/-- `A034957(n+1)-A008837(n+1)` -/
def P16089396671889784659.Spec : Prop :=
  ∀ n, P16089396671889784659.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P10795457252678022342

`A034956(n+1)-A034953(n+1)`
-/

namespace A339194.P10795457252678022342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034956 (n + 1) - A034953 (n + 1)

end

end A339194.P10795457252678022342

namespace A339194

/-- `A034956(n+1)-A034953(n+1)` -/
def P10795457252678022342.Spec : Prop :=
  ∀ n, P10795457252678022342.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P11546996584842414768

`A143215(n+1)-A001248(n+1)`
-/

namespace A339194.P11546996584842414768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143215 (n + 1) - A001248 (n + 1)

end

end A339194.P11546996584842414768

namespace A339194

/-- `A143215(n+1)-A001248(n+1)` -/
def P11546996584842414768.Spec : Prop :=
  ∀ n, P11546996584842414768.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P11716110540007802170

`(A006093(n+1)+1)*A007504(n)`
-/

namespace A339194.P11716110540007802170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) * A007504 n

end

end A339194.P11716110540007802170

namespace A339194

/-- `(A006093(n+1)+1)*A007504(n)` -/
def P11716110540007802170.Spec : Prop :=
  ∀ n, P11716110540007802170.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P13948125271913591915

`(A008864(n+1)-1)*A007504(n)`
-/

namespace A339194.P13948125271913591915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008864 (n + 1) - 1) * A007504 n

end

end A339194.P13948125271913591915

namespace A339194

/-- `(A008864(n+1)-1)*A007504(n)` -/
def P13948125271913591915.Spec : Prop :=
  ∀ n, P13948125271913591915.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P1479288906481069638

`(A040976(n+1)+2)*A007504(n)`
-/

namespace A339194.P1479288906481069638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040976 (n + 1) + 2) * A007504 n

end

end A339194.P1479288906481069638

namespace A339194

/-- `(A040976(n+1)+2)*A007504(n)` -/
def P1479288906481069638.Spec : Prop :=
  ∀ n, P1479288906481069638.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P10759020978153226598

`(A052147(n+1)-2)*A007504(n)`
-/

namespace A339194.P10759020978153226598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A052147 (n + 1) - 2) * A007504 n

end

end A339194.P10759020978153226598

namespace A339194

/-- `(A052147(n+1)-2)*A007504(n)` -/
def P10759020978153226598.Spec : Prop :=
  ∀ n, P10759020978153226598.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P14414258709556378254

`A100484(n+1)/2*A007504(n)`
-/

namespace A339194.P14414258709556378254
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100484 (n + 1) : ℚ) / 2 * (A007504 n : ℚ)

end

end A339194.P14414258709556378254

namespace A339194

/-- `A100484(n+1)/2*A007504(n)` -/
def P14414258709556378254.Spec : Prop :=
  ∀ n, P14414258709556378254.a n = (A339194 (n + 1) : ℚ)

end A339194

/-! ## A339194.P18259623192184439813

`(A014692(n+1)+n)*A007504(n)`
-/

namespace A339194.P18259623192184439813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014692 (n + 1) + (n : ℤ)) * A007504 n

end

end A339194.P18259623192184439813

namespace A339194

/-- `(A014692(n+1)+n)*A007504(n)` -/
def P18259623192184439813.Spec : Prop :=
  ∀ n, P18259623192184439813.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P2600295609639769522

`(A095116(n+1)-n)*A007504(n)`
-/

namespace A339194.P2600295609639769522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A095116 (n + 1) - (n : ℤ)) * A007504 n

end

end A339194.P2600295609639769522

namespace A339194

/-- `(A095116(n+1)-n)*A007504(n)` -/
def P2600295609639769522.Spec : Prop :=
  ∀ n, P2600295609639769522.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P7008257651671532913

`A143215(n+1)-A000040(n+1)²`
-/

namespace A339194.P7008257651671532913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143215 (n + 1) - A000040 (n + 1) ^ 2

end

end A339194.P7008257651671532913

namespace A339194

/-- `A143215(n+1)-A000040(n+1)²` -/
def P7008257651671532913.Spec : Prop :=
  ∀ n, P7008257651671532913.a n = A339194 (n + 1)

end A339194

/-! ## A339194.P13551947444452384433

`A000040(n+1)*∑[A182986(n+1)]`
-/

namespace A339194.P13551947444452384433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A339194.P13551947444452384433

namespace A339194

/-- `A000040(n+1)*∑[A182986(n+1)]` -/
def P13551947444452384433.Spec : Prop :=
  ∀ n, P13551947444452384433.a n = A339194 (n + 1)

end A339194

/-!
# A339195: Triangle of squarefree numbers grouped by greatest prime factor, read by rows.

The programs for A339195, there is no canonical definition to state claims against.
-/

/-! ## A339195.P10654026887324421346

`filter[A379746(1+n), A008966(#)]`
-/

namespace A339195.P10654026887324421346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379746 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A339195.P10654026887324421346

/-! ## A339195.P10741828526567056955

`filter[A381112(1+n), A008966(#)]`
-/

namespace A339195.P10741828526567056955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381112 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A339195.P10741828526567056955

/-! ## A339195.P13789590891013896617

`filter[A305325(1+n), A008966(#)]`
-/

namespace A339195.P13789590891013896617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305325 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A339195.P13789590891013896617

/-! ## A339195.P11307144049511279265

`filter[A305325(n+1), A353519(#)]`
-/

namespace A339195.P11307144049511279265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305325 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353519 (f1 j).toNat = 1) n)

end

end A339195.P11307144049511279265

/-! ## A339195.P9231246778905207546

`filter[A381112(n+1), A384667(#)]`
-/

namespace A339195.P9231246778905207546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A384667 (f1 j).toNat = 1) n)

end

end A339195.P9231246778905207546

/-!
# A339196: Number of (undirected) cycles on the n X 2 king graph.

The programs for A339196, the canonical program `A339196.P11634121647790676471` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339196 has offset 2).

The definition of A339196 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 328 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A339196.P2132042407293539927

`ogf((7+2x)/(1-4x+5x^2-2x^3))`
-/

namespace A339196.P2132042407293539927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 2] [1, -4, 5, -2] n

end

end A339196.P2132042407293539927

namespace A339196

/-- `ogf((7+2x)/(1-4x+5x^2-2x^3))` -/
def P2132042407293539927.Spec : Prop :=
  ∀ n, P2132042407293539927.a n = A339196 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P2132042407293539927.correct : P2132042407293539927.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A339196, Nat.add_sub_cancel, A339196.P2132042407293539927.a, A339196.P11634121647790676471.f1, A339196.P11634121647790676471.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A339196

/-! ## A339196.P11634121647790676471

`∑[2^(4+n)-9]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A339196

/-- `∑[2^(4+n)-9]` -/
def P11634121647790676471.Spec : Prop :=
  ∀ n, P11634121647790676471.a n = A339196 (n + 2)

theorem P11634121647790676471.correct : P11634121647790676471.Spec := by
  intro n
  simp only [A339196, Nat.add_sub_cancel]

end A339196

/-! ## A339196.P9599132422493943340

`∑[2*a(n-1)+9]` with `a(0)=7`
-/

namespace A339196.P9599132422493943340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7] fun n f1 =>
  2 * f1 (n - 1) + 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339196.P9599132422493943340

namespace A339196

/-- `∑[2*a(n-1)+9]` -/
def P9599132422493943340.Spec : Prop :=
  ∀ n, (P9599132422493943340.a n : ℤ) = A339196 (n + 2)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9599132422493943340.correct : P9599132422493943340.Spec := by
  sequence_tactic Tactics.offset_window_closers [A339196] [A339196.P9599132422493943340.f1, A339196.P9599132422493943340.a, A339196.P11634121647790676471.f1, A339196.P11634121647790676471.a] []

end A339196

/-! ## A339196.P10978410951231814942

`∑[∑[2*a(n-1)]]` with `a(0)=7, a(1)=16`
-/

namespace A339196.P10978410951231814942
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [7, 16] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339196.P10978410951231814942

namespace A339196

/-- `∑[∑[2*a(n-1)]]` -/
def P10978410951231814942.Spec : Prop :=
  ∀ n, (P10978410951231814942.a n : ℤ) = A339196 (n + 2)

end A339196

/-! ## A339196.P11336233656221934901

`floor(∑[a(n-1)+a(n-1)+9])` with `a(0)=7`

`floor` is left out, it is the identity on integers.
-/

namespace A339196.P11336233656221934901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 9)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A339196.P11336233656221934901

namespace A339196

/-- `floor(∑[a(n-1)+a(n-1)+9])` -/
def P11336233656221934901.Spec : Prop :=
  ∀ n, (P11336233656221934901.a n : ℤ) = A339196 (n + 2)

end A339196

/-! ## A339196.P12242283704738247812

`∑[a(n-1)+a(n-1)+8]-(n+1)` with `a(0)=8`
-/

namespace A339196.P12242283704738247812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n + 1 : ℤ)

end

end A339196.P12242283704738247812

namespace A339196

/-- `∑[a(n-1)+a(n-1)+8]-(n+1)` -/
def P12242283704738247812.Spec : Prop :=
  ∀ n, P12242283704738247812.a n = A339196 (n + 2)

end A339196

/-! ## A339196.P18158072987363765244

`A308585(n+2)+1+n`
-/

namespace A339196.P18158072987363765244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308585 (n + 2) + 1 + (n : ℤ)

end

end A339196.P18158072987363765244

namespace A339196

/-- `A308585(n+2)+1+n` -/
def P18158072987363765244.Spec : Prop :=
  ∀ n, P18158072987363765244.a n = A339196 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18158072987363765244.correct : P18158072987363765244.Spec := by
  sequence_tactic Tactics.window7_closers_references [A339196] [A339196.P18158072987363765244.a, A339196.P11634121647790676471.f1, A339196.P11634121647790676471.a] [A308585, A308585.P14641193061789545395.a]

end A339196

/-! ## A339196.P4166833940533422033

`2*A247618(n+1)-(n+3)`
-/

namespace A339196.P4166833940533422033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A247618 (n + 1) - (n + 3 : ℤ)

end

end A339196.P4166833940533422033

namespace A339196

/-- `2*A247618(n+1)-(n+3)` -/
def P4166833940533422033.Spec : Prop :=
  ∀ n, P4166833940533422033.a n = A339196 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4166833940533422033.correct : P4166833940533422033.Spec := by
  sequence_tactic Tactics.window7_closers_references [A339196] [A339196.P4166833940533422033.a, A339196.P11634121647790676471.f1, A339196.P11634121647790676471.a] [A247618, A247618.P4960337282067690901.a]

end A339196

/-! ## A339196.P6901456134133966878

`A320661(n+2)-3*(n+2)`
-/

namespace A339196.P6901456134133966878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320661 (n + 2) - (3 * (n + 2) : ℤ)

end

end A339196.P6901456134133966878

namespace A339196

/-- `A320661(n+2)-3*(n+2)` -/
def P6901456134133966878.Spec : Prop :=
  ∀ n, P6901456134133966878.a n = A339196 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6901456134133966878.correct : P6901456134133966878.Spec := by
  sequence_tactic Tactics.window7_closers_references [A339196] [A339196.P6901456134133966878.a, A339196.P11634121647790676471.f1, A339196.P11634121647790676471.a] [A320661, A320661.P10572897147368588178.a]

end A339196

/-! ## A339196.P5912736998144366590

`a(n-1)+A017245(n)+a(n-1)` with `a(0)=7`
-/

namespace A339196.P5912736998144366590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  a (n - 1) + (A017245 n + a (n - 1))

end

end A339196.P5912736998144366590

namespace A339196

/-- `a(n-1)+A017245(n)+a(n-1)` -/
def P5912736998144366590.Spec : Prop :=
  ∀ n, P5912736998144366590.a n = A339196 (n + 2)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P5912736998144366590.correct : P5912736998144366590.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A339196] [A339196.P5912736998144366590.a, A339196.P11634121647790676471.f1, A339196.P11634121647790676471.a] [A017245, A017245.P13986592314876826789.a]

end A339196

/-! ## A339196.P7976386266811362369

`A166118(n+1)-A017257(n)`
-/

namespace A339196.P7976386266811362369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166118 (n + 1) - A017257 n

end

end A339196.P7976386266811362369

namespace A339196

/-- `A166118(n+1)-A017257(n)` -/
def P7976386266811362369.Spec : Prop :=
  ∀ n, P7976386266811362369.a n = A339196 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7976386266811362369.correct : P7976386266811362369.Spec := by
  sequence_tactic Tactics.window7_closers_references [A339196] [A339196.P7976386266811362369.a, A339196.P11634121647790676471.f1, A339196.P11634121647790676471.a] [A017257, A017257.P3330609659631501478.a, A166118, A166118.P6969598070021077412.a]

end A339196

/-! ## A339196.P9385301064502452238

`A320661(n+1)+A320661(n+1)+A016777(n)`
-/

namespace A339196.P9385301064502452238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320661 (n + 1) + A320661 (n + 1) + A016777 n

end

end A339196.P9385301064502452238

namespace A339196

/-- `A320661(n+1)+A320661(n+1)+A016777(n)` -/
def P9385301064502452238.Spec : Prop :=
  ∀ n, P9385301064502452238.a n = A339196 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9385301064502452238.correct : P9385301064502452238.Spec := by
  sequence_tactic Tactics.window7_closers_references [A339196] [A339196.P9385301064502452238.a, A339196.P11634121647790676471.f1, A339196.P11634121647790676471.a] [A016777, A016777.P9931792138852554157.a, A320661, A320661.P10572897147368588178.a]

end A339196

/-! ## A339196.P10563824223341631313

`A321257(n+3)-A095121(n+3)`
-/

namespace A339196.P10563824223341631313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321257 (n + 3) - A095121 (n + 3)

end

end A339196.P10563824223341631313

namespace A339196

/-- `A321257(n+3)-A095121(n+3)` -/
def P10563824223341631313.Spec : Prop :=
  ∀ n, P10563824223341631313.a n = A339196 (n + 2)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P10563824223341631313.correct : P10563824223341631313.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A339196] [A339196.P10563824223341631313.a, A339196.P11634121647790676471.f1, A339196.P11634121647790676471.a] [A095121, A095121.P4101196610852856255.a, A321257, A321257.P9359642871969296086.a]

end A339196

/-!
# A339197: Number of (undirected) cycles on the n X 3 king graph.

The programs for A339197, the canonical program `A339197.P12120013485847751818` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A339197 has offset 2).

The definition of A339197 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A339197.P12120013485847751818

`ogf((30+48x+69x^2+49x^3+11x^4)/(1-10x+3x^2+15x^3-10x^4+7x^5-6x^6))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A339197

/-- `ogf((30+48x+69x^2+49x^3+11x^4)/(1-10x+3x^2+15x^3-10x^4+7x^5-6x^6))` -/
def P12120013485847751818.Spec : Prop :=
  ∀ n, P12120013485847751818.a n = A339197 (n + 2)

theorem P12120013485847751818.correct : P12120013485847751818.Spec := by
  intro n
  simp only [A339197, Nat.add_sub_cancel]

end A339197

/-! ## A339197.P11990658913939223382

`A339098(C(n+3, 2))`
-/

namespace A339197.P11990658913939223382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339098 (Nat.choose (n + 3) 2)

end

end A339197.P11990658913939223382

namespace A339197

/-- `A339098(C(n+3, 2))` -/
def P11990658913939223382.Spec : Prop :=
  ∀ n, P11990658913939223382.a n = A339197 (n + 2)

end A339197

/-!
# A339198: Number of (undirected) cycles on the n X 4 king graph.

The programs for A339198, there is no canonical definition to state claims against.
-/

/-! ## A339198.P103524545411227445

`A339098(∑[n+3]+2)`
-/

namespace A339198.P103524545411227445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339098 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A339198.P103524545411227445

/-! ## A339198.P5780858857433105377

`record[A339098(A267379(n+2))]`
-/

namespace A339198.P5780858857433105377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339098 (A267379 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A339198.P5780858857433105377

/-!
# A339199: Number of (undirected) cycles on the n X 5 king graph.

The programs for A339199, there is no canonical definition to state claims against.
-/

/-! ## A339199.P10291052410048859543

`A339098(C(n+4, 2)+5)`
-/

namespace A339199.P10291052410048859543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339098 (Nat.choose (n + 4) 2 + 5)

end

end A339199.P10291052410048859543

