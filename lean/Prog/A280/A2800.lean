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
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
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
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A280000: Number of free pure symmetric multifunctions in one symbol with n positions.

The programs for A280000, there is no canonical definition to state claims against.
-/

/-! ## A280000.P8867764041539529767

`A055641(A278428(n+1))+A004148(n)-a(n-1)` with `a(0)=1`
-/

namespace A280000.P8867764041539529767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A055641 (A278428 (n + 1)).toNat + A004148 n - a (n - 1)

end

end A280000.P8867764041539529767

/-! ## A280000.P7856912085174406566

`A085022(n^A085094(n+1))-a(n-1)` with `a(0)=1`
-/

namespace A280000.P7856912085174406566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A085022 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A085094 (n + 1) : ℤ))).toNat - a (n - 1)

end

end A280000.P7856912085174406566

/-! ## A280000.P9076210692351530438

`A004148(n)-A180198(A303587(n+1))`
-/

namespace A280000.P9076210692351530438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004148 n - A180198 (A303587 (n + 1)).toNat

end

end A280000.P9076210692351530438

/-! ## A280000.P3223175547784031902

`A085022(n)-A180198(A303587(n+1))`
-/

namespace A280000.P3223175547784031902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085022 n - A180198 (A303587 (n + 1)).toNat

end

end A280000.P3223175547784031902

/-! ## A280000.P15094768895998365725

`A114516((n+1)²)-a(n-1)` with `a(0)=1`
-/

namespace A280000.P15094768895998365725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A114516 ((n + 1) ^ 2) - a (n - 1)

end

end A280000.P15094768895998365725

/-!
# A280002: Integers n such that A157752 (n) are primes.

The programs for A280002, there is no canonical definition to state claims against.
-/

/-! ## A280002.P336469494995127013

`record[A119842(n+1)]+lcm(2, n)+n`
-/

namespace A280002.P336469494995127013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119842 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (Nat.lcm 2 n + n : ℤ)

end

end A280002.P336469494995127013

/-!
# A280006: Number of possible connected steric graphs with n nodes of degree less than 5, excluding the ones with all nodes of degree 4 and trees.

The programs for A280006, there is no canonical definition to state claims against.
-/

/-! ## A280006.P6991986756345888772

`round(A360879(n+1)/3)`
-/

namespace A280006.P6991986756345888772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A360879 (n + 1) : ℚ) / 3)

end

end A280006.P6991986756345888772

/-!
# A280007: Balanced single (or balanced isolated) numbers (of order one): single (or isolated) numbers which are the average of the previous single (or isolated) number and the following single (or isolated) number.

The programs for A280007, there is no canonical definition to state claims against.
-/

/-! ## A280007.P9894583328091391151

`A233550(4*a(n-1))` with `a(0)=4`
-/

namespace A280007.P9894583328091391151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A233550 (4 * a (n - 1)).toNat

end

end A280007.P9894583328091391151

/-! ## A280007.P2571338144580498407

`A053320(A155212(n)^A003056(n))`
-/

namespace A280007.P2571338144580498407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053320 (SequenceMachineLib.roundAway ((A155212 n : ℚ) ^ (A003056 n : ℤ))).toNat

end

end A280007.P2571338144580498407

/-!
# A280008: First differences of A002375.

The programs for A280008, the canonical program `A280008.P10938950252498374127` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280008 has offset 1).

The definition of A280008 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A002375, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A280008.P10938950252498374127

`A002375(n+2)-A002375(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A280008

/-- `A002375(n+2)-A002375(n+1)` -/
def P10938950252498374127.Spec : Prop :=
  ∀ n, P10938950252498374127.a n = A280008 (n + 1)

theorem P10938950252498374127.correct : P10938950252498374127.Spec := by
  intro n
  simp only [A280008, Nat.add_sub_cancel]

end A280008

/-! ## A280008.P8723927415032320566

`Δ[A002375(1+n)]`
-/

namespace A280008.P8723927415032320566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002375 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A280008.P8723927415032320566

namespace A280008

/-- `Δ[A002375(1+n)]` -/
def P8723927415032320566.Spec : Prop :=
  ∀ n, P8723927415032320566.a n = A280008 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P8723927415032320566.correct : P8723927415032320566.Spec := by
  intro n
  simp only [A280008, Nat.add_sub_cancel, A280008.P8723927415032320566.f1, A280008.P8723927415032320566.a, A280008.P10938950252498374127.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A280008

/-! ## A280008.P6447661322854886983

`Δ[A045917(1-char[1]+n)]`
-/

namespace A280008.P6447661322854886983
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045917 (1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A280008.P6447661322854886983

namespace A280008

/-- `Δ[A045917(1-char[1]+n)]` -/
def P6447661322854886983.Spec : Prop :=
  ∀ n, P6447661322854886983.a n = A280008 (n + 1)

end A280008

/-! ## A280008.P12235752126744088375

`Δ[A045917(n+1)%(floor(n/log2(3))+1)]`
-/

namespace A280008.P12235752126744088375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A045917 (n + 1)) (⌊(n : ℝ) / Real.logb 2 (3 : ℝ)⌋ + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A280008.P12235752126744088375

namespace A280008

/-- `Δ[A045917(n+1)%(floor(n/log2(3))+1)]` -/
def P12235752126744088375.Spec : Prop :=
  ∀ n, P12235752126744088375.a n = A280008 (n + 1)

end A280008

/-! ## A280008.P5087410832338336111

`Δ[(A045917(n+1)%A000008(n))%(n+1)]`
-/

namespace A280008.P5087410832338336111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A045917 (n + 1)) (A000008 n)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A280008.P5087410832338336111

namespace A280008

/-- `Δ[(A045917(n+1)%A000008(n))%(n+1)]` -/
def P5087410832338336111.Spec : Prop :=
  ∀ n, P5087410832338336111.a n = A280008 (n + 1)

end A280008

/-! ## A280008.P5909764282555528243

`Δ[A190353(2*(1+n))]`
-/

namespace A280008.P5909764282555528243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190353 (2 * (1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A280008.P5909764282555528243

namespace A280008

/-- `Δ[A190353(2*(1+n))]` -/
def P5909764282555528243.Spec : Prop :=
  ∀ n, P5909764282555528243.a n = A280008 (n + 1)

end A280008

/-! ## A280008.P8381951012796450597

`Δ[ceil(A002372(1+n)/2)]`
-/

namespace A280008.P8381951012796450597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A002372 (1 + n) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A280008.P8381951012796450597

namespace A280008

/-- `Δ[ceil(A002372(1+n)/2)]` -/
def P8381951012796450597.Spec : Prop :=
  ∀ n, P8381951012796450597.a n = A280008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8381951012796450597.correct : P8381951012796450597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280008] [A280008.P8381951012796450597.f1, A280008.P8381951012796450597.a, A280008.P10938950252498374127.a] [A002372, A002372.P4018651741811705935.a, A002375, A002375.P12597412754433005688.a, A035026, A035026.P6817091043811235421.a, A060576, A060576.P1912365932169338834.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A061357, A061357.P8691350643323572907.a, A045917, A045917.P11130213963118040287.f1, A045917.P11130213963118040287.a]

end A280008

/-! ## A280008.P13101927190769486091

`Δ[A110654(A002372(n+1))]`
-/

namespace A280008.P13101927190769486091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A002372 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A280008.P13101927190769486091

namespace A280008

/-- `Δ[A110654(A002372(n+1))]` -/
def P13101927190769486091.Spec : Prop :=
  ∀ n, P13101927190769486091.a n = A280008 (n + 1)

end A280008

/-! ## A280008.P10985342748100860870

`Δ[A002372(n+1)-A061357(n+1)]`
-/

namespace A280008.P10985342748100860870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002372 (n + 1) - A061357 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A280008.P10985342748100860870

namespace A280008

/-- `Δ[A002372(n+1)-A061357(n+1)]` -/
def P10985342748100860870.Spec : Prop :=
  ∀ n, P10985342748100860870.a n = A280008 (n + 1)

end A280008

/-! ## A280008.P621661153055666928

`A190353(2*(n+2))-A190353(2*(n+1))`
-/

namespace A280008.P621661153055666928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190353 (2 * (n + 2)) - A190353 (2 * (n + 1))

end

end A280008.P621661153055666928

namespace A280008

/-- `A190353(2*(n+2))-A190353(2*(n+1))` -/
def P621661153055666928.Spec : Prop :=
  ∀ n, P621661153055666928.a n = A280008 (n + 1)

end A280008

/-!
# A280009: Orders of consecutive clusters of Chen primes.

The programs for A280009, there is no canonical definition to state claims against.
-/

/-! ## A280009.P5800254416279487039

`runs[A062778(A109611(n+1))%(n+1)]`
-/

namespace A280009.P5800254416279487039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062778 (A109611 (n + 1)).toNat) (n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A280009.P5800254416279487039

/-!
# A280010: Orders of consecutive clusters of non-Chen primes.

The programs for A280010, the canonical program `A280010.P10072737570612715891` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280010 has offset 1).

The definition of A280010 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2756 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280010.P10072737570612715891

`runs[eq[0, A106667(n+1)]-n]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A280010

/-- `runs[eq[0, A106667(n+1)]-n]` -/
def P10072737570612715891.Spec : Prop :=
  ∀ n, (P10072737570612715891.a n : ℤ) = A280010 (n + 1)

theorem P10072737570612715891.correct : P10072737570612715891.Spec := by
  intro n
  simp only [A280010, Nat.add_sub_cancel]

end A280010

/-! ## A280010.P5377428679855622418

`A002260(gcd(A063657(n+1), A331028(n+1)))`
-/

namespace A280010.P5377428679855622418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (Int.gcd (A063657 (n + 1)) (A331028 (n + 1)))

end

end A280010.P5377428679855622418

namespace A280010

/-- `A002260(gcd(A063657(n+1), A331028(n+1)))` -/
def P5377428679855622418.Spec : Prop :=
  ∀ n, P5377428679855622418.a n = A280010 (n + 1)

end A280010

/-! ## A280010.P12649052995829142722

`A278538(gcd(A177862(n), A263883(n)))`
-/

namespace A280010.P12649052995829142722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278538 (Int.gcd (A177862 n) (A263883 n))

end

end A280010.P12649052995829142722

namespace A280010

/-- `A278538(gcd(A177862(n), A263883(n)))` -/
def P12649052995829142722.Spec : Prop :=
  ∀ n, P12649052995829142722.a n = A280010 (n + 1)

end A280010

/-! ## A280010.P13943741526543330668

`A290106(lcm(A254321(n+1), A329600(n+1)))`
-/

namespace A280010.P13943741526543330668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290106 (Int.lcm (A254321 (n + 1)) (A329600 (n + 1)))

end

end A280010.P13943741526543330668

namespace A280010

/-- `A290106(lcm(A254321(n+1), A329600(n+1)))` -/
def P13943741526543330668.Spec : Prop :=
  ∀ n, P13943741526543330668.a n = A280010 (n + 1)

end A280010

/-! ## A280010.P16321070775969835777

`A005361(A153448(3*n+1)-1)`
-/

namespace A280010.P16321070775969835777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A153448 (3 * n + 1) - 1).toNat

end

end A280010.P16321070775969835777

namespace A280010

/-- `A005361(A153448(3*n+1)-1)` -/
def P16321070775969835777.Spec : Prop :=
  ∀ n, P16321070775969835777.a n = A280010 (n + 1)

end A280010

/-!
# A280011: Let d(1) < d(2) < ... < d(q) be the q distinct prime divisors of an integer m. The sequence lists the numbers m such that d(k) == d(k+2) mod d(k+1) for k = 1,2,...,q-2.

The programs for A280011, there is no canonical definition to state claims against.
-/

/-! ## A280011.P3832006596869715490

`A343340(∑[((n-and(n, 3*n))/2)!])`
-/

namespace A280011.P3832006596869715490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (((n : ℤ) - (Nat.land n (3 * n) : ℤ) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343340 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A280011.P3832006596869715490

/-! ## A280011.P1568281199260736342

`∩[A328168(n+1), A343340(n+1)]`
-/

namespace A280011.P1568281199260736342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328168 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343340 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280011.P1568281199260736342

/-! ## A280011.P4123443120250733059

`∩[A337091(n+1), A343340(n+1)]`
-/

namespace A280011.P4123443120250733059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343340 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280011.P4123443120250733059

/-! ## A280011.P5700713087160348294

`∩[A343340(n+1), A366532(n+1)]`
-/

namespace A280011.P5700713087160348294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343340 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366532 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280011.P5700713087160348294

/-! ## A280011.P16786048800607764637

`∩[A051756(n+2), A318992(n+1)]`
-/

namespace A280011.P16786048800607764637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051756 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318992 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280011.P16786048800607764637

/-!
# A280012: a(n) = least positive integer k such that sumdigits(k^2) = n*sumdigits(k).

The programs for A280012, there is no canonical definition to state claims against.
-/

/-! ## A280012.P691995532485558157

`A007090(∑[∏[A081676(n+1)]])`
-/

namespace A280012.P691995532485558157
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081676 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A280012.P691995532485558157

/-! ## A280012.P8668141129643286577

`floor((floor(10^(n^gcd(7, n)-1))-1)/9)+2`
-/

namespace A280012.P8668141129643286577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(10 : ℚ) ^ ((n ^ Nat.gcd 7 n : ℤ) - 1 : ℤ)⌋ - 1 : ℚ) / 9⌋ + 2

end

end A280012.P8668141129643286577

/-!
# A280013: Numbers k such that sum of squarefree divisors of k > sum of squarefree divisors of m for all m < k.

The programs for A280013, there is no canonical definition to state claims against.
-/

/-! ## A280013.P2572625489509370135

`record[A325314(A285614(n+1))]`
-/

namespace A280013.P2572625489509370135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325314 (A285614 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280013.P2572625489509370135

/-! ## A280013.P18383460584292633131

`record[A331737(A285614(1+n))]`
-/

namespace A280013.P18383460584292633131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331737 (A285614 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280013.P18383460584292633131

/-! ## A280013.P6769793339704999942

`filter[A285614(n+1), A183097(#)]`
-/

namespace A280013.P6769793339704999942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285614 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A183097 (f1 j).toNat = 1) n)

end

end A280013.P6769793339704999942

/-! ## A280013.P4170617865646608106

`∩[A064594(n+1), A285614(n+1)]`
-/

namespace A280013.P4170617865646608106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064594 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285614 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280013.P4170617865646608106

/-! ## A280013.P15086196072204364117

`∩[A197680(n+1), A285614(n+1)]`
-/

namespace A280013.P15086196072204364117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197680 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285614 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280013.P15086196072204364117

/-! ## A280013.P4330493559829866654

`∩[A274034(n+1), A285614(n+1)]`
-/

namespace A280013.P4330493559829866654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274034 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285614 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280013.P4330493559829866654

/-! ## A280013.P15067833237924321026

`∩[A285614(n+1), A336223(n+1)]`
-/

namespace A280013.P15067833237924321026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336223 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280013.P15067833237924321026

/-! ## A280013.P16668267247974347108

`∩[A285614(n+1), A348961(n+1)]`
-/

namespace A280013.P16668267247974347108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280013.P16668267247974347108

/-! ## A280013.P11712705207695470655

`∩[A285614(n+1), A361177(n+1)]`
-/

namespace A280013.P11712705207695470655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361177 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280013.P11712705207695470655

/-! ## A280013.P1853987510637246102

`∩[A285614(n+1), A366762(n+1)]`
-/

namespace A280013.P1853987510637246102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280013.P1853987510637246102

/-!
# A280014: Numbers m == +- 2 (mod 10) but not m == 2 (mod 6).

The programs for A280014, the canonical program `A280014.P1757462979713616885` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280014 has offset 1).

The definition of A280014 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280014.P11962279718938086422

`ogf((12+6x+4x^2+6x^3+2x^4)/(1-x-x^4+x^5))`
-/

namespace A280014.P11962279718938086422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, 6, 4, 6, 2] [1, -1, 0, 0, -1, 1] n

end

end A280014.P11962279718938086422

namespace A280014

/-- `ogf((12+6x+4x^2+6x^3+2x^4)/(1-x-x^4+x^5))` -/
def P11962279718938086422.Spec : Prop :=
  ∀ n, P11962279718938086422.a n = A280014 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11962279718938086422.correct : P11962279718938086422.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A280014, Nat.add_sub_cancel, A280014.P11962279718938086422.a, A280014.P1757462979713616885.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A280014

/-! ## A280014.P1757462979713616885

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=12, a(1)=18, a(2)=22, a(3)=28, a(4)=42`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280014

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P1757462979713616885.Spec : Prop :=
  ∀ n, P1757462979713616885.a n = A280014 (n + 1)

theorem P1757462979713616885.correct : P1757462979713616885.Spec := by
  intro n
  simp only [A280014, Nat.add_sub_cancel]

end A280014

/-! ## A280014.P13993787794852181095

`A063225(A047250(2+n))`
-/

namespace A280014.P13993787794852181095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063225 (A047250 (2 + n)).toNat

end

end A280014.P13993787794852181095

namespace A280014

/-- `A063225(A047250(2+n))` -/
def P13993787794852181095.Spec : Prop :=
  ∀ n, P13993787794852181095.a n = A280014 (n + 1)

end A280014

/-! ## A280014.P7498774305397489318

`filter[A063225(n+1), A380534(#)]`
-/

namespace A280014.P7498774305397489318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063225 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380534 (f1 j).toNat = 1) n)

end

end A280014.P7498774305397489318

namespace A280014

/-- `filter[A063225(n+1), A380534(#)]` -/
def P7498774305397489318.Spec : Prop :=
  ∀ n, P7498774305397489318.a n = A280014 (n + 1)

end A280014

/-! ## A280014.P14382907437837956753

`filter[A090772(n+1), A380534(#)]`
-/

namespace A280014.P14382907437837956753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090772 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380534 (f1 j).toNat = 1) n)

end

end A280014.P14382907437837956753

namespace A280014

/-- `filter[A090772(n+1), A380534(#)]` -/
def P14382907437837956753.Spec : Prop :=
  ∀ n, P14382907437837956753.a n = A280014 (n + 1)

end A280014

/-! ## A280014.P16060707099045401299

`∩[A063225(n+1), A380535(n+1)]`
-/

namespace A280014.P16060707099045401299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063225 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280014.P16060707099045401299

namespace A280014

/-- `∩[A063225(n+1), A380535(n+1)]` -/
def P16060707099045401299.Spec : Prop :=
  ∀ n, (P16060707099045401299.a n : ℤ) = A280014 (n + 1)

end A280014

/-! ## A280014.P7949081809098808525

`∩[A090772(n+1), A380535(n+1)]`
-/

namespace A280014.P7949081809098808525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280014.P7949081809098808525

namespace A280014

/-- `∩[A090772(n+1), A380535(n+1)]` -/
def P7949081809098808525.Spec : Prop :=
  ∀ n, (P7949081809098808525.a n : ℤ) = A280014 (n + 1)

end A280014

/-! ## A280014.P11998353722825355320

`∩[A047233(n+1), A063225(n+1)]`
-/

namespace A280014.P11998353722825355320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063225 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280014.P11998353722825355320

namespace A280014

/-- `∩[A047233(n+1), A063225(n+1)]` -/
def P11998353722825355320.Spec : Prop :=
  ∀ n, (P11998353722825355320.a n : ℤ) = A280014 (n + 1)

end A280014

/-! ## A280014.P10403315087962008893

`∩[A047233(n+1), A090772(n+1)]`
-/

namespace A280014.P10403315087962008893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090772 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280014.P10403315087962008893

namespace A280014

/-- `∩[A047233(n+1), A090772(n+1)]` -/
def P10403315087962008893.Spec : Prop :=
  ∀ n, (P10403315087962008893.a n : ℤ) = A280014 (n + 1)

end A280014

/-! ## A280014.P1267757032760335823

`2*(A047203(or(2, n)+2*n)+2)+4`
-/

namespace A280014.P1267757032760335823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A047203 (Nat.lor 2 n + 2 * n) + 2) + 4

end

end A280014.P1267757032760335823

namespace A280014

/-- `2*(A047203(or(2, n)+2*n)+2)+4` -/
def P1267757032760335823.Spec : Prop :=
  ∀ n, P1267757032760335823.a n = A280014 (n + 1)

end A280014

/-! ## A280014.P2895949202093678944

`A047221(A072833(n+1))`
-/

namespace A280014.P2895949202093678944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047221 (A072833 (n + 1)).toNat

end

end A280014.P2895949202093678944

namespace A280014

/-- `A047221(A072833(n+1))` -/
def P2895949202093678944.Spec : Prop :=
  ∀ n, P2895949202093678944.a n = A280014 (n + 1)

end A280014

/-! ## A280014.P4070503996902353101

`A235700(2*A047250(n+2))`
-/

namespace A280014.P4070503996902353101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235700 (2 * A047250 (n + 2)).toNat

end

end A280014.P4070503996902353101

namespace A280014

/-- `A235700(2*A047250(n+2))` -/
def P4070503996902353101.Spec : Prop :=
  ∀ n, P4070503996902353101.a n = A280014 (n + 1)

end A280014

/-! ## A280014.P6799976821547667799

`filter[A047221(n+1), A380534(#)]`
-/

namespace A280014.P6799976821547667799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380534 (f1 j).toNat = 1) n)

end

end A280014.P6799976821547667799

namespace A280014

/-- `filter[A047221(n+1), A380534(#)]` -/
def P6799976821547667799.Spec : Prop :=
  ∀ n, P6799976821547667799.a n = A280014 (n + 1)

end A280014

/-! ## A280014.P7013879134517891874

`filter[A166539(n+1), A380534(#)]`
-/

namespace A280014.P7013879134517891874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166539 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380534 (f1 j).toNat = 1) n)

end

end A280014.P7013879134517891874

namespace A280014

/-- `filter[A166539(n+1), A380534(#)]` -/
def P7013879134517891874.Spec : Prop :=
  ∀ n, P7013879134517891874.a n = A280014 (n + 1)

end A280014

/-! ## A280014.P9037622669261343045

`filter[A345019(n+1), A380534(#)]`
-/

namespace A280014.P9037622669261343045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345019 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380534 (f1 j).toNat = 1) n)

end

end A280014.P9037622669261343045

namespace A280014

/-- `filter[A345019(n+1), A380534(#)]` -/
def P9037622669261343045.Spec : Prop :=
  ∀ n, P9037622669261343045.a n = A280014 (n + 1)

end A280014

/-! ## A280014.P8826406220716798857

`filter[A235700(2*(n+1)), A380534(#)]`
-/

namespace A280014.P8826406220716798857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235700 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380534 (f1 j).toNat = 1) n)

end

end A280014.P8826406220716798857

namespace A280014

/-- `filter[A235700(2*(n+1)), A380534(#)]` -/
def P8826406220716798857.Spec : Prop :=
  ∀ n, P8826406220716798857.a n = A280014 (n + 1)

end A280014

/-! ## A280014.P5768100601123425167

`∩[A047221(n+1), A047233(n+1)]`
-/

namespace A280014.P5768100601123425167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280014.P5768100601123425167

namespace A280014

/-- `∩[A047221(n+1), A047233(n+1)]` -/
def P5768100601123425167.Spec : Prop :=
  ∀ n, (P5768100601123425167.a n : ℤ) = A280014 (n + 1)

end A280014

/-! ## A280014.P4577349548633891813

`∩[A047233(n+1), A345019(n+1)]`
-/

namespace A280014.P4577349548633891813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047233 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345019 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280014.P4577349548633891813

namespace A280014

/-- `∩[A047233(n+1), A345019(n+1)]` -/
def P4577349548633891813.Spec : Prop :=
  ∀ n, (P4577349548633891813.a n : ℤ) = A280014 (n + 1)

end A280014

/-! ## A280014.P14848473620230100114

`∩[A047221(n+1), A380535(n+1)]`
-/

namespace A280014.P14848473620230100114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280014.P14848473620230100114

namespace A280014

/-- `∩[A047221(n+1), A380535(n+1)]` -/
def P14848473620230100114.Spec : Prop :=
  ∀ n, (P14848473620230100114.a n : ℤ) = A280014 (n + 1)

end A280014

/-! ## A280014.P13371130596964277683

`∩[A345019(n+1), A380535(n+1)]`
-/

namespace A280014.P13371130596964277683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345019 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380535 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280014.P13371130596964277683

namespace A280014

/-- `∩[A345019(n+1), A380535(n+1)]` -/
def P13371130596964277683.Spec : Prop :=
  ∀ n, (P13371130596964277683.a n : ℤ) = A280014 (n + 1)

end A280014

/-!
# A280018: Numbers k such that 34*10^k - 3 is prime.

The programs for A280018, there is no canonical definition to state claims against.
-/

/-! ## A280018.P10181487774674411920

`round(sqrt(A151733(A151733(n))))`
-/

namespace A280018.P10181487774674411920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A151733 (A151733 n).toNat : ℝ))

end

end A280018.P10181487774674411920

/-! ## A280018.P7260395410997688939

`A004526(A087051(n)+A049630(n))`
-/

namespace A280018.P7260395410997688939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A087051 n + A049630 n).toNat

end

end A280018.P7260395410997688939

/-! ## A280018.P17463656294839680537

`A111660(A178063(n)+A007095(n))`
-/

namespace A280018.P17463656294839680537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111660 (A178063 n + A007095 n).toNat

end

end A280018.P17463656294839680537

/-! ## A280018.P7758603036921671514

`A357865(A056142(n))+A032766(n)`
-/

namespace A280018.P7758603036921671514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357865 (A056142 n).toNat + A032766 n

end

end A280018.P7758603036921671514

/-! ## A280018.P12162838488161363934

`A238659(n+1)+A010815(A045655(n))`
-/

namespace A280018.P12162838488161363934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238659 (n + 1) + A010815 (A045655 n).toNat

end

end A280018.P12162838488161363934

/-!
# A280020: Number of maximal triangle-free labeled graphs on n vertices.

The programs for A280020, there is no canonical definition to state claims against.
-/

/-! ## A280020.P9344804268409029481

`A080542(or(n, A053525(n)))`
-/

namespace A280020.P9344804268409029481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080542 (Int.lor (n : ℤ) (A053525 n)).toNat

end

end A280020.P9344804268409029481

/-! ## A280020.P10827287208751212726

`A028234(A095121(n)+A028245(n+1))`
-/

namespace A280020.P10827287208751212726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028234 (A095121 n + A028245 (n + 1)).toNat

end

end A280020.P10827287208751212726

/-! ## A280020.P3047920542934018338

`A255047(n)+A001281(A028245(n+1))`
-/

namespace A280020.P3047920542934018338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255047 n + A001281 (A028245 (n + 1)).toNat

end

end A280020.P3047920542934018338

/-!
# A280021: Expansion of phi_{11, 2}(x) where phi_{r, s}(x) = Sum_{n, m>0} m^r * n^s * x^{m*n}.

The programs for A280021, the canonical program `A280021.P16471366917816413619` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280021 has offset 0).

The definition of A280021 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280021.P16471366917816413619

`∑{d}[n, n²*#^9]`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280021

/-- `∑{d}[n, n²*#^9]` -/
def P16471366917816413619.Spec : Prop :=
  ∀ n, (P16471366917816413619.a n : ℤ) = A280021 n

theorem P16471366917816413619.correct : P16471366917816413619.Spec := by
  intro n
  simp only [A280021]

end A280021

/-! ## A280021.P12530556312659546133

`n^2*∑{d}[n, #^9]`
-/

namespace A280021.P12530556312659546133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (∑ d ∈ Nat.divisors (f1 n), d ^ 9)

end

end A280021.P12530556312659546133

namespace A280021

/-- `n^2*∑{d}[n, #^9]` -/
def P12530556312659546133.Spec : Prop :=
  ∀ n, (P12530556312659546133.a n : ℤ) = A280021 n

end A280021

/-! ## A280021.P16767966961597628593

`n*n*∑{d}[n, #*#²²²]`
-/

namespace A280021.P16767966961597628593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n * (∑ d ∈ Nat.divisors (f1 n), d * ((d ^ 2) ^ 2) ^ 2))

end

end A280021.P16767966961597628593

namespace A280021

/-- `n*n*∑{d}[n, #*#²²²]` -/
def P16767966961597628593.Spec : Prop :=
  ∀ n, (P16767966961597628593.a n : ℤ) = A280021 n

end A280021

/-! ## A280021.P8108726897670086010

`n*A282254(n)`
-/

namespace A280021.P8108726897670086010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A282254 n

end

end A280021.P8108726897670086010

namespace A280021

/-- `n*A282254(n)` -/
def P8108726897670086010.Spec : Prop :=
  ∀ n, P8108726897670086010.a n = A280021 n

end A280021

/-! ## A280021.P8902009771743329233

`n*n*A013957(C(2, n+2)+n)`
-/

namespace A280021.P8902009771743329233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) * A013957 (Nat.choose 2 (n + 2) + n))

end

end A280021.P8902009771743329233

namespace A280021

/-- `n*n*A013957(C(2, n+2)+n)` -/
def P8902009771743329233.Spec : Prop :=
  ∀ n, P8902009771743329233.a n = A280021 n

end A280021

/-! ## A280021.P6635809115457992183

`n*n*A013957((2*n)%(n+1)+1)`
-/

namespace A280021.P6635809115457992183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) * A013957 (2 * n % (n + 1) + 1))

end

end A280021.P6635809115457992183

namespace A280021

/-- `n*n*A013957((2*n)%(n+1)+1)` -/
def P6635809115457992183.Spec : Prop :=
  ∀ n, P6635809115457992183.a n = A280021 n

end A280021

/-! ## A280021.P1341648705594336018

`n²*A013957(A028310(n))`
-/

namespace A280021.P1341648705594336018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A013957 (A028310 n).toNat

end

end A280021.P1341648705594336018

namespace A280021

/-- `n²*A013957(A028310(n))` -/
def P1341648705594336018.Spec : Prop :=
  ∀ n, P1341648705594336018.a n = A280021 n

end A280021

/-! ## A280021.P5309473233429719223

`n²*A013957(A123108(2*n))`
-/

namespace A280021.P5309473233429719223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A013957 (A123108 (2 * n)).toNat

end

end A280021.P5309473233429719223

namespace A280021

/-- `n²*A013957(A123108(2*n))` -/
def P5309473233429719223.Spec : Prop :=
  ∀ n, P5309473233429719223.a n = A280021 n

end A280021

/-!
# A280022: Expansion of phi_{5, 4}(x) where phi_{r, s}(x) = Sum_{n, m>0} m^r * n^s * x^{m*n}.

The programs for A280022, the canonical program `A280022.P14357542867709837807` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280022 has offset 0).

The definition of A280022 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280022.P14357542867709837807

`n^4*∑{d}[n, #]`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280022

/-- `n^4*∑{d}[n, #]` -/
def P14357542867709837807.Spec : Prop :=
  ∀ n, (P14357542867709837807.a n : ℤ) = A280022 n

theorem P14357542867709837807.correct : P14357542867709837807.Spec := by
  intro n
  simp only [A280022]

end A280022

/-! ## A280022.P14546368377816374812

`∑{d}[n, n^5/#]`
-/

namespace A280022.P14546368377816374812
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n ^ 5 : ℚ) / (d : ℚ)

end

end A280022.P14546368377816374812

namespace A280022

/-- `∑{d}[n, n^5/#]` -/
def P14546368377816374812.Spec : Prop :=
  ∀ n, P14546368377816374812.a n = (A280022 n : ℚ)

end A280022

/-! ## A280022.P9368502167139210530

`∑{d}[n, #]*n²²`
-/

namespace A280022.P9368502167139210530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d) * (n ^ 2) ^ 2

end

end A280022.P9368502167139210530

namespace A280022

/-- `∑{d}[n, #]*n²²` -/
def P9368502167139210530.Spec : Prop :=
  ∀ n, (P9368502167139210530.a n : ℤ) = A280022 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9368502167139210530.correct : P9368502167139210530.Spec := by
  intro n
  simp only [A280022, Nat.add_sub_cancel, A280022.P9368502167139210530.f1, A280022.P9368502167139210530.a, A280022.P14357542867709837807.f1, A280022.P14357542867709837807.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A280022

/-! ## A280022.P18029142224351396625

`∑{d}[n, n*#]*n*n*n`
-/

namespace A280022.P18029142224351396625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), n * d) * n * n * n

end

end A280022.P18029142224351396625

namespace A280022

/-- `∑{d}[n, n*#]*n*n*n` -/
def P18029142224351396625.Spec : Prop :=
  ∀ n, (P18029142224351396625.a n : ℤ) = A280022 n

end A280022

/-! ## A280022.P819929650177333192

`n*A282211(n)`
-/

namespace A280022.P819929650177333192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A282211 n

end

end A280022.P819929650177333192

namespace A280022

/-- `n*A282211(n)` -/
def P819929650177333192.Spec : Prop :=
  ∀ n, P819929650177333192.a n = A280022 n

/-- Found by the tactic `unfold_references`. -/
theorem P819929650177333192.correct : P819929650177333192.Spec := by
  intro n
  simp only [A280022, Nat.add_sub_cancel, A280022.P819929650177333192.a, A280022.P14357542867709837807.f1, A280022.P14357542867709837807.a, A282211, A282211.P15595228018349612783.f1, A282211.P15595228018349612783.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280022

/-! ## A280022.P5572542833026938197

`n²*A282097(n)`
-/

namespace A280022.P5572542833026938197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A282097 n

end

end A280022.P5572542833026938197

namespace A280022

/-- `n²*A282097(n)` -/
def P5572542833026938197.Spec : Prop :=
  ∀ n, P5572542833026938197.a n = A280022 n

end A280022

/-! ## A280022.P4768740945293665995

`(A039653(n)+1)*n²²`
-/

namespace A280022.P4768740945293665995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A039653 n + 1) * ((n ^ 2) ^ 2 : ℤ)

end

end A280022.P4768740945293665995

namespace A280022

/-- `(A039653(n)+1)*n²²` -/
def P4768740945293665995.Spec : Prop :=
  ∀ n, P4768740945293665995.a n = A280022 n

end A280022

/-! ## A280022.P11384877861308557876

`n^4*A000203(abs(1-n)+1)`
-/

namespace A280022.P11384877861308557876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 4 : ℤ) * A000203 (|1 - (n : ℤ)| + 1).toNat

end

end A280022.P11384877861308557876

namespace A280022

/-- `n^4*A000203(abs(1-n)+1)` -/
def P11384877861308557876.Spec : Prop :=
  ∀ n, P11384877861308557876.a n = A280022 n

end A280022

/-! ## A280022.P9790548774359145537

`n²²*A245092(A004273(n))`
-/

namespace A280022.P9790548774359145537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) * A245092 (A004273 n).toNat

end

end A280022.P9790548774359145537

namespace A280022

/-- `n²²*A245092(A004273(n))` -/
def P9790548774359145537.Spec : Prop :=
  ∀ n, P9790548774359145537.a n = A280022 n

end A280022

/-! ## A280022.P13557245269900041032

`n²/A040132(n)*A282154(n)`
-/

namespace A280022.P13557245269900041032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / (A040132 n : ℚ) * (A282154 n : ℚ)

end

end A280022.P13557245269900041032

namespace A280022

/-- `n²/A040132(n)*A282154(n)` -/
def P13557245269900041032.Spec : Prop :=
  ∀ n, P13557245269900041032.a n = (A280022 n : ℚ)

end A280022

/-! ## A280022.P2772784333793432201

`n*A000203(A028310(n))*A000578(n)`
-/

namespace A280022.P2772784333793432201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000203 (A028310 n).toNat * A000578 n)

end

end A280022.P2772784333793432201

namespace A280022

/-- `n*A000203(A028310(n))*A000578(n)` -/
def P2772784333793432201.Spec : Prop :=
  ∀ n, P2772784333793432201.a n = A280022 n

end A280022

/-! ## A280022.P15361275460532406182

`n²²*A319083(A000124(n))`
-/

namespace A280022.P15361275460532406182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) * A319083 (A000124 n).toNat

end

end A280022.P15361275460532406182

namespace A280022

/-- `n²²*A319083(A000124(n))` -/
def P15361275460532406182.Spec : Prop :=
  ∀ n, P15361275460532406182.a n = A280022 n

end A280022

/-! ## A280022.P14003588291292844348

`n²²*A245093(A034856(n+1))`
-/

namespace A280022.P14003588291292844348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) * A245093 (A034856 (n + 1)).toNat

end

end A280022.P14003588291292844348

namespace A280022

/-- `n²²*A245093(A034856(n+1))` -/
def P14003588291292844348.Spec : Prop :=
  ∀ n, P14003588291292844348.a n = A280022 n

end A280022

/-! ## A280022.P4422321670643430230

`n²²*A323243(A005940(n+1))`
-/

namespace A280022.P4422321670643430230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2) ^ 2 : ℤ) * A323243 (A005940 (n + 1)).toNat

end

end A280022.P4422321670643430230

namespace A280022

/-- `n²²*A323243(A005940(n+1))` -/
def P4422321670643430230.Spec : Prop :=
  ∀ n, P4422321670643430230.a n = A280022 n

end A280022

/-!
# A280025: Expansion of phi_{7, 4}(x) where phi_{r, s}(x) = Sum_{n, m>0} m^r * n^s * x^{m*n}.

The programs for A280025, the canonical program `A280025.P14944939746828360361` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280025 has offset 0).

The definition of A280025 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280025.P14944939746828360361

`n*∑{d}[n, (n*#)^3]`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280025

/-- `n*∑{d}[n, (n*#)^3]` -/
def P14944939746828360361.Spec : Prop :=
  ∀ n, (P14944939746828360361.a n : ℤ) = A280025 n

theorem P14944939746828360361.correct : P14944939746828360361.Spec := by
  intro n
  simp only [A280025]

end A280025

/-! ## A280025.P4966994496513011006

`∑{d}[n, #*#²]*n²*n²`
-/

namespace A280025.P4966994496513011006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), d * d ^ 2) * n ^ 2 * n ^ 2

end

end A280025.P4966994496513011006

namespace A280025

/-- `∑{d}[n, #*#²]*n²*n²` -/
def P4966994496513011006.Spec : Prop :=
  ∀ n, (P4966994496513011006.a n : ℤ) = A280025 n

end A280025

/-! ## A280025.P8561474295508530597

`n*A282213(n)`
-/

namespace A280025.P8561474295508530597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A282213 n

end

end A280025.P8561474295508530597

namespace A280025

/-- `n*A282213(n)` -/
def P8561474295508530597.Spec : Prop :=
  ∀ n, P8561474295508530597.a n = A280025 n

/-- Found by the tactic `unfold_references`. -/
theorem P8561474295508530597.correct : P8561474295508530597.Spec := by
  intro n
  simp only [A280025, Nat.add_sub_cancel, A280025.P8561474295508530597.a, A280025.P14944939746828360361.f1, A280025.P14944939746828360361.a, A282213, A282213.P5575369131733367512.f1, A282213.P5575369131733367512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280025

/-! ## A280025.P3586739696430835149

`n²*A282099(n)`
-/

namespace A280025.P3586739696430835149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A282099 n

end

end A280025.P3586739696430835149

namespace A280025

/-- `n²*A282099(n)` -/
def P3586739696430835149.Spec : Prop :=
  ∀ n, P3586739696430835149.a n = A280025 n

end A280025

/-! ## A280025.P3603357880169594742

`n^3*A281372(n)`
-/

namespace A280025.P3603357880169594742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) * A281372 n

end

end A280025.P3603357880169594742

namespace A280025

/-- `n^3*A281372(n)` -/
def P3603357880169594742.Spec : Prop :=
  ∀ n, P3603357880169594742.a n = A280025 n

end A280025

/-! ## A280025.P8477780253102548195

`n*A000290(n)*A281372(n)`
-/

namespace A280025.P8477780253102548195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000290 n * A281372 n)

end

end A280025.P8477780253102548195

namespace A280025

/-- `n*A000290(n)*A281372(n)` -/
def P8477780253102548195.Spec : Prop :=
  ∀ n, P8477780253102548195.a n = A280025 n

end A280025

/-! ## A280025.P4494024555388792416

`n*A253909(n)*A281372(n)`
-/

namespace A280025.P4494024555388792416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A253909 n * A281372 n)

end

end A280025.P4494024555388792416

namespace A280025

/-- `n*A253909(n)*A281372(n)` -/
def P4494024555388792416.Spec : Prop :=
  ∀ n, P4494024555388792416.a n = A280025 n

end A280025

/-! ## A280025.P3878160835259046260

`A282099(n)/(1/A028310(n))²`
-/

namespace A280025.P3878160835259046260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282099 n : ℚ) / (1 / (A028310 n : ℚ)) ^ 2

end

end A280025.P3878160835259046260

namespace A280025

/-- `A282099(n)/(1/A028310(n))²` -/
def P3878160835259046260.Spec : Prop :=
  ∀ n, P3878160835259046260.a n = (A280025 n : ℚ)

end A280025

/-!
# A280026: Fill an infinite square array by following a spiral around the origin; in the n-th cell, enter the number of earlier cells that can be seen from that cell.

The programs for A280026, the canonical program `A280026.P12511479644503027020` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280026 has offset 0).

The definition of A280026 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280026.P1433408724878308955

`2*n-eq[0, T(n-2,k-1)+T(n-1,k)]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=-1`
-/

namespace A280026.P1433408724878308955
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, -1] fun n f2 =>
  SequenceMachineLib.triUp2Left f2 n + SequenceMachineLib.triUp f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A280026.P1433408724878308955

namespace A280026

/-- `2*n-eq[0, T(n-2,k-1)+T(n-1,k)]` -/
def P1433408724878308955.Spec : Prop :=
  ∀ n, P1433408724878308955.a n = A280026 n

end A280026

/-! ## A280026.P15965295828236974961

`n%floor(sqrt(1+n))+ceil(2*sqrt(n+1))-2`
-/

namespace A280026.P15965295828236974961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % Nat.sqrt (1 + n) : ℕ) : ℤ) + (⌈2 * Real.sqrt (n + 1 : ℝ)⌉ - 2)

end

end A280026.P15965295828236974961

namespace A280026

/-- `n%floor(sqrt(1+n))+ceil(2*sqrt(n+1))-2` -/
def P15965295828236974961.Spec : Prop :=
  ∀ n, P15965295828236974961.a n = A280026 n

/-- Found by the tactic `unfold_references`. -/
theorem P15965295828236974961.correct : P15965295828236974961.Spec := by
  intro n
  simp only [A280026, Nat.add_sub_cancel, A280026.P15965295828236974961.a, A280026.P12511479644503027020.a, A055086, A055086.P18168198331367643999.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A280026

/-! ## A280026.P12511479644503027020

`A055086(n)+n%floor(sqrt(n+1))`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A280026

/-- `A055086(n)+n%floor(sqrt(n+1))` -/
def P12511479644503027020.Spec : Prop :=
  ∀ n, P12511479644503027020.a n = A280026 n

theorem P12511479644503027020.correct : P12511479644503027020.Spec := by
  intro n
  simp only [A280026]

end A280026

/-! ## A280026.P3343778262968190083

`A055087(n)+A055086(n)`
-/

namespace A280026.P3343778262968190083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055087 n + A055086 n

end

end A280026.P3343778262968190083

namespace A280026

/-- `A055087(n)+A055086(n)` -/
def P3343778262968190083.Spec : Prop :=
  ∀ n, P3343778262968190083.a n = A280026 n

/-- Found by the tactic `unfold_references`. -/
theorem P3343778262968190083.correct : P3343778262968190083.Spec := by
  intro n
  simp only [A280026, Nat.add_sub_cancel, A280026.P3343778262968190083.a, A280026.P12511479644503027020.a, A055086, A055086.P18168198331367643999.a, A055087, A055087.P7292023998189211287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A280026

/-! ## A280026.P9024459023769130903

`A322832(n)+A259361(n)`
-/

namespace A280026.P9024459023769130903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322832 n + A259361 n

end

end A280026.P9024459023769130903

namespace A280026

/-- `A322832(n)+A259361(n)` -/
def P9024459023769130903.Spec : Prop :=
  ∀ n, P9024459023769130903.a n = A280026 n

end A280026

/-! ## A280026.P7991393943785865684

`n-A206224(A206224(n))`
-/

namespace A280026.P7991393943785865684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A206224 (A206224 n).toNat

end

end A280026.P7991393943785865684

namespace A280026

/-- `n-A206224(A206224(n))` -/
def P7991393943785865684.Spec : Prop :=
  ∀ n, P7991393943785865684.a n = A280026 n

end A280026

/-! ## A280026.P312936466209037025

`A000267(n)+A055087(n)-1`
-/

namespace A280026.P312936466209037025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 n + (A055087 n - 1)

end

end A280026.P312936466209037025

namespace A280026

/-- `A000267(n)+A055087(n)-1` -/
def P312936466209037025.Spec : Prop :=
  ∀ n, P312936466209037025.a n = A280026 n

end A280026

/-! ## A280026.P4640199973142922937

`A122197(n+1)+A000267(n)-2`
-/

namespace A280026.P4640199973142922937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122197 (n + 1) + (A000267 n - 2)

end

end A280026.P4640199973142922937

namespace A280026

/-- `A122197(n+1)+A000267(n)-2` -/
def P4640199973142922937.Spec : Prop :=
  ∀ n, P4640199973142922937.a n = A280026 n

end A280026

/-! ## A280026.P4004455701657784322

`n-A002620(A004526(A265359(n)))`
-/

namespace A280026.P4004455701657784322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A002620 (A004526 (A265359 n).toNat).toNat

end

end A280026.P4004455701657784322

namespace A280026

/-- `n-A002620(A004526(A265359(n)))` -/
def P4004455701657784322.Spec : Prop :=
  ∀ n, P4004455701657784322.a n = A280026 n

end A280026

/-! ## A280026.P8303070117773307399

`A055086(n)+n-A002620(A000267(n))`
-/

namespace A280026.P8303070117773307399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 n + ((n : ℤ) - A002620 (A000267 n).toNat)

end

end A280026.P8303070117773307399

namespace A280026

/-- `A055086(n)+n-A002620(A000267(n))` -/
def P8303070117773307399.Spec : Prop :=
  ∀ n, P8303070117773307399.a n = A280026 n

end A280026

/-! ## A280026.P13752062743371462921

`A055087(n)+n-A028391(A028391(n))`
-/

namespace A280026.P13752062743371462921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055087 n + ((n : ℤ) - A028391 (A028391 n).toNat)

end

end A280026.P13752062743371462921

namespace A280026

/-- `A055087(n)+n-A028391(A028391(n))` -/
def P13752062743371462921.Spec : Prop :=
  ∀ n, P13752062743371462921.a n = A280026 n

end A280026

/-! ## A280026.P17427600003928254347

`A082375(n-A055087(n))+A055087(n)`
-/

namespace A280026.P17427600003928254347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082375 ((n : ℤ) - A055087 n).toNat + A055087 n

end

end A280026.P17427600003928254347

namespace A280026

/-- `A082375(n-A055087(n))+A055087(n)` -/
def P17427600003928254347.Spec : Prop :=
  ∀ n, P17427600003928254347.a n = A280026 n

end A280026

/-! ## A280026.P1359819026394216857

`A322832(n)+A000196(n-A000196(n))`
-/

namespace A280026.P1359819026394216857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322832 n + A000196 ((n : ℤ) - A000196 n).toNat

end

end A280026.P1359819026394216857

namespace A280026

/-- `A322832(n)+A000196(n-A000196(n))` -/
def P1359819026394216857.Spec : Prop :=
  ∀ n, P1359819026394216857.a n = A280026 n

end A280026

/-! ## A280026.P5302773931483467473

`A322832(n-A322832(n))+A322832(n)`
-/

namespace A280026.P5302773931483467473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322832 ((n : ℤ) - A322832 n).toNat + A322832 n

end

end A280026.P5302773931483467473

namespace A280026

/-- `A322832(n-A322832(n))+A322832(n)` -/
def P5302773931483467473.Spec : Prop :=
  ∀ n, P5302773931483467473.a n = A280026 n

end A280026

/-! ## A280026.P14985634000737327566

`n-A028391(A028391(n-A055087(n)))`
-/

namespace A280026.P14985634000737327566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A028391 (A028391 ((n : ℤ) - A055087 n).toNat).toNat

end

end A280026.P14985634000737327566

namespace A280026

/-- `n-A028391(A028391(n-A055087(n)))` -/
def P14985634000737327566.Spec : Prop :=
  ∀ n, P14985634000737327566.a n = A280026 n

end A280026

/-! ## A280026.P2844586218483787341

`(A001000(n+2)*n)%(n+1)`
-/

namespace A280026.P2844586218483787341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001000 (n + 2) * (n : ℤ)) (n + 1 : ℤ)

end

end A280026.P2844586218483787341

namespace A280026

/-- `(A001000(n+2)*n)%(n+1)` -/
def P2844586218483787341.Spec : Prop :=
  ∀ n, P2844586218483787341.a n = A280026 n

end A280026

/-! ## A280026.P1966880814523680776

`abs(comp[lt[A114114(n), 1]+1]-n-n)`
-/

namespace A280026.P1966880814523680776
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114114 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) - (n : ℤ)|

end

end A280026.P1966880814523680776

namespace A280026

/-- `abs(comp[lt[A114114(n), 1]+1]-n-n)` -/
def P1966880814523680776.Spec : Prop :=
  ∀ n, P1966880814523680776.a n = A280026 n

end A280026

/-! ## A280026.P9940653378727043497

`A051162(lt[A008482(n), 1])`
-/

namespace A280026.P9940653378727043497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008482 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A280026.P9940653378727043497

namespace A280026

/-- `A051162(lt[A008482(n), 1])` -/
def P9940653378727043497.Spec : Prop :=
  ∀ n, P9940653378727043497.a n = A280026 n

end A280026

/-! ## A280026.P2507962968280171113

`A003056(A091018(n))+2*A055087(n)`
-/

namespace A280026.P2507962968280171113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A091018 n).toNat + 2 * A055087 n

end

end A280026.P2507962968280171113

namespace A280026

/-- `A003056(A091018(n))+2*A055087(n)` -/
def P2507962968280171113.Spec : Prop :=
  ∀ n, P2507962968280171113.a n = A280026 n

end A280026

/-! ## A280026.P14047515792418120359

`A051162(lt[A007318(n), A007318(n+1)])-2`
-/

namespace A280026.P14047515792418120359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n) - 2

end

end A280026.P14047515792418120359

namespace A280026

/-- `A051162(lt[A007318(n), A007318(n+1)])-2` -/
def P14047515792418120359.Spec : Prop :=
  ∀ n, P14047515792418120359.a n = A280026 n

end A280026

/-!
# A280027: Fill an infinite square array by following a spiral around the origin; in the central cell enter a(0)=1; thereafter, in the n-th cell, enter the sum of the entries of those earlier cells that can be seen from that cell.

The programs for A280027, there is no canonical definition to state claims against.
-/

/-! ## A280027.P1001968795862966331

`A261104(A176361(n)+A000044(n))`
-/

namespace A280027.P1001968795862966331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (A176361 n + A000044 n).toNat

end

end A280027.P1001968795862966331

/-! ## A280027.P9812045125174762665

`A111654(A104522(n))`
-/

namespace A280027.P9812045125174762665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111654 (A104522 n).toNat

end

end A280027.P9812045125174762665

/-! ## A280027.P6640798999448920243

`A180447(A063727(n))`
-/

namespace A280027.P6640798999448920243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180447 (A063727 n).toNat

end

end A280027.P6640798999448920243

/-! ## A280027.P12443803366889474940

`A089646(A167270(n))`
-/

namespace A280027.P12443803366889474940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089646 (A167270 n).toNat

end

end A280027.P12443803366889474940

/-! ## A280027.P7154396570049508302

`A168255(A099235(n))`
-/

namespace A280027.P7154396570049508302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168255 (A099235 n).toNat

end

end A280027.P7154396570049508302

/-!
# A280028: a(1)=1; thereafter, if n even, a(n) = a(n-1)-st prime, and if n odd, a(n) = a(n-1)-st nonprime.

The programs for A280028, there is no canonical definition to state claims against.
-/

/-! ## A280028.P1093479048400171374

`A237739(A000975(n))`
-/

namespace A280028.P1093479048400171374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237739 (A000975 n).toNat

end

end A280028.P1093479048400171374

/-! ## A280028.P6561373241132896790

`A097457(a(n-1))` with `a(0)=1`
-/

namespace A280028.P6561373241132896790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097457 (a (n - 1)).toNat

end

end A280028.P6561373241132896790

/-!
# A280029: a(1)=3; thereafter, if n odd, a(n) = a(n-1)-st prime, and if n even, a(n) = a(n-1)-st nonprime.

The programs for A280029, there is no canonical definition to state claims against.
-/

/-! ## A280029.P16414065706398427210

`A237739(A081254(n+2))`
-/

namespace A280029.P16414065706398427210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237739 (A081254 (n + 2)).toNat

end

end A280029.P16414065706398427210

/-!
# A280030: a(1)=5; thereafter, if n odd, a(n) = a(n-1)-st prime, and if n even, a(n) = a(n-1)-st nonprime.

The programs for A280030, there is no canonical definition to state claims against.
-/

/-! ## A280030.P2139967880834741360

`A237739(eq[3, A227184(n)])`
-/

namespace A280030.P2139967880834741360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227184 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237739 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A280030.P2139967880834741360

/-!
# A280032: Composite numbers n such that the number of digits in n equals the total number of digits in the prime power factorization of n.

The programs for A280032, there is no canonical definition to state claims against.
-/

/-! ## A280032.P10886934651702271671

`filter[A046758(1+n), A066247(#)]`
-/

namespace A280032.P10886934651702271671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046758 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A280032.P10886934651702271671

/-! ## A280032.P12745142248761171172

`filter[A046758(2+n), A005171(#)]`
-/

namespace A280032.P12745142248761171172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046758 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A280032.P12745142248761171172

/-! ## A280032.P6378674313497046113

`∩[A002808(n+1), A046758(n+1)]`
-/

namespace A280032.P6378674313497046113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046758 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280032.P6378674313497046113

/-! ## A280032.P991028337933033231

`∩[A018252(n+1), A046758(n+3)]`
-/

namespace A280032.P991028337933033231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046758 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280032.P991028337933033231

/-! ## A280032.P12934928776208428024

`∩[record[A112975(n+1)], A046758(n+4)]`
-/

namespace A280032.P12934928776208428024
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112975 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046758 (n + 4)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A280032.P12934928776208428024

/-!
# A280033: Irregular triangle read by rows: numbers (2n-1)!*F(n,m) related to Fekete polynomials.

The programs for A280033, there is no canonical definition to state claims against.
-/

/-! ## A280033.P5789429530826217349

`A268481(A337409(n+1)+A324347(n))`
-/

namespace A280033.P5789429530826217349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268481 (A337409 (n + 1) + A324347 n).toNat

end

end A280033.P5789429530826217349

/-! ## A280033.P12772788937227669848

`A268481(A324347(n)^A263144(n))`
-/

namespace A280033.P12772788937227669848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268481 (SequenceMachineLib.roundAway ((A324347 n : ℚ) ^ (A263144 n : ℤ))).toNat

end

end A280033.P12772788937227669848

/-!
# A280035: Denominators of fractions converging to limiting value of Fekete polynomials.

The programs for A280035, there is no canonical definition to state claims against.
-/

/-! ## A280035.P7992221551186587677

`A266913(2*a(floor(n/2))-(-1)^n)` with `a(0)=1`
-/

namespace A280035.P7992221551186587677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A266913 (2 * a ⌊(n : ℚ) / 2⌋.toNat - (-1) ^ n).toNat

end

end A280035.P7992221551186587677

/-! ## A280035.P2969239142146971636

`record[A248592(A339491(n+1))]`
-/

namespace A280035.P2969239142146971636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248592 (A339491 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280035.P2969239142146971636

/-!
# A280037: Denominators of fractions converging to limiting value of Galois polynomials.

The programs for A280037, there is no canonical definition to state claims against.
-/

/-! ## A280037.P7185517131631331602

`A023675(A208715(n+1))`
-/

namespace A280037.P7185517131631331602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023675 (A208715 (n + 1)).toNat

end

end A280037.P7185517131631331602

/-!
# A280039: Denominators of fractions converging to limiting value of shifted Fekete polynomials.

The programs for A280039, there is no canonical definition to state claims against.
-/

/-! ## A280039.P976756091716898997

`A126342(A014105(n))/A070667(n+1)`
-/

namespace A280039.P976756091716898997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126342 (A014105 n).toNat : ℚ) / (A070667 (n + 1) : ℚ)

end

end A280039.P976756091716898997

/-!
# A280041: Solutions to the congruence 1^n+2^n+...+n^n == 19 (mod n).

The programs for A280041, there is no canonical definition to state claims against.
-/

/-! ## A280041.P15648833517085472083

`A018343(2*(n+1))/2`
-/

namespace A280041.P15648833517085472083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A018343 (2 * (n + 1)) : ℚ) / 2

end

end A280041.P15648833517085472083

/-! ## A280041.P16636916547279938601

`A325393(A301180(n))`
-/

namespace A280041.P16636916547279938601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325393 (A301180 n).toNat

end

end A280041.P16636916547279938601

/-!
# A280042: a(1) = 1, a(n+1) is the numerator of n-th partial fraction of the continued fraction [1; 10, 100, 1000, ..., 10^n].

The programs for A280042, the canonical program `A280042.P15825611832940832822` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280042 has offset 1).

The definition of A280042 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280042.P15825611832940832822

`10^n*a(n-1)+a(n-2)` with `a(0)=1, a(1)=11`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280042

/-- `10^n*a(n-1)+a(n-2)` -/
def P15825611832940832822.Spec : Prop :=
  ∀ n, (P15825611832940832822.a n : ℤ) = A280042 (n + 1)

theorem P15825611832940832822.correct : P15825611832940832822.Spec := by
  intro n
  simp only [A280042, Nat.add_sub_cancel]

end A280042

/-!
# A280046: Image of A053838 under the morphism 0 -> 0000, 1 -> 0100, 2 -> 0110.

The programs for A280046, the canonical program `A280046.P8165045859776700570` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280046 has offset 0).

The definition of A280046 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280046.P8165045859776700570

`and(A003188(n), A057215(A004526(3*(n+1))))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A280046

/-- `and(A003188(n), A057215(A004526(3*(n+1))))` -/
def P8165045859776700570.Spec : Prop :=
  ∀ n, P8165045859776700570.a n = A280046 n

theorem P8165045859776700570.correct : P8165045859776700570.Spec := by
  intro n
  simp only [A280046]

end A280046

/-! ## A280046.P14677589028768358962

`and(A037800(n), A326849(A227310(n+1)))`
-/

namespace A280046.P14677589028768358962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A037800 n) (A326849 (A227310 (n + 1)).toNat)

end

end A280046.P14677589028768358962

namespace A280046

/-- `and(A037800(n), A326849(A227310(n+1)))` -/
def P14677589028768358962.Spec : Prop :=
  ∀ n, P14677589028768358962.a n = A280046 n

end A280046

/-! ## A280046.P10589633566495570622

`A352521(A033950(n+1))%A341765(3*n+5)`
-/

namespace A280046.P10589633566495570622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A352521 (A033950 (n + 1)).toNat) (A341765 (3 * n + 5))

end

end A280046.P10589633566495570622

namespace A280046

/-- `A352521(A033950(n+1))%A341765(3*n+5)` -/
def P10589633566495570622.Spec : Prop :=
  ∀ n, P10589633566495570622.a n = A280046 n

end A280046

/-! ## A280046.P2362990992258033632

`A124762(A345992(n+1)+A124778(n))`
-/

namespace A280046.P2362990992258033632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124762 (A345992 (n + 1) + A124778 n).toNat

end

end A280046.P2362990992258033632

namespace A280046

/-- `A124762(A345992(n+1)+A124778(n))` -/
def P2362990992258033632.Spec : Prop :=
  ∀ n, P2362990992258033632.a n = A280046 n

end A280046

/-! ## A280046.P1161498647809003295

`A124752(A124778(n)*A345942(n+1))`
-/

namespace A280046.P1161498647809003295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124752 (A124778 n * A345942 (n + 1)).toNat

end

end A280046.P1161498647809003295

namespace A280046

/-- `A124752(A124778(n)*A345942(n+1))` -/
def P1161498647809003295.Spec : Prop :=
  ∀ n, P1161498647809003295.a n = A280046 n

end A280046

/-!
# A280048: The Tower of Hanoi word, with a,b,c,a-bar,b-bar,c-bar encoded as 1,2,3,-1,-2,-3 respectively.

The programs for A280048, the canonical program `A280048.P14757921311873397482` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280048 has offset 0).

The definition of A280048 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280048.P14757921311873397482

`A130784(n)*A309873(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A280048

/-- `A130784(n)*A309873(n+1)` -/
def P14757921311873397482.Spec : Prop :=
  ∀ n, P14757921311873397482.a n = A280048 n

theorem P14757921311873397482.correct : P14757921311873397482.Spec := by
  intro n
  simp only [A280048]

end A280048

/-! ## A280048.P3549635924743181718

`(2-A049347(n))*A309873(n+1)`
-/

namespace A280048.P3549635924743181718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A049347 n) * A309873 (n + 1)

end

end A280048.P3549635924743181718

namespace A280048

/-- `(2-A049347(n))*A309873(n+1)` -/
def P3549635924743181718.Spec : Prop :=
  ∀ n, P3549635924743181718.a n = A280048 n

end A280048

/-! ## A280048.P1770846024544417372

`(2-A049347(n))*A049347(A135481(n))`
-/

namespace A280048.P1770846024544417372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A049347 n) * A049347 (A135481 n).toNat

end

end A280048.P1770846024544417372

namespace A280048

/-- `(2-A049347(n))*A049347(A135481(n))` -/
def P1770846024544417372.Spec : Prop :=
  ∀ n, P1770846024544417372.a n = A280048 n

end A280048

/-! ## A280048.P14151511101974057342

`A099636(A099636(a(n-1)²+1)+1)*A309873(n+1)` with `a(0)=1`
-/

namespace A280048.P14151511101974057342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A099636 (A099636 (a (n - 1) ^ 2 + 1).toNat + 1).toNat * A309873 (n + 1)

end

end A280048.P14151511101974057342

namespace A280048

/-- `A099636(A099636(a(n-1)²+1)+1)*A309873(n+1)` -/
def P14151511101974057342.Spec : Prop :=
  ∀ n, P14151511101974057342.a n = A280048 n

end A280048

/-! ## A280048.P14260364567008926261

`Δ[A047234(n+1)]*A309873(n+1)`
-/

namespace A280048.P14260364567008926261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047234 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A309873 (n + 1)

end

end A280048.P14260364567008926261

namespace A280048

/-- `Δ[A047234(n+1)]*A309873(n+1)` -/
def P14260364567008926261.Spec : Prop :=
  ∀ n, P14260364567008926261.a n = A280048 n

end A280048

/-! ## A280048.P5503039281588487187

`Δ[A047268(n+1)]*A309873(n+1)`
-/

namespace A280048.P5503039281588487187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047268 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A309873 (n + 1)

end

end A280048.P5503039281588487187

namespace A280048

/-- `Δ[A047268(n+1)]*A309873(n+1)` -/
def P5503039281588487187.Spec : Prop :=
  ∀ n, P5503039281588487187.a n = A280048 n

end A280048

/-! ## A280048.P10351616986521303560

`A010882(2*n)*A309873(n+1)`
-/

namespace A280048.P10351616986521303560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010882 (2 * n) * A309873 (n + 1)

end

end A280048.P10351616986521303560

namespace A280048

/-- `A010882(2*n)*A309873(n+1)` -/
def P10351616986521303560.Spec : Prop :=
  ∀ n, P10351616986521303560.a n = A280048 n

end A280048

/-! ## A280048.P3826870845415906590

`A100833(2*n+1)*A309873(n+1)`
-/

namespace A280048.P3826870845415906590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100833 (2 * n + 1) * A309873 (n + 1)

end

end A280048.P3826870845415906590

namespace A280048

/-- `A100833(2*n+1)*A309873(n+1)` -/
def P3826870845415906590.Spec : Prop :=
  ∀ n, P3826870845415906590.a n = A280048 n

end A280048

/-! ## A280048.P6570405772120993827

`A106400(2*n+1)*A106400(n+1)*A010882(2*n)`
-/

namespace A280048.P6570405772120993827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (2 * n + 1) * A106400 (n + 1) * A010882 (2 * n)

end

end A280048.P6570405772120993827

namespace A280048

/-- `A106400(2*n+1)*A106400(n+1)*A010882(2*n)` -/
def P6570405772120993827.Spec : Prop :=
  ∀ n, P6570405772120993827.a n = A280048 n

end A280048

/-! ## A280048.P11321805138233074444

`A089045(A038712(n+1))*A130784(n)`
-/

namespace A280048.P11321805138233074444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089045 (A038712 (n + 1)).toNat * A130784 n

end

end A280048.P11321805138233074444

namespace A280048

/-- `A089045(A038712(n+1))*A130784(n)` -/
def P11321805138233074444.Spec : Prop :=
  ∀ n, P11321805138233074444.a n = A280048 n

end A280048

/-! ## A280048.P16588818674835539903

`A130784(n)/A309873(A250246(n+1))`
-/

namespace A280048.P16588818674835539903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130784 n : ℚ) / (A309873 (A250246 (n + 1)).toNat : ℚ)

end

end A280048.P16588818674835539903

namespace A280048

/-- `A130784(n)/A309873(A250246(n+1))` -/
def P16588818674835539903.Spec : Prop :=
  ∀ n, P16588818674835539903.a n = (A280048 n : ℚ)

end A280048

/-!
# A280049: Canonical representation of n as a sum of distinct Jacobsthal numbers J(n) (A001045) (see Comments for details); also binary numbers that end in an even number of zeros.

The programs for A280049, the canonical program `A280049.P1262711397762833047` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280049 has offset 1).

The definition of A280049 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003159, A007088, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A280049.P1262711397762833047

`A007088(A003159(n+1))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A280049

/-- `A007088(A003159(n+1))` -/
def P1262711397762833047.Spec : Prop :=
  ∀ n, P1262711397762833047.a n = A280049 (n + 1)

theorem P1262711397762833047.correct : P1262711397762833047.Spec := by
  intro n
  simp only [A280049, Nat.add_sub_cancel]

end A280049

/-! ## A280049.P8606294975565157680

`A007088(eq[1, and(n, -n)%3])`
-/

namespace A280049.P8606294975565157680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land (n : ℤ) (-(n : ℤ))) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A280049.P8606294975565157680

namespace A280049

/-- `A007088(eq[1, and(n, -n)%3])` -/
def P8606294975565157680.Spec : Prop :=
  ∀ n, P8606294975565157680.a n = A280049 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8606294975565157680.correct : P8606294975565157680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280049] [A280049.P8606294975565157680.f1, A280049.P8606294975565157680.f2, A280049.P8606294975565157680.a, A280049.P1262711397762833047.a] [A003159, A003159.P11089210282787626786.f1, A003159.P11089210282787626786.f2, A003159.P11089210282787626786.a, A007088, A007088.P12432121332583687413.a, A097256, A097256.P15554420871632320681.a]

end A280049

/-! ## A280049.P9660804113204113389

`A265747(A003156(n+1))`
-/

namespace A280049.P9660804113204113389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265747 (A003156 (n + 1)).toNat

end

end A280049.P9660804113204113389

namespace A280049

/-- `A265747(A003156(n+1))` -/
def P9660804113204113389.Spec : Prop :=
  ∀ n, P9660804113204113389.a n = A280049 (n + 1)

end A280049

/-! ## A280049.P4379130588634962511

`A185544(A036554(n+1))`
-/

namespace A280049.P4379130588634962511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (A036554 (n + 1)).toNat

end

end A280049.P4379130588634962511

namespace A280049

/-- `A185544(A036554(n+1))` -/
def P4379130588634962511.Spec : Prop :=
  ∀ n, P4379130588634962511.a n = A280049 (n + 1)

end A280049

/-! ## A280049.P3655521702465785501

`filter[A007088(n+1), A035263(#)]`
-/

namespace A280049.P3655521702465785501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A035263 (f1 j).toNat = 1) n)

end

end A280049.P3655521702465785501

namespace A280049

/-- `filter[A007088(n+1), A035263(#)]` -/
def P3655521702465785501.Spec : Prop :=
  ∀ n, P3655521702465785501.a n = A280049 (n + 1)

end A280049

/-!
# A280050: a(n) = Sum_{k=2..n} k/lpf(k), where lpf(k) is the least prime dividing k (A020639).

The programs for A280050, the canonical program `A280050.P12248322162063129301` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280050 has offset 1).

The definition of A280050 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280050.P18033297668288104833

`∑[col(A285729(1+n))]`
-/

namespace A280050.P18033297668288104833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A285729 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280050.P18033297668288104833

namespace A280050

/-- `∑[col(A285729(1+n))]` -/
def P18033297668288104833.Spec : Prop :=
  ∀ n, (P18033297668288104833.a n : ℤ) = A280050 (n + 1)

end A280050

/-! ## A280050.P12248322162063129301

`∑[A032742(1+n)]-1`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A280050

/-- `∑[A032742(1+n)]-1` -/
def P12248322162063129301.Spec : Prop :=
  ∀ n, P12248322162063129301.a n = A280050 (n + 1)

theorem P12248322162063129301.correct : P12248322162063129301.Spec := by
  intro n
  simp only [A280050, Nat.add_sub_cancel]

end A280050

/-! ## A280050.P8109206720991239018

`∑[floor(A286473(1+n)/4)]`
-/

namespace A280050.P8109206720991239018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A286473 (1 + n) : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280050.P8109206720991239018

namespace A280050

/-- `∑[floor(A286473(1+n)/4)]` -/
def P8109206720991239018.Spec : Prop :=
  ∀ n, P8109206720991239018.a n = A280050 (n + 1)

end A280050

/-! ## A280050.P1895000612911892365

`∑[ceil(n/A020639(n+1))]`
-/

namespace A280050.P1895000612911892365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / (A020639 (n + 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280050.P1895000612911892365

namespace A280050

/-- `∑[ceil(n/A020639(n+1))]` -/
def P1895000612911892365.Spec : Prop :=
  ∀ n, P1895000612911892365.a n = A280050 (n + 1)

end A280050

/-! ## A280050.P147996618133181231

`∑[A054576(2*(n+1))]-1`
-/

namespace A280050.P147996618133181231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054576 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A280050.P147996618133181231

namespace A280050

/-- `∑[A054576(2*(n+1))]-1` -/
def P147996618133181231.Spec : Prop :=
  ∀ n, P147996618133181231.a n = A280050 (n + 1)

end A280050

/-! ## A280050.P16718234728576342289

`∑[A080211(n+1)%(n+1)]`
-/

namespace A280050.P16718234728576342289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080211 (n + 1)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280050.P16718234728576342289

namespace A280050

/-- `∑[A080211(n+1)%(n+1)]` -/
def P16718234728576342289.Spec : Prop :=
  ∀ n, P16718234728576342289.a n = A280050 (n + 1)

end A280050

/-! ## A280050.P8254141355059470303

`fp[A387698(n+1)]`
-/

namespace A280050.P8254141355059470303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387698 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A280050.P8254141355059470303

namespace A280050

/-- `fp[A387698(n+1)]` -/
def P8254141355059470303.Spec : Prop :=
  ∀ n, (P8254141355059470303.a n : ℤ) = A280050 (n + 1)

end A280050

/-! ## A280050.P17587520598792644470

`∑[A220096((n+1)²)/(n+1)]`
-/

namespace A280050.P17587520598792644470
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220096 ((n + 1) ^ 2) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280050.P17587520598792644470

namespace A280050

/-- `∑[A220096((n+1)²)/(n+1)]` -/
def P17587520598792644470.Spec : Prop :=
  ∀ n, P17587520598792644470.a n = (A280050 (n + 1) : ℚ)

end A280050

/-!
# A280052: Let c_n(k) be the sequence defined in A278743; here we give the associated values of b.

The programs for A280052, there is no canonical definition to state claims against.
-/

/-! ## A280052.P2570126892204382169

`A333749(A312526(n)^A080934(n))`
-/

namespace A280052.P2570126892204382169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333749 (SequenceMachineLib.roundAway ((A312526 n : ℚ) ^ (A080934 n : ℤ))).toNat

end

end A280052.P2570126892204382169

/-! ## A280052.P8395934627429467151

`A275117(A143397(n+1))`
-/

namespace A280052.P8395934627429467151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275117 (A143397 (n + 1)).toNat

end

end A280052.P8395934627429467151

/-! ## A280052.P10527272593824533528

`A322169(18*A322222(n))`
-/

namespace A280052.P10527272593824533528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322169 (18 * A322222 n).toNat

end

end A280052.P10527272593824533528

/-! ## A280052.P6951611822639539796

`A274917(xor(A008292(n+1), A026836(n+1)))`
-/

namespace A280052.P6951611822639539796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274917 (Int.xor (A008292 (n + 1)) (A026836 (n + 1))).toNat

end

end A280052.P6951611822639539796

/-! ## A280052.P951435865355015325

`A000005(gcd(A027749(n+1), A272154(n)))`
-/

namespace A280052.P951435865355015325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.gcd (A027749 (n + 1)) (A272154 n))

end

end A280052.P951435865355015325

/-!
# A280053: "Nachos" sequence based on squares.

The programs for A280053, there is no canonical definition to state claims against.
-/

/-! ## A280053.P14025152430420839418

`A338493(n+1)+A210717(A059328(A210717(n)))`
-/

namespace A280053.P14025152430420839418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338493 (n + 1) + A210717 (A059328 (A210717 n).toNat).toNat

end

end A280053.P14025152430420839418

/-! ## A280053.P6076950059993927455

`A338493(A090110(n+1))`
-/

namespace A280053.P6076950059993927455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338493 (A090110 (n + 1)).toNat

end

end A280053.P6076950059993927455

/-! ## A280053.P7533669993203972667

`A338493(n+1)-A010815((3*(n+1))²)`
-/

namespace A280053.P7533669993203972667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338493 (n + 1) - A010815 ((3 * (n + 1)) ^ 2)

end

end A280053.P7533669993203972667

/-!
# A280055: Nachos sequence based on 1 plus primes (A008578).

The programs for A280055, there is no canonical definition to state claims against.
-/

/-! ## A280055.P1159665002953649993

`A333226(A018894(A037125(n+1)))`
-/

namespace A280055.P1159665002953649993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333226 (A018894 (A037125 (n + 1)).toNat).toNat

end

end A280055.P1159665002953649993

/-! ## A280055.P8891097973344230625

`∑{e}[A139247(n+1), A037125(#)]`
-/

namespace A280055.P8891097973344230625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139247 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A037125 (Nat.factorization (f1 n).natAbs p)

end

end A280055.P8891097973344230625

/-! ## A280055.P4802867545816892593

`∑{e}[A139247(n+1), A001222(A139247(#))]`
-/

namespace A280055.P4802867545816892593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139247 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001222 (A139247 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A280055.P4802867545816892593

/-! ## A280055.P407602676244494429

`A001221(A053304(A037125(n+1))*A240107(n+1))`
-/

namespace A280055.P407602676244494429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A053304 (A037125 (n + 1)).toNat * A240107 (n + 1)).toNat

end

end A280055.P407602676244494429

/-! ## A280055.P6659714734936961886

`A064569(A138882(n+1))`
-/

namespace A280055.P6659714734936961886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064569 (A138882 (n + 1)).toNat

end

end A280055.P6659714734936961886

/-!
# A280056: Number of 2 X 2 matrices with entries in {0,1,...,n} and even trace with no entries repeated.

The programs for A280056, the canonical program `A280056.P1496369730994719249` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280056 has offset 0).

The definition of A280056 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280056.P1496369730994719249

`ogf((8x^3+32x^4+32x^5+24x^6)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280056

/-- `ogf((8x^3+32x^4+32x^5+24x^6)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))` -/
def P1496369730994719249.Spec : Prop :=
  ∀ n, P1496369730994719249.a n = A280056 n

theorem P1496369730994719249.correct : P1496369730994719249.Spec := by
  intro n
  simp only [A280056]

end A280056

/-! ## A280056.P8334208161821929315

`((-1)^n+2*n²-1)*(n-1)*(n-2)/4`
-/

namespace A280056.P8334208161821929315
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((-1) ^ n + (2 * n ^ 2 : ℤ) - 1) * ((n : ℤ) - 1) * ((n : ℤ) - 2) : ℚ) / 4

end

end A280056.P8334208161821929315

namespace A280056

/-- `((-1)^n+2*n²-1)*(n-1)*(n-2)/4` -/
def P8334208161821929315.Spec : Prop :=
  ∀ n, P8334208161821929315.a n = (A280056 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8334208161821929315.correct : P8334208161821929315.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A280056, Nat.add_sub_cancel, A280056.P8334208161821929315.a, A280056.P1496369730994719249.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A280056

/-! ## A280056.P692613905023469307

`-(4*(1-n)*A111384(n))`
-/

namespace A280056.P692613905023469307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(4 * (1 - (n : ℤ)) * A111384 n)

end

end A280056.P692613905023469307

namespace A280056

/-- `-(4*(1-n)*A111384(n))` -/
def P692613905023469307.Spec : Prop :=
  ∀ n, P692613905023469307.a n = A280056 n

end A280056

/-! ## A280056.P100638358404729588

`(n-1)*(n-2)*A007590(n)`
-/

namespace A280056.P100638358404729588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((n : ℤ) - 2) * A007590 n

end

end A280056.P100638358404729588

namespace A280056

/-- `(n-1)*(n-2)*A007590(n)` -/
def P100638358404729588.Spec : Prop :=
  ∀ n, P100638358404729588.a n = A280056 n

end A280056

/-! ## A280056.P17391642348272133438

`2*(n-1)*A002620(n)*(n-2)`
-/

namespace A280056.P17391642348272133438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((n : ℤ) - 1) * A002620 n * ((n : ℤ) - 2))

end

end A280056.P17391642348272133438

namespace A280056

/-- `2*(n-1)*A002620(n)*(n-2)` -/
def P17391642348272133438.Spec : Prop :=
  ∀ n, P17391642348272133438.a n = A280056 n

end A280056

/-! ## A280056.P4250822606717067139

`2*A004275(n)*A111384(n)`
-/

namespace A280056.P4250822606717067139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A004275 n * A111384 n)

end

end A280056.P4250822606717067139

namespace A280056

/-- `2*A004275(n)*A111384(n)` -/
def P4250822606717067139.Spec : Prop :=
  ∀ n, P4250822606717067139.a n = A280056 n

end A280056

/-! ## A280056.P12644838881322271032

`(A137932(n+1)-A000217(n))*A137932(n)`
-/

namespace A280056.P12644838881322271032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A137932 (n + 1) - A000217 n) * A137932 n

end

end A280056.P12644838881322271032

namespace A280056

/-- `(A137932(n+1)-A000217(n))*A137932(n)` -/
def P12644838881322271032.Spec : Prop :=
  ∀ n, P12644838881322271032.a n = A280056 n

end A280056

/-! ## A280056.P12069299214457104871

`A002620(n)*A325689(2*n)`
-/

namespace A280056.P12069299214457104871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 n * A325689 (2 * n)

end

end A280056.P12069299214457104871

namespace A280056

/-- `A002620(n)*A325689(2*n)` -/
def P12069299214457104871.Spec : Prop :=
  ∀ n, P12069299214457104871.a n = A280056 n

end A280056

/-! ## A280056.P16999046291527822599

`A325689(2*n)*A348542(2*n+1)`
-/

namespace A280056.P16999046291527822599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325689 (2 * n) * A348542 (2 * n + 1)

end

end A280056.P16999046291527822599

namespace A280056

/-- `A325689(2*n)*A348542(2*n+1)` -/
def P16999046291527822599.Spec : Prop :=
  ∀ n, P16999046291527822599.a n = A280056 n

end A280056

/-! ## A280056.P1107282299303563350

`A019442(n+1)*A111384(n)`
-/

namespace A280056.P1107282299303563350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019442 (n + 1) * A111384 n

end

end A280056.P1107282299303563350

namespace A280056

/-- `A019442(n+1)*A111384(n)` -/
def P1107282299303563350.Spec : Prop :=
  ∀ n, P1107282299303563350.a n = A280056 n

end A280056

/-!
# A280057: a(n) = (-1)^n * 4*n/3 if n = 3*k and n!=0, otherwise a(n) = (-1)^n * n except a(0) = 1.

The programs for A280057, the canonical program `A280057.P4993139028131818465` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280057 has offset 0).

The definition of A280057 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280057.P15412168813515144698

`ogf((1+x^2+x^5+x^7)/(1+x+2x^3+2x^4+x^6+x^7))`
-/

namespace A280057.P15412168813515144698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, 0, 0, 1, 0, 1] [1, 1, 0, 2, 2, 0, 1, 1] n

end

end A280057.P15412168813515144698

namespace A280057

/-- `ogf((1+x^2+x^5+x^7)/(1+x+2x^3+2x^4+x^6+x^7))` -/
def P15412168813515144698.Spec : Prop :=
  ∀ n, P15412168813515144698.a n = A280057 n

end A280057

/-! ## A280057.P4993139028131818465

`(-1)^n*A257174(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A280057

/-- `(-1)^n*A257174(n)` -/
def P4993139028131818465.Spec : Prop :=
  ∀ n, P4993139028131818465.a n = A280057 n

theorem P4993139028131818465.correct : P4993139028131818465.Spec := by
  intro n
  simp only [A280057]

end A280057

/-! ## A280057.P2218649220760486983

`A257174(n)/A033999(n)`
-/

namespace A280057.P2218649220760486983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257174 n : ℚ) / (A033999 n : ℚ)

end

end A280057.P2218649220760486983

namespace A280057

/-- `A257174(n)/A033999(n)` -/
def P2218649220760486983.Spec : Prop :=
  ∀ n, P2218649220760486983.a n = (A280057 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2218649220760486983.correct : P2218649220760486983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280057] [A280057.P2218649220760486983.a, A280057.P4993139028131818465.a] [A033999, A033999.P17703899380244199787.a, A257174, A257174.P5072874939289098305.a]

end A280057

/-! ## A280057.P4286316595723128860

`A257174(n)/A062157(n+1)`
-/

namespace A280057.P4286316595723128860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257174 n : ℚ) / (A062157 (n + 1) : ℚ)

end

end A280057.P4286316595723128860

namespace A280057

/-- `A257174(n)/A062157(n+1)` -/
def P4286316595723128860.Spec : Prop :=
  ∀ n, P4286316595723128860.a n = (A280057 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4286316595723128860.correct : P4286316595723128860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280057] [A280057.P4286316595723128860.a, A280057.P4993139028131818465.a] [A062157, A062157.P13834877263571195293.a, A257174, A257174.P5072874939289098305.a]

end A280057

/-! ## A280057.P6538785183688978811

`A257174(n)/A087960(2*n)`
-/

namespace A280057.P6538785183688978811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257174 n : ℚ) / (A087960 (2 * n) : ℚ)

end

end A280057.P6538785183688978811

namespace A280057

/-- `A257174(n)/A087960(2*n)` -/
def P6538785183688978811.Spec : Prop :=
  ∀ n, P6538785183688978811.a n = (A280057 n : ℚ)

end A280057

/-! ## A280057.P8289119179468399944

`A257174(n)/A034947(n²+5)`
-/

namespace A280057.P8289119179468399944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257174 n : ℚ) / (A034947 (n ^ 2 + 5) : ℚ)

end

end A280057.P8289119179468399944

namespace A280057

/-- `A257174(n)/A034947(n²+5)` -/
def P8289119179468399944.Spec : Prop :=
  ∀ n, P8289119179468399944.a n = (A280057 n : ℚ)

end A280057

/-!
# A280058: Number of 2 X 2 matrices with entries in {0,1,...,n} with determinant = permanent with no entries repeated.

The programs for A280058, the canonical program `A280058.P16968223727792884466` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280058 has offset 0).

The definition of A280058 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280058.P16968223727792884466

`12*C(n, 3)`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280058

/-- `12*C(n, 3)` -/
def P16968223727792884466.Spec : Prop :=
  ∀ n, (P16968223727792884466.a n : ℤ) = A280058 n

theorem P16968223727792884466.correct : P16968223727792884466.Spec := by
  intro n
  simp only [A280058]

end A280058

/-! ## A280058.P6480810971892972756

`2*n*(n-1)*(n-2)`
-/

namespace A280058.P6480810971892972756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2)

end

end A280058.P6480810971892972756

namespace A280058

/-- `2*n*(n-1)*(n-2)` -/
def P6480810971892972756.Spec : Prop :=
  ∀ n, P6480810971892972756.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P6480810971892972756.correct : P6480810971892972756.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P6480810971892972756.a, A280058.P16968223727792884466.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P10811134356334471803

`ogf(12x^3/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A280058.P10811134356334471803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 12] [1, -4, 6, -4, 1] n

end

end A280058.P10811134356334471803

namespace A280058

/-- `ogf(12x^3/(1-4x+6x^2-4x^3+x^4))` -/
def P10811134356334471803.Spec : Prop :=
  ∀ n, P10811134356334471803.a n = A280058 n

/-- Found by the tactic `generating_function`. -/
theorem P10811134356334471803.correct : P10811134356334471803.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A280058, Nat.add_sub_cancel, A280058.P10811134356334471803.a, A280058.P16968223727792884466.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A280058

/-! ## A280058.P11990758217539078322

`∑[∑[12+a(n-1)]]` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A280058.P11990758217539078322
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0] fun n f2 =>
  12 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280058.P11990758217539078322

namespace A280058

/-- `∑[∑[12+a(n-1)]]` -/
def P11990758217539078322.Spec : Prop :=
  ∀ n, (P11990758217539078322.a n : ℤ) = A280058 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11990758217539078322.correct : P11990758217539078322.Spec := by
  sequence_tactic Tactics.keepers_merged [A280058] [A280058.P11990758217539078322.f2, A280058.P11990758217539078322.f1, A280058.P11990758217539078322.a, A280058.P16968223727792884466.a] []

end A280058

/-! ## A280058.P8669776501409822114

`lcm(3, Δ[((n-1)²-n)²])/2`
-/

namespace A280058.P8669776501409822114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 1) ^ 2 - (n : ℤ)) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A280058.P8669776501409822114

namespace A280058

/-- `lcm(3, Δ[((n-1)²-n)²])/2` -/
def P8669776501409822114.Spec : Prop :=
  ∀ n, P8669776501409822114.a n = (A280058 n : ℚ)

end A280058

/-! ## A280058.P8123445723732612986

`∑[abs(∑[a(n-1)-12]-1)]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A280058.P8123445723732612986
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n f2 =>
  f2 (n - 1) - 12

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j - 1|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280058.P8123445723732612986

namespace A280058

/-- `∑[abs(∑[a(n-1)-12]-1)]` -/
def P8123445723732612986.Spec : Prop :=
  ∀ n, P8123445723732612986.a n = A280058 n

end A280058

/-! ## A280058.P5594311671692262626

`Δ[C((1-n)²-(n-1), 2)]-(n-1)`
-/

namespace A280058.P5594311671692262626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((1 - (n : ℤ)) ^ 2 - ((n : ℤ) - 1)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - ((n : ℤ) - 1)

end

end A280058.P5594311671692262626

namespace A280058

/-- `Δ[C((1-n)²-(n-1), 2)]-(n-1)` -/
def P5594311671692262626.Spec : Prop :=
  ∀ n, P5594311671692262626.a n = A280058 n

end A280058

/-! ## A280058.P13454825216958620570

`Δ[(2-n)²²-a(n-1)]-(n-1)` with `a(0)=1`
-/

namespace A280058.P13454825216958620570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ((2 - (n : ℤ)) ^ 2) ^ 2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((n : ℤ) - 1)

end

end A280058.P13454825216958620570

namespace A280058

/-- `Δ[(2-n)²²-a(n-1)]-(n-1)` -/
def P13454825216958620570.Spec : Prop :=
  ∀ n, P13454825216958620570.a n = A280058 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13454825216958620570.correct : P13454825216958620570.Spec := by
  sequence_tactic Tactics.offset_window_closers [A280058] [A280058.P13454825216958620570.f1, A280058.P13454825216958620570.a, A280058.P16968223727792884466.a] []

end A280058

/-! ## A280058.P9411655616075477593

`A007531(n)+A007531(n)`
-/

namespace A280058.P9411655616075477593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007531 n + A007531 n

end

end A280058.P9411655616075477593

namespace A280058

/-- `A007531(n)+A007531(n)` -/
def P9411655616075477593.Spec : Prop :=
  ∀ n, P9411655616075477593.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P9411655616075477593.correct : P9411655616075477593.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P9411655616075477593.a, A280058.P16968223727792884466.a, A007531, A007531.P15538264737483534371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P14729543986588488698

`A135705(n)+A015245(n)`
-/

namespace A280058.P14729543986588488698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135705 n + A015245 n

end

end A280058.P14729543986588488698

namespace A280058

/-- `A135705(n)+A015245(n)` -/
def P14729543986588488698.Spec : Prop :=
  ∀ n, P14729543986588488698.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P14729543986588488698.correct : P14729543986588488698.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P14729543986588488698.a, A280058.P16968223727792884466.a, A015245, A015245.P18268065709349994577.a, A135705, A135705.P9136998948891428335.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P9918966917004023952

`A140676(n)+A015243(n)`
-/

namespace A280058.P9918966917004023952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140676 n + A015243 n

end

end A280058.P9918966917004023952

namespace A280058

/-- `A140676(n)+A015243(n)` -/
def P9918966917004023952.Spec : Prop :=
  ∀ n, P9918966917004023952.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P9918966917004023952.correct : P9918966917004023952.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P9918966917004023952.a, A280058.P16968223727792884466.a, A015243, A015243.P656564678258870490.a, A140676, A140676.P3650156373276300927.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P5913202475356351888

`A007588(n)-A051866(n)`
-/

namespace A280058.P5913202475356351888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007588 n - A051866 n

end

end A280058.P5913202475356351888

namespace A280058

/-- `A007588(n)-A051866(n)` -/
def P5913202475356351888.Spec : Prop :=
  ∀ n, P5913202475356351888.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P5913202475356351888.correct : P5913202475356351888.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P5913202475356351888.a, A280058.P16968223727792884466.a, A007588, A007588.P13302891266756921093.a, A051866, A051866.P7037994286834974710.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P6398444682123299576

`A059722(n)-A001107(n)`
-/

namespace A280058.P6398444682123299576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059722 n - A001107 n

end

end A280058.P6398444682123299576

namespace A280058

/-- `A059722(n)-A001107(n)` -/
def P6398444682123299576.Spec : Prop :=
  ∀ n, P6398444682123299576.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P6398444682123299576.correct : P6398444682123299576.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P6398444682123299576.a, A280058.P16968223727792884466.a, A001107, A001107.P15766833630772781234.a, A059722, A059722.P11059442351168334169.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P8570579934823362441

`A015237(n)-A051624(n)`
-/

namespace A280058.P8570579934823362441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015237 n - A051624 n

end

end A280058.P8570579934823362441

namespace A280058

/-- `A015237(n)-A051624(n)` -/
def P8570579934823362441.Spec : Prop :=
  ∀ n, P8570579934823362441.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P8570579934823362441.correct : P8570579934823362441.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P8570579934823362441.a, A280058.P16968223727792884466.a, A015237, A015237.P2392393478135424708.a, A051624, A051624.P2353499915457724243.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P2227904310238318677

`A006592(n)-A144138(n)`
-/

namespace A280058.P2227904310238318677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006592 n - A144138 n

end

end A280058.P2227904310238318677

namespace A280058

/-- `A006592(n)-A144138(n)` -/
def P2227904310238318677.Spec : Prop :=
  ∀ n, P2227904310238318677.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P2227904310238318677.correct : P2227904310238318677.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P2227904310238318677.a, A280058.P16968223727792884466.a, A006592, A006592.P16309854090343874468.a, A144138, A144138.P7220908367457548337.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P11413137522103130985

`A061317(n)-A094159(n)`
-/

namespace A280058.P11413137522103130985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061317 n - A094159 n

end

end A280058.P11413137522103130985

namespace A280058

/-- `A061317(n)-A094159(n)` -/
def P11413137522103130985.Spec : Prop :=
  ∀ n, P11413137522103130985.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P11413137522103130985.correct : P11413137522103130985.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P11413137522103130985.a, A280058.P16968223727792884466.a, A061317, A061317.P8488168899613189018.a, A094159, A094159.P13229722457034603277.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P11697493342248120958

`A033431(n)-A139267(n)`
-/

namespace A280058.P11697493342248120958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033431 n - A139267 n

end

end A280058.P11697493342248120958

namespace A280058

/-- `A033431(n)-A139267(n)` -/
def P11697493342248120958.Spec : Prop :=
  ∀ n, P11697493342248120958.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P11697493342248120958.correct : P11697493342248120958.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P11697493342248120958.a, A280058.P16968223727792884466.a, A033431, A033431.P14261726496554658204.a, A139267, A139267.P13870518576682485828.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P7647872264740771943

`A048395(n)-A139273(n)`
-/

namespace A280058.P7647872264740771943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048395 n - A139273 n

end

end A280058.P7647872264740771943

namespace A280058

/-- `A048395(n)-A139273(n)` -/
def P7647872264740771943.Spec : Prop :=
  ∀ n, P7647872264740771943.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P7647872264740771943.correct : P7647872264740771943.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P7647872264740771943.a, A280058.P16968223727792884466.a, A048395, A048395.P3571630861933578872.a, A139273, A139273.P14013562454579091989.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P15294804826770808380

`A055112(n)-A152743(n)`
-/

namespace A280058.P15294804826770808380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055112 n - A152743 n

end

end A280058.P15294804826770808380

namespace A280058

/-- `A055112(n)-A152743(n)` -/
def P15294804826770808380.Spec : Prop :=
  ∀ n, P15294804826770808380.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P15294804826770808380.correct : P15294804826770808380.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P15294804826770808380.a, A280058.P16968223727792884466.a, A055112, A055112.P15553195109781773626.a, A152743, A152743.P11194544778889005777.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-! ## A280058.P13058981931609550657

`A212133(n)-A000567(n)`
-/

namespace A280058.P13058981931609550657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212133 n - A000567 n

end

end A280058.P13058981931609550657

namespace A280058

/-- `A212133(n)-A000567(n)` -/
def P13058981931609550657.Spec : Prop :=
  ∀ n, P13058981931609550657.a n = A280058 n

/-- Found by the tactic `unfold_references`. -/
theorem P13058981931609550657.correct : P13058981931609550657.Spec := by
  intro n
  simp only [A280058, Nat.add_sub_cancel, A280058.P13058981931609550657.a, A280058.P16968223727792884466.a, A000567, A000567.P17850767079432249295.a, A212133, A212133.P14369258408973180320.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280058

/-!
# A280059: Number of 2 X 2 matrices having all elements in {-n,..,0,..,n} with determinant = permanent.

The programs for A280059, the canonical program `A280059.P842335069521915048` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280059 has offset 0).

The definition of A280059 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280059.P3193825045157374300

`ogf((1+41x+51x^2+3x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A280059.P3193825045157374300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 41, 51, 3] [1, -4, 6, -4, 1] n

end

end A280059.P3193825045157374300

namespace A280059

/-- `ogf((1+41x+51x^2+3x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P3193825045157374300.Spec : Prop :=
  ∀ n, P3193825045157374300.a n = A280059 n

/-- Found by the tactic `generating_function`. -/
theorem P3193825045157374300.correct : P3193825045157374300.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A280059, Nat.add_sub_cancel, A280059.P3193825045157374300.a, A280059.P842335069521915048.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A280059

/-! ## A280059.P842335069521915048

`16*(n+1)^3-28*(n+1)²+16*(n+1)-3`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280059

/-- `16*(n+1)^3-28*(n+1)²+16*(n+1)-3` -/
def P842335069521915048.Spec : Prop :=
  ∀ n, P842335069521915048.a n = A280059 n

theorem P842335069521915048.correct : P842335069521915048.Spec := by
  intro n
  simp only [A280059]

end A280059

/-! ## A280059.P8070170972584946667

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=45, a(2)=225, a(3)=637`
-/

namespace A280059.P8070170972584946667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 45, 225, 637] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A280059.P8070170972584946667

namespace A280059

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P8070170972584946667.Spec : Prop :=
  ∀ n, P8070170972584946667.a n = A280059 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8070170972584946667.correct : P8070170972584946667.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A280059, Nat.add_sub_cancel, A280059.P8070170972584946667.a, A280059.P842335069521915048.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A280059, Nat.add_sub_cancel, A280059.P8070170972584946667.a, A280059.P842335069521915048.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A280059

/-! ## A280059.P3969962236080755314

`lcm(4*n+1, Δ[n²]²)`
-/

namespace A280059.P3969962236080755314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (4 * n + 1 : ℤ) (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2)

end

end A280059.P3969962236080755314

namespace A280059

/-- `lcm(4*n+1, Δ[n²]²)` -/
def P3969962236080755314.Spec : Prop :=
  ∀ n, (P3969962236080755314.a n : ℤ) = A280059 n

end A280059

/-! ## A280059.P1672890640056641293

`C(4*n+2, 2)*Δ[n²]`
-/

namespace A280059.P1672890640056641293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (4 * n + 2) 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A280059.P1672890640056641293

namespace A280059

/-- `C(4*n+2, 2)*Δ[n²]` -/
def P1672890640056641293.Spec : Prop :=
  ∀ n, P1672890640056641293.a n = A280059 n

/-- Found by the tactic `unfold_references`. -/
theorem P1672890640056641293.correct : P1672890640056641293.Spec := by
  intro n
  simp only [A280059, Nat.add_sub_cancel, A280059.P1672890640056641293.f1, A280059.P1672890640056641293.a, A280059.P842335069521915048.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280059

/-! ## A280059.P16152833900516101296

`record[(2*n+1)*xor(1, n)²]`
-/

namespace A280059.P16152833900516101296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * Nat.xor 1 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280059.P16152833900516101296

namespace A280059

/-- `record[(2*n+1)*xor(1, n)²]` -/
def P16152833900516101296.Spec : Prop :=
  ∀ n, (P16152833900516101296.a n : ℤ) = A280059 n

end A280059

/-! ## A280059.P6252036536613207665

`Δ[n²]²*Δ[C(2*n, 2)]`
-/

namespace A280059.P6252036536613207665
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2 * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A280059.P6252036536613207665

namespace A280059

/-- `Δ[n²]²*Δ[C(2*n, 2)]` -/
def P6252036536613207665.Spec : Prop :=
  ∀ n, P6252036536613207665.a n = A280059 n

/-- Found by the tactic `unfold_references`. -/
theorem P6252036536613207665.correct : P6252036536613207665.Spec := by
  intro n
  simp only [A280059, Nat.add_sub_cancel, A280059.P6252036536613207665.f1, A280059.P6252036536613207665.f2, A280059.P6252036536613207665.a, A280059.P842335069521915048.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A280059

/-! ## A280059.P8360657659777661505

`(2*n+1)²*or(1, 4*n)`
-/

namespace A280059.P8360657659777661505
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 2 * Nat.lor 1 (4 * n)

end

end A280059.P8360657659777661505

namespace A280059

/-- `(2*n+1)²*or(1, 4*n)` -/
def P8360657659777661505.Spec : Prop :=
  ∀ n, (P8360657659777661505.a n : ℤ) = A280059 n

end A280059

/-! ## A280059.P10596249845316243299

`(2*n+1)²*xor(1, 4*n)`
-/

namespace A280059.P10596249845316243299
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) ^ 2 * Nat.xor 1 (4 * n)

end

end A280059.P10596249845316243299

namespace A280059

/-- `(2*n+1)²*xor(1, 4*n)` -/
def P10596249845316243299.Spec : Prop :=
  ∀ n, (P10596249845316243299.a n : ℤ) = A280059 n

end A280059

/-! ## A280059.P14768686666118675860

`record[(2*n+1)*xor(1, n)*xor(1, n)]`
-/

namespace A280059.P14768686666118675860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * Nat.xor 1 n * Nat.xor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280059.P14768686666118675860

namespace A280059

/-- `record[(2*n+1)*xor(1, n)*xor(1, n)]` -/
def P14768686666118675860.Spec : Prop :=
  ∀ n, (P14768686666118675860.a n : ℤ) = A280059 n

end A280059

/-! ## A280059.P10333421064337894279

`Δ[n²]*A014634(n)`
-/

namespace A280059.P10333421064337894279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A014634 n

end

end A280059.P10333421064337894279

namespace A280059

/-- `Δ[n²]*A014634(n)` -/
def P10333421064337894279.Spec : Prop :=
  ∀ n, P10333421064337894279.a n = A280059 n

/-- Found by the tactic `unfold_references`. -/
theorem P10333421064337894279.correct : P10333421064337894279.Spec := by
  intro n
  simp only [A280059, Nat.add_sub_cancel, A280059.P10333421064337894279.f1, A280059.P10333421064337894279.a, A280059.P842335069521915048.a, A014634, A014634.P13834563675282914036.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280059

/-! ## A280059.P2767644160690295139

`A016754(n)*A016813(n)`
-/

namespace A280059.P2767644160690295139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 n * A016813 n

end

end A280059.P2767644160690295139

namespace A280059

/-- `A016754(n)*A016813(n)` -/
def P2767644160690295139.Spec : Prop :=
  ∀ n, P2767644160690295139.a n = A280059 n

/-- Found by the tactic `unfold_references`. -/
theorem P2767644160690295139.correct : P2767644160690295139.Spec := by
  intro n
  simp only [A280059, Nat.add_sub_cancel, A280059.P2767644160690295139.a, A280059.P842335069521915048.a, A016754, A016754.P2987865549988322084.a, A016813, A016813.P15626904835145642280.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280059

/-! ## A280059.P10490691450399804552

`A014799(n)/A016815(n)`
-/

namespace A280059.P10490691450399804552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014799 n : ℚ) / (A016815 n : ℚ)

end

end A280059.P10490691450399804552

namespace A280059

/-- `A014799(n)/A016815(n)` -/
def P10490691450399804552.Spec : Prop :=
  ∀ n, P10490691450399804552.a n = (A280059 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10490691450399804552.correct : P10490691450399804552.Spec := by
  intro n
  simp only [A280059, Nat.add_sub_cancel, A280059.P10490691450399804552.a, A280059.P842335069521915048.a, A014799, A014799.P10410546948635018073.a, A016815, A016815.P10670090077902171970.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280059

/-! ## A280059.P7919566296139052233

`A014634(n)²/A016813(n)`
-/

namespace A280059.P7919566296139052233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014634 n ^ 2 : ℚ) / (A016813 n : ℚ)

end

end A280059.P7919566296139052233

namespace A280059

/-- `A014634(n)²/A016813(n)` -/
def P7919566296139052233.Spec : Prop :=
  ∀ n, P7919566296139052233.a n = (A280059 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7919566296139052233.correct : P7919566296139052233.Spec := by
  intro n
  simp only [A280059, Nat.add_sub_cancel, A280059.P7919566296139052233.a, A280059.P842335069521915048.a, A014634, A014634.P13834563675282914036.a, A016813, A016813.P15626904835145642280.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280059

/-! ## A280059.P11934252118202331924

`A014634(n)*A317439(n+1)`
-/

namespace A280059.P11934252118202331924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014634 n * A317439 (n + 1)

end

end A280059.P11934252118202331924

namespace A280059

/-- `A014634(n)*A317439(n+1)` -/
def P11934252118202331924.Spec : Prop :=
  ∀ n, P11934252118202331924.a n = A280059 n

end A280059

/-! ## A280059.P4730002003807127823

`A014771(n+1)/A016813(n)`
-/

namespace A280059.P4730002003807127823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014771 (n + 1) : ℚ) / (A016813 n : ℚ)

end

end A280059.P4730002003807127823

namespace A280059

/-- `A014771(n+1)/A016813(n)` -/
def P4730002003807127823.Spec : Prop :=
  ∀ n, P4730002003807127823.a n = (A280059 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4730002003807127823.correct : P4730002003807127823.Spec := by
  intro n
  simp only [A280059, Nat.add_sub_cancel, A280059.P4730002003807127823.a, A280059.P842335069521915048.a, A014771, A014771.P15166460962546886426.a, A016813, A016813.P15626904835145642280.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280059

/-! ## A280059.P4612125900491875726

`A014634(n)*A109613(2*n)`
-/

namespace A280059.P4612125900491875726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014634 n * A109613 (2 * n)

end

end A280059.P4612125900491875726

namespace A280059

/-- `A014634(n)*A109613(2*n)` -/
def P4612125900491875726.Spec : Prop :=
  ∀ n, P4612125900491875726.a n = A280059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4612125900491875726.correct : P4612125900491875726.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280059] [A280059.P4612125900491875726.a, A280059.P842335069521915048.a] [A014634, A014634.P13834563675282914036.a, A109613, A109613.P11033607296544520888.a]

end A280059

/-! ## A280059.P3010346690465663467

`A015237(Δ[n²])`
-/

namespace A280059.P3010346690465663467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015237 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A280059.P3010346690465663467

namespace A280059

/-- `A015237(Δ[n²])` -/
def P3010346690465663467.Spec : Prop :=
  ∀ n, P3010346690465663467.a n = A280059 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3010346690465663467.correct : P3010346690465663467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280059] [A280059.P3010346690465663467.f1, A280059.P3010346690465663467.a, A280059.P842335069521915048.a] [A015237, A015237.P2392393478135424708.a]

end A280059

/-! ## A280059.P15086227921425150040

`A192418(2*n+1)/4`
-/

namespace A280059.P15086227921425150040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192418 (2 * n + 1) : ℚ) / 4

end

end A280059.P15086227921425150040

namespace A280059

/-- `A192418(2*n+1)/4` -/
def P15086227921425150040.Spec : Prop :=
  ∀ n, P15086227921425150040.a n = (A280059 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15086227921425150040.correct : P15086227921425150040.Spec := by
  intro n
  simp only [A280059, Nat.add_sub_cancel, A280059.P15086227921425150040.a, A280059.P842335069521915048.a, A192418, A192418.P8311162932736270715.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280059

/-! ## A280059.P16594397161063048135

`(2*n+1)*A000384(2*n+1)`
-/

namespace A280059.P16594397161063048135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A000384 (2 * n + 1)

end

end A280059.P16594397161063048135

namespace A280059

/-- `(2*n+1)*A000384(2*n+1)` -/
def P16594397161063048135.Spec : Prop :=
  ∀ n, P16594397161063048135.a n = A280059 n

/-- Found by the tactic `unfold_references`. -/
theorem P16594397161063048135.correct : P16594397161063048135.Spec := by
  intro n
  simp only [A280059, Nat.add_sub_cancel, A280059.P16594397161063048135.a, A280059.P842335069521915048.a, A000384, A000384.P5392390561999168282.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280059

/-!
# A280060: Numbers k such that (2*10^k + 49)/3 is prime.

The programs for A280060, there is no canonical definition to state claims against.
-/

/-! ## A280060.P3689372163462101125

`lt[A003963(2*n+5), A088684(A088684(3*n+2))]`
-/

namespace A280060.P3689372163462101125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088684 (A088684 (3 * n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A280060.P3689372163462101125

/-!
# A280062: a(n) = A049502(A000142(n)).

The programs for A280062, there is no canonical definition to state claims against.
-/

/-! ## A280062.P7221944236959290771

`A007953(A002385(2*n+1))*A337634(n)`
-/

namespace A280062.P7221944236959290771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A002385 (2 * n + 1)).toNat * A337634 n

end

end A280062.P7221944236959290771

/-!
# A280063: Number of n X n 0..1 arrays with no element unequal to a strict majority of its horizontal, vertical and antidiagonal neighbors and with new values introduced in order 0 sequentially upwards.

The programs for A280063, there is no canonical definition to state claims against.
-/

/-! ## A280063.P8707541460675282390

`A280069(∑[4*n]+1)`
-/

namespace A280063.P8707541460675282390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280069 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A280063.P8707541460675282390

/-!
# A280064: Number of n X 3 0..1 arrays with no element unequal to a strict majority of its horizontal, vertical and antidiagonal neighbors and with new values introduced in order 0 sequentially upwards.

The programs for A280064, the canonical program `A280064.P8100231062646994837` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280064 has offset 1).

The definition of A280064 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 227 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280064.P8100231062646994837

`ogf((1-x-2x^2+4x^3-4x^4-6x^5+x^6-2x^7-x^8)/(1-3x-x^2+6x^3-5x^4+2x^5+2x^6+x^7))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280064

/-- `ogf((1-x-2x^2+4x^3-4x^4-6x^5+x^6-2x^7-x^8)/(1-3x-x^2+6x^3-5x^4+2x^5+2x^6+x^7))` -/
def P8100231062646994837.Spec : Prop :=
  ∀ n, P8100231062646994837.a n = A280064 (n + 1)

theorem P8100231062646994837.correct : P8100231062646994837.Spec := by
  intro n
  simp only [A280064, Nat.add_sub_cancel]

end A280064

/-! ## A280064.P15021668080792103121

`A280069(∑[n+2]+4)`
-/

namespace A280064.P15021668080792103121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280069 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A280064.P15021668080792103121

namespace A280064

/-- `A280069(∑[n+2]+4)` -/
def P15021668080792103121.Spec : Prop :=
  ∀ n, P15021668080792103121.a n = A280064 (n + 1)

end A280064

/-!
# A280065: Number of nX4 0..1 arrays with no element unequal to a strict majority of its horizontal, vertical and antidiagonal neighbors and with new values introduced in order 0 sequentially upwards.

The programs for A280065, there is no canonical definition to state claims against.
-/

/-! ## A280065.P245102597717153728

`A280069(A374004(n+1))`
-/

namespace A280065.P245102597717153728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280069 (A374004 (n + 1)).toNat

end

end A280065.P245102597717153728

/-! ## A280065.P16603754547250493109

`A280069(A141214(n+1))`
-/

namespace A280065.P16603754547250493109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280069 (A141214 (n + 1)).toNat

end

end A280065.P16603754547250493109

/-!
# A280066: Number of nX5 0..1 arrays with no element unequal to a strict majority of its horizontal, vertical and antidiagonal neighbors and with new values introduced in order 0 sequentially upwards.

The programs for A280066, there is no canonical definition to state claims against.
-/

/-! ## A280066.P4600765330666026085

`A280069(A374005(n+1))`
-/

namespace A280066.P4600765330666026085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280069 (A374005 (n + 1)).toNat

end

end A280066.P4600765330666026085

/-!
# A280067: Number of nX6 0..1 arrays with no element unequal to a strict majority of its horizontal, vertical and antidiagonal neighbors and with new values introduced in order 0 sequentially upwards.

The programs for A280067, there is no canonical definition to state claims against.
-/

/-! ## A280067.P8359624220968138202

`A280069(A374007(n+1))`
-/

namespace A280067.P8359624220968138202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280069 (A374007 (n + 1)).toNat

end

end A280067.P8359624220968138202

/-!
# A280068: Number of nX7 0..1 arrays with no element unequal to a strict majority of its horizontal, vertical and antidiagonal neighbors and with new values introduced in order 0 sequentially upwards.

The programs for A280068, there is no canonical definition to state claims against.
-/

/-! ## A280068.P16737718316120460769

`A280069(A374008(n+1))`
-/

namespace A280068.P16737718316120460769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280069 (A374008 (n + 1)).toNat

end

end A280068.P16737718316120460769

/-!
# A280070: Indices of 10-gonal numbers (A001107) that are also centered 10-gonal numbers (A062786).

The programs for A280070, the canonical program `A280070.P9864589724084629693` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280070 has offset 1).

The definition of A280070 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280070.P1673128050802561807

`ogf((1-8x+x^2)/(1-19x+19x^2-x^3))`
-/

namespace A280070.P1673128050802561807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8, 1] [1, -19, 19, -1] n

end

end A280070.P1673128050802561807

namespace A280070

/-- `ogf((1-8x+x^2)/(1-19x+19x^2-x^3))` -/
def P1673128050802561807.Spec : Prop :=
  ∀ n, P1673128050802561807.a n = A280070 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1673128050802561807.correct : P1673128050802561807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A280070, Nat.add_sub_cancel, A280070.P1673128050802561807.a, A280070.P9864589724084629693.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A280070

/-! ## A280070.P9864589724084629693

`19*a(n-1)-19*a(n-2)+a(n-3)` with `a(0)=1, a(1)=11, a(2)=191`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280070

/-- `19*a(n-1)-19*a(n-2)+a(n-3)` -/
def P9864589724084629693.Spec : Prop :=
  ∀ n, P9864589724084629693.a n = A280070 (n + 1)

theorem P9864589724084629693.correct : P9864589724084629693.Spec := by
  intro n
  simp only [A280070, Nat.add_sub_cancel]

end A280070

/-! ## A280070.P8541278494821701045

`floor(ϕ^6*a(n-1))-6` with `a(0)=1`
-/

namespace A280070.P8541278494821701045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊Real.goldenRatio ^ 6 * (a (n - 1) : ℝ)⌋ - 6

end

end A280070.P8541278494821701045

namespace A280070

/-- `floor(ϕ^6*a(n-1))-6` -/
def P8541278494821701045.Spec : Prop :=
  ∀ n, P8541278494821701045.a n = A280070 (n + 1)

end A280070

/-! ## A280070.P3602948693926140783

`A157093(n)/4`
-/

namespace A280070.P3602948693926140783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157093 n : ℚ) / 4

end

end A280070.P3602948693926140783

namespace A280070

/-- `A157093(n)/4` -/
def P3602948693926140783.Spec : Prop :=
  ∀ n, P3602948693926140783.a n = (A280070 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3602948693926140783.correct : P3602948693926140783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280070] [A280070.P3602948693926140783.a, A280070.P9864589724084629693.a] [A157093, A157093.P15066128868496699469.a]

end A280070

/-! ## A280070.P16577193826365137495

`ceil(A246642(n)/4)`
-/

namespace A280070.P16577193826365137495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A246642 n : ℚ) / 4⌉

end

end A280070.P16577193826365137495

namespace A280070

/-- `ceil(A246642(n)/4)` -/
def P16577193826365137495.Spec : Prop :=
  ∀ n, P16577193826365137495.a n = A280070 (n + 1)

end A280070

/-! ## A280070.P443004466916662721

`10*A049664(n)+1`
-/

namespace A280070.P443004466916662721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A049664 n + 1

end

end A280070.P443004466916662721

namespace A280070

/-- `10*A049664(n)+1` -/
def P443004466916662721.Spec : Prop :=
  ∀ n, P443004466916662721.a n = A280070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P443004466916662721.correct : P443004466916662721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280070] [A280070.P443004466916662721.a, A280070.P9864589724084629693.a] [A049664, A049664.P2325392752604248159.a]

end A280070

/-! ## A280070.P14479087994210766350

`(∑[A004292(n)]+1)/2`
-/

namespace A280070.P14479087994210766350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004292 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2

end

end A280070.P14479087994210766350

namespace A280070

/-- `(∑[A004292(n)]+1)/2` -/
def P14479087994210766350.Spec : Prop :=
  ∀ n, P14479087994210766350.a n = (A280070 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14479087994210766350.correct : P14479087994210766350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280070] [A280070.P14479087994210766350.f1, A280070.P14479087994210766350.a, A280070.P9864589724084629693.a] [A004292, A004292.P14479645207775577014.a]

end A280070

/-! ## A280070.P10429674820984198368

`∑[10*A049660(n)]+1`
-/

namespace A280070.P10429674820984198368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A049660 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A280070.P10429674820984198368

namespace A280070

/-- `∑[10*A049660(n)]+1` -/
def P10429674820984198368.Spec : Prop :=
  ∀ n, P10429674820984198368.a n = A280070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10429674820984198368.correct : P10429674820984198368.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280070] [A280070.P10429674820984198368.f1, A280070.P10429674820984198368.a, A280070.P9864589724084629693.a] [A049660, A049660.P3237877005541122845.a]

end A280070

/-! ## A280070.P6460221101373502609

`(5*∑[A000045(6*n)]+4)/4`
-/

namespace A280070.P6460221101373502609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (6 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * (∑ j ∈ Finset.range (n + 1), f1 j) + 4 : ℤ) : ℚ) / 4

end

end A280070.P6460221101373502609

namespace A280070

/-- `(5*∑[A000045(6*n)]+4)/4` -/
def P6460221101373502609.Spec : Prop :=
  ∀ n, P6460221101373502609.a n = (A280070 (n + 1) : ℚ)

end A280070

/-! ## A280070.P5470883217016358933

`A246641(n)+∑[A207832(n)]`
-/

namespace A280070.P5470883217016358933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207832 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246641 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280070.P5470883217016358933

namespace A280070

/-- `A246641(n)+∑[A207832(n)]` -/
def P5470883217016358933.Spec : Prop :=
  ∀ n, P5470883217016358933.a n = A280070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5470883217016358933.correct : P5470883217016358933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280070] [A280070.P5470883217016358933.f1, A280070.P5470883217016358933.a, A280070.P9864589724084629693.a] [A207832, A207832.P8036040487885689871.a, A246641, A246641.P3335875455613299149.a]

end A280070

/-!
# A280071: Indices of 11-gonal numbers (A051682) that are also centered 11-gonal numbers (A060544).

The programs for A280071, the canonical program `A280071.P11206667239535620169` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280071 has offset 1).

The definition of A280071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280071.P5470693021566649557

`ogf((1-9x+x^2)/(1-21x+21x^2-x^3))`
-/

namespace A280071.P5470693021566649557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -9, 1] [1, -21, 21, -1] n

end

end A280071.P5470693021566649557

namespace A280071

/-- `ogf((1-9x+x^2)/(1-21x+21x^2-x^3))` -/
def P5470693021566649557.Spec : Prop :=
  ∀ n, P5470693021566649557.a n = A280071 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5470693021566649557.correct : P5470693021566649557.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A280071, Nat.add_sub_cancel, A280071.P5470693021566649557.a, A280071.P11206667239535620169.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A280071

/-! ## A280071.P11206667239535620169

`21*a(n-1)-21*a(n-2)+a(n-3)` with `a(0)=1, a(1)=12, a(2)=232`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280071

/-- `21*a(n-1)-21*a(n-2)+a(n-3)` -/
def P11206667239535620169.Spec : Prop :=
  ∀ n, P11206667239535620169.a n = A280071 (n + 1)

theorem P11206667239535620169.correct : P11206667239535620169.Spec := by
  intro n
  simp only [A280071, Nat.add_sub_cancel]

end A280071

/-! ## A280071.P3516557045897107608

`∑[11*A075843(n)]+1`
-/

namespace A280071.P3516557045897107608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A075843 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A280071.P3516557045897107608

namespace A280071

/-- `∑[11*A075843(n)]+1` -/
def P3516557045897107608.Spec : Prop :=
  ∀ n, P3516557045897107608.a n = A280071 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3516557045897107608.correct : P3516557045897107608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280071] [A280071.P3516557045897107608.f1, A280071.P3516557045897107608.a, A280071.P11206667239535620169.a] [A075843, A075843.P2752168464053313940.a]

end A280071

/-! ## A280071.P7453036224157788303

`∑[(11*A075843(n))^A178334(n)]`
-/

namespace A280071.P7453036224157788303
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 * A075843 n : ℚ) ^ (A178334 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280071.P7453036224157788303

namespace A280071

/-- `∑[(11*A075843(n))^A178334(n)]` -/
def P7453036224157788303.Spec : Prop :=
  ∀ n, P7453036224157788303.a n = (A280071 (n + 1) : ℚ)

end A280071

/-! ## A280071.P522342232862116876

`∑[or(11*A075843(n), A151933(n))]`
-/

namespace A280071.P522342232862116876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (11 * A075843 n) (A151933 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280071.P522342232862116876

namespace A280071

/-- `∑[or(11*A075843(n), A151933(n))]` -/
def P522342232862116876.Spec : Prop :=
  ∀ n, P522342232862116876.a n = A280071 (n + 1)

end A280071

/-! ## A280071.P16493891294218512826

`A016777(n)-(3*n-∑[11*A075843(n)])`
-/

namespace A280071.P16493891294218512826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A075843 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n - ((3 * n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A280071.P16493891294218512826

namespace A280071

/-- `A016777(n)-(3*n-∑[11*A075843(n)])` -/
def P16493891294218512826.Spec : Prop :=
  ∀ n, P16493891294218512826.a n = A280071 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16493891294218512826.correct : P16493891294218512826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280071] [A280071.P16493891294218512826.f1, A280071.P16493891294218512826.a, A280071.P11206667239535620169.a] [A016777, A016777.P9931792138852554157.a, A075843, A075843.P2752168464053313940.a]

end A280071

/-! ## A280071.P466256752304000987

`ceil(A131216(n+1)/18)`
-/

namespace A280071.P466256752304000987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A131216 (n + 1) : ℚ) / 18⌉

end

end A280071.P466256752304000987

namespace A280071

/-- `ceil(A131216(n+1)/18)` -/
def P466256752304000987.Spec : Prop :=
  ∀ n, P466256752304000987.a n = A280071 (n + 1)

end A280071

/-! ## A280071.P14029228096601752722

`∑[(11*A075843(n))^A178489(n)]`
-/

namespace A280071.P14029228096601752722
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 * A075843 n : ℚ) ^ (A178489 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280071.P14029228096601752722

namespace A280071

/-- `∑[(11*A075843(n))^A178489(n)]` -/
def P14029228096601752722.Spec : Prop :=
  ∀ n, P14029228096601752722.a n = (A280071 (n + 1) : ℚ)

end A280071

/-!
# A280072: Indices of centered 11-gonal numbers (A060544) that are also 11-gonal numbers (A051682).

The programs for A280072, the canonical program `A280072.P4464898860996871283` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280072 has offset 1).

The definition of A280072 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280072.P11918465233836134709

`ogf((1-10x)/(1-21x+21x^2-x^3))`
-/

namespace A280072.P11918465233836134709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -10] [1, -21, 21, -1] n

end

end A280072.P11918465233836134709

namespace A280072

/-- `ogf((1-10x)/(1-21x+21x^2-x^3))` -/
def P11918465233836134709.Spec : Prop :=
  ∀ n, P11918465233836134709.a n = A280072 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11918465233836134709.correct : P11918465233836134709.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A280072, Nat.add_sub_cancel, A280072.P11918465233836134709.a, A280072.P4464898860996871283.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A280072

/-! ## A280072.P4464898860996871283

`21*a(n-1)-21*a(n-2)+a(n-3)` with `a(0)=1, a(1)=11, a(2)=210`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280072

/-- `21*a(n-1)-21*a(n-2)+a(n-3)` -/
def P4464898860996871283.Spec : Prop :=
  ∀ n, P4464898860996871283.a n = A280072 (n + 1)

theorem P4464898860996871283.correct : P4464898860996871283.Spec := by
  intro n
  simp only [A280072, Nat.add_sub_cancel]

end A280072

/-! ## A280072.P3349594102549252366

`∑[ogf((1-10x)/(1-20x+x^2))]`
-/

namespace A280072.P3349594102549252366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -10] [1, -20, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280072.P3349594102549252366

namespace A280072

/-- `∑[ogf((1-10x)/(1-20x+x^2))]` -/
def P3349594102549252366.Spec : Prop :=
  ∀ n, P3349594102549252366.a n = A280072 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3349594102549252366.correct : P3349594102549252366.Spec := by
  sequence_tactic Tactics.keepers_merged [A280072] [A280072.P3349594102549252366.f1, A280072.P3349594102549252366.a, A280072.P4464898860996871283.a] []

end A280072

/-! ## A280072.P8969553960057819505

`∑[20*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=10`
-/

namespace A280072.P8969553960057819505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n f1 =>
  20 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280072.P8969553960057819505

namespace A280072

/-- `∑[20*a(n-1)-a(n-2)]` -/
def P8969553960057819505.Spec : Prop :=
  ∀ n, P8969553960057819505.a n = A280072 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8969553960057819505.correct : P8969553960057819505.Spec := by
  sequence_tactic Tactics.keepers_merged [A280072] [A280072.P8969553960057819505.f1, A280072.P8969553960057819505.a, A280072.P4464898860996871283.a] []

end A280072

/-! ## A280072.P13250747623018746842

`∑[A001085(n)]`
-/

namespace A280072.P13250747623018746842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001085 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280072.P13250747623018746842

namespace A280072

/-- `∑[A001085(n)]` -/
def P13250747623018746842.Spec : Prop :=
  ∀ n, P13250747623018746842.a n = A280072 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13250747623018746842.correct : P13250747623018746842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280072] [A280072.P13250747623018746842.f1, A280072.P13250747623018746842.a, A280072.P4464898860996871283.a] [A001085, A001085.P9170597169267186961.a]

end A280072

/-! ## A280072.P15831263109406638856

`∑[A131216(n)-a(n-1)]` with `a(0)=1`
-/

namespace A280072.P15831263109406638856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A131216 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280072.P15831263109406638856

namespace A280072

/-- `∑[A131216(n)-a(n-1)]` -/
def P15831263109406638856.Spec : Prop :=
  ∀ n, P15831263109406638856.a n = A280072 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15831263109406638856.correct : P15831263109406638856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280072] [A280072.P15831263109406638856.f1, A280072.P15831263109406638856.a, A280072.P4464898860996871283.a] [A131216, A131216.P6855995766277961637.a]

end A280072

/-! ## A280072.P3555156654549587992

`∑[A090728(n)/2]`
-/

namespace A280072.P3555156654549587992
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090728 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280072.P3555156654549587992

namespace A280072

/-- `∑[A090728(n)/2]` -/
def P3555156654549587992.Spec : Prop :=
  ∀ n, P3555156654549587992.a n = (A280072 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3555156654549587992.correct : P3555156654549587992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280072] [A280072.P3555156654549587992.f1, A280072.P3555156654549587992.a, A280072.P4464898860996871283.a] [A090728, A090728.P7869236324471757852.a]

end A280072

/-! ## A280072.P14210942526722688592

`ceil(A083043(n+1)/2)`
-/

namespace A280072.P14210942526722688592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A083043 (n + 1) : ℚ) / 2⌉

end

end A280072.P14210942526722688592

namespace A280072

/-- `ceil(A083043(n+1)/2)` -/
def P14210942526722688592.Spec : Prop :=
  ∀ n, P14210942526722688592.a n = A280072 (n + 1)

end A280072

/-! ## A280072.P16066387924093310382

`(A041014(2*n)/3+1)/2`
-/

namespace A280072.P16066387924093310382
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A041014 (2 * n) : ℚ) / 3 + 1) / 2

end

end A280072.P16066387924093310382

namespace A280072

/-- `(A041014(2*n)/3+1)/2` -/
def P16066387924093310382.Spec : Prop :=
  ∀ n, P16066387924093310382.a n = (A280072 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16066387924093310382.correct : P16066387924093310382.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280072] [A280072.P16066387924093310382.a, A280072.P4464898860996871283.a] [A041014, A041014.P4734597588293575210.a]

end A280072

/-! ## A280072.P9204702855818998868

`∑[A041178(2*n+1)-A041178(2*n)]`
-/

namespace A280072.P9204702855818998868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041178 (2 * n + 1) - A041178 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280072.P9204702855818998868

namespace A280072

/-- `∑[A041178(2*n+1)-A041178(2*n)]` -/
def P9204702855818998868.Spec : Prop :=
  ∀ n, P9204702855818998868.a n = A280072 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9204702855818998868.correct : P9204702855818998868.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280072] [A280072.P9204702855818998868.f1, A280072.P9204702855818998868.a, A280072.P4464898860996871283.a] [A041178, A041178.P1006599862422733848.a]

end A280072

/-!
# A280073: Numerator of Farey fractions sorted according to increasing k, with k = numerator + denominator. Fractions with same k are sorted in order of increasing denominator.

The programs for A280073, the canonical program `A280073.P1889891825876315429` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280073 has offset 1).

The definition of A280073 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 104 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280073.P1889891825876315429

`A025581(lt[n, A051173(1+n)])`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A280073

/-- `A025581(lt[n, A051173(1+n)])` -/
def P1889891825876315429.Spec : Prop :=
  ∀ n, P1889891825876315429.a n = A280073 (n + 1)

theorem P1889891825876315429.correct : P1889891825876315429.Spec := by
  intro n
  simp only [A280073, Nat.add_sub_cancel]

end A280073

/-! ## A280073.P10778769861553272968

`A004736(lt[n, A051173(n+1)]+1)-1`
-/

namespace A280073.P10778769861553272968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051173 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) - 1

end

end A280073.P10778769861553272968

namespace A280073

/-- `A004736(lt[n, A051173(n+1)]+1)-1` -/
def P10778769861553272968.Spec : Prop :=
  ∀ n, P10778769861553272968.a n = A280073 (n + 1)

end A280073

/-! ## A280073.P5231314511096499506

`A004197(eq[A101688(n), A109004(n)])`
-/

namespace A280073.P5231314511096499506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109004 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004197 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A280073.P5231314511096499506

namespace A280073

/-- `A004197(eq[A101688(n), A109004(n)])` -/
def P5231314511096499506.Spec : Prop :=
  ∀ n, P5231314511096499506.a n = A280073 (n + 1)

end A280073

/-! ## A280073.P9938670525269467093

`A038567(A004273(n))-A280315(n+1)`
-/

namespace A280073.P9938670525269467093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038567 (A004273 n).toNat - A280315 (n + 1)

end

end A280073.P9938670525269467093

namespace A280073

/-- `A038567(A004273(n))-A280315(n+1)` -/
def P9938670525269467093.Spec : Prop :=
  ∀ n, P9938670525269467093.a n = A280073 (n + 1)

end A280073

/-! ## A280073.P7373154462724705307

`A284154(A017912(n))`
-/

namespace A280073.P7373154462724705307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284154 (A017912 n).toNat

end

end A280073.P7373154462724705307

namespace A280073

/-- `A284154(A017912(n))` -/
def P7373154462724705307.Spec : Prop :=
  ∀ n, P7373154462724705307.a n = A280073 (n + 1)

end A280073

/-!
# A280074: Numbers k such that Sum_{d|k} tau(d) = Sum_{d|k+1} tau(d).

The programs for A280074, there is no canonical definition to state claims against.
-/

/-! ## A280074.P2312889547612094943

`∪[A052213(n+1), A333057(n+1)]`
-/

namespace A280074.P2312889547612094943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052213 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333057 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A280074.P2312889547612094943

/-! ## A280074.P15915707506164338063

`eq[A007425(n+2), A007425(n+1)]+1`
-/

namespace A280074.P15915707506164338063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007425 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007425 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A280074.P15915707506164338063

/-!
# A280075: Partial products of A211776 (Product_{d|n} tau(d)).

The programs for A280075, there is no canonical definition to state claims against.
-/

/-! ## A280075.P12977319501840653127

`∏[A211776(1+n)]`
-/

namespace A280075.P12977319501840653127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211776 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280075.P12977319501840653127

/-! ## A280075.P9949135393121099244

`∏[∏{d}[1+n, A000005(#)]]`
-/

namespace A280075.P9949135393121099244
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), A000005 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280075.P9949135393121099244

/-! ## A280075.P6620468178757324281

`∏[∏{d}[n+1, A322483(#²)]]`
-/

namespace A280075.P6620468178757324281
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), A322483 (d ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280075.P6620468178757324281

/-! ## A280075.P4871066394392073639

`∏[∏{d}[n+1, A332712(#²)]]`
-/

namespace A280075.P4871066394392073639
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), A332712 (d ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280075.P4871066394392073639

/-! ## A280075.P1180723385943173825

`A211776(n+1)*a(A028310(n)-1)` with `a(0)=1`
-/

namespace A280075.P1180723385943173825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A211776 (n + 1) * a (A028310 n - 1).toNat

end

end A280075.P1180723385943173825

/-! ## A280075.P8229468477984455791

`a(A023443(n))*∏{d}[n+1, A000005(#)]` with `a(0)=1`
-/

namespace A280075.P8229468477984455791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (A023443 n).toNat * (∏ d ∈ Nat.divisors (f1 n), A000005 d)

end

end A280075.P8229468477984455791

/-!
# A280076: Numbers n such that Sum_{d|n} tau(d) = Product_{d|n} tau(d).

The programs for A280076, the canonical program `A280076.P4901522912243900716` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280076 has offset 1).

The definition of A280076 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280076.P10328147394904108209

`A008578(1+n)²`
-/

namespace A280076.P10328147394904108209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + n) ^ 2

end

end A280076.P10328147394904108209

namespace A280076

/-- `A008578(1+n)²` -/
def P10328147394904108209.Spec : Prop :=
  ∀ n, P10328147394904108209.a n = A280076 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10328147394904108209.correct : P10328147394904108209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280076] [A280076.P10328147394904108209.a, A280076.P4901522912243900716.a] [A008578, A008578.P3639467937083264764.a, A162177, A162177.P8282933836838632122.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A280076

/-! ## A280076.P14434106703276778273

`(1-A028815(n))²`
-/

namespace A280076.P14434106703276778273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A028815 n) ^ 2

end

end A280076.P14434106703276778273

namespace A280076

/-- `(1-A028815(n))²` -/
def P14434106703276778273.Spec : Prop :=
  ∀ n, P14434106703276778273.a n = A280076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14434106703276778273.correct : P14434106703276778273.Spec := by
  intro n
  simp only [A280076, Nat.add_sub_cancel, A280076.P14434106703276778273.a, A280076.P4901522912243900716.a, A028815, A028815.P810525423351225743.a, A162177, A162177.P8282933836838632122.a, A008578, A008578.P3639467937083264764.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280076

/-! ## A280076.P12040215487749973066

`A008578(n+1)^2`
-/

namespace A280076.P12040215487749973066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) ^ 2

end

end A280076.P12040215487749973066

namespace A280076

/-- `A008578(n+1)^2` -/
def P12040215487749973066.Spec : Prop :=
  ∀ n, P12040215487749973066.a n = A280076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12040215487749973066.correct : P12040215487749973066.Spec := by
  intro n
  simp only [A280076, Nat.add_sub_cancel, A280076.P12040215487749973066.a, A280076.P4901522912243900716.a, A008578, A008578.P3639467937083264764.a, A162177, A162177.P8282933836838632122.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280076

/-! ## A280076.P8299579277143321349

`record[A259153(n+1)²]`
-/

namespace A280076.P8299579277143321349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259153 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280076.P8299579277143321349

namespace A280076

/-- `record[A259153(n+1)²]` -/
def P8299579277143321349.Spec : Prop :=
  ∀ n, P8299579277143321349.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P11399874182313997839

`(A001747(n+1)/2)²`
-/

namespace A280076.P11399874182313997839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A001747 (n + 1) : ℚ) / 2) ^ 2

end

end A280076.P11399874182313997839

namespace A280076

/-- `(A001747(n+1)/2)²` -/
def P11399874182313997839.Spec : Prop :=
  ∀ n, P11399874182313997839.a n = (A280076 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11399874182313997839.correct : P11399874182313997839.Spec := by
  intro n
  simp only [A280076, Nat.add_sub_cancel, A280076.P11399874182313997839.a, A280076.P4901522912243900716.a, A001747, A001747.P198467477273308856.a, A162177, A162177.P8282933836838632122.a, A008578, A008578.P3639467937083264764.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280076

/-! ## A280076.P4901522912243900716

`(A162177(n+1)+1+n)²`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A280076

/-- `(A162177(n+1)+1+n)²` -/
def P4901522912243900716.Spec : Prop :=
  ∀ n, P4901522912243900716.a n = A280076 (n + 1)

theorem P4901522912243900716.correct : P4901522912243900716.Spec := by
  intro n
  simp only [A280076, Nat.add_sub_cancel]

end A280076

/-! ## A280076.P1943986573448452173

`(A164931(n+1)/(n+1))²`
-/

namespace A280076.P1943986573448452173
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A164931 (n + 1) : ℚ) / (n + 1 : ℚ)) ^ 2

end

end A280076.P1943986573448452173

namespace A280076

/-- `(A164931(n+1)/(n+1))²` -/
def P1943986573448452173.Spec : Prop :=
  ∀ n, P1943986573448452173.a n = (A280076 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1943986573448452173.correct : P1943986573448452173.Spec := by
  intro n
  simp only [A280076, Nat.add_sub_cancel, A280076.P1943986573448452173.a, A280076.P4901522912243900716.a, A162177, A162177.P8282933836838632122.a, A164931, A164931.P11447713035022642152.a, A008578, A008578.P3639467937083264764.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280076

/-! ## A280076.P495687688821375575

`(A090178(n+1)-(n+1))^2`
-/

namespace A280076.P495687688821375575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A090178 (n + 1) - (n + 1 : ℤ)) ^ 2

end

end A280076.P495687688821375575

namespace A280076

/-- `(A090178(n+1)-(n+1))^2` -/
def P495687688821375575.Spec : Prop :=
  ∀ n, P495687688821375575.a n = A280076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P495687688821375575.correct : P495687688821375575.Spec := by
  intro n
  simp only [A280076, Nat.add_sub_cancel, A280076.P495687688821375575.a, A280076.P4901522912243900716.a, A090178, A090178.P3922482968985292774.a, A162177, A162177.P8282933836838632122.a, A008578, A008578.P3639467937083264764.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280076

/-! ## A280076.P14391006987520011803

`A000040(n%a(n-1))²` with `a(0)=1, a(1)=4`
-/

namespace A280076.P14391006987520011803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  A000040 (Int.tmod (n : ℤ) (a (n - 1))).toNat ^ 2

end

end A280076.P14391006987520011803

namespace A280076

/-- `A000040(n%a(n-1))²` -/
def P14391006987520011803.Spec : Prop :=
  ∀ n, P14391006987520011803.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P14219381351902204574

`A000040(and(2, a(n-1))+n)²` with `a(0)=1`
-/

namespace A280076.P14219381351902204574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000040 (Int.land 2 (a (n - 1)) + (n : ℤ)).toNat ^ 2

end

end A280076.P14219381351902204574

namespace A280076

/-- `A000040(and(2, a(n-1))+n)²` -/
def P14219381351902204574.Spec : Prop :=
  ∀ n, P14219381351902204574.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P566833150275878499

`(and(2, a(n-1))-A000040(n))²` with `a(0)=1`
-/

namespace A280076.P566833150275878499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.land 2 (a (n - 1)) - A000040 n) ^ 2

end

end A280076.P566833150275878499

namespace A280076

/-- `(and(2, a(n-1))-A000040(n))²` -/
def P566833150275878499.Spec : Prop :=
  ∀ n, P566833150275878499.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P16326118031434453364

`A000040(n*a(C(2, n+2)))²` with `a(0)=1`
-/

namespace A280076.P16326118031434453364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000040 ((n : ℤ) * a (Nat.choose 2 (n + 2))).toNat ^ 2

end

end A280076.P16326118031434453364

namespace A280076

/-- `A000040(n*a(C(2, n+2)))²` -/
def P16326118031434453364.Spec : Prop :=
  ∀ n, P16326118031434453364.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P7144989030738217160

`A000040(n/a(C(2, n+2)))²` with `a(0)=1`
-/

namespace A280076.P7144989030738217160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000040 (SequenceMachineLib.roundAway ((n : ℚ) / (a (Nat.choose 2 (n + 2)) : ℚ))).toNat ^ 2

end

end A280076.P7144989030738217160

namespace A280076

/-- `A000040(n/a(C(2, n+2)))²` -/
def P7144989030738217160.Spec : Prop :=
  ∀ n, P7144989030738217160.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P2711267851915286430

`A000040(n*a(and(1, 2*n)))²` with `a(0)=1`
-/

namespace A280076.P2711267851915286430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000040 ((n : ℤ) * a (Nat.land 1 (2 * n))).toNat ^ 2

end

end A280076.P2711267851915286430

namespace A280076

/-- `A000040(n*a(and(1, 2*n)))²` -/
def P2711267851915286430.Spec : Prop :=
  ∀ n, P2711267851915286430.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P8592360988319898359

`A000040(lcm(n, gcd(2, a(n-1))))²` with `a(0)=1`
-/

namespace A280076.P8592360988319898359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000040 (Nat.lcm n (Int.gcd 2 (a (n - 1)))) ^ 2

end

end A280076.P8592360988319898359

namespace A280076

/-- `A000040(lcm(n, gcd(2, a(n-1))))²` -/
def P8592360988319898359.Spec : Prop :=
  ∀ n, P8592360988319898359.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P14221911037904487829

`A000040(gcd(n, C(2, a(n-1))))²` with `a(0)=1`
-/

namespace A280076.P14221911037904487829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000040 (Nat.gcd n (Nat.choose 2 (a (n - 1)).toNat)) ^ 2

end

end A280076.P14221911037904487829

namespace A280076

/-- `A000040(gcd(n, C(2, a(n-1))))²` -/
def P14221911037904487829.Spec : Prop :=
  ∀ n, P14221911037904487829.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P18184950124432183581

`Δ[A000040(n-1)+a(n-1)]²` with `a(0)=1, a(1)=2`
-/

namespace A280076.P18184950124432183581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  A000040 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A280076.P18184950124432183581

namespace A280076

/-- `Δ[A000040(n-1)+a(n-1)]²` -/
def P18184950124432183581.Spec : Prop :=
  ∀ n, P18184950124432183581.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P17139225333565617823

`∪[A000040(n+1), A206288(n+1)²²]²`
-/

namespace A280076.P17139225333565617823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A206288 (n + 1) ^ 2) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A280076.P17139225333565617823

namespace A280076

/-- `∪[A000040(n+1), A206288(n+1)²²]²` -/
def P17139225333565617823.Spec : Prop :=
  ∀ n, (P17139225333565617823.a n : ℤ) = A280076 (n + 1)

end A280076

/-! ## A280076.P12424251705556932101

`A158611(2+n)²`
-/

namespace A280076.P12424251705556932101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (2 + n) ^ 2

end

end A280076.P12424251705556932101

namespace A280076

/-- `A158611(2+n)²` -/
def P12424251705556932101.Spec : Prop :=
  ∀ n, P12424251705556932101.a n = A280076 (n + 1)

end A280076

/-! ## A280076.P3254132008578476822

`Δ[A175965(n+1)]²`
-/

namespace A280076.P3254132008578476822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175965 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A280076.P3254132008578476822

namespace A280076

/-- `Δ[A175965(n+1)]²` -/
def P3254132008578476822.Spec : Prop :=
  ∀ n, P3254132008578476822.a n = A280076 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3254132008578476822.correct : P3254132008578476822.Spec := by
  sequence_tactic Tactics.window7_closers_references [A280076] [A280076.P3254132008578476822.f1, A280076.P3254132008578476822.a, A280076.P4901522912243900716.a] [A162177, A162177.P8282933836838632122.a, A175965, A175965.P13863414929434054363.f1, A175965.P13863414929434054363.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A280076

/-! ## A280076.P8058055181159084007

`lt[∑{d}[n, #-1], n]²`
-/

namespace A280076.P8058055181159084007
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), ((d : ℤ) - 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n ^ 2

end

end A280076.P8058055181159084007

namespace A280076

/-- `lt[∑{d}[n, #-1], n]²` -/
def P8058055181159084007.Spec : Prop :=
  ∀ n, (P8058055181159084007.a n : ℤ) = A280076 (n + 1)

end A280076

/-!
# A280077: Partial sums of A007429 (Sum_{d|n} sigma(d)).

The programs for A280077, the canonical program `A280077.P3989354076283039702` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280077 has offset 1).

The definition of A280077 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280077.P3989354076283039702

`∑{#}[n, A000203(#+1)*floor((n+1)/(#+1))]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A280077

/-- `∑{#}[n, A000203(#+1)*floor((n+1)/(#+1))]` -/
def P3989354076283039702.Spec : Prop :=
  ∀ n, P3989354076283039702.a n = A280077 (n + 1)

theorem P3989354076283039702.correct : P3989354076283039702.Spec := by
  intro n
  simp only [A280077, Nat.add_sub_cancel]

end A280077

/-! ## A280077.P10337608473529290853

`∑[A007429(1+n)]`
-/

namespace A280077.P10337608473529290853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007429 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280077.P10337608473529290853

namespace A280077

/-- `∑[A007429(1+n)]` -/
def P10337608473529290853.Spec : Prop :=
  ∀ n, P10337608473529290853.a n = A280077 (n + 1)

end A280077

/-! ## A280077.P7738791390667652701

`∑[∑{d}[1+n, A000203(#)]]`
-/

namespace A280077.P7738791390667652701
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A000203 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280077.P7738791390667652701

namespace A280077

/-- `∑[∑{d}[1+n, A000203(#)]]` -/
def P7738791390667652701.Spec : Prop :=
  ∀ n, P7738791390667652701.a n = A280077 (n + 1)

end A280077

/-! ## A280077.P15397496703783508588

`∑[∑{d}[n+1, sqrt(A072861(#))]]`
-/

namespace A280077.P15397496703783508588
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Real.sqrt (A072861 d : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280077.P15397496703783508588

namespace A280077

/-- `∑[∑{d}[n+1, sqrt(A072861(#))]]` -/
def P15397496703783508588.Spec : Prop :=
  ∀ n, P15397496703783508588.a n = (A280077 (n + 1) : ℝ)

end A280077

/-! ## A280077.P6196463878229163884

`∑[A211780(n+1)+1+n]`
-/

namespace A280077.P6196463878229163884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211780 (n + 1) + (1 + n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280077.P6196463878229163884

namespace A280077

/-- `∑[A211780(n+1)+1+n]` -/
def P6196463878229163884.Spec : Prop :=
  ∀ n, P6196463878229163884.a n = A280077 (n + 1)

end A280077

/-! ## A280077.P13815737298705663957

`∑[∑{d}[n+1, A001065(#)+#]]`
-/

namespace A280077.P13815737298705663957
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (A001065 d + (d : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280077.P13815737298705663957

namespace A280077

/-- `∑[∑{d}[n+1, A001065(#)+#]]` -/
def P13815737298705663957.Spec : Prop :=
  ∀ n, P13815737298705663957.a n = A280077 (n + 1)

end A280077

/-! ## A280077.P4765769252083901686

`∑[A211779(n+1)+∑{d}[n+1, #]]`
-/

namespace A280077.P4765769252083901686
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211779 (n + 1) + ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280077.P4765769252083901686

namespace A280077

/-- `∑[A211779(n+1)+∑{d}[n+1, #]]` -/
def P4765769252083901686.Spec : Prop :=
  ∀ n, P4765769252083901686.a n = A280077 (n + 1)

end A280077

/-! ## A280077.P6514145028645900584

`∑[A318446(n+1)-A318448(n+1)]`
-/

namespace A280077.P6514145028645900584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318446 (n + 1) - A318448 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280077.P6514145028645900584

namespace A280077

/-- `∑[A318446(n+1)-A318448(n+1)]` -/
def P6514145028645900584.Spec : Prop :=
  ∀ n, P6514145028645900584.a n = A280077 (n + 1)

end A280077

/-! ## A280077.P2871613096095531871

`A356045(∑[n+2])`
-/

namespace A280077.P2871613096095531871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356045 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A280077.P2871613096095531871

namespace A280077

/-- `A356045(∑[n+2])` -/
def P2871613096095531871.Spec : Prop :=
  ∀ n, P2871613096095531871.a n = A280077 (n + 1)

end A280077

/-! ## A280077.P15197549533934900267

`∑[A322103(∑[n+2])]`
-/

namespace A280077.P15197549533934900267
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322103 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280077.P15197549533934900267

namespace A280077

/-- `∑[A322103(∑[n+2])]` -/
def P15197549533934900267.Spec : Prop :=
  ∀ n, P15197549533934900267.a n = A280077 (n + 1)

end A280077

/-!
# A280078: Partial products of A007429 (Sum_{d|n} sigma(d)).

The programs for A280078, there is no canonical definition to state claims against.
-/

/-! ## A280078.P1112945144166568698

`∏[A007429(1+n)]`
-/

namespace A280078.P1112945144166568698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007429 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280078.P1112945144166568698

/-! ## A280078.P9386610971586707810

`∏[A206028(1+n)]`
-/

namespace A280078.P9386610971586707810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206028 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280078.P9386610971586707810

/-! ## A280078.P9391293885590810261

`∏[A322103(∑[2+n])]`
-/

namespace A280078.P9391293885590810261
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322103 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280078.P9391293885590810261

/-! ## A280078.P5014380871396520570

`∏[∑{d}[n+1, A000203(#)]]`
-/

namespace A280078.P5014380871396520570
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A000203 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280078.P5014380871396520570

/-! ## A280078.P178128829764303385

`∏[∑{d}[n+1, sqrt(A072861(#))]]`
-/

namespace A280078.P178128829764303385
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Real.sqrt (A072861 d : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280078.P178128829764303385

/-!
# A280079: Abscissa of points (x,y) of the square lattice such that x >= 0 and 0 <= y <= x, and ranked in order of increasing distance from the origin. Equidistant points are ranked in order of increasing ordinate.

The programs for A280079, there is no canonical definition to state claims against.
-/

/-! ## A280079.P18229623436968684402

`A059906(A283618(n+1))`
-/

namespace A280079.P18229623436968684402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059906 (A283618 (n + 1)).toNat

end

end A280079.P18229623436968684402

/-! ## A280079.P14022746883944209793

`xor(A025455(A036600(n)), A283303(n+1))`
-/

namespace A280079.P14022746883944209793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A025455 (A036600 n).toNat) (A283303 (n + 1))

end

end A280079.P14022746883944209793

/-! ## A280079.P9560021083953063135

`floor(sqrt(2*n))-A353354(ceil(2^(n-1)))`
-/

namespace A280079.P9560021083953063135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt (2 * n) : ℤ) - A353354 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat

end

end A280079.P9560021083953063135

/-! ## A280079.P15308531289172387235

`floor(sqrt(2*n))-A000035(A187892(n))`
-/

namespace A280079.P15308531289172387235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt (2 * n) : ℤ) - A000035 (A187892 n).toNat

end

end A280079.P15308531289172387235

/-! ## A280079.P15716566847769812966

`A000196(2*n)-char[A213900(2*(n+1))]`
-/

namespace A280079.P15716566847769812966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213900 (2 * (n + 1))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (2 * n) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A280079.P15716566847769812966

/-!
# A280080: Lower ends of record gaps between prime-indexed primes.

The programs for A280080, there is no canonical definition to state claims against.
-/

/-! ## A280080.P3015477356354320138

`A280081(n+1)-A280082(n+1)`
-/

namespace A280080.P3015477356354320138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280081 (n + 1) - A280082 (n + 1)

end

end A280080.P3015477356354320138

/-! ## A280080.P23541493172010035

`A280081(n+1)-record[A006450(n+2)-A006450(n+1)]`
-/

namespace A280080.P23541493172010035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 2) - A006450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280081 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280080.P23541493172010035

/-! ## A280080.P2202349427976306871

`A280081(n+1)-record[A073131(n+1)]`
-/

namespace A280080.P2202349427976306871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073131 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280081 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280080.P2202349427976306871

/-! ## A280080.P11672413769941216072

`A280081(n+1)-record[Δ[A006450(n+1)]]`
-/

namespace A280080.P11672413769941216072
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280081 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280080.P11672413769941216072

/-! ## A280080.P8052424488696025821

`A006450(A132090(A280081(n+1)-(n+1)))`
-/

namespace A280080.P8052424488696025821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (A132090 (A280081 (n + 1) - (n + 1 : ℤ)).toNat).toNat

end

end A280080.P8052424488696025821

/-!
# A280081: Upper ends of record gaps between prime-indexed primes.

The programs for A280081, there is no canonical definition to state claims against.
-/

/-! ## A280081.P3511782579312723243

`A280082(n+1)+A280080(n+1)`
-/

namespace A280081.P3511782579312723243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280082 (n + 1) + A280080 (n + 1)

end

end A280081.P3511782579312723243

/-! ## A280081.P1504075595517763182

`A280080(n+1)+record[A006450(n+2)-A006450(n+1)]`
-/

namespace A280081.P1504075595517763182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 2) - A006450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280080 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280081.P1504075595517763182

/-! ## A280081.P11502408308630909129

`A280080(n+1)+record[A073131(n+1)]`
-/

namespace A280081.P11502408308630909129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073131 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280080 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280081.P11502408308630909129

/-! ## A280081.P15289549325659163614

`A280080(n+1)+record[Δ[A006450(n+1)]]`
-/

namespace A280081.P15289549325659163614
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280080 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280081.P15289549325659163614

/-! ## A280081.P15051486058769201278

`A280080(n+1)+record[Δ[A262021(n+1)]+1]`
-/

namespace A280081.P15051486058769201278
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262021 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280080 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280081.P15051486058769201278

/-!
# A280082: Record gaps between prime-indexed primes.

The programs for A280082, there is no canonical definition to state claims against.
-/

/-! ## A280082.P9765176932751346277

`A280081(n+1)-A280080(n+1)`
-/

namespace A280082.P9765176932751346277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280081 (n + 1) - A280080 (n + 1)

end

end A280082.P9765176932751346277

/-! ## A280082.P11679395162480151176

`record[A006450(n+2)-A006450(n+1)]`
-/

namespace A280082.P11679395162480151176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 2) - A006450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280082.P11679395162480151176

/-! ## A280082.P5961134176808147759

`record[A073131(n+1)]`
-/

namespace A280082.P5961134176808147759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073131 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280082.P5961134176808147759

/-! ## A280082.P12440873959874968742

`record[Δ[A006450(n+1)]]`
-/

namespace A280082.P12440873959874968742
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006450 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280082.P12440873959874968742

/-! ## A280082.P15634948000647720392

`record[Δ[A141138(n+1)]]`
-/

namespace A280082.P15634948000647720392
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141138 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280082.P15634948000647720392

/-!
# A280083: Numbers k such that (2^k + 1)/(2 - (-1)^k) is a prime.

The programs for A280083, there is no canonical definition to state claims against.
-/

/-! ## A280083.P9471943926668836370

`eq[A000034(n), A054992(A028310(n))]`
-/

namespace A280083.P9471943926668836370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054992 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A280083.P9471943926668836370

/-! ## A280083.P3199813265183333063

`eq[A000034(n), A046799(A060000(n+1))]`
-/

namespace A280083.P3199813265183333063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046799 (A060000 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A280083.P3199813265183333063

/-! ## A280083.P10164689545060840186

`eq[A000034(n), A054992(A233583(n+1))]`
-/

namespace A280083.P10164689545060840186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054992 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A280083.P10164689545060840186

/-! ## A280083.P5645257950656263284

`record[lcm(2, n)/A000010(A046798(n))]`
-/

namespace A280083.P5645257950656263284
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / (A000010 (A046798 n).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A280083.P5645257950656263284

/-! ## A280083.P3146930317147747905

`eq[A000010(A046798(n)), A000034(n)]`
-/

namespace A280083.P3146930317147747905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A046798 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A280083.P3146930317147747905

/-!
# A280084: 1 together with the Pythagorean primes.

The programs for A280084, the canonical program `A280084.P16125585662034977001` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280084 has offset 1).

The definition of A280084 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280084.P3015195056962440038

`lcm(2, A002313(n+1))/2`
-/

namespace A280084.P3015195056962440038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A002313 (n + 1)) : ℚ) / 2

end

end A280084.P3015195056962440038

namespace A280084

/-- `lcm(2, A002313(n+1))/2` -/
def P3015195056962440038.Spec : Prop :=
  ∀ n, P3015195056962440038.a n = (A280084 (n + 1) : ℚ)

end A280084

/-! ## A280084.P9262279020069383051

`A002144(n)%(6*a(n-1))` with `a(0)=1`
-/

namespace A280084.P9262279020069383051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (A002144 n) (6 * a (n - 1))

end

end A280084.P9262279020069383051

namespace A280084

/-- `A002144(n)%(6*a(n-1))` -/
def P9262279020069383051.Spec : Prop :=
  ∀ n, P9262279020069383051.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P16125585662034977001

`A002313(n+1)-A000007(n)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A280084

/-- `A002313(n+1)-A000007(n)` -/
def P16125585662034977001.Spec : Prop :=
  ∀ n, P16125585662034977001.a n = A280084 (n + 1)

theorem P16125585662034977001.correct : P16125585662034977001.Spec := by
  intro n
  simp only [A280084, Nat.add_sub_cancel]

end A280084

/-! ## A280084.P11071322788619053493

`A002313(n+1)/A054977(n)`
-/

namespace A280084.P11071322788619053493
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002313 (n + 1) : ℚ) / (A054977 n : ℚ)

end

end A280084.P11071322788619053493

namespace A280084

/-- `A002313(n+1)/A054977(n)` -/
def P11071322788619053493.Spec : Prop :=
  ∀ n, P11071322788619053493.a n = (A280084 (n + 1) : ℚ)

end A280084

/-! ## A280084.P12768051402288609144

`A002144(n*a(A000038(n)))` with `a(0)=1`
-/

namespace A280084.P12768051402288609144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002144 ((n : ℤ) * a (A000038 n).toNat).toNat

end

end A280084.P12768051402288609144

namespace A280084

/-- `A002144(n*a(A000038(n)))` -/
def P12768051402288609144.Spec : Prop :=
  ∀ n, P12768051402288609144.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P14733309392545736223

`A002313(n+1)^abs(A062157(n))`
-/

namespace A280084.P14733309392545736223
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002313 (n + 1) : ℚ) ^ (|A062157 n| : ℤ)

end

end A280084.P14733309392545736223

namespace A280084

/-- `A002313(n+1)^abs(A062157(n))` -/
def P14733309392545736223.Spec : Prop :=
  ∀ n, P14733309392545736223.a n = (A280084 (n + 1) : ℚ)

end A280084

/-! ## A280084.P12152834596170776409

`C(A002313(n+1), abs(A057428(n)))`
-/

namespace A280084.P12152834596170776409
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A002313 (n + 1)).toNat |A057428 n|.toNat

end

end A280084.P12152834596170776409

namespace A280084

/-- `C(A002313(n+1), abs(A057428(n)))` -/
def P12152834596170776409.Spec : Prop :=
  ∀ n, (P12152834596170776409.a n : ℤ) = A280084 (n + 1)

end A280084

/-! ## A280084.P14310811348056124031

`C(A002313(n+1), log2(A040000(n)))`
-/

namespace A280084.P14310811348056124031
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A002313 (n + 1)).toNat (SequenceMachineLib.roundAway (Real.logb 2 (A040000 n : ℝ))).toNat

end

end A280084.P14310811348056124031

namespace A280084

/-- `C(A002313(n+1), log2(A040000(n)))` -/
def P14310811348056124031.Spec : Prop :=
  ∀ n, (P14310811348056124031.a n : ℤ) = A280084 (n + 1)

end A280084

/-! ## A280084.P12506810777600329787

`A002313(n+1)-A036987(2*n)`
-/

namespace A280084.P12506810777600329787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1) - A036987 (2 * n)

end

end A280084.P12506810777600329787

namespace A280084

/-- `A002313(n+1)-A036987(2*n)` -/
def P12506810777600329787.Spec : Prop :=
  ∀ n, P12506810777600329787.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P14457664625551315426

`gcd(A002313(n+1), A034954(n+1))`
-/

namespace A280084.P14457664625551315426
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002313 (n + 1)) (A034954 (n + 1))

end

end A280084.P14457664625551315426

namespace A280084

/-- `gcd(A002313(n+1), A034954(n+1))` -/
def P14457664625551315426.Spec : Prop :=
  ∀ n, (P14457664625551315426.a n : ℤ) = A280084 (n + 1)

end A280084

/-! ## A280084.P14898076508175685388

`min(A000578(n+1), A002313(n+1))`
-/

namespace A280084.P14898076508175685388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A000578 (n + 1)) (A002313 (n + 1))

end

end A280084.P14898076508175685388

namespace A280084

/-- `min(A000578(n+1), A002313(n+1))` -/
def P14898076508175685388.Spec : Prop :=
  ∀ n, P14898076508175685388.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P5941395653255802821

`A002313(n+1)-A295405(2*n+1)`
-/

namespace A280084.P5941395653255802821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1) - A295405 (2 * n + 1)

end

end A280084.P5941395653255802821

namespace A280084

/-- `A002313(n+1)-A295405(2*n+1)` -/
def P5941395653255802821.Spec : Prop :=
  ∀ n, P5941395653255802821.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P9260942892848991928

`A002313(n+1)-A005153(n+1)%2`
-/

namespace A280084.P9260942892848991928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1) - Int.tmod (A005153 (n + 1)) 2

end

end A280084.P9260942892848991928

namespace A280084

/-- `A002313(n+1)-A005153(n+1)%2` -/
def P9260942892848991928.Spec : Prop :=
  ∀ n, P9260942892848991928.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P4041660540127754261

`A002313(n+1)-A010052(n+1)*A010052(n)`
-/

namespace A280084.P4041660540127754261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1) - A010052 (n + 1) * A010052 n

end

end A280084.P4041660540127754261

namespace A280084

/-- `A002313(n+1)-A010052(n+1)*A010052(n)` -/
def P4041660540127754261.Spec : Prop :=
  ∀ n, P4041660540127754261.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P311990714357462855

`A002313(n+1)+A045375(n+1)-A007645(n+1)`
-/

namespace A280084.P311990714357462855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1) + (A045375 (n + 1) - A007645 (n + 1))

end

end A280084.P311990714357462855

namespace A280084

/-- `A002313(n+1)+A045375(n+1)-A007645(n+1)` -/
def P311990714357462855.Spec : Prop :=
  ∀ n, P311990714357462855.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P9069572937133025347

`A002313(n+1)+A139831(n+1)-A107169(n+1)`
-/

namespace A280084.P9069572937133025347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1) + (A139831 (n + 1) - A107169 (n + 1))

end

end A280084.P9069572937133025347

namespace A280084

/-- `A002313(n+1)+A139831(n+1)-A107169(n+1)` -/
def P9069572937133025347.Spec : Prop :=
  ∀ n, P9069572937133025347.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P6008852333657760726

`A002313(n+1)-A008683(n+1)*A304819(n+1)`
-/

namespace A280084.P6008852333657760726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1) - A008683 (n + 1) * A304819 (n + 1)

end

end A280084.P6008852333657760726

namespace A280084

/-- `A002313(n+1)-A008683(n+1)*A304819(n+1)` -/
def P6008852333657760726.Spec : Prop :=
  ∀ n, P6008852333657760726.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P14418050220347200789

`A154955(n+2)+A002313(n+1)`
-/

namespace A280084.P14418050220347200789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154955 (n + 2) + A002313 (n + 1)

end

end A280084.P14418050220347200789

namespace A280084

/-- `A154955(n+2)+A002313(n+1)` -/
def P14418050220347200789.Spec : Prop :=
  ∀ n, P14418050220347200789.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P5420525229784960586

`min(A000583(n+1), A002313(n+1))`
-/

namespace A280084.P5420525229784960586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A000583 (n + 1)) (A002313 (n + 1))

end

end A280084.P5420525229784960586

namespace A280084

/-- `min(A000583(n+1), A002313(n+1))` -/
def P5420525229784960586.Spec : Prop :=
  ∀ n, P5420525229784960586.a n = A280084 (n + 1)

end A280084

/-! ## A280084.P3177539094593441321

`A002313(n+1)+A006005(n+1)-A008578(n+2)`
-/

namespace A280084.P3177539094593441321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1) + (A006005 (n + 1) - A008578 (n + 2))

end

end A280084.P3177539094593441321

namespace A280084

/-- `A002313(n+1)+A006005(n+1)-A008578(n+2)` -/
def P3177539094593441321.Spec : Prop :=
  ∀ n, P3177539094593441321.a n = A280084 (n + 1)

end A280084

/-!
# A280085: Partial sums of A206032 (Product_{d|n} sigma(d)).

The programs for A280085, the canonical program `A280085.P7380611703245399481` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280085 has offset 1).

The definition of A280085 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3359 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A280085.P7380611703245399481

`∑[A206032(1+n)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A280085

/-- `∑[A206032(1+n)]` -/
def P7380611703245399481.Spec : Prop :=
  ∀ n, P7380611703245399481.a n = A280085 (n + 1)

theorem P7380611703245399481.correct : P7380611703245399481.Spec := by
  intro n
  simp only [A280085, Nat.add_sub_cancel]

end A280085

/-! ## A280085.P11184822464923298823

`∑[∏{d}[1+n, A000203(#)]]`
-/

namespace A280085.P11184822464923298823
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), A000203 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280085.P11184822464923298823

namespace A280085

/-- `∑[∏{d}[1+n, A000203(#)]]` -/
def P11184822464923298823.Spec : Prop :=
  ∀ n, P11184822464923298823.a n = A280085 (n + 1)

end A280085

/-! ## A280085.P14395294730612225398

`∑[∏{d}[n+1, sqrt(A072861(#))]]`
-/

namespace A280085.P14395294730612225398
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), Real.sqrt (A072861 d : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280085.P14395294730612225398

namespace A280085

/-- `∑[∏{d}[n+1, sqrt(A072861(#))]]` -/
def P14395294730612225398.Spec : Prop :=
  ∀ n, P14395294730612225398.a n = (A280085 (n + 1) : ℝ)

end A280085

/-! ## A280085.P4386476406645312951

`A206032(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A280085.P4386476406645312951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A206032 (n + 1) + a (n - 1)

end

end A280085.P4386476406645312951

namespace A280085

/-- `A206032(n+1)+a(n-1)` -/
def P4386476406645312951.Spec : Prop :=
  ∀ n, P4386476406645312951.a n = A280085 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4386476406645312951.correct : P4386476406645312951.Spec := by
  sequence_tactic Tactics.offset_window_closers [A280085] [A280085.P4386476406645312951.a, A280085.P7380611703245399481.f1, A280085.P7380611703245399481.a] []

end A280085

/-! ## A280085.P4529048584931313029

`∑[A324987(n+1)/A211776(n+1)]`
-/

namespace A280085.P4529048584931313029
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324987 (n + 1) : ℚ) / (A211776 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280085.P4529048584931313029

namespace A280085

/-- `∑[A324987(n+1)/A211776(n+1)]` -/
def P4529048584931313029.Spec : Prop :=
  ∀ n, P4529048584931313029.a n = (A280085 (n + 1) : ℚ)

end A280085

/-! ## A280085.P8383785262135531512

`∑[A334491(n+1)/A007955(n+1)*A334805(n+1)]`
-/

namespace A280085.P8383785262135531512
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A334491 (n + 1) : ℚ) / (A007955 (n + 1) : ℚ) * (A334805 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280085.P8383785262135531512

namespace A280085

/-- `∑[A334491(n+1)/A007955(n+1)*A334805(n+1)]` -/
def P8383785262135531512.Spec : Prop :=
  ∀ n, P8383785262135531512.a n = (A280085 (n + 1) : ℚ)

end A280085

/-!
# A280086: Partial products of A206032 (Product_{d|n} sigma(d)).

The programs for A280086, there is no canonical definition to state claims against.
-/

/-! ## A280086.P13715603520138029572

`∏[A206031(n+1)]`
-/

namespace A280086.P13715603520138029572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206031 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280086.P13715603520138029572

/-! ## A280086.P11214254441095600514

`∏[A206032(1+n)]`
-/

namespace A280086.P11214254441095600514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206032 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280086.P11214254441095600514

/-! ## A280086.P6603201868640242442

`∏[∏{d}[n+1, A000203(#)]]`
-/

namespace A280086.P6603201868640242442
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), A000203 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280086.P6603201868640242442

/-! ## A280086.P17159170938963672853

`∏[∏{d}[n+1, A097012(#)]]`
-/

namespace A280086.P17159170938963672853
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), A097012 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A280086.P17159170938963672853

/-! ## A280086.P497157376679435425

`A206032(n+1)*a(n-1)` with `a(0)=1`
-/

namespace A280086.P497157376679435425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A206032 (n + 1) * a (n - 1)

end

end A280086.P497157376679435425

/-!
# A280087: Numbers n such that Product_{d|n} sigma(d) = Product_{d|n+1} sigma(d).

The programs for A280087, there is no canonical definition to state claims against.
-/

/-! ## A280087.P14894582777915903248

`∩[A002961(n+1), A064348(n+1)]`
-/

namespace A280087.P14894582777915903248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064348 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280087.P14894582777915903248

/-! ## A280087.P15727789778351646230

`∩[A054004(n+1), A063964(n+1)]`
-/

namespace A280087.P15727789778351646230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063964 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280087.P15727789778351646230

/-! ## A280087.P3712038378639715845

`∩[A054004(n+1), A064125(n+1)]`
-/

namespace A280087.P3712038378639715845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280087.P3712038378639715845

/-! ## A280087.P907998948506561563

`∩[A054004(n+1), A064348(n+1)]`
-/

namespace A280087.P907998948506561563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064348 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280087.P907998948506561563

/-! ## A280087.P7703601293157553000

`∩[A054004(n+1), A064729(n+1)]`
-/

namespace A280087.P7703601293157553000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054004 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064729 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A280087.P7703601293157553000

/-!
# A280088: Expansion of Product_{k>=1} 1/(1 - x^k)^(k!!).

The programs for A280088, there is no canonical definition to state claims against.
-/

/-! ## A280088.P917743606737907105

`A190900(ceil(2^(n-1)))-∑[log2(gcd(2, n))]`
-/

namespace A280088.P917743606737907105
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A190900 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat : ℝ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280088.P917743606737907105

/-! ## A280088.P5443534991086170655

`n-(1-A326669(a(n-1)+val(n, 2)))` with `a(0)=1`
-/

namespace A280088.P5443534991086170655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) - (1 - A326669 (a (n - 1) + (SequenceMachineLib.valuation n 2 : ℤ)).toNat)

end

end A280088.P5443534991086170655

/-! ## A280088.P1164394243049848316

`A356081(A384820(n))`
-/

namespace A280088.P1164394243049848316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356081 (A384820 n).toNat

end

end A280088.P1164394243049848316

/-!
# A280089: a(n) = 4*n^3 - 3*n + 1.

The programs for A280089, the canonical program `A280089.P6118679900806487457` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280089 has offset 0).

The definition of A280089 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*n^3-3*n+1` (program `A280089.P6118679900806487457`, by `A280089.P6118679900806487457.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A280089.P7398444898319583861

`(2*n-1)²*(n+1)`
-/

namespace A280089.P7398444898319583861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℤ) - 1) ^ 2 * (n + 1 : ℤ)

end

end A280089.P7398444898319583861

namespace A280089

/-- `(2*n-1)²*(n+1)` -/
def P7398444898319583861.Spec : Prop :=
  ∀ n, P7398444898319583861.a n = A280089 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7398444898319583861.correct : P7398444898319583861.Spec := by
  intro n
  simp only [A280089, Nat.add_sub_cancel, A280089.P7398444898319583861.a, A280089.P6118679900806487457.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A280089

/-! ## A280089.P8653310893881650044

`ogf((1-2x+25x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A280089.P8653310893881650044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 25] [1, -4, 6, -4, 1] n

end

end A280089.P8653310893881650044

namespace A280089

/-- `ogf((1-2x+25x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P8653310893881650044.Spec : Prop :=
  ∀ n, P8653310893881650044.a n = A280089 n

/-- Found by the tactic `generating_function`. -/
theorem P8653310893881650044.correct : P8653310893881650044.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A280089, Nat.add_sub_cancel, A280089.P8653310893881650044.a, A280089.P6118679900806487457.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A280089

/-! ## A280089.P6118679900806487457

`4*n^3-3*n+1`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A280089

/-- `4*n^3-3*n+1` -/
def P6118679900806487457.Spec : Prop :=
  ∀ n, P6118679900806487457.a n = A280089 n

theorem P6118679900806487457.correct : P6118679900806487457.Spec := by
  intro n
  simp only [A280089]

end A280089

/-! ## A280089.P14312038873501401162

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=27, a(3)=100`
-/

namespace A280089.P14312038873501401162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 27, 100] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A280089.P14312038873501401162

namespace A280089

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P14312038873501401162.Spec : Prop :=
  ∀ n, P14312038873501401162.a n = A280089 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14312038873501401162.correct : P14312038873501401162.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A280089, Nat.add_sub_cancel, A280089.P14312038873501401162.a, A280089.P6118679900806487457.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A280089, Nat.add_sub_cancel, A280089.P14312038873501401162.a, A280089.P6118679900806487457.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A280089

/-! ## A280089.P11198738166332140068

`∑[1+24*C(n, 2)]`
-/

namespace A280089.P11198738166332140068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 24 * Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280089.P11198738166332140068

namespace A280089

/-- `∑[1+24*C(n, 2)]` -/
def P11198738166332140068.Spec : Prop :=
  ∀ n, (P11198738166332140068.a n : ℤ) = A280089 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11198738166332140068.correct : P11198738166332140068.Spec := by
  sequence_tactic Tactics.keepers_merged [A280089] [A280089.P11198738166332140068.f1, A280089.P11198738166332140068.a, A280089.P6118679900806487457.a] []

end A280089

/-! ## A280089.P92879531054359045

`∑[xor(1, 24*C(n, 2))]`
-/

namespace A280089.P92879531054359045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (24 * Nat.choose n 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280089.P92879531054359045

namespace A280089

/-- `∑[xor(1, 24*C(n, 2))]` -/
def P92879531054359045.Spec : Prop :=
  ∀ n, (P92879531054359045.a n : ℤ) = A280089 n

end A280089

/-! ## A280089.P3516341871529866585

`∑[∑[a(n-1)+24]]` with `a(0)=1, a(1)=0`
-/

namespace A280089.P3516341871529866585
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  f2 (n - 1) + 24

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280089.P3516341871529866585

namespace A280089

/-- `∑[∑[a(n-1)+24]]` -/
def P3516341871529866585.Spec : Prop :=
  ∀ n, (P3516341871529866585.a n : ℤ) = A280089 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3516341871529866585.correct : P3516341871529866585.Spec := by
  sequence_tactic Tactics.keepers_merged [A280089] [A280089.P3516341871529866585.f2, A280089.P3516341871529866585.f1, A280089.P3516341871529866585.a, A280089.P6118679900806487457.a] []

end A280089

/-! ## A280089.P14735601334234237305

`∑[lcm(2, (n-1)*12*n)+1]`
-/

namespace A280089.P14735601334234237305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (((n : ℤ) - 1) * (12 * n : ℤ)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280089.P14735601334234237305

namespace A280089

/-- `∑[lcm(2, (n-1)*12*n)+1]` -/
def P14735601334234237305.Spec : Prop :=
  ∀ n, (P14735601334234237305.a n : ℤ) = A280089 n

end A280089

/-! ## A280089.P11221202327385033682

`lcm((2*n+1)*(2*n+1)*(n-1)+2, n+1)`
-/

namespace A280089.P11221202327385033682
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((2 * n + 1 : ℤ) * ((2 * n + 1 : ℤ) * ((n : ℤ) - 1)) + 2) (n + 1 : ℤ)

end

end A280089.P11221202327385033682

namespace A280089

/-- `lcm((2*n+1)*(2*n+1)*(n-1)+2, n+1)` -/
def P11221202327385033682.Spec : Prop :=
  ∀ n, (P11221202327385033682.a n : ℤ) = A280089 n

end A280089

/-! ## A280089.P14749108090697796649

`∑[A064200(n)+1]`
-/

namespace A280089.P14749108090697796649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064200 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280089.P14749108090697796649

namespace A280089

/-- `∑[A064200(n)+1]` -/
def P14749108090697796649.Spec : Prop :=
  ∀ n, P14749108090697796649.a n = A280089 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14749108090697796649.correct : P14749108090697796649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280089] [A280089.P14749108090697796649.f1, A280089.P14749108090697796649.a, A280089.P6118679900806487457.a] [A064200, A064200.P18272209519029569283.a]

end A280089

/-! ## A280089.P70171011224497008

`(A369922(n)+3)/2`
-/

namespace A280089.P70171011224497008
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A369922 n + 3 : ℚ) / 2

end

end A280089.P70171011224497008

namespace A280089

/-- `(A369922(n)+3)/2` -/
def P70171011224497008.Spec : Prop :=
  ∀ n, P70171011224497008.a n = (A280089 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P70171011224497008.correct : P70171011224497008.Spec := by
  intro n
  simp only [A280089, Nat.add_sub_cancel, A280089.P70171011224497008.a, A280089.P6118679900806487457.a, A369922, A369922.P11658645378781673811.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280089

/-! ## A280089.P3821771433591279416

`A123198(n)/(n+1)`
-/

namespace A280089.P3821771433591279416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123198 n : ℚ) / (n + 1 : ℚ)

end

end A280089.P3821771433591279416

namespace A280089

/-- `A123198(n)/(n+1)` -/
def P3821771433591279416.Spec : Prop :=
  ∀ n, P3821771433591279416.a n = (A280089 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3821771433591279416.correct : P3821771433591279416.Spec := by
  intro n
  simp only [A280089, Nat.add_sub_cancel, A280089.P3821771433591279416.a, A280089.P6118679900806487457.a, A123198, A123198.P11688853995310839355.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A280089

/-! ## A280089.P13696745214564654363

`∑[A255185(n)+1-n]`
-/

namespace A280089.P13696745214564654363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255185 n + (1 - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280089.P13696745214564654363

namespace A280089

/-- `∑[A255185(n)+1-n]` -/
def P13696745214564654363.Spec : Prop :=
  ∀ n, P13696745214564654363.a n = A280089 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13696745214564654363.correct : P13696745214564654363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280089] [A280089.P13696745214564654363.f1, A280089.P13696745214564654363.a, A280089.P6118679900806487457.a] [A255185, A255185.P14062524724034212959.a]

end A280089

/-! ## A280089.P6813349566220525975

`A069190(n)+a(n-1)` with `a(0)=1`
-/

namespace A280089.P6813349566220525975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A069190 n + a (n - 1)

end

end A280089.P6813349566220525975

namespace A280089

/-- `A069190(n)+a(n-1)` -/
def P6813349566220525975.Spec : Prop :=
  ∀ n, P6813349566220525975.a n = A280089 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6813349566220525975.correct : P6813349566220525975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A280089] [A280089.P6813349566220525975.a, A280089.P6118679900806487457.a] [A069190, A069190.P7174808803043212073.a]

end A280089

/-! ## A280089.P258867450544276900

`xor(A038712(n+1), A144129(n))`
-/

namespace A280089.P258867450544276900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A038712 (n + 1)) (A144129 n)

end

end A280089.P258867450544276900

namespace A280089

/-- `xor(A038712(n+1), A144129(n))` -/
def P258867450544276900.Spec : Prop :=
  ∀ n, P258867450544276900.a n = A280089 n

end A280089

/-! ## A280089.P7460344158229819117

`∑{#}[n, (n-1+#+#)*(2*n-1)]`
-/

namespace A280089.P7460344158229819117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((n : ℤ) - 1 + (k : ℤ) + (k : ℤ)) * ((2 * n : ℤ) - 1)

end

end A280089.P7460344158229819117

namespace A280089

/-- `∑{#}[n, (n-1+#+#)*(2*n-1)]` -/
def P7460344158229819117.Spec : Prop :=
  ∀ n, P7460344158229819117.a n = A280089 n

end A280089

/-! ## A280089.P18135883315486588027

`∑[A017533(n²-n)]`
-/

namespace A280089.P18135883315486588027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017533 (n ^ 2 - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A280089.P18135883315486588027

namespace A280089

/-- `∑[A017533(n²-n)]` -/
def P18135883315486588027.Spec : Prop :=
  ∀ n, P18135883315486588027.a n = A280089 n

end A280089

/-!
# A280091: Pierce Expansion of tanh(1).

The programs for A280091, there is no canonical definition to state claims against.
-/

/-! ## A280091.P10488630136609069049

`A015948(A054602(n))`
-/

namespace A280091.P10488630136609069049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015948 (A054602 n).toNat

end

end A280091.P10488630136609069049

/-!
# A280097: Sum of the divisors of 24*n - 1.

The programs for A280097, the canonical program `A280097.P3682465358543759489` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280097 has offset 1).

The definition of A280097 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280097.P3682465358543759489

`A000203(24*(n+1)-1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A280097

/-- `A000203(24*(n+1)-1)` -/
def P3682465358543759489.Spec : Prop :=
  ∀ n, P3682465358543759489.a n = A280097 (n + 1)

theorem P3682465358543759489.correct : P3682465358543759489.Spec := by
  intro n
  simp only [A280097, Nat.add_sub_cancel]

end A280097

/-! ## A280097.P8413393320751806649

`∑{d}[23+n*24, #]`
-/

namespace A280097.P8413393320751806649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  23 + n * 24

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A280097.P8413393320751806649

namespace A280097

/-- `∑{d}[23+n*24, #]` -/
def P8413393320751806649.Spec : Prop :=
  ∀ n, (P8413393320751806649.a n : ℤ) = A280097 (n + 1)

end A280097

/-! ## A280097.P11372802935014773894

`24*A280098(n+1)`
-/

namespace A280097.P11372802935014773894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  24 * A280098 (n + 1)

end

end A280097.P11372802935014773894

namespace A280097

/-- `24*A280098(n+1)` -/
def P11372802935014773894.Spec : Prop :=
  ∀ n, P11372802935014773894.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P14564234237954291917

`12*A295012(2*(n+1))`
-/

namespace A280097.P14564234237954291917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A295012 (2 * (n + 1))

end

end A280097.P14564234237954291917

namespace A280097

/-- `12*A295012(2*(n+1))` -/
def P14564234237954291917.Spec : Prop :=
  ∀ n, P14564234237954291917.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P10214381221148302294

`24*(A291900(n+1)+1+n)`
-/

namespace A280097.P10214381221148302294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  24 * (A291900 (n + 1) + 1 + (n : ℤ))

end

end A280097.P10214381221148302294

namespace A280097

/-- `24*(A291900(n+1)+1+n)` -/
def P10214381221148302294.Spec : Prop :=
  ∀ n, P10214381221148302294.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P10591335995138887957

`A008606(A291900(n+1))+A008606(n+1)`
-/

namespace A280097.P10591335995138887957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008606 (A291900 (n + 1)).toNat + A008606 (n + 1)

end

end A280097.P10591335995138887957

namespace A280097

/-- `A008606(A291900(n+1))+A008606(n+1)` -/
def P10591335995138887957.Spec : Prop :=
  ∀ n, P10591335995138887957.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P18108487200912813676

`A008606(A280098(n+1))`
-/

namespace A280097.P18108487200912813676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008606 (A280098 (n + 1)).toNat

end

end A280097.P18108487200912813676

namespace A280097

/-- `A008606(A280098(n+1))` -/
def P18108487200912813676.Spec : Prop :=
  ∀ n, P18108487200912813676.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P17077572252723917336

`A008588(A098098(A016789(n)+n+1))`
-/

namespace A280097.P17077572252723917336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 (A098098 (A016789 n + (n + 1 : ℤ)).toNat).toNat

end

end A280097.P17077572252723917336

namespace A280097

/-- `A008588(A098098(A016789(n)+n+1))` -/
def P17077572252723917336.Spec : Prop :=
  ∀ n, P17077572252723917336.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P14896500943757515519

`A239053(6*(n+1))`
-/

namespace A280097.P14896500943757515519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239053 (6 * (n + 1))

end

end A280097.P14896500943757515519

namespace A280097

/-- `A239053(6*(n+1))` -/
def P14896500943757515519.Spec : Prop :=
  ∀ n, P14896500943757515519.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P2390861478680641333

`A008438(12*n+11)`
-/

namespace A280097.P2390861478680641333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008438 (12 * n + 11)

end

end A280097.P2390861478680641333

namespace A280097

/-- `A008438(12*n+11)` -/
def P2390861478680641333.Spec : Prop :=
  ∀ n, P2390861478680641333.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P4535096600387919431

`A366442(8*(n+1))`
-/

namespace A280097.P4535096600387919431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366442 (8 * (n + 1))

end

end A280097.P4535096600387919431

namespace A280097

/-- `A366442(8*(n+1))` -/
def P4535096600387919431.Spec : Prop :=
  ∀ n, P4535096600387919431.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P15045787105339601147

`A144615(A004771(n))`
-/

namespace A280097.P15045787105339601147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144615 (A004771 n).toNat

end

end A280097.P15045787105339601147

namespace A280097

/-- `A144615(A004771(n))` -/
def P15045787105339601147.Spec : Prop :=
  ∀ n, P15045787105339601147.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P3492972084100106324

`A185717(3*Δ[n*(2*n+1)]+2)`
-/

namespace A280097.P3492972084100106324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185717 (3 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) + 2).toNat

end

end A280097.P3492972084100106324

namespace A280097

/-- `A185717(3*Δ[n*(2*n+1)]+2)` -/
def P3492972084100106324.Spec : Prop :=
  ∀ n, P3492972084100106324.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P3653454588909710101

`A000593(24*n+23)`
-/

namespace A280097.P3653454588909710101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (24 * n + 23)

end

end A280097.P3653454588909710101

namespace A280097

/-- `A000593(24*n+23)` -/
def P3653454588909710101.Spec : Prop :=
  ∀ n, P3653454588909710101.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P685926712178444204

`A002129(22*(n+1)+2*n+1)`
-/

namespace A280097.P685926712178444204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002129 (22 * (n + 1) + (2 * n + 1))

end

end A280097.P685926712178444204

namespace A280097

/-- `A002129(22*(n+1)+2*n+1)` -/
def P685926712178444204.Spec : Prop :=
  ∀ n, P685926712178444204.a n = A280097 (n + 1)

end A280097

/-! ## A280097.P14060337076420297106

`A215947(A007310(8*(n+1)))`
-/

namespace A280097.P14060337076420297106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215947 (A007310 (8 * (n + 1))).toNat

end

end A280097.P14060337076420297106

namespace A280097

/-- `A215947(A007310(8*(n+1)))` -/
def P14060337076420297106.Spec : Prop :=
  ∀ n, P14060337076420297106.a n = A280097 (n + 1)

end A280097

/-!
# A280098: The sum of the divisors of 24*n - 1, divided by 24.

The programs for A280098, the canonical program `A280098.P5959995611617743735` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A280098 has offset 1).

The definition of A280098 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A280098.P5959995611617743735

`A280097(n+1)/24`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A280098

/-- `A280097(n+1)/24` -/
def P5959995611617743735.Spec : Prop :=
  ∀ n, P5959995611617743735.a n = (A280098 (n + 1) : ℚ)

end A280098

/-! ## A280098.P4752291616368525621

`A000203(24*(n+1)-1)/24`
-/

namespace A280098.P4752291616368525621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (24 * (n + 1) - 1) : ℚ) / 24

end

end A280098.P4752291616368525621

namespace A280098

/-- `A000203(24*(n+1)-1)/24` -/
def P4752291616368525621.Spec : Prop :=
  ∀ n, P4752291616368525621.a n = (A280098 (n + 1) : ℚ)

end A280098

/-! ## A280098.P7717457058352075801

`A295012(2*(1+n))/2`
-/

namespace A280098.P7717457058352075801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295012 (2 * (1 + n)) : ℚ) / 2

end

end A280098.P7717457058352075801

namespace A280098

/-- `A295012(2*(1+n))/2` -/
def P7717457058352075801.Spec : Prop :=
  ∀ n, P7717457058352075801.a n = (A280098 (n + 1) : ℚ)

end A280098

/-! ## A280098.P8951396623607859149

`A291900(1+n)+1+n`
-/

namespace A280098.P8951396623607859149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291900 (1 + n) + (1 + n : ℤ)

end

end A280098.P8951396623607859149

namespace A280098

/-- `A291900(1+n)+1+n` -/
def P8951396623607859149.Spec : Prop :=
  ∀ n, P8951396623607859149.a n = A280098 (n + 1)

end A280098

/-! ## A280098.P4826847105391953192

`A258835(3*n+2)/3`
-/

namespace A280098.P4826847105391953192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258835 (3 * n + 2) : ℚ) / 3

end

end A280098.P4826847105391953192

namespace A280098

/-- `A258835(3*n+2)/3` -/
def P4826847105391953192.Spec : Prop :=
  ∀ n, P4826847105391953192.a n = (A280098 (n + 1) : ℚ)

end A280098

/-! ## A280098.P18331757203126272352

`A004525(A295012(2*(n+1)))`
-/

namespace A280098.P18331757203126272352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A295012 (2 * (n + 1))).toNat

end

end A280098.P18331757203126272352

namespace A280098

/-- `A004525(A295012(2*(n+1)))` -/
def P18331757203126272352.Spec : Prop :=
  ∀ n, P18331757203126272352.a n = A280098 (n + 1)

end A280098

/-! ## A280098.P12154600548683852925

`A008619(A295012(2*(n+1))-1)`
-/

namespace A280098.P12154600548683852925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A295012 (2 * (n + 1)) - 1).toNat

end

end A280098.P12154600548683852925

namespace A280098

/-- `A008619(A295012(2*(n+1))-1)` -/
def P12154600548683852925.Spec : Prop :=
  ∀ n, P12154600548683852925.a n = A280098 (n + 1)

end A280098

/-! ## A280098.P17532418000158582142

`A194698(A280097(n+1))`
-/

namespace A280098.P17532418000158582142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194698 (A280097 (n + 1)).toNat

end

end A280098.P17532418000158582142

namespace A280098

/-- `A194698(A280097(n+1))` -/
def P17532418000158582142.Spec : Prop :=
  ∀ n, P17532418000158582142.a n = A280098 (n + 1)

end A280098

/-!
# A280099: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 334", based on the 5-celled von Neumann neighborhood.

The programs for A280099, there is no canonical definition to state claims against.
-/

/-! ## A280099.P5710979726706457187

`A007088(A281212(n))`
-/

namespace A280099.P5710979726706457187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A281212 n).toNat

end

end A280099.P5710979726706457187

/-! ## A280099.P15651602335638859381

`A256078(A283059(n+1))`
-/

namespace A280099.P15651602335638859381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256078 (A283059 (n + 1)).toNat

end

end A280099.P15651602335638859381

