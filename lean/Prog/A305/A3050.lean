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
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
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
# A305000: Number of labeled antichains of finite sets spanning some subset of {1,...,n} with singleton edges allowed.

The programs for A305000, there is no canonical definition to state claims against.
-/

/-! ## A305000.P2321072700927031452

`2^n*A307249(n)`
-/

namespace A305000.P2321072700927031452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A307249 n

end

end A305000.P2321072700927031452

/-! ## A305000.P13317625289753969556

`A307249(n)*A320487(n)`
-/

namespace A305000.P13317625289753969556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307249 n * A320487 n

end

end A305000.P13317625289753969556

/-! ## A305000.P2996898439117081784

`A307249(n)*A329562(n)`
-/

namespace A305000.P2996898439117081784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307249 n * A329562 n

end

end A305000.P2996898439117081784

/-! ## A305000.P11670801177722680198

`A006126(A111332(n)+n)*2^n`
-/

namespace A305000.P11670801177722680198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006126 (A111332 n + (n : ℤ)).toNat * (2 ^ n : ℤ)

end

end A305000.P11670801177722680198

/-! ## A305000.P15279747386980497607

`(A006126(n)-A111332(n))*2^n`
-/

namespace A305000.P15279747386980497607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006126 n - A111332 n) * (2 ^ n : ℤ)

end

end A305000.P15279747386980497607

/-!
# A305002: Expansion of (1 + 20*x + 30*x^2 + 50*x^3 + 7*x^4 + 10*x^5)/((1 - x)*(1 + x^4)).

The programs for A305002, the canonical program `A305002.P7872995484369043211` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305002 has offset 0).

The definition of A305002 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+20x+30x^2+50x^3+7x^4+10x^5)/(1-x+x^4-x^5))` (program `A305002.P7872995484369043211`, by `A305002.P7872995484369043211.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305002.P7872995484369043211

`ogf((1+20x+30x^2+50x^3+7x^4+10x^5)/(1-x+x^4-x^5))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305002

/-- `ogf((1+20x+30x^2+50x^3+7x^4+10x^5)/(1-x+x^4-x^5))` -/
def P7872995484369043211.Spec : Prop :=
  ∀ n, P7872995484369043211.a n = A305002 n

theorem P7872995484369043211.correct : P7872995484369043211.Spec := by
  intro n
  simp only [A305002]

end A305002

/-!
# A305003: Number of length-n binary words having no subwords that are abelian fourth powers.

The programs for A305003, there is no canonical definition to state claims against.
-/

/-! ## A305003.P4719441757745875337

`A308148(n)-A185284((2-n)²)`
-/

namespace A305003.P4719441757745875337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308148 n - A185284 ((2 - (n : ℤ)) ^ 2).toNat

end

end A305003.P4719441757745875337

/-! ## A305003.P3013942959047182694

`A066635(A000110(n))+A066624(n)`
-/

namespace A305003.P3013942959047182694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066635 (A000110 n).toNat + A066624 n

end

end A305003.P3013942959047182694

/-! ## A305003.P13456676844991229117

`A273154(n)-A185284(A000217(n))`
-/

namespace A305003.P13456676844991229117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273154 n - A185284 (A000217 n).toNat

end

end A305003.P13456676844991229117

/-! ## A305003.P39309595679032908

`A117633(n)-A344022(A291700(n))`
-/

namespace A305003.P39309595679032908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117633 n - A344022 (A291700 n).toNat

end

end A305003.P39309595679032908

/-! ## A305003.P5130351753408999101

`A004185(A164154(n)^A027828(n))`
-/

namespace A305003.P5130351753408999101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004185 (SequenceMachineLib.roundAway ((A164154 n : ℚ) ^ (A027828 n : ℤ))).toNat

end

end A305003.P5130351753408999101

/-!
# A305004: Number of labeled hypertrees (connected acyclic antichains) spanning some subset of {1,...,n} without singleton edges.

The programs for A305004, there is no canonical definition to state claims against.
-/

/-! ## A305004.P10733114888537191218

`A304939(n)-(floor(acot(n))-1)`
-/

namespace A305004.P10733114888537191218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304939 n - (⌊SequenceMachineLib.acot (n : ℝ)⌋ - 1)

end

end A305004.P10733114888537191218

/-! ## A305004.P9754332835013286546

`A304939(round(sqrt(n²+1)))+1`
-/

namespace A305004.P9754332835013286546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304939 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat + 1

end

end A305004.P9754332835013286546

/-! ## A305004.P6038967072826726610

`A304939(n)%A012240(n)+1`
-/

namespace A305004.P6038967072826726610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A304939 n) (A012240 n) + 1

end

end A305004.P6038967072826726610

/-!
# A305005: Number of labeled clutters (connected antichains) spanning some subset of {1,...,n} without singleton edges.

The programs for A305005, there is no canonical definition to state claims against.
-/

/-! ## A305005.P2414899031539224466

`A304986(n)-n`
-/

namespace A305005.P2414899031539224466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304986 n - (n : ℤ)

end

end A305005.P2414899031539224466

/-! ## A305005.P15345180821832799297

`A000372(n)-(A327354(n)+n)`
-/

namespace A305005.P15345180821832799297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000372 n - (A327354 n + (n : ℤ))

end

end A305005.P15345180821832799297

/-! ## A305005.P5262428729803294725

`A014466(n)+1-A327354(n)-n`
-/

namespace A305005.P5262428729803294725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014466 n + (1 - A327354 n) - (n : ℤ)

end

end A305005.P5262428729803294725

/-!
# A305006: Numerators of coefficients in expansion of Sum_{k>=1} x^k/(k*(1 + x^k)).

The programs for A305006, the canonical program `A305006.P10100576833363132034` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305006 has offset 1).

The definition of A305006 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A305006.P16095671233593515485

`A002129(n+1)/A401393(n+1)`
-/

namespace A305006.P16095671233593515485
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002129 (n + 1) : ℚ) / (A401393 (n + 1) : ℚ)

end

end A305006.P16095671233593515485

namespace A305006

/-- `A002129(n+1)/A401393(n+1)` -/
def P16095671233593515485.Spec : Prop :=
  ∀ n, P16095671233593515485.a n = (A305006 (n + 1) : ℚ)

end A305006

/-! ## A305006.P2626976647992377928

`A002129(n+1)/(n+1)*A305007(n+1)`
-/

namespace A305006.P2626976647992377928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002129 (n + 1) : ℚ) / (n + 1 : ℚ) * (A305007 (n + 1) : ℚ)

end

end A305006.P2626976647992377928

namespace A305006

/-- `A002129(n+1)/(n+1)*A305007(n+1)` -/
def P2626976647992377928.Spec : Prop :=
  ∀ n, P2626976647992377928.a n = (A305006 (n + 1) : ℚ)

end A305006

/-! ## A305006.P10100576833363132034

`lcm((n+1)², A326238(n+1))/A162395(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A305006

/-- `lcm((n+1)², A326238(n+1))/A162395(n+1)` -/
def P10100576833363132034.Spec : Prop :=
  ∀ n, P10100576833363132034.a n = (A305006 (n + 1) : ℚ)

end A305006

/-! ## A305006.P4289382110807152107

`A002129(n+1)/gcd(A002129(n+1), A153152(n))`
-/

namespace A305006.P4289382110807152107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002129 (n + 1) : ℚ) / (Int.gcd (A002129 (n + 1)) (A153152 n) : ℚ)

end

end A305006.P4289382110807152107

namespace A305006

/-- `A002129(n+1)/gcd(A002129(n+1), A153152(n))` -/
def P4289382110807152107.Spec : Prop :=
  ∀ n, P4289382110807152107.a n = (A305006 (n + 1) : ℚ)

end A305006

/-! ## A305006.P14246545449768528081

`A002129(n+1)/gcd(A032742(2*(n+1)), A113184(n+1))`
-/

namespace A305006.P14246545449768528081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002129 (n + 1) : ℚ) / (Int.gcd (A032742 (2 * (n + 1))) (A113184 (n + 1)) : ℚ)

end

end A305006.P14246545449768528081

namespace A305006

/-- `A002129(n+1)/gcd(A032742(2*(n+1)), A113184(n+1))` -/
def P14246545449768528081.Spec : Prop :=
  ∀ n, P14246545449768528081.a n = (A305006 (n + 1) : ℚ)

end A305006

/-!
# A305007: Denominators of coefficients in expansion of Sum_{k>=1} x^k/(k*(1 + x^k)).

The programs for A305007, the canonical program `A305007.P6262789419513029025` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305007 has offset 1).

The definition of A305007 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A305007.P8350782285248502714

`(n+1)/A401393(n+1)`
-/

namespace A305007.P8350782285248502714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A401393 (n + 1) : ℚ)

end

end A305007.P8350782285248502714

namespace A305007

/-- `(n+1)/A401393(n+1)` -/
def P8350782285248502714.Spec : Prop :=
  ∀ n, P8350782285248502714.a n = (A305007 (n + 1) : ℚ)

end A305007

/-! ## A305007.P6262789419513029025

`(n+1)/gcd(n+1, A002129(n+1))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A305007

/-- `(n+1)/gcd(n+1, A002129(n+1))` -/
def P6262789419513029025.Spec : Prop :=
  ∀ n, P6262789419513029025.a n = (A305007 (n + 1) : ℚ)

end A305007

/-! ## A305007.P10483600281673666500

`(n+1)/gcd(A002129(n+1), A153152(n))`
-/

namespace A305007.P10483600281673666500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.gcd (A002129 (n + 1)) (A153152 n) : ℚ)

end

end A305007.P10483600281673666500

namespace A305007

/-- `(n+1)/gcd(A002129(n+1), A153152(n))` -/
def P10483600281673666500.Spec : Prop :=
  ∀ n, P10483600281673666500.a n = (A305007 (n + 1) : ℚ)

end A305007

/-! ## A305007.P11790891503715367667

`(n+1)/A002129(n+1)*A305006(n+1)`
-/

namespace A305007.P11790891503715367667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A002129 (n + 1) : ℚ) * (A305006 (n + 1) : ℚ)

end

end A305007.P11790891503715367667

namespace A305007

/-- `(n+1)/A002129(n+1)*A305006(n+1)` -/
def P11790891503715367667.Spec : Prop :=
  ∀ n, P11790891503715367667.a n = (A305007 (n + 1) : ℚ)

end A305007

/-! ## A305007.P1048184932804354907

`lcm(n+1, A002129(n+1))/A113184(n+1)`
-/

namespace A305007.P1048184932804354907
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 1 : ℤ) (A002129 (n + 1)) : ℚ) / (A113184 (n + 1) : ℚ)

end

end A305007.P1048184932804354907

namespace A305007

/-- `lcm(n+1, A002129(n+1))/A113184(n+1)` -/
def P1048184932804354907.Spec : Prop :=
  ∀ n, P1048184932804354907.a n = (A305007 (n + 1) : ℚ)

end A305007

/-! ## A305007.P18010193523025298508

`A000027(n+1)/gcd(A000027(n+1), A058344(n+1))`
-/

namespace A305007.P18010193523025298508
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 1) : ℚ) / (Int.gcd (A000027 (n + 1)) (A058344 (n + 1)) : ℚ)

end

end A305007.P18010193523025298508

namespace A305007

/-- `A000027(n+1)/gcd(A000027(n+1), A058344(n+1))` -/
def P18010193523025298508.Spec : Prop :=
  ∀ n, P18010193523025298508.a n = (A305007 (n + 1) : ℚ)

end A305007

/-! ## A305007.P17404682915418916224

`lcm(A000027(n+1), A113184(n+1))/A113184(n+1)`
-/

namespace A305007.P17404682915418916224
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A000027 (n + 1)) (A113184 (n + 1)) : ℚ) / (A113184 (n + 1) : ℚ)

end

end A305007.P17404682915418916224

namespace A305007

/-- `lcm(A000027(n+1), A113184(n+1))/A113184(n+1)` -/
def P17404682915418916224.Spec : Prop :=
  ∀ n, P17404682915418916224.a n = (A305007 (n + 1) : ℚ)

end A305007

/-!
# A305008: Triangle read by rows of coefficients for functions and generating functions for the number of achiral color patterns (set partitions) for a row or loop of varying length using exactly n colors (sets).

The programs for A305008, there is no canonical definition to state claims against.
-/

/-! ## A305008.P4363318337334889663

`T(n-2,k)+T(n-1,k-1)+(1-row(n))*T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1`
-/

namespace A305008.P4363318337334889663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUpLeft a n + (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A305008.P4363318337334889663

/-!
# A305009: Number of n X n 0..1 arrays with every element unequal to 1, 2, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305009, there is no canonical definition to state claims against.
-/

/-! ## A305009.P15067760661195972425

`A305015(∑[4*n]+1)`
-/

namespace A305009.P15067760661195972425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305015 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A305009.P15067760661195972425

/-! ## A305009.P13951932092567144755

`record[A305015(Δ[A235355(n)])]`
-/

namespace A305009.P13951932092567144755
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305015 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305009.P13951932092567144755

/-! ## A305009.P11736687685858225057

`record[A305015(A330613(n+1))]`
-/

namespace A305009.P11736687685858225057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305015 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305009.P11736687685858225057

/-! ## A305009.P3601618623857314705

`record[A216230(2*n)*A305015(2*n+1)]`
-/

namespace A305009.P3601618623857314705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216230 (2 * n) * A305015 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305009.P3601618623857314705

/-!
# A305010: Number of nX3 0..1 arrays with every element unequal to 1, 2, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305010, there is no canonical definition to state claims against.
-/

/-! ## A305010.P715476874124704052

`A305015(∑[n+2]+4)`
-/

namespace A305010.P715476874124704052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305015 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A305010.P715476874124704052

/-! ## A305010.P17590794499661958022

`record[gcd(A303913(n), A305015(n+1))]`
-/

namespace A305010.P17590794499661958022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A303913 n) (A305015 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305010.P17590794499661958022

/-!
# A305011: Number of nX4 0..1 arrays with every element unequal to 1, 2, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305011, there is no canonical definition to state claims against.
-/

/-! ## A305011.P2281729049817068393

`A305015(∑[n+3]+7)`
-/

namespace A305011.P2281729049817068393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305015 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A305011.P2281729049817068393

/-!
# A305012: Number of nX5 0..1 arrays with every element unequal to 1, 2, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305012, there is no canonical definition to state claims against.
-/

/-! ## A305012.P9296269900336766802

`A305015(∑[n+4]+11)`
-/

namespace A305012.P9296269900336766802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305015 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A305012.P9296269900336766802

/-!
# A305013: Number of nX6 0..1 arrays with every element unequal to 1, 2, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305013, there is no canonical definition to state claims against.
-/

/-! ## A305013.P1665164721650014424

`A305015(A166136(n+4))`
-/

namespace A305013.P1665164721650014424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305015 (A166136 (n + 4)).toNat

end

end A305013.P1665164721650014424

/-! ## A305013.P3068209516157017815

`A305015(A374007(n+1))`
-/

namespace A305013.P3068209516157017815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305015 (A374007 (n + 1)).toNat

end

end A305013.P3068209516157017815

/-!
# A305014: Number of nX7 0..1 arrays with every element unequal to 1, 2, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305014, there is no canonical definition to state claims against.
-/

/-! ## A305014.P225786867176093141

`A305015(A056119(n)+28)`
-/

namespace A305014.P225786867176093141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305015 (A056119 n + 28).toNat

end

end A305014.P225786867176093141

/-! ## A305014.P5610496655505812868

`A305015(A374008(n+1))`
-/

namespace A305014.P5610496655505812868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305015 (A374008 (n + 1)).toNat

end

end A305014.P5610496655505812868

/-!
# A305015: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 1, 2, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305015, there is no canonical definition to state claims against.
-/

/-! ## A305015.P6505662079424669435

`A316648(n+1)-A186034(A022167(n))`
-/

namespace A305015.P6505662079424669435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316648 (n + 1) - A186034 (A022167 n).toNat

end

end A305015.P6505662079424669435

/-! ## A305015.P9466620994911409042

`A316648(n+1)-A184159(A099594(n))`
-/

namespace A305015.P9466620994911409042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316648 (n + 1) - A184159 (A099594 n).toNat

end

end A305015.P9466620994911409042

/-! ## A305015.P3133436607385992351

`A316648(n+1)-A124762(A174545(n))`
-/

namespace A305015.P3133436607385992351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316648 (n + 1) - A124762 (A174545 n).toNat

end

end A305015.P3133436607385992351

/-! ## A305015.P18067984783547807035

`A316648(n+1)-A173920(A173917(n))`
-/

namespace A305015.P18067984783547807035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316648 (n + 1) - A173920 (A173917 n).toNat

end

end A305015.P18067984783547807035

/-! ## A305015.P18068579480028502866

`A316648(n+1)-A173920(A282230(n+1))`
-/

namespace A305015.P18068579480028502866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316648 (n + 1) - A173920 (A282230 (n + 1)).toNat

end

end A305015.P18068579480028502866

/-!
# A305016: Number of n X n 0..1 arrays with every element unequal to 2, 3, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305016, there is no canonical definition to state claims against.
-/

/-! ## A305016.P804349443773076583

`A305022(∑[4*n]+1)`
-/

namespace A305016.P804349443773076583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305022 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A305016.P804349443773076583

/-! ## A305016.P10320017128546785036

`record[A305022(A152271(n²))]`
-/

namespace A305016.P10320017128546785036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305022 (A152271 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305016.P10320017128546785036

/-! ## A305016.P12036461768636494112

`record[A003982(n)*A305022(n+1)]`
-/

namespace A305016.P12036461768636494112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A305022 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305016.P12036461768636494112

/-!
# A305017: Number of nX3 0..1 arrays with every element unequal to 2, 3, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305017, there is no canonical definition to state claims against.
-/

/-! ## A305017.P6324366605941851248

`A305022(∑[n+2]+4)`
-/

namespace A305017.P6324366605941851248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305022 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A305017.P6324366605941851248

/-! ## A305017.P7268738696466625339

`A316686(∑[n+2]+4)`
-/

namespace A305017.P7268738696466625339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316686 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A305017.P7268738696466625339

/-!
# A305018: Number of nX4 0..1 arrays with every element unequal to 2, 3, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305018, there is no canonical definition to state claims against.
-/

/-! ## A305018.P16487773115099196658

`A305022(A374004(n+1))`
-/

namespace A305018.P16487773115099196658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305022 (A374004 (n + 1)).toNat

end

end A305018.P16487773115099196658

/-! ## A305018.P9705802740019386484

`A316686(A141214(n)+7)`
-/

namespace A305018.P9705802740019386484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316686 (A141214 n + 7).toNat

end

end A305018.P9705802740019386484

/-! ## A305018.P9574268491642539930

`A305022(A141214(n+1))`
-/

namespace A305018.P9574268491642539930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305022 (A141214 (n + 1)).toNat

end

end A305018.P9574268491642539930

/-!
# A305019: Number of nX5 0..1 arrays with every element unequal to 2, 3, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305019, there is no canonical definition to state claims against.
-/

/-! ## A305019.P8892546871689509640

`A305022(A374005(n+1))`
-/

namespace A305019.P8892546871689509640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305022 (A374005 (n + 1)).toNat

end

end A305019.P8892546871689509640

/-!
# A305020: Number of nX6 0..1 arrays with every element unequal to 2, 3, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305020, there is no canonical definition to state claims against.
-/

/-! ## A305020.P38350065294264725

`A305022(A374007(n+1))`
-/

namespace A305020.P38350065294264725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305022 (A374007 (n + 1)).toNat

end

end A305020.P38350065294264725

/-!
# A305021: Number of nX7 0..1 arrays with every element unequal to 2, 3, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305021, there is no canonical definition to state claims against.
-/

/-! ## A305021.P7855887654268295101

`A305022(A374008(n+1))`
-/

namespace A305021.P7855887654268295101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305022 (A374008 (n + 1)).toNat

end

end A305021.P7855887654268295101

/-!
# A305022: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 2, 3, 4, 5 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305022, there is no canonical definition to state claims against.
-/

/-! ## A305022.P13569214012732259907

`A316686(A010894(n)!+n)`
-/

namespace A305022.P13569214012732259907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316686 (Nat.factorial (A010894 (n + 21)).toNat + n)

end

end A305022.P13569214012732259907

/-! ## A305022.P9644922870074380518

`A316686(n+1)%A007825(n)`
-/

namespace A305022.P9644922870074380518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A316686 (n + 1)) (A007825 n)

end

end A305022.P9644922870074380518

/-!
# A305023: Number of triples (p,q,r) of partitions such that p is a partition of n and r <= q <= p (by diagram containment).

The programs for A305023, there is no canonical definition to state claims against.
-/

/-! ## A305023.P6948195607897132807

`A243185(A218575(n+1)+1)`
-/

namespace A305023.P6948195607897132807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243185 (A218575 (n + 1) + 1).toNat

end

end A305023.P6948195607897132807

/-! ## A305023.P9807330010212774104

`A244970(A113699(n+1))+A000337(n)`
-/

namespace A305023.P9807330010212774104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244970 (A113699 (n + 1)).toNat + A000337 n

end

end A305023.P9807330010212774104

/-!
# A305024: Minimal number of squares, not all equal to 1, having as sum prime(n), such that their squares also sum to a prime; 0 if no such decomposition exists.

The programs for A305024, there is no canonical definition to state claims against.
-/

/-! ## A305024.P5249267262588354182

`char[A100869(n+1)]*A100876(n+1)`
-/

namespace A305024.P5249267262588354182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100869 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A100876 (n + 1)

end

end A305024.P5249267262588354182

/-! ## A305024.P14576169145525485401

`A002828(A000040(n+1)%A350426(n+2))`
-/

namespace A305024.P14576169145525485401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002828 (Int.tmod (A000040 (n + 1)) (A350426 (n + 2))).toNat

end

end A305024.P14576169145525485401

/-!
# A305025: a(n) = A001221(A004394(n)).

The programs for A305025, there is no canonical definition to state claims against.
-/

/-! ## A305025.P318650039828619942

`A061394(A293635(1+n))`
-/

namespace A305025.P318650039828619942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061394 (A293635 (1 + n)).toNat

end

end A305025.P318650039828619942

/-! ## A305025.P4195783346342642326

`A061395(A004394(n+1)/A139554(n))`
-/

namespace A305025.P4195783346342642326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (SequenceMachineLib.roundAway ((A004394 (n + 1) : ℚ) / (A139554 n : ℚ))).toNat

end

end A305025.P4195783346342642326

/-! ## A305025.P10673805470109120761

`A124830(A332035(1+n))`
-/

namespace A305025.P10673805470109120761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124830 (A332035 (1 + n)).toNat

end

end A305025.P10673805470109120761

/-! ## A305025.P425778521057595428

`floor(sqrt(A147820(n+1)%A127302(n)))`
-/

namespace A305025.P425778521057595428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (Int.tmod (A147820 (n + 1)) (A127302 n))

end

end A305025.P425778521057595428

/-! ## A305025.P15275135531452320433

`∑{e}[A247451(A293635(n+1)), A000108(#)]`
-/

namespace A305025.P15275135531452320433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247451 (A293635 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000108 (Nat.factorization (f1 n).natAbs p)

end

end A305025.P15275135531452320433

/-!
# A305027: Array read by antidiagonals: T(n,m) is the number of nonisomorphic binary n X m matrices with 3 1's per column under row and column permutations (m >= 3).

The programs for A305027, there is no canonical definition to state claims against.
-/

/-! ## A305027.P11568249254306120574

`A364144(A362897(n))`
-/

namespace A305027.P11568249254306120574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364144 (A362897 n).toNat

end

end A305027.P11568249254306120574

/-! ## A305027.P11715632956158099243

`A351700(A384437(n))`
-/

namespace A305027.P11715632956158099243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351700 (A384437 n).toNat

end

end A305027.P11715632956158099243

/-! ## A305027.P94711972502951878

`A362644(n)-A326852(A362897(n))`
-/

namespace A305027.P94711972502951878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362644 n - A326852 (A362897 n).toNat

end

end A305027.P94711972502951878

/-! ## A305027.P13324657196869147575

`A039996(A184639(n+1)^A351357(n+1))`
-/

namespace A305027.P13324657196869147575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (SequenceMachineLib.roundAway ((A184639 (n + 1) : ℚ) ^ (A351357 (n + 1) : ℤ))).toNat

end

end A305027.P13324657196869147575

/-!
# A305028: Number of unlabeled blobs spanning n vertices without singleton edges.

The programs for A305028, there is no canonical definition to state claims against.
-/

/-! ## A305028.P15324253005107431725

`a(n-3)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2, a(4)=10, a(5)=128`
-/

namespace A305028.P15324253005107431725
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1, 2, 10, 128] fun n a =>
  a (n - 3)

end

end A305028.P15324253005107431725

/-!
# A305029: Period 10 sequence [ 0, 2, 2, 2, 2, 0, -2, -2, -2, -2, ...] except a(0) = 1.

The programs for A305029, the canonical program `A305029.P10678244042815880744` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305029 has offset 0).

The definition of A305029 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A305029.P10678244042815880744

`ogf((1+x+x^2+x^3+x^4)/(1-x+x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305029

/-- `ogf((1+x+x^2+x^3+x^4)/(1-x+x^2-x^3+x^4))` -/
def P10678244042815880744.Spec : Prop :=
  ∀ n, P10678244042815880744.a n = A305029 n

theorem P10678244042815880744.correct : P10678244042815880744.Spec := by
  intro n
  simp only [A305029]

end A305029

/-!
# A305030: Number of pairs {k, m} with 0 <= k <= m such that binomial(2k,k) + binomial(2m,m) is not only a primitive root modulo prime(n) but also smaller than prime(n).

The programs for A305030, there is no canonical definition to state claims against.
-/

/-! ## A305030.P5312526411828845057

`A001222(A048896(n)+A002605(n))`
-/

namespace A305030.P5312526411828845057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A048896 n + A002605 n).toNat

end

end A305030.P5312526411828845057

/-! ## A305030.P13415935782163749346

`A363944(C(A229724(n+1)+n, n))`
-/

namespace A305030.P13415935782163749346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363944 (Nat.choose (A229724 (n + 1) + (n : ℤ)).toNat n)

end

end A305030.P13415935782163749346

/-! ## A305030.P11202293961060419713

`A322862(A222176(n)+A218482(n))`
-/

namespace A305030.P11202293961060419713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322862 (A222176 n + A218482 n).toNat

end

end A305030.P11202293961060419713

/-! ## A305030.P4613928794728921295

`A122922(A002350(n+1))+A122922(n)`
-/

namespace A305030.P4613928794728921295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122922 (A002350 (n + 1)).toNat + A122922 n

end

end A305030.P4613928794728921295

/-!
# A305031: Expansion of ((1 + 2*x)/(1 - 2*x))^(3/2).

The programs for A305031, the canonical program `A305031.P14394790363772778778` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305031 has offset 0).

The definition of A305031 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 327 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A305031.P14394790363772778778

`A047471(1+n)*A063886(n)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A305031

/-- `A047471(1+n)*A063886(n)` -/
def P14394790363772778778.Spec : Prop :=
  ∀ n, P14394790363772778778.a n = A305031 n

theorem P14394790363772778778.correct : P14394790363772778778.Spec := by
  intro n
  simp only [A305031]

end A305031

/-! ## A305031.P1930050822559438949

`A000007(n)+2*A305612(n)`
-/

namespace A305031.P1930050822559438949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + 2 * A305612 n

end

end A305031.P1930050822559438949

namespace A305031

/-- `A000007(n)+2*A305612(n)` -/
def P1930050822559438949.Spec : Prop :=
  ∀ n, P1930050822559438949.a n = A305031 n

end A305031

/-! ## A305031.P4831226865049815175

`A005408(A042948(n))*A063886(n)`
-/

namespace A305031.P4831226865049815175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A042948 n).toNat * A063886 n

end

end A305031.P4831226865049815175

namespace A305031

/-- `A005408(A042948(n))*A063886(n)` -/
def P4831226865049815175.Spec : Prop :=
  ∀ n, P4831226865049815175.a n = A305031 n

end A305031

/-! ## A305031.P6650949120157524641

`A063886(n)*A080414(A016825(n))`
-/

namespace A305031.P6650949120157524641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 n * A080414 (A016825 n).toNat

end

end A305031.P6650949120157524641

namespace A305031

/-- `A063886(n)*A080414(A016825(n))` -/
def P6650949120157524641.Spec : Prop :=
  ∀ n, P6650949120157524641.a n = A305031 n

end A305031

/-! ## A305031.P8345015619678509341

`A004273(A042948(n)+1)*A063886(n)`
-/

namespace A305031.P8345015619678509341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A042948 n + 1).toNat * A063886 n

end

end A305031.P8345015619678509341

namespace A305031

/-- `A004273(A042948(n)+1)*A063886(n)` -/
def P8345015619678509341.Spec : Prop :=
  ∀ n, P8345015619678509341.a n = A305031 n

end A305031

/-! ## A305031.P9334629495225261548

`A004273(A042963(n+1))*A063886(n)`
-/

namespace A305031.P9334629495225261548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A042963 (n + 1)).toNat * A063886 n

end

end A305031.P9334629495225261548

namespace A305031

/-- `A004273(A042963(n+1))*A063886(n)` -/
def P9334629495225261548.Spec : Prop :=
  ∀ n, P9334629495225261548.a n = A305031 n

end A305031

/-!
# A305032: a(0) = 0, a(1) = 1 and a(n) = 6*a(n-1)/(n-1) + 4*a(n-2) for n > 1.

The programs for A305032, the canonical program `A305032.P5721359160864012643` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305032 has offset 0).

The definition of A305032 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A305032.P5721359160864012643

`6*a(n-1)/(n-1)+4*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305032

/-- `6*a(n-1)/(n-1)+4*a(n-2)` -/
def P5721359160864012643.Spec : Prop :=
  ∀ n, P5721359160864012643.a n = (A305032 n : ℚ)

end A305032

/-! ## A305032.P11997207290302997167

`n*A305031(n)/6`
-/

namespace A305032.P11997207290302997167
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A305031 n : ℚ) / 6

end

end A305032.P11997207290302997167

namespace A305032

/-- `n*A305031(n)/6` -/
def P11997207290302997167.Spec : Prop :=
  ∀ n, P11997207290302997167.a n = (A305032 n : ℚ)

end A305032

/-! ## A305032.P17865456835936156532

`n/3*A305612(n)`
-/

namespace A305032.P17865456835936156532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * (A305612 n : ℚ)

end

end A305032.P17865456835936156532

namespace A305032

/-- `n/3*A305612(n)` -/
def P17865456835936156532.Spec : Prop :=
  ∀ n, P17865456835936156532.a n = (A305032 n : ℚ)

end A305032

/-! ## A305032.P4990882210572933832

`n*(A099326(n)-A102699(n))/3`
-/

namespace A305032.P4990882210572933832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((A099326 n - A102699 n : ℚ) / 3)

end

end A305032.P4990882210572933832

namespace A305032

/-- `n*(A099326(n)-A102699(n))/3` -/
def P4990882210572933832.Spec : Prop :=
  ∀ n, P4990882210572933832.a n = (A305032 n : ℚ)

end A305032

/-! ## A305032.P5587923736462743650

`n*(A152548(n)-A210736(n))/3`
-/

namespace A305032.P5587923736462743650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((A152548 n - A210736 n : ℚ) / 3)

end

end A305032.P5587923736462743650

namespace A305032

/-- `n*(A152548(n)-A210736(n))/3` -/
def P5587923736462743650.Spec : Prop :=
  ∀ n, P5587923736462743650.a n = (A305032 n : ℚ)

end A305032

/-! ## A305032.P446712919997951402

`A099327(n+1)-(A099326(n+1)+A099326(n))`
-/

namespace A305032.P446712919997951402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099327 (n + 1) - (A099326 (n + 1) + A099326 n)

end

end A305032.P446712919997951402

namespace A305032

/-- `A099327(n+1)-(A099326(n+1)+A099326(n))` -/
def P446712919997951402.Spec : Prop :=
  ∀ n, P446712919997951402.a n = A305032 n

end A305032

/-!
# A305033: Numbers m such that m + k# is a prime, where k = floor(sqrt(m)) and k# is the primorial A034386(k).

The programs for A305033, there is no canonical definition to state claims against.
-/

/-! ## A305033.P17475268549851731620

`record[A014963(A284776(n+1)-A123068(n+1))]`
-/

namespace A305033.P17475268549851731620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A284776 (n + 1) - A123068 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305033.P17475268549851731620

/-! ## A305033.P15491813019319807824

`lt[A003415(n), A032741(A324781(n))]`
-/

namespace A305033.P15491813019319807824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A324781 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A305033.P15491813019319807824

/-! ## A305033.P3163469014195057776

`A045320(n+1)-A000122(A336632(n))`
-/

namespace A305033.P3163469014195057776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045320 (n + 1) - A000122 (A336632 n).toNat

end

end A305033.P3163469014195057776

/-! ## A305033.P1063130874479664291

`lt[A191122(A326002(n)), A057821(n+3)]`
-/

namespace A305033.P1063130874479664291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191122 (A326002 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057821 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A305033.P1063130874479664291

/-! ## A305033.P5139843149571524614

`record[A020639(A107896(n+1)-A321921(3*n+2)+n)]`
-/

namespace A305033.P5139843149571524614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A107896 (n + 1) - A321921 (3 * n + 2) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305033.P5139843149571524614

/-!
# A305034: Number of n X n 0..1 arrays with every element unequal to 0, 1, 2, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305034, there is no canonical definition to state claims against.
-/

/-! ## A305034.P961345716605739609

`A305040(∑[4*n]+1)`
-/

namespace A305034.P961345716605739609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305040 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A305034.P961345716605739609

/-! ## A305034.P9784497650613877733

`record[A003982(n)*A305040(n+1)]`
-/

namespace A305034.P9784497650613877733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A305040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305034.P9784497650613877733

/-! ## A305034.P9297798688019820572

`record[A214505(n)*A305040(n+1)]`
-/

namespace A305034.P9297798688019820572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214505 n * A305040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305034.P9297798688019820572

/-! ## A305034.P5491481495337259461

`record[gcd(A008482(n), A305040(n+1))]`
-/

namespace A305034.P5491481495337259461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008482 n) (A305040 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305034.P5491481495337259461

/-!
# A305035: Number of nX3 0..1 arrays with every element unequal to 0, 1, 2, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305035, the canonical program `A305035.P16917004683546799366` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305035 has offset 1).

The definition of A305035 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 436 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A305035.P16917004683546799366

`a(n-1)+2*a(n-3)` with `a(0)=4, a(1)=3, a(2)=7, a(3)=7, a(4)=13, a(5)=23`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305035

/-- `a(n-1)+2*a(n-3)` -/
def P16917004683546799366.Spec : Prop :=
  ∀ n, (P16917004683546799366.a n : ℤ) = A305035 (n + 1)

theorem P16917004683546799366.correct : P16917004683546799366.Spec := by
  intro n
  simp only [A305035, Nat.add_sub_cancel]

end A305035

/-! ## A305035.P14859833952942968707

`A305040(∑[n+2]+4)`
-/

namespace A305035.P14859833952942968707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305040 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A305035.P14859833952942968707

namespace A305035

/-- `A305040(∑[n+2]+4)` -/
def P14859833952942968707.Spec : Prop :=
  ∀ n, P14859833952942968707.a n = A305035 (n + 1)

end A305035

/-!
# A305036: Number of nX4 0..1 arrays with every element unequal to 0, 1, 2, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305036, there is no canonical definition to state claims against.
-/

/-! ## A305036.P10664216768796930311

`A305040(A141214(n)+7)`
-/

namespace A305036.P10664216768796930311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305040 (A141214 n + 7).toNat

end

end A305036.P10664216768796930311

/-! ## A305036.P966449203701239424

`A305040(A141214(n+1))`
-/

namespace A305036.P966449203701239424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305040 (A141214 (n + 1)).toNat

end

end A305036.P966449203701239424

/-!
# A305037: Number of nX5 0..1 arrays with every element unequal to 0, 1, 2, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305037, there is no canonical definition to state claims against.
-/

/-! ## A305037.P16869820990931990266

`A305040(A167499(n+3))`
-/

namespace A305037.P16869820990931990266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305040 (A167499 (n + 3)).toNat

end

end A305037.P16869820990931990266

/-! ## A305037.P12070963698192476996

`A305040(A374005(n+1))`
-/

namespace A305037.P12070963698192476996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305040 (A374005 (n + 1)).toNat

end

end A305037.P12070963698192476996

/-!
# A305038: Number of n X 6 0..1 arrays with every element unequal to 0, 1, 2, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305038, there is no canonical definition to state claims against.
-/

/-! ## A305038.P5869702581495016379

`A305040(A166136(n+4))`
-/

namespace A305038.P5869702581495016379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305040 (A166136 (n + 4)).toNat

end

end A305038.P5869702581495016379

/-! ## A305038.P290246193135457576

`A305040(A374007(n+1))`
-/

namespace A305038.P290246193135457576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305040 (A374007 (n + 1)).toNat

end

end A305038.P290246193135457576

/-!
# A305039: Number of nX7 0..1 arrays with every element unequal to 0, 1, 2, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305039, there is no canonical definition to state claims against.
-/

/-! ## A305039.P1146305751285576091

`A305040(A166136(n+5)+1)`
-/

namespace A305039.P1146305751285576091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305040 (A166136 (n + 5) + 1).toNat

end

end A305039.P1146305751285576091

/-! ## A305039.P8638743210476469578

`A305040(A374008(n+1))`
-/

namespace A305039.P8638743210476469578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305040 (A374008 (n + 1)).toNat

end

end A305039.P8638743210476469578

/-!
# A305040: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 0, 1, 2, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305040, there is no canonical definition to state claims against.
-/

/-! ## A305040.P5306621653762977849

`A316693(n+1)-A124762(A174545(n))`
-/

namespace A305040.P5306621653762977849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316693 (n + 1) - A124762 (A174545 n).toNat

end

end A305040.P5306621653762977849

/-! ## A305040.P773855804118186572

`A316693(n+1)-A173920(A173917(n))`
-/

namespace A305040.P773855804118186572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316693 (n + 1) - A173920 (A173917 n).toNat

end

end A305040.P773855804118186572

/-! ## A305040.P4127250005699395174

`A304230(n+1)-A305258(A131235(n))`
-/

namespace A305040.P4127250005699395174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304230 (n + 1) - A305258 (A131235 n).toNat

end

end A305040.P4127250005699395174

/-! ## A305040.P11743273461206518089

`A316693(n+1)-A340998(A174376(n))`
-/

namespace A305040.P11743273461206518089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316693 (n + 1) - A340998 ((A174376 n).toNat + 140)

end

end A305040.P11743273461206518089

/-! ## A305040.P16050627886480411439

`A304230(n+1)+A082858(A059441(n+1))`
-/

namespace A305040.P16050627886480411439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304230 (n + 1) + A082858 (A059441 (n + 1)).toNat

end

end A305040.P16050627886480411439

/-!
# A305041: Number of n X n 0..1 arrays with every element unequal to 0, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305041, there is no canonical definition to state claims against.
-/

/-! ## A305041.P6890812448095740512

`A305047(∑[4*n]+1)`
-/

namespace A305041.P6890812448095740512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305047 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A305041.P6890812448095740512

/-!
# A305042: Number of nX3 0..1 arrays with every element unequal to 0, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305042, there is no canonical definition to state claims against.
-/

/-! ## A305042.P206442015029336337

`A305047(∑[n+2]+4)`
-/

namespace A305042.P206442015029336337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305047 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A305042.P206442015029336337

/-! ## A305042.P5849504686366783395

`A316733(A167614(n+1))`
-/

namespace A305042.P5849504686366783395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316733 (A167614 (n + 1)).toNat

end

end A305042.P5849504686366783395

/-!
# A305043: Number of nX4 0..1 arrays with every element unequal to 0, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305043, there is no canonical definition to state claims against.
-/

/-! ## A305043.P492076331021682024

`A305047(∑[n+3]+7)`
-/

namespace A305043.P492076331021682024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305047 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A305043.P492076331021682024

/-! ## A305043.P9381538901104602284

`A316733(A374004(n+1))`
-/

namespace A305043.P9381538901104602284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316733 (A374004 (n + 1)).toNat

end

end A305043.P9381538901104602284

/-! ## A305043.P4878231456549055073

`A316733(A141214(n+1))`
-/

namespace A305043.P4878231456549055073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316733 (A141214 (n + 1)).toNat

end

end A305043.P4878231456549055073

/-!
# A305044: Number of nX5 0..1 arrays with every element unequal to 0, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305044, there is no canonical definition to state claims against.
-/

/-! ## A305044.P11132808661123996631

`A305047(A167499(n+3))`
-/

namespace A305044.P11132808661123996631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305047 (A167499 (n + 3)).toNat

end

end A305044.P11132808661123996631

/-! ## A305044.P6904358341476732705

`A305047(A374005(n+1))`
-/

namespace A305044.P6904358341476732705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305047 (A374005 (n + 1)).toNat

end

end A305044.P6904358341476732705

/-!
# A305045: Number of nX6 0..1 arrays with every element unequal to 0, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305045, there is no canonical definition to state claims against.
-/

/-! ## A305045.P17209926656034670023

`A305047(A166136(n+4))`
-/

namespace A305045.P17209926656034670023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305047 (A166136 (n + 4)).toNat

end

end A305045.P17209926656034670023

/-! ## A305045.P12417599306661840259

`A305047(A374007(n+1))`
-/

namespace A305045.P12417599306661840259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305047 (A374007 (n + 1)).toNat

end

end A305045.P12417599306661840259

/-!
# A305046: Number of nX7 0..1 arrays with every element unequal to 0, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305046, there is no canonical definition to state claims against.
-/

/-! ## A305046.P8248034611738566448

`A305047(A167487(n+5))`
-/

namespace A305046.P8248034611738566448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305047 (A167487 (n + 5)).toNat

end

end A305046.P8248034611738566448

/-! ## A305046.P249219514366656422

`A305047(A374008(n+1))`
-/

namespace A305046.P249219514366656422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305047 (A374008 (n + 1)).toNat

end

end A305046.P249219514366656422

/-!
# A305047: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 0, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305047, there is no canonical definition to state claims against.
-/

/-! ## A305047.P8269389618308463623

`A316733(1+n)%∑[A219802(n+1)]`
-/

namespace A305047.P8269389618308463623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219802 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A316733 (1 + n)) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A305047.P8269389618308463623

/-! ## A305047.P4425514139108169683

`or(C(A316695(n+1), n), A316733(n+1))`
-/

namespace A305047.P4425514139108169683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.choose (A316695 (n + 1)).toNat n : ℤ) (A316733 (n + 1))

end

end A305047.P4425514139108169683

/-! ## A305047.P12992069331646231639

`A316733(1+n)+A000007(A051715(n))`
-/

namespace A305047.P12992069331646231639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316733 (1 + n) + A000007 (A051715 n).toNat

end

end A305047.P12992069331646231639

/-! ## A305047.P16114283148603941361

`A316733(n+1)+A000007(A219924(n))`
-/

namespace A305047.P16114283148603941361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316733 (n + 1) + A000007 (A219924 n).toNat

end

end A305047.P16114283148603941361

/-! ## A305047.P4962465157491858

`A316733(n+1)+A000007(A329316(n))`
-/

namespace A305047.P4962465157491858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316733 (n + 1) + A000007 (A329316 n).toNat

end

end A305047.P4962465157491858

/-! ## A305047.P17007886530271814109

`A316733(n+1)%A254242(A013598(n))`
-/

namespace A305047.P17007886530271814109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A316733 (n + 1)) (A254242 (A013598 n).toNat)

end

end A305047.P17007886530271814109

/-! ## A305047.P17691517432459039330

`A316733(n+1)+A007814(A125636(n+1))`
-/

namespace A305047.P17691517432459039330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316733 (n + 1) + A007814 (A125636 (n + 1)).toNat

end

end A305047.P17691517432459039330

/-! ## A305047.P12140827053626103514

`A316733(n+1)+A025469(A316695(n+1))`
-/

namespace A305047.P12140827053626103514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316733 (n + 1) + A025469 (A316695 (n + 1)).toNat

end

end A305047.P12140827053626103514

/-! ## A305047.P9453739182932822395

`A316733(n+1)+A025469(A316767(n+1))`
-/

namespace A305047.P9453739182932822395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316733 (n + 1) + A025469 (A316767 (n + 1)).toNat

end

end A305047.P9453739182932822395

/-! ## A305047.P5516271105831967414

`A001222(A306537(n+1))*A316733(n+1)`
-/

namespace A305047.P5516271105831967414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A306537 (n + 1)).toNat * A316733 (n + 1)

end

end A305047.P5516271105831967414

/-!
# A305049: Expansion of 1/(1 - Sum_{k>=1} tau_k(k)*x^k), where tau_k(k) = number of ordered k-factorizations of k (A163767).

The programs for A305049, there is no canonical definition to state claims against.
-/

/-! ## A305049.P373449303009931460

`A116111(A018072(n))`
-/

namespace A305049.P373449303009931460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116111 (A018072 n).toNat

end

end A305049.P373449303009931460

/-! ## A305049.P4429214591805894796

`A206141(n)+A069843(A094545(n))`
-/

namespace A305049.P4429214591805894796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206141 n + A069843 (A094545 n).toNat

end

end A305049.P4429214591805894796

/-!
# A305050: Expansion of Product_{i>=1, j>=1, k>=1} (1 + x^(i*j*k))/(1 - x^(i*j*k)).

The programs for A305050, there is no canonical definition to state claims against.
-/

/-! ## A305050.P8711661027360862055

`A294659(3*a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A305050.P8711661027360862055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A294659 (3 * a (n - 2)).toNat

end

end A305050.P8711661027360862055

/-! ## A305050.P11398083230861281990

`∏{p}[(4^n+2)/3, A360457(#)]`
-/

namespace A305050.P11398083230861281990
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ n + 2 : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, A360457 p

end

end A305050.P11398083230861281990

/-!
# A305051: a(n) = n! * [x^n] exp(exp(x) - 1)/(1 - x)^n.

The programs for A305051, there is no canonical definition to state claims against.
-/

/-! ## A305051.P7411743567041454625

`∑[A131835(A300995(n))]`
-/

namespace A305051.P7411743567041454625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131835 (A300995 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305051.P7411743567041454625

/-!
# A305052: z-density of the integer partition with Heinz number n. Clutter density of the n-th multiset multisystem (A302242).

The programs for A305052, there is no canonical definition to state claims against.
-/

/-! ## A305052.P2015600139358409786

`-A305079(1+n)`
-/

namespace A305052.P2015600139358409786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A305079 (1 + n)

end

end A305052.P2015600139358409786

/-! ## A305052.P9807037042682169464

`∑{e}[A327389(1+n), -#]`
-/

namespace A305052.P9807037042682169464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327389 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (-(Nat.factorization (f1 n).natAbs p : ℤ))

end

end A305052.P9807037042682169464

/-! ## A305052.P5726601829808123706

`a(A327395(n+1)-1)-1` with `a(0)=0`
-/

namespace A305052.P5726601829808123706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (A327395 (n + 1) - 1).toNat - 1

end

end A305052.P5726601829808123706

/-! ## A305052.P12486246137543917731

`a((n+1)/A327076(n+1)-1)-1` with `a(0)=0`
-/

namespace A305052.P12486246137543917731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A327076 (n + 1) : ℚ) - 1)).toNat - 1

end

end A305052.P12486246137543917731

/-! ## A305052.P12473504957270846490

`A001489(A305079(n+1))`
-/

namespace A305052.P12473504957270846490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (A305079 (n + 1)).toNat

end

end A305052.P12473504957270846490

/-! ## A305052.P11669573170808666292

`-A001222(A327389(n+1))`
-/

namespace A305052.P11669573170808666292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A001222 (A327389 (n + 1)).toNat

end

end A305052.P11669573170808666292

/-! ## A305052.P2595135359286549408

`A024000(A305079(n+1)+1)`
-/

namespace A305052.P2595135359286549408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024000 (A305079 (n + 1) + 1).toNat

end

end A305052.P2595135359286549408

/-! ## A305052.P9131140040557721301

`A057428(n)*A305079(n+1)`
-/

namespace A305052.P9131140040557721301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n * A305079 (n + 1)

end

end A305052.P9131140040557721301

/-! ## A305052.P14650013574702978951

`A153881(n+1)*A305079(n+1)`
-/

namespace A305052.P14650013574702978951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (n + 1) * A305079 (n + 1)

end

end A305052.P14650013574702978951

/-!
# A305053: If n = Product_i prime(x_i)^k_i, then a(n) = Sum_i k_i * omega(x_i) - omega(n), where omega = A001221 is number of distinct prime factors.

The programs for A305053, the canonical program `A305053.P7789054138584323973` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305053 has offset 1).

The definition of A305053 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A305054, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A305053.P7789054138584323973

`A305054(n+1)-A001221(n+1)`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A305053

/-- `A305054(n+1)-A001221(n+1)` -/
def P7789054138584323973.Spec : Prop :=
  ∀ n, P7789054138584323973.a n = A305053 (n + 1)

theorem P7789054138584323973.correct : P7789054138584323973.Spec := by
  intro n
  simp only [A305053, Nat.add_sub_cancel]

end A305053

/-! ## A305053.P10535379997166119381

`A305054((n+1)/2^val(n+1, 2))-∑{p}[n+1, gcd(n, #)]`
-/

namespace A305053.P10535379997166119381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305054 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p : ℕ) : ℤ)

end

end A305053.P10535379997166119381

namespace A305053

/-- `A305054((n+1)/2^val(n+1, 2))-∑{p}[n+1, gcd(n, #)]` -/
def P10535379997166119381.Spec : Prop :=
  ∀ n, P10535379997166119381.a n = A305053 (n + 1)

end A305053

/-! ## A305053.P17566900040986004606

`A305054(n+1)-∑{p}[n+1, A001222(#)]`
-/

namespace A305053.P17566900040986004606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305054 (n + 1) - ∑ p ∈ Nat.primeFactors (f1 n), A001222 p

end

end A305053.P17566900040986004606

namespace A305053

/-- `A305054(n+1)-∑{p}[n+1, A001222(#)]` -/
def P17566900040986004606.Spec : Prop :=
  ∀ n, P17566900040986004606.a n = A305053 (n + 1)

end A305053

/-! ## A305053.P10455530873938109319

`A305054(n+1)-A001222(∏{p}[n+1, #])`
-/

namespace A305053.P10455530873938109319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305054 (n + 1) - A001222 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A305053.P10455530873938109319

namespace A305053

/-- `A305054(n+1)-A001222(∏{p}[n+1, #])` -/
def P10455530873938109319.Spec : Prop :=
  ∀ n, P10455530873938109319.a n = A305053 (n + 1)

end A305053

/-! ## A305053.P304263794996376321

`∑{e}[A353394(n+1), #]-A001221(n+1)`
-/

namespace A305053.P304263794996376321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353394 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ) - A001221 (n + 1)

end

end A305053.P304263794996376321

namespace A305053

/-- `∑{e}[A353394(n+1), #]-A001221(n+1)` -/
def P304263794996376321.Spec : Prop :=
  ∀ n, P304263794996376321.a n = A305053 (n + 1)

end A305053

/-! ## A305053.P6069078813745886220

`A305054(n+1)-log2(A000005(∏{p}[n+1, #]))`
-/

namespace A305053.P6069078813745886220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A305054 (n + 1) : ℝ) - Real.logb 2 (A000005 (∏ p ∈ Nat.primeFactors (f1 n), p) : ℝ)

end

end A305053.P6069078813745886220

namespace A305053

/-- `A305054(n+1)-log2(A000005(∏{p}[n+1, #]))` -/
def P6069078813745886220.Spec : Prop :=
  ∀ n, P6069078813745886220.a n = (A305053 (n + 1) : ℝ)

end A305053

/-! ## A305053.P7757903271246620350

`A305054(n+1)-A001222(A007947(n+1))`
-/

namespace A305053.P7757903271246620350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305054 (n + 1) - A001222 (A007947 (n + 1)).toNat

end

end A305053.P7757903271246620350

namespace A305053

/-- `A305054(n+1)-A001222(A007947(n+1))` -/
def P7757903271246620350.Spec : Prop :=
  ∀ n, P7757903271246620350.a n = A305053 (n + 1)

end A305053

/-! ## A305053.P9141214758075834248

`A305054(n+1)-A001222(A034444(n+1))`
-/

namespace A305053.P9141214758075834248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305054 (n + 1) - A001222 (A034444 (n + 1)).toNat

end

end A305053.P9141214758075834248

namespace A305053

/-- `A305054(n+1)-A001222(A034444(n+1))` -/
def P9141214758075834248.Spec : Prop :=
  ∀ n, P9141214758075834248.a n = A305053 (n + 1)

end A305053

/-! ## A305053.P9831035663690652906

`A305054(n+1)-A322307(n+1)`
-/

namespace A305053.P9831035663690652906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305054 (n + 1) - A322307 (n + 1)

end

end A305053.P9831035663690652906

namespace A305053

/-- `A305054(n+1)-A322307(n+1)` -/
def P9831035663690652906.Spec : Prop :=
  ∀ n, P9831035663690652906.a n = A305053 (n + 1)

end A305053

/-!
# A305054: If n = Product_i prime(x_i)^k_i, then a(n) = Sum_i k_i * omega(x_i), where omega = A001221 is number of distinct prime factors.

The programs for A305054, the canonical program `A305054.P1284775843080478101` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305054 has offset 1).

The definition of A305054 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A305054.P1941672279722299921

`A305053(n+1)+A001221(n+1)`
-/

namespace A305054.P1941672279722299921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305053 (n + 1) + A001221 (n + 1)

end

end A305054.P1941672279722299921

namespace A305054

/-- `A305053(n+1)+A001221(n+1)` -/
def P1941672279722299921.Spec : Prop :=
  ∀ n, P1941672279722299921.a n = A305054 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1941672279722299921.correct : P1941672279722299921.Spec := by
  intro n
  simp only [A305054, Nat.add_sub_cancel, A305054.P1941672279722299921.a, A305054.P1284775843080478101.f1, A305054.P1284775843080478101.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A014963, A014963.P5975177236000282614.a, A303975, A303975.P10388066123834061487.a, A305053, A305053.P7789054138584323973.a, A156061, A156061.P5488025562778292049.a, A166140, A166140.P17649384582351937107.f1, A166140.P17649384582351937107.a, A166142, A166142.P2815951119682625865.f1, A166142.P2815951119682625865.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A080304, A080304.P9910366703239988167.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A055615, A055615.P8993130195977213181.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305054

/-! ## A305054.P4478914921492426517

`∑{e}[A353394(n+1), #]`
-/

namespace A305054.P4478914921492426517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353394 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A305054.P4478914921492426517

namespace A305054

/-- `∑{e}[A353394(n+1), #]` -/
def P4478914921492426517.Spec : Prop :=
  ∀ n, (P4478914921492426517.a n : ℤ) = A305054 (n + 1)

end A305054

/-! ## A305054.P13941124427088838739

`A001222(A353394(1+n))`
-/

namespace A305054.P13941124427088838739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A353394 (1 + n)).toNat

end

end A305054.P13941124427088838739

namespace A305054

/-- `A001222(A353394(1+n))` -/
def P13941124427088838739.Spec : Prop :=
  ∀ n, P13941124427088838739.a n = A305054 (n + 1)

end A305054

/-! ## A305054.P7824637325314769989

`A252736(2*A353394(n+1))`
-/

namespace A305054.P7824637325314769989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252736 (2 * A353394 (n + 1)).toNat

end

end A305054.P7824637325314769989

namespace A305054

/-- `A252736(2*A353394(n+1))` -/
def P7824637325314769989.Spec : Prop :=
  ∀ n, P7824637325314769989.a n = A305054 (n + 1)

end A305054

/-! ## A305054.P1284775843080478101

`∑{d}[n+1, A303975(A014963(#))]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A305054

/-- `∑{d}[n+1, A303975(A014963(#))]` -/
def P1284775843080478101.Spec : Prop :=
  ∀ n, P1284775843080478101.a n = A305054 (n + 1)

theorem P1284775843080478101.correct : P1284775843080478101.Spec := by
  intro n
  simp only [A305054, Nat.add_sub_cancel]

end A305054

/-! ## A305054.P11052275230255523624

`A305053(n+1)+A001222(A007947(n+1))`
-/

namespace A305054.P11052275230255523624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305053 (n + 1) + A001222 (A007947 (n + 1)).toNat

end

end A305054.P11052275230255523624

namespace A305054

/-- `A305053(n+1)+A001222(A007947(n+1))` -/
def P11052275230255523624.Spec : Prop :=
  ∀ n, P11052275230255523624.a n = A305054 (n + 1)

end A305054

/-! ## A305054.P15054849279689548566

`A347395(A353394(n+1)²)`
-/

namespace A305054.P15054849279689548566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347395 (A353394 (n + 1) ^ 2).toNat

end

end A305054.P15054849279689548566

namespace A305054

/-- `A347395(A353394(n+1)²)` -/
def P15054849279689548566.Spec : Prop :=
  ∀ n, P15054849279689548566.a n = A305054 (n + 1)

end A305054

/-! ## A305054.P12013874467491027243

`A001221(A181821(A353394(n+1))²)`
-/

namespace A305054.P12013874467491027243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A181821 (A353394 (n + 1)).toNat ^ 2).toNat

end

end A305054.P12013874467491027243

namespace A305054

/-- `A001221(A181821(A353394(n+1))²)` -/
def P12013874467491027243.Spec : Prop :=
  ∀ n, P12013874467491027243.a n = A305054 (n + 1)

end A305054

/-! ## A305054.P1360910270615378783

`A347395(A353394((n+1)²))`
-/

namespace A305054.P1360910270615378783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347395 (A353394 ((n + 1) ^ 2)).toNat

end

end A305054.P1360910270615378783

namespace A305054

/-- `A347395(A353394((n+1)²))` -/
def P1360910270615378783.Spec : Prop :=
  ∀ n, P1360910270615378783.a n = A305054 (n + 1)

end A305054

/-! ## A305054.P11170292183807464366

`A305053((n+1)²)-A305053(n+1)`
-/

namespace A305054.P11170292183807464366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305053 ((n + 1) ^ 2) - A305053 (n + 1)

end

end A305054.P11170292183807464366

namespace A305054

/-- `A305053((n+1)²)-A305053(n+1)` -/
def P11170292183807464366.Spec : Prop :=
  ∀ n, P11170292183807464366.a n = A305054 (n + 1)

end A305054

/-!
# A305056: a(n) = A004394(n)/A002110(A001221(A004394(n))).

The programs for A305056, there is no canonical definition to state claims against.
-/

/-! ## A305056.P5778167458040712066

`A004394(n+1)/A002110(A001221(A004394(n+1)))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A305056.P5778167458040712066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004394 (n + 1) : ℚ) / (A002110 (A001221 (A004394 (n + 1)).toNat).toNat : ℚ)

end

end A305056.P5778167458040712066

/-! ## A305056.P14527190269714279456

`A004394(n+1)/A002110(A305025(n+1))`
-/

namespace A305056.P14527190269714279456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004394 (n + 1) : ℚ) / (A002110 (A305025 (n + 1)).toNat : ℚ)

end

end A305056.P14527190269714279456

/-! ## A305056.P14676667969329026719

`gcd(A004394(n+1), A046952(n+1))/A319865(n+1)`
-/

namespace A305056.P14676667969329026719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A004394 (n + 1)) (A046952 (n + 1)) : ℚ) / (A319865 (n + 1) : ℚ)

end

end A305056.P14676667969329026719

/-! ## A305056.P16028196309127666406

`A307107(A293635(n+1))`
-/

namespace A305056.P16028196309127666406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307107 (A293635 (n + 1)).toNat

end

end A305056.P16028196309127666406

/-! ## A305056.P2059806816025400985

`A004394(n+1)/A247451(A293635(n+1))`
-/

namespace A305056.P2059806816025400985
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004394 (n + 1) : ℚ) / (A247451 (A293635 (n + 1)).toNat : ℚ)

end

end A305056.P2059806816025400985

/-! ## A305056.P783134365739653944

`A025487(A293635(n+1))/A002110(A305025(n+1))`
-/

namespace A305056.P783134365739653944
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025487 (A293635 (n + 1)).toNat : ℚ) / (A002110 (A305025 (n + 1)).toNat : ℚ)

end

end A305056.P783134365739653944

/-! ## A305056.P6659832140327090333

`A397499(A332035(n+1))`
-/

namespace A305056.P6659832140327090333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397499 (A332035 (n + 1)).toNat

end

end A305056.P6659832140327090333

/-! ## A305056.P1488443561963811023

`A004394(n+1)/gcd(A002110(n), A004394(n+1))`
-/

namespace A305056.P1488443561963811023
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004394 (n + 1) : ℚ) / (Int.gcd (A002110 n) (A004394 (n + 1)) : ℚ)

end

end A305056.P1488443561963811023

/-! ## A305056.P11622161446968074864

`A055932(A332035(n+1))/A002110(A305025(n+1))`
-/

namespace A305056.P11622161446968074864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055932 (A332035 (n + 1)).toNat : ℚ) / (A002110 (A305025 (n + 1)).toNat : ℚ)

end

end A305056.P11622161446968074864

/-! ## A305056.P6468527155917783752

`lcm(A002110(n), A004394(n+1))/A002110(n)`
-/

namespace A305056.P6468527155917783752
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A002110 n) (A004394 (n + 1)) : ℚ) / (A002110 n : ℚ)

end

end A305056.P6468527155917783752

/-!
# A305058: Totients t such that the number of divisors of t equals the number of solutions of phi(x) = t.

The programs for A305058, there is no canonical definition to state claims against.
-/

/-! ## A305058.P6733457268690130871

`eq[0, A322019(A028310(n))]`
-/

namespace A305058.P6733457268690130871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322019 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A305058.P6733457268690130871

/-!
# A305059: Triangle read by rows: T(n,k) is the number of connected unicyclic graphs on n unlabeled nodes with cycle length k and all nodes having degree at most 4.

The programs for A305059, there is no canonical definition to state claims against.
-/

/-! ## A305059.P14432135069990282750

`A340792(A098747(n+1))`
-/

namespace A305059.P14432135069990282750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340792 (A098747 (n + 1)).toNat

end

end A305059.P14432135069990282750

/-! ## A305059.P6252822290733239359

`A381637(A144886(n+1))`
-/

namespace A305059.P6252822290733239359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381637 (A144886 (n + 1)).toNat

end

end A305059.P6252822290733239359

/-! ## A305059.P15697403528467193449

`A087845(3*A213936(n+1))`
-/

namespace A305059.P15697403528467193449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087845 (3 * A213936 (n + 1)).toNat

end

end A305059.P15697403528467193449

/-! ## A305059.P3304027195166035473

`∑{e}[A059474(A134134(n+1)), #]`
-/

namespace A305059.P3304027195166035473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059474 (A134134 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A305059.P3304027195166035473

/-! ## A305059.P5089848437140137423

`∑{e}[A134401(A106240(n+1)), #]`
-/

namespace A305059.P5089848437140137423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134401 (A106240 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A305059.P5089848437140137423

/-!
# A305060: a(n) = 18*2^n + 10.

The programs for A305060, the canonical program `A305060.P11071758838076518638` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305060 has offset 0).

The definition of A305060 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `18*2^n+10` (program `A305060.P11071758838076518638`, by `A305060.P11071758838076518638.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305060.P11071758838076518638

`18*2^n+10`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305060

/-- `18*2^n+10` -/
def P11071758838076518638.Spec : Prop :=
  ∀ n, (P11071758838076518638.a n : ℤ) = A305060 n

theorem P11071758838076518638.correct : P11071758838076518638.Spec := by
  intro n
  simp only [A305060]

end A305060

/-! ## A305060.P887488186241302429

`ogf((28-38x)/(1-3x+2x^2))`
-/

namespace A305060.P887488186241302429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [28, -38] [1, -3, 2] n

end

end A305060.P887488186241302429

namespace A305060

/-- `ogf((28-38x)/(1-3x+2x^2))` -/
def P887488186241302429.Spec : Prop :=
  ∀ n, P887488186241302429.a n = A305060 n

/-- Found by the tactic `generating_function`. -/
theorem P887488186241302429.correct : P887488186241302429.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A305060, Nat.add_sub_cancel, A305060.P887488186241302429.a, A305060.P11071758838076518638.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A305060

/-! ## A305060.P4253743445952928515

`2*a(n-1)-10` with `a(0)=28`
-/

namespace A305060.P4253743445952928515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [28] fun n a =>
  2 * a (n - 1) - 10

end

end A305060.P4253743445952928515

namespace A305060

/-- `2*a(n-1)-10` -/
def P4253743445952928515.Spec : Prop :=
  ∀ n, P4253743445952928515.a n = A305060 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4253743445952928515.correct : P4253743445952928515.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A305060, Nat.add_sub_cancel, A305060.P4253743445952928515.a, A305060.P11071758838076518638.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A305060, Nat.add_sub_cancel, A305060.P4253743445952928515.a, A305060.P11071758838076518638.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305060

/-! ## A305060.P17482624661130670057

`2*(a(n-1)-5)` with `a(0)=28`
-/

namespace A305060.P17482624661130670057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [28] fun n a =>
  2 * (a (n - 1) - 5)

end

end A305060.P17482624661130670057

namespace A305060

/-- `2*(a(n-1)-5)` -/
def P17482624661130670057.Spec : Prop :=
  ∀ n, P17482624661130670057.a n = A305060 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17482624661130670057.correct : P17482624661130670057.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A305060, Nat.add_sub_cancel, A305060.P17482624661130670057.a, A305060.P11071758838076518638.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A305060, Nat.add_sub_cancel, A305060.P17482624661130670057.a, A305060.P11071758838076518638.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305060

/-! ## A305060.P10722646832076517059

`lcm(2, 5-a(n-1))` with `a(0)=28`
-/

namespace A305060.P10722646832076517059
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [28] fun n a =>
  Int.lcm 2 (5 - (a (n - 1) : ℤ))

end

end A305060.P10722646832076517059

namespace A305060

/-- `lcm(2, 5-a(n-1))` -/
def P10722646832076517059.Spec : Prop :=
  ∀ n, (P10722646832076517059.a n : ℤ) = A305060 n

end A305060

/-! ## A305060.P9448938953577975094

`2*(A083705(n)+4)`
-/

namespace A305060.P9448938953577975094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A083705 n + 4)

end

end A305060.P9448938953577975094

namespace A305060

/-- `2*(A083705(n)+4)` -/
def P9448938953577975094.Spec : Prop :=
  ∀ n, P9448938953577975094.a n = A305060 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9448938953577975094.correct : P9448938953577975094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305060] [A305060.P9448938953577975094.a, A305060.P11071758838076518638.a] [A083705, A083705.P9593566167320411800.a]

end A305060

/-! ## A305060.P5138433847078288629

`2*(A005010(n)+5)`
-/

namespace A305060.P5138433847078288629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A005010 n + 5)

end

end A305060.P5138433847078288629

namespace A305060

/-- `2*(A005010(n)+5)` -/
def P5138433847078288629.Spec : Prop :=
  ∀ n, P5138433847078288629.a n = A305060 n

/-- Found by the tactic `unfold_references`. -/
theorem P5138433847078288629.correct : P5138433847078288629.Spec := by
  intro n
  simp only [A305060, Nat.add_sub_cancel, A305060.P5138433847078288629.a, A305060.P11071758838076518638.a, A005010, A005010.P13530636184195266107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305060

/-! ## A305060.P16288409407817567222

`2*(A168596(n)-A028399(n+2))`
-/

namespace A305060.P16288409407817567222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A168596 n - A028399 (n + 2))

end

end A305060.P16288409407817567222

namespace A305060

/-- `2*(A168596(n)-A028399(n+2))` -/
def P16288409407817567222.Spec : Prop :=
  ∀ n, P16288409407817567222.a n = A305060 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16288409407817567222.correct : P16288409407817567222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305060] [A305060.P16288409407817567222.a, A305060.P11071758838076518638.a] [A028399, A028399.P13231387857369289055.a, A168596, A168596.P5310469418955877328.a]

end A305060

/-!
# A305061: a(n) = 20*2^n + 14.

The programs for A305061, the canonical program `A305061.P15642789242644756684` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305061 has offset 0).

The definition of A305061 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `20*2^n+14` (program `A305061.P15642789242644756684`, by `A305061.P15642789242644756684.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305061.P15642789242644756684

`20*2^n+14`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305061

/-- `20*2^n+14` -/
def P15642789242644756684.Spec : Prop :=
  ∀ n, (P15642789242644756684.a n : ℤ) = A305061 n

theorem P15642789242644756684.correct : P15642789242644756684.Spec := by
  intro n
  simp only [A305061]

end A305061

/-! ## A305061.P8440348579277486488

`ogf((34-48x)/(1-3x+2x^2))`
-/

namespace A305061.P8440348579277486488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [34, -48] [1, -3, 2] n

end

end A305061.P8440348579277486488

namespace A305061

/-- `ogf((34-48x)/(1-3x+2x^2))` -/
def P8440348579277486488.Spec : Prop :=
  ∀ n, P8440348579277486488.a n = A305061 n

/-- Found by the tactic `generating_function`. -/
theorem P8440348579277486488.correct : P8440348579277486488.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A305061, Nat.add_sub_cancel, A305061.P8440348579277486488.a, A305061.P15642789242644756684.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A305061

/-! ## A305061.P7006287984025849904

`3*a(n-1)-2*a(n-2)` with `a(0)=34, a(1)=54`
-/

namespace A305061.P7006287984025849904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [34, 54] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A305061.P7006287984025849904

namespace A305061

/-- `3*a(n-1)-2*a(n-2)` -/
def P7006287984025849904.Spec : Prop :=
  ∀ n, P7006287984025849904.a n = A305061 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7006287984025849904.correct : P7006287984025849904.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A305061, Nat.add_sub_cancel, A305061.P7006287984025849904.a, A305061.P15642789242644756684.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A305061, Nat.add_sub_cancel, A305061.P7006287984025849904.a, A305061.P15642789242644756684.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305061

/-! ## A305061.P17342314483023970154

`2*(a(n-1)-7)` with `a(0)=34`
-/

namespace A305061.P17342314483023970154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [34] fun n a =>
  2 * (a (n - 1) - 7)

end

end A305061.P17342314483023970154

namespace A305061

/-- `2*(a(n-1)-7)` -/
def P17342314483023970154.Spec : Prop :=
  ∀ n, P17342314483023970154.a n = A305061 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17342314483023970154.correct : P17342314483023970154.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A305061, Nat.add_sub_cancel, A305061.P17342314483023970154.a, A305061.P15642789242644756684.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A305061, Nat.add_sub_cancel, A305061.P17342314483023970154.a, A305061.P15642789242644756684.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305061

/-! ## A305061.P9371980820550585309

`∑[a(n-1)/sqrt(1/4)]` with `a(0)=34, a(1)=20`
-/

namespace A305061.P9371980820550585309
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [34, 20] fun n f1 =>
  f1 (n - 1) / Real.sqrt ((1 : ℚ) / 4 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305061.P9371980820550585309

namespace A305061

/-- `∑[a(n-1)/sqrt(1/4)]` -/
def P9371980820550585309.Spec : Prop :=
  ∀ n, P9371980820550585309.a n = (A305061 n : ℝ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9371980820550585309.correct : P9371980820550585309.Spec := by
  sequence_tactic Tactics.offset_window_closers [A305061] [A305061.P9371980820550585309.f1, A305061.P9371980820550585309.a, A305061.P15642789242644756684.a] []

end A305061

/-! ## A305061.P9974250166745128070

`2*(A231643(n+1)+2)`
-/

namespace A305061.P9974250166745128070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A231643 (n + 1) + 2)

end

end A305061.P9974250166745128070

namespace A305061

/-- `2*(A231643(n+1)+2)` -/
def P9974250166745128070.Spec : Prop :=
  ∀ n, P9974250166745128070.a n = A305061 n

/-- Found by the tactic `unfold_references`. -/
theorem P9974250166745128070.correct : P9974250166745128070.Spec := by
  intro n
  simp only [A305061, Nat.add_sub_cancel, A305061.P9974250166745128070.a, A305061.P15642789242644756684.a, A231643, A231643.P11920559642325864734.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305061

/-! ## A305061.P12485758496832621190

`2*(7+A020714(n+1))`
-/

namespace A305061.P12485758496832621190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (7 + A020714 (n + 1))

end

end A305061.P12485758496832621190

namespace A305061

/-- `2*(7+A020714(n+1))` -/
def P12485758496832621190.Spec : Prop :=
  ∀ n, P12485758496832621190.a n = A305061 n

/-- Found by the tactic `unfold_references`. -/
theorem P12485758496832621190.correct : P12485758496832621190.Spec := by
  intro n
  simp only [A305061, Nat.add_sub_cancel, A305061.P12485758496832621190.a, A305061.P15642789242644756684.a, A020714, A020714.P4672987561035728998.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305061

/-! ## A305061.P9347614437118070409

`2*(A063920(2*n)+7)`
-/

namespace A305061.P9347614437118070409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A063920 (2 * n) + 7)

end

end A305061.P9347614437118070409

namespace A305061

/-- `2*(A063920(2*n)+7)` -/
def P9347614437118070409.Spec : Prop :=
  ∀ n, P9347614437118070409.a n = A305061 n

end A305061

/-! ## A305061.P2089742264987071497

`2*(A168415(n)+A005010(n))`
-/

namespace A305061.P2089742264987071497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A168415 n + A005010 n)

end

end A305061.P2089742264987071497

namespace A305061

/-- `2*(A168415(n)+A005010(n))` -/
def P2089742264987071497.Spec : Prop :=
  ∀ n, P2089742264987071497.a n = A305061 n

/-- Found by the tactic `unfold_references`. -/
theorem P2089742264987071497.correct : P2089742264987071497.Spec := by
  intro n
  simp only [A305061, Nat.add_sub_cancel, A305061.P2089742264987071497.a, A305061.P15642789242644756684.a, A005010, A005010.P13530636184195266107.a, A168415, A168415.P15469723963420890649.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305061

/-!
# A305062: a(n) = 96*2^n + 80.

The programs for A305062, the canonical program `A305062.P6751208431558569708` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305062 has offset 0).

The definition of A305062 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `96*2^n+80` (program `A305062.P6751208431558569708`, by `A305062.P6751208431558569708.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305062.P6751208431558569708

`96*2^n+80`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305062

/-- `96*2^n+80` -/
def P6751208431558569708.Spec : Prop :=
  ∀ n, (P6751208431558569708.a n : ℤ) = A305062 n

theorem P6751208431558569708.correct : P6751208431558569708.Spec := by
  intro n
  simp only [A305062]

end A305062

/-! ## A305062.P1023687377734585613

`ogf((176-256x)/(1-3x+2x^2))`
-/

namespace A305062.P1023687377734585613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [176, -256] [1, -3, 2] n

end

end A305062.P1023687377734585613

namespace A305062

/-- `ogf((176-256x)/(1-3x+2x^2))` -/
def P1023687377734585613.Spec : Prop :=
  ∀ n, P1023687377734585613.a n = A305062 n

/-- Found by the tactic `generating_function`. -/
theorem P1023687377734585613.correct : P1023687377734585613.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A305062, Nat.add_sub_cancel, A305062.P1023687377734585613.a, A305062.P6751208431558569708.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A305062

/-! ## A305062.P12809212860882383912

`3*a(n-1)-2*a(n-2)` with `a(0)=176, a(1)=272`
-/

namespace A305062.P12809212860882383912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [176, 272] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A305062.P12809212860882383912

namespace A305062

/-- `3*a(n-1)-2*a(n-2)` -/
def P12809212860882383912.Spec : Prop :=
  ∀ n, P12809212860882383912.a n = A305062 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12809212860882383912.correct : P12809212860882383912.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A305062, Nat.add_sub_cancel, A305062.P12809212860882383912.a, A305062.P6751208431558569708.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A305062, Nat.add_sub_cancel, A305062.P12809212860882383912.a, A305062.P6751208431558569708.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305062

/-! ## A305062.P5143793354515643451

`4*(A211715(1+n)+10)`
-/

namespace A305062.P5143793354515643451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A211715 (1 + n) + 10)

end

end A305062.P5143793354515643451

namespace A305062

/-- `4*(A211715(1+n)+10)` -/
def P5143793354515643451.Spec : Prop :=
  ∀ n, P5143793354515643451.a n = A305062 n

end A305062

/-! ## A305062.P6272813387390262270

`8*(A081808(n+1)+10)`
-/

namespace A305062.P6272813387390262270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (A081808 (n + 1) + 10)

end

end A305062.P6272813387390262270

namespace A305062

/-- `8*(A081808(n+1)+10)` -/
def P6272813387390262270.Spec : Prop :=
  ∀ n, P6272813387390262270.a n = A305062 n

/-- Found by the tactic `unfold_references`. -/
theorem P6272813387390262270.correct : P6272813387390262270.Spec := by
  intro n
  simp only [A305062, Nat.add_sub_cancel, A305062.P6272813387390262270.a, A305062.P6751208431558569708.a, A081808, A081808.P2560799609935196517.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305062

/-! ## A305062.P9337775451953912997

`8*(A007283(n+2)+10)`
-/

namespace A305062.P9337775451953912997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (A007283 (n + 2) + 10)

end

end A305062.P9337775451953912997

namespace A305062

/-- `8*(A007283(n+2)+10)` -/
def P9337775451953912997.Spec : Prop :=
  ∀ n, P9337775451953912997.a n = A305062 n

/-- Found by the tactic `unfold_references`. -/
theorem P9337775451953912997.correct : P9337775451953912997.Spec := by
  intro n
  simp only [A305062, Nat.add_sub_cancel, A305062.P9337775451953912997.a, A305062.P6751208431558569708.a, A007283, A007283.P7218590649391847614.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305062

/-! ## A305062.P13289574434348894638

`8*(A003945(n+3)+10)`
-/

namespace A305062.P13289574434348894638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (A003945 (n + 3) + 10)

end

end A305062.P13289574434348894638

namespace A305062

/-- `8*(A003945(n+3)+10)` -/
def P13289574434348894638.Spec : Prop :=
  ∀ n, P13289574434348894638.a n = A305062 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13289574434348894638.correct : P13289574434348894638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305062] [A305062.P13289574434348894638.a, A305062.P6751208431558569708.a] [A003945, A003945.P12788170286662564492.a]

end A305062

/-! ## A305062.P2473735008210476374

`16*(A153893(n+1)+6)`
-/

namespace A305062.P2473735008210476374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * (A153893 (n + 1) + 6)

end

end A305062.P2473735008210476374

namespace A305062

/-- `16*(A153893(n+1)+6)` -/
def P2473735008210476374.Spec : Prop :=
  ∀ n, P2473735008210476374.a n = A305062 n

/-- Found by the tactic `unfold_references`. -/
theorem P2473735008210476374.correct : P2473735008210476374.Spec := by
  intro n
  simp only [A305062, Nat.add_sub_cancel, A305062.P2473735008210476374.a, A305062.P6751208431558569708.a, A153893, A153893.P14487975062432883580.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305062

/-! ## A305062.P7396593811663528066

`8*(2*A164094(n+1)+6)`
-/

namespace A305062.P7396593811663528066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (2 * A164094 (n + 1) + 6)

end

end A305062.P7396593811663528066

namespace A305062

/-- `8*(2*A164094(n+1)+6)` -/
def P7396593811663528066.Spec : Prop :=
  ∀ n, P7396593811663528066.a n = A305062 n

/-- Found by the tactic `unfold_references`. -/
theorem P7396593811663528066.correct : P7396593811663528066.Spec := by
  intro n
  simp only [A305062, Nat.add_sub_cancel, A305062.P7396593811663528066.a, A305062.P6751208431558569708.a, A164094, A164094.P5637307154488565271.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305062

/-! ## A305062.P10629410505041775656

`8*(3*(A000079(n+2)+3)+1)`
-/

namespace A305062.P10629410505041775656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (3 * (A000079 (n + 2) + 3) + 1)

end

end A305062.P10629410505041775656

namespace A305062

/-- `8*(3*(A000079(n+2)+3)+1)` -/
def P10629410505041775656.Spec : Prop :=
  ∀ n, P10629410505041775656.a n = A305062 n

/-- Found by the tactic `unfold_references`. -/
theorem P10629410505041775656.correct : P10629410505041775656.Spec := by
  intro n
  simp only [A305062, Nat.add_sub_cancel, A305062.P10629410505041775656.a, A305062.P6751208431558569708.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305062

/-! ## A305062.P407356356750200475

`A329637(A000124(n+9)-9)/2`
-/

namespace A305062.P407356356750200475
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A329637 (A000124 (n + 9) - 9).toNat : ℚ) / 2

end

end A305062.P407356356750200475

namespace A305062

/-- `A329637(A000124(n+9)-9)/2` -/
def P407356356750200475.Spec : Prop :=
  ∀ n, P407356356750200475.a n = (A305062 n : ℚ)

end A305062

/-!
# A305063: a(n) = 110*2^n + 118.

The programs for A305063, the canonical program `A305063.P17760620064274113846` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305063 has offset 0).

The definition of A305063 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `110*2^n+118` (program `A305063.P17760620064274113846`, by `A305063.P17760620064274113846.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305063.P17760620064274113846

`110*2^n+118`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305063

/-- `110*2^n+118` -/
def P17760620064274113846.Spec : Prop :=
  ∀ n, (P17760620064274113846.a n : ℤ) = A305063 n

theorem P17760620064274113846.correct : P17760620064274113846.Spec := by
  intro n
  simp only [A305063]

end A305063

/-! ## A305063.P17466440115648227526

`ogf((228-346x)/(1-3x+2x^2))`
-/

namespace A305063.P17466440115648227526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [228, -346] [1, -3, 2] n

end

end A305063.P17466440115648227526

namespace A305063

/-- `ogf((228-346x)/(1-3x+2x^2))` -/
def P17466440115648227526.Spec : Prop :=
  ∀ n, P17466440115648227526.a n = A305063 n

/-- Found by the tactic `generating_function`. -/
theorem P17466440115648227526.correct : P17466440115648227526.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A305063, Nat.add_sub_cancel, A305063.P17466440115648227526.a, A305063.P17760620064274113846.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A305063

/-! ## A305063.P11643662095424063474

`3*a(n-1)-2*a(n-2)` with `a(0)=228, a(1)=338`
-/

namespace A305063.P11643662095424063474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [228, 338] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A305063.P11643662095424063474

namespace A305063

/-- `3*a(n-1)-2*a(n-2)` -/
def P11643662095424063474.Spec : Prop :=
  ∀ n, P11643662095424063474.a n = A305063 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11643662095424063474.correct : P11643662095424063474.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A305063, Nat.add_sub_cancel, A305063.P11643662095424063474.a, A305063.P17760620064274113846.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A305063, Nat.add_sub_cancel, A305063.P11643662095424063474.a, A305063.P17760620064274113846.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305063

/-! ## A305063.P15061697782192541640

`A017485(2*A231643(n))`
-/

namespace A305063.P15061697782192541640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017485 (2 * A231643 n).toNat

end

end A305063.P15061697782192541640

namespace A305063

/-- `A017485(2*A231643(n))` -/
def P15061697782192541640.Spec : Prop :=
  ∀ n, P15061697782192541640.a n = A305063 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15061697782192541640.correct : P15061697782192541640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305063] [A305063.P15061697782192541640.a, A305063.P17760620064274113846.a] [A017485, A017485.P4370091181196038588.a, A231643, A231643.P11920559642325864734.a]

end A305063

/-!
# A305064: a(n) = 42*2^n - 20.

The programs for A305064, the canonical program `A305064.P8398010822638105161` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305064 has offset 0).

The definition of A305064 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `42*2^n-20` (program `A305064.P8398010822638105161`, by `A305064.P8398010822638105161.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305064.P8398010822638105161

`42*2^n-20`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305064

/-- `42*2^n-20` -/
def P8398010822638105161.Spec : Prop :=
  ∀ n, P8398010822638105161.a n = A305064 n

theorem P8398010822638105161.correct : P8398010822638105161.Spec := by
  intro n
  simp only [A305064]

end A305064

/-! ## A305064.P4993787956661571219

`ogf((22-2x)/(1-3x+2x^2))`
-/

namespace A305064.P4993787956661571219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [22, -2] [1, -3, 2] n

end

end A305064.P4993787956661571219

namespace A305064

/-- `ogf((22-2x)/(1-3x+2x^2))` -/
def P4993787956661571219.Spec : Prop :=
  ∀ n, P4993787956661571219.a n = A305064 n

/-- Found by the tactic `generating_function`. -/
theorem P4993787956661571219.correct : P4993787956661571219.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A305064, Nat.add_sub_cancel, A305064.P4993787956661571219.a, A305064.P8398010822638105161.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A305064

/-! ## A305064.P18076688483223719724

`3*a(n-1)-2*a(n-2)` with `a(0)=22, a(1)=64`
-/

namespace A305064.P18076688483223719724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [22, 64] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A305064.P18076688483223719724

namespace A305064

/-- `3*a(n-1)-2*a(n-2)` -/
def P18076688483223719724.Spec : Prop :=
  ∀ n, P18076688483223719724.a n = A305064 n

/-- Found by the tactic `recursion_induction`. -/
theorem P18076688483223719724.correct : P18076688483223719724.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A305064, Nat.add_sub_cancel, A305064.P18076688483223719724.a, A305064.P8398010822638105161.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A305064, Nat.add_sub_cancel, A305064.P18076688483223719724.a, A305064.P8398010822638105161.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305064

/-! ## A305064.P17702015667492521387

`2*(10+a(n-1))` with `a(0)=22`
-/

namespace A305064.P17702015667492521387
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [22] fun n a =>
  2 * (10 + a (n - 1))

end

end A305064.P17702015667492521387

namespace A305064

/-- `2*(10+a(n-1))` -/
def P17702015667492521387.Spec : Prop :=
  ∀ n, (P17702015667492521387.a n : ℤ) = A305064 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17702015667492521387.correct : P17702015667492521387.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A305064, Nat.add_sub_cancel, A305064.P17702015667492521387.a, A305064.P8398010822638105161.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A305064, Nat.add_sub_cancel, A305064.P17702015667492521387.a, A305064.P8398010822638105161.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305064

/-! ## A305064.P9167035718170549139

`∑[2*a(n-1)]` with `a(0)=22, a(1)=42`
-/

namespace A305064.P9167035718170549139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [22, 42] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305064.P9167035718170549139

namespace A305064

/-- `∑[2*a(n-1)]` -/
def P9167035718170549139.Spec : Prop :=
  ∀ n, (P9167035718170549139.a n : ℤ) = A305064 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9167035718170549139.correct : P9167035718170549139.Spec := by
  sequence_tactic Tactics.keepers_merged [A305064] [A305064.P9167035718170549139.f1, A305064.P9167035718170549139.a, A305064.P8398010822638105161.a] []

end A305064

/-! ## A305064.P7725995208164547816

`22-2*(1-a(n-1))` with `a(0)=22`
-/

namespace A305064.P7725995208164547816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [22] fun n a =>
  22 - 2 * (1 - a (n - 1))

end

end A305064.P7725995208164547816

namespace A305064

/-- `22-2*(1-a(n-1))` -/
def P7725995208164547816.Spec : Prop :=
  ∀ n, P7725995208164547816.a n = A305064 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7725995208164547816.correct : P7725995208164547816.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A305064, Nat.add_sub_cancel, A305064.P7725995208164547816.a, A305064.P8398010822638105161.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A305064, Nat.add_sub_cancel, A305064.P7725995208164547816.a, A305064.P8398010822638105161.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305064

/-! ## A305064.P15875557833790693822

`2*(A305158(n)+5)`
-/

namespace A305064.P15875557833790693822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A305158 n + 5)

end

end A305064.P15875557833790693822

namespace A305064

/-- `2*(A305158(n)+5)` -/
def P15875557833790693822.Spec : Prop :=
  ∀ n, P15875557833790693822.a n = A305064 n

/-- Found by the tactic `unfold_references`. -/
theorem P15875557833790693822.correct : P15875557833790693822.Spec := by
  intro n
  simp only [A305064, Nat.add_sub_cancel, A305064.P15875557833790693822.a, A305064.P8398010822638105161.a, A305158, A305158.P8022986441186121754.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305064

/-! ## A305064.P10790096712403526632

`2*(A304517(n+1)-A086225(n))`
-/

namespace A305064.P10790096712403526632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A304517 (n + 1) - A086225 n)

end

end A305064.P10790096712403526632

namespace A305064

/-- `2*(A304517(n+1)-A086225(n))` -/
def P10790096712403526632.Spec : Prop :=
  ∀ n, P10790096712403526632.a n = A305064 n

/-- Found by the tactic `unfold_references`. -/
theorem P10790096712403526632.correct : P10790096712403526632.Spec := by
  intro n
  simp only [A305064, Nat.add_sub_cancel, A305064.P10790096712403526632.a, A305064.P8398010822638105161.a, A086225, A086225.P10155150668756747458.a, A304517, A304517.P10519424751215155361.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A305064

/-! ## A305064.P11233446319891694749

`2*(A139697(n+2)-A083329(n+1))`
-/

namespace A305064.P11233446319891694749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A139697 (n + 2) - A083329 (n + 1))

end

end A305064.P11233446319891694749

namespace A305064

/-- `2*(A139697(n+2)-A083329(n+1))` -/
def P11233446319891694749.Spec : Prop :=
  ∀ n, P11233446319891694749.a n = A305064 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11233446319891694749.correct : P11233446319891694749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305064] [A305064.P11233446319891694749.a, A305064.P8398010822638105161.a] [A083329, A083329.P4694049377414067129.a, A139697, A139697.P3441591318575593331.a]

end A305064

/-! ## A305064.P6755915153150335971

`(A139700(n+2)+A139697(n+2))/2`
-/

namespace A305064.P6755915153150335971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139700 (n + 2) + A139697 (n + 2) : ℚ) / 2

end

end A305064.P6755915153150335971

namespace A305064

/-- `(A139700(n+2)+A139697(n+2))/2` -/
def P6755915153150335971.Spec : Prop :=
  ∀ n, P6755915153150335971.a n = (A305064 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6755915153150335971.correct : P6755915153150335971.Spec := by
  intro n
  simp only [A305064, Nat.add_sub_cancel, A305064.P6755915153150335971.a, A305064.P8398010822638105161.a, A139697, A139697.P3441591318575593331.a, A139700, A139700.P14305388242412979496.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305064

/-! ## A305064.P15825561471001465063

`A305066(n)%A248877(n+1)`
-/

namespace A305064.P15825561471001465063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A305066 n) (A248877 (n + 1))

end

end A305064.P15825561471001465063

namespace A305064

/-- `A305066(n)%A248877(n+1)` -/
def P15825561471001465063.Spec : Prop :=
  ∀ n, P15825561471001465063.a n = A305064 n

end A305064

/-! ## A305064.P12543432155479553470

`∑{#}[n+1, C(n+1, #)*A040399(#)]`
-/

namespace A305064.P12543432155479553470
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A040399 k

end

end A305064.P12543432155479553470

namespace A305064

/-- `∑{#}[n+1, C(n+1, #)*A040399(#)]` -/
def P12543432155479553470.Spec : Prop :=
  ∀ n, P12543432155479553470.a n = A305064 n

end A305064

/-!
# A305065: a(n) = 48*2^n - 24.

The programs for A305065, the canonical program `A305065.P15176425881241093860` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305065 has offset 0).

The definition of A305065 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `48*2^n-24` (program `A305065.P15176425881241093860`, by `A305065.P15176425881241093860.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305065.P14215534680015458263

`ogf(24/(1-3x+2x^2))`
-/

namespace A305065.P14215534680015458263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24] [1, -3, 2] n

end

end A305065.P14215534680015458263

namespace A305065

/-- `ogf(24/(1-3x+2x^2))` -/
def P14215534680015458263.Spec : Prop :=
  ∀ n, P14215534680015458263.a n = A305065 n

/-- Found by the tactic `generating_function`. -/
theorem P14215534680015458263.correct : P14215534680015458263.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A305065, Nat.add_sub_cancel, A305065.P14215534680015458263.a, A305065.P15176425881241093860.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A305065

/-! ## A305065.P15176425881241093860

`48*2^n-24`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305065

/-- `48*2^n-24` -/
def P15176425881241093860.Spec : Prop :=
  ∀ n, P15176425881241093860.a n = A305065 n

theorem P15176425881241093860.correct : P15176425881241093860.Spec := by
  intro n
  simp only [A305065]

end A305065

/-! ## A305065.P8080228182224473417

`3*a(n-1)-2*a(n-2)` with `a(0)=24, a(1)=72`
-/

namespace A305065.P8080228182224473417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [24, 72] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A305065.P8080228182224473417

namespace A305065

/-- `3*a(n-1)-2*a(n-2)` -/
def P8080228182224473417.Spec : Prop :=
  ∀ n, P8080228182224473417.a n = A305065 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8080228182224473417.correct : P8080228182224473417.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A305065, Nat.add_sub_cancel, A305065.P8080228182224473417.a, A305065.P15176425881241093860.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A305065, Nat.add_sub_cancel, A305065.P8080228182224473417.a, A305065.P15176425881241093860.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305065

/-! ## A305065.P3465436699115494254

`∑[lcm(3, 2^(n+3))]`
-/

namespace A305065.P3465436699115494254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (2 ^ (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P3465436699115494254

namespace A305065

/-- `∑[lcm(3, 2^(n+3))]` -/
def P3465436699115494254.Spec : Prop :=
  ∀ n, (P3465436699115494254.a n : ℤ) = A305065 n

end A305065

/-! ## A305065.P10872451232882403303

`lcm(8, ∑[3*2^n])`
-/

namespace A305065.P10872451232882403303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * 2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 8 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A305065.P10872451232882403303

namespace A305065

/-- `lcm(8, ∑[3*2^n])` -/
def P10872451232882403303.Spec : Prop :=
  ∀ n, (P10872451232882403303.a n : ℤ) = A305065 n

end A305065

/-! ## A305065.P5983662691226648529

`∑[2*a(n-1)]` with `a(0)=24`
-/

namespace A305065.P5983662691226648529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [24] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P5983662691226648529

namespace A305065

/-- `∑[2*a(n-1)]` -/
def P5983662691226648529.Spec : Prop :=
  ∀ n, (P5983662691226648529.a n : ℤ) = A305065 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5983662691226648529.correct : P5983662691226648529.Spec := by
  sequence_tactic Tactics.keepers_merged [A305065] [A305065.P5983662691226648529.f1, A305065.P5983662691226648529.a, A305065.P15176425881241093860.a] []

end A305065

/-! ## A305065.P7502421536285415241

`2*(a(n-1)+12)` with `a(0)=24`
-/

namespace A305065.P7502421536285415241
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [24] fun n a =>
  2 * (a (n - 1) + 12)

end

end A305065.P7502421536285415241

namespace A305065

/-- `2*(a(n-1)+12)` -/
def P7502421536285415241.Spec : Prop :=
  ∀ n, (P7502421536285415241.a n : ℤ) = A305065 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7502421536285415241.correct : P7502421536285415241.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A305065, Nat.add_sub_cancel, A305065.P7502421536285415241.a, A305065.P15176425881241093860.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A305065, Nat.add_sub_cancel, A305065.P7502421536285415241.a, A305065.P15176425881241093860.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305065

/-! ## A305065.P15090355380358044463

`∑[a(n-1)+a(n-1)]` with `a(0)=24`
-/

namespace A305065.P15090355380358044463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [24] fun n f1 =>
  f1 (n - 1) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P15090355380358044463

namespace A305065

/-- `∑[a(n-1)+a(n-1)]` -/
def P15090355380358044463.Spec : Prop :=
  ∀ n, (P15090355380358044463.a n : ℤ) = A305065 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15090355380358044463.correct : P15090355380358044463.Spec := by
  sequence_tactic Tactics.offset_window_closers [A305065] [A305065.P15090355380358044463.f1, A305065.P15090355380358044463.a, A305065.P15176425881241093860.a] []

end A305065

/-! ## A305065.P6339582754433639072

`∑[A081808(n+2)]`
-/

namespace A305065.P6339582754433639072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081808 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P6339582754433639072

namespace A305065

/-- `∑[A081808(n+2)]` -/
def P6339582754433639072.Spec : Prop :=
  ∀ n, P6339582754433639072.a n = A305065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6339582754433639072.correct : P6339582754433639072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305065] [A305065.P6339582754433639072.f1, A305065.P6339582754433639072.a, A305065.P15176425881241093860.a] [A081808, A081808.P2560799609935196517.a]

end A305065

/-! ## A305065.P11461543719268679646

`∑[A007283(n+3)]`
-/

namespace A305065.P11461543719268679646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P11461543719268679646

namespace A305065

/-- `∑[A007283(n+3)]` -/
def P11461543719268679646.Spec : Prop :=
  ∀ n, P11461543719268679646.a n = A305065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11461543719268679646.correct : P11461543719268679646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305065] [A305065.P11461543719268679646.f1, A305065.P11461543719268679646.a, A305065.P15176425881241093860.a] [A007283, A007283.P7218590649391847614.a]

end A305065

/-! ## A305065.P8687431170984765117

`∑[A091629(n+3)]`
-/

namespace A305065.P8687431170984765117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091629 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P8687431170984765117

namespace A305065

/-- `∑[A091629(n+3)]` -/
def P8687431170984765117.Spec : Prop :=
  ∀ n, P8687431170984765117.a n = A305065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8687431170984765117.correct : P8687431170984765117.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305065] [A305065.P8687431170984765117.f1, A305065.P8687431170984765117.a, A305065.P15176425881241093860.a] [A091629, A091629.P15422059899758948286.a]

end A305065

/-! ## A305065.P6622083853576629489

`∑[A132477(n+3)]`
-/

namespace A305065.P6622083853576629489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132477 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P6622083853576629489

namespace A305065

/-- `∑[A132477(n+3)]` -/
def P6622083853576629489.Spec : Prop :=
  ∀ n, P6622083853576629489.a n = A305065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6622083853576629489.correct : P6622083853576629489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305065] [A305065.P6622083853576629489.f1, A305065.P6622083853576629489.a, A305065.P15176425881241093860.a] [A132477, A132477.P11905172552266908438.a]

end A305065

/-! ## A305065.P3215637631235064834

`∑[A003945(n+4)]`
-/

namespace A305065.P3215637631235064834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P3215637631235064834

namespace A305065

/-- `∑[A003945(n+4)]` -/
def P3215637631235064834.Spec : Prop :=
  ∀ n, P3215637631235064834.a n = A305065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3215637631235064834.correct : P3215637631235064834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305065] [A305065.P3215637631235064834.f1, A305065.P3215637631235064834.a, A305065.P15176425881241093860.a] [A003945, A003945.P12788170286662564492.a]

end A305065

/-! ## A305065.P8329137581612090902

`∑[A042950(n+4)]`
-/

namespace A305065.P8329137581612090902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P8329137581612090902

namespace A305065

/-- `∑[A042950(n+4)]` -/
def P8329137581612090902.Spec : Prop :=
  ∀ n, P8329137581612090902.a n = A305065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8329137581612090902.correct : P8329137581612090902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305065] [A305065.P8329137581612090902.f1, A305065.P8329137581612090902.a, A305065.P15176425881241093860.a] [A042950, A042950.P4347672096873643109.a]

end A305065

/-! ## A305065.P7087082951185350438

`∑[A058764(n+4)]`
-/

namespace A305065.P7087082951185350438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058764 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P7087082951185350438

namespace A305065

/-- `∑[A058764(n+4)]` -/
def P7087082951185350438.Spec : Prop :=
  ∀ n, P7087082951185350438.a n = A305065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7087082951185350438.correct : P7087082951185350438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305065] [A305065.P7087082951185350438.f1, A305065.P7087082951185350438.a, A305065.P15176425881241093860.a] [A058764, A058764.P7242570610008364563.a]

end A305065

/-! ## A305065.P16299801204741143806

`∑[A082505(n+4)]`
-/

namespace A305065.P16299801204741143806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082505 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P16299801204741143806

namespace A305065

/-- `∑[A082505(n+4)]` -/
def P16299801204741143806.Spec : Prop :=
  ∀ n, P16299801204741143806.a n = A305065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16299801204741143806.correct : P16299801204741143806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305065] [A305065.P16299801204741143806.f1, A305065.P16299801204741143806.a, A305065.P15176425881241093860.a] [A082505, A082505.P9746330865414232677.a]

end A305065

/-! ## A305065.P10500411881135255921

`∑[A290859(n+4)]`
-/

namespace A305065.P10500411881135255921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290859 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P10500411881135255921

namespace A305065

/-- `∑[A290859(n+4)]` -/
def P10500411881135255921.Spec : Prop :=
  ∀ n, P10500411881135255921.a n = A305065 n

end A305065

/-! ## A305065.P13986961966531844136

`∑[A111286(n+5)]`
-/

namespace A305065.P13986961966531844136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111286 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305065.P13986961966531844136

namespace A305065

/-- `∑[A111286(n+5)]` -/
def P13986961966531844136.Spec : Prop :=
  ∀ n, P13986961966531844136.a n = A305065 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13986961966531844136.correct : P13986961966531844136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305065] [A305065.P13986961966531844136.f1, A305065.P13986961966531844136.a, A305065.P15176425881241093860.a] [A111286, A111286.P3549598627187142190.a]

end A305065

/-! ## A305065.P12459581759377649990

`4*Δ[A247620(n)]`
-/

namespace A305065.P12459581759377649990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247620 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (f1 (n + 1) - f1 n)

end

end A305065.P12459581759377649990

namespace A305065

/-- `4*Δ[A247620(n)]` -/
def P12459581759377649990.Spec : Prop :=
  ∀ n, P12459581759377649990.a n = A305065 n

/-- Found by the tactic `unfold_references`. -/
theorem P12459581759377649990.correct : P12459581759377649990.Spec := by
  intro n
  simp only [A305065, Nat.add_sub_cancel, A305065.P12459581759377649990.f1, A305065.P12459581759377649990.a, A305065.P15176425881241093860.a, A247620, A247620.P3501996909612434225.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A305065

/-! ## A305065.P9110245254768284887

`3*A159741(n+1)`
-/

namespace A305065.P9110245254768284887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A159741 (n + 1)

end

end A305065.P9110245254768284887

namespace A305065

/-- `3*A159741(n+1)` -/
def P9110245254768284887.Spec : Prop :=
  ∀ n, P9110245254768284887.a n = A305065 n

/-- Found by the tactic `unfold_references`. -/
theorem P9110245254768284887.correct : P9110245254768284887.Spec := by
  intro n
  simp only [A305065, Nat.add_sub_cancel, A305065.P9110245254768284887.a, A305065.P15176425881241093860.a, A159741, A159741.P12178551765370653186.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A305065

/-!
# A305066: a(n) = 234*2^n - 120.

The programs for A305066, the canonical program `A305066.P921502333372402444` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305066 has offset 0).

The definition of A305066 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `234*2^n-120` (program `A305066.P921502333372402444`, by `A305066.P921502333372402444.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305066.P921502333372402444

`234*2^n-120`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305066

/-- `234*2^n-120` -/
def P921502333372402444.Spec : Prop :=
  ∀ n, P921502333372402444.a n = A305066 n

theorem P921502333372402444.correct : P921502333372402444.Spec := by
  intro n
  simp only [A305066]

end A305066

/-! ## A305066.P11705043258917142844

`ogf((114+6x)/(1-3x+2x^2))`
-/

namespace A305066.P11705043258917142844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [114, 6] [1, -3, 2] n

end

end A305066.P11705043258917142844

namespace A305066

/-- `ogf((114+6x)/(1-3x+2x^2))` -/
def P11705043258917142844.Spec : Prop :=
  ∀ n, P11705043258917142844.a n = A305066 n

/-- Found by the tactic `generating_function`. -/
theorem P11705043258917142844.correct : P11705043258917142844.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A305066, Nat.add_sub_cancel, A305066.P11705043258917142844.a, A305066.P921502333372402444.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A305066

/-! ## A305066.P560362082292381366

`3*a(n-1)-2*a(n-2)` with `a(0)=114, a(1)=348`
-/

namespace A305066.P560362082292381366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [114, 348] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A305066.P560362082292381366

namespace A305066

/-- `3*a(n-1)-2*a(n-2)` -/
def P560362082292381366.Spec : Prop :=
  ∀ n, P560362082292381366.a n = A305066 n

/-- Found by the tactic `recursion_induction`. -/
theorem P560362082292381366.correct : P560362082292381366.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A305066, Nat.add_sub_cancel, A305066.P560362082292381366.a, A305066.P921502333372402444.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A305066, Nat.add_sub_cancel, A305066.P560362082292381366.a, A305066.P921502333372402444.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305066

/-! ## A305066.P8658973649978254273

`6*(3*A100206(n+1)-2)`
-/

namespace A305066.P8658973649978254273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (3 * A100206 (n + 1) - 2)

end

end A305066.P8658973649978254273

namespace A305066

/-- `6*(3*A100206(n+1)-2)` -/
def P8658973649978254273.Spec : Prop :=
  ∀ n, P8658973649978254273.a n = A305066 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8658973649978254273.correct : P8658973649978254273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305066] [A305066.P8658973649978254273.a, A305066.P921502333372402444.a] [A100206, A100206.P14311148647834747884.a]

end A305066

/-! ## A305066.P17041432909430387481

`3*(39*A255047(n+1)-1)`
-/

namespace A305066.P17041432909430387481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (39 * A255047 (n + 1) - 1)

end

end A305066.P17041432909430387481

namespace A305066

/-- `3*(39*A255047(n+1)-1)` -/
def P17041432909430387481.Spec : Prop :=
  ∀ n, P17041432909430387481.a n = A305066 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17041432909430387481.correct : P17041432909430387481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305066] [A305066.P17041432909430387481.a, A305066.P921502333372402444.a] [A255047, A255047.P15151361186674472798.a]

end A305066

/-! ## A305066.P8058772560150904598

`3*(A304612(n)+A033484(n))`
-/

namespace A305066.P8058772560150904598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A304612 n + A033484 n)

end

end A305066.P8058772560150904598

namespace A305066

/-- `3*(A304612(n)+A033484(n))` -/
def P8058772560150904598.Spec : Prop :=
  ∀ n, P8058772560150904598.a n = A305066 n

/-- Found by the tactic `unfold_references`. -/
theorem P8058772560150904598.correct : P8058772560150904598.Spec := by
  intro n
  simp only [A305066, Nat.add_sub_cancel, A305066.P8058772560150904598.a, A305066.P921502333372402444.a, A033484, A033484.P10856640375789116383.a, A304612, A304612.P12006408916224947038.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305066

/-!
# A305067: a(n) = 282*2^n - 150.

The programs for A305067, the canonical program `A305067.P15912666456447076027` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305067 has offset 0).

The definition of A305067 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `282*2^n-150` (program `A305067.P15912666456447076027`, by `A305067.P15912666456447076027.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305067.P15912666456447076027

`282*2^n-150`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305067

/-- `282*2^n-150` -/
def P15912666456447076027.Spec : Prop :=
  ∀ n, P15912666456447076027.a n = A305067 n

theorem P15912666456447076027.correct : P15912666456447076027.Spec := by
  intro n
  simp only [A305067]

end A305067

/-! ## A305067.P12619981344407090089

`3*a(n-1)-2*a(n-2)` with `a(0)=132, a(1)=414`
-/

namespace A305067.P12619981344407090089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [132, 414] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2)

end

end A305067.P12619981344407090089

namespace A305067

/-- `3*a(n-1)-2*a(n-2)` -/
def P12619981344407090089.Spec : Prop :=
  ∀ n, P12619981344407090089.a n = A305067 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12619981344407090089.correct : P12619981344407090089.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A305067, Nat.add_sub_cancel, A305067.P12619981344407090089.a, A305067.P15912666456447076027.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A305067, Nat.add_sub_cancel, A305067.P12619981344407090089.a, A305067.P15912666456447076027.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A305067

/-! ## A305067.P12342995236305210708

`6*(A305065(n)-A000051(n))`
-/

namespace A305067.P12342995236305210708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A305065 n - A000051 n)

end

end A305067.P12342995236305210708

namespace A305067

/-- `6*(A305065(n)-A000051(n))` -/
def P12342995236305210708.Spec : Prop :=
  ∀ n, P12342995236305210708.a n = A305067 n

/-- Found by the tactic `unfold_references`. -/
theorem P12342995236305210708.correct : P12342995236305210708.Spec := by
  intro n
  simp only [A305067, Nat.add_sub_cancel, A305067.P12342995236305210708.a, A305067.P15912666456447076027.a, A000051, A000051.P14067217022188782580.a, A305065, A305065.P15176425881241093860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305067

/-! ## A305067.P4639997025983273642

`6*(A248877(1+n)-A000079(n))`
-/

namespace A305067.P4639997025983273642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A248877 (1 + n) - A000079 n)

end

end A305067.P4639997025983273642

namespace A305067

/-- `6*(A248877(1+n)-A000079(n))` -/
def P4639997025983273642.Spec : Prop :=
  ∀ n, P4639997025983273642.a n = A305067 n

end A305067

/-!
# A305068: a(n) = 54*n - 18 (n>=1).

The programs for A305068, the canonical program `A305068.P4121231179080299152` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305068 has offset 1).

The definition of A305068 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `54*(n+1)-18` (program `A305068.P4121231179080299152`, by `A305068.P4121231179080299152.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305068.P4121231179080299152

`54*(n+1)-18`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305068

/-- `54*(n+1)-18` -/
def P4121231179080299152.Spec : Prop :=
  ∀ n, P4121231179080299152.a n = A305068 (n + 1)

theorem P4121231179080299152.correct : P4121231179080299152.Spec := by
  intro n
  simp only [A305068, Nat.add_sub_cancel]

end A305068

/-!
# A305069: a(n) = 117*n - 72 (n>=1).

The programs for A305069, the canonical program `A305069.P4398503455629357812` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305069 has offset 1).

The definition of A305069 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `117*(n+1)-72` (program `A305069.P4398503455629357812`, by `A305069.P4398503455629357812.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305069.P4398503455629357812

`117*(n+1)-72`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305069

/-- `117*(n+1)-72` -/
def P4398503455629357812.Spec : Prop :=
  ∀ n, P4398503455629357812.a n = A305069 (n + 1)

theorem P4398503455629357812.correct : P4398503455629357812.Spec := by
  intro n
  simp only [A305069, Nat.add_sub_cancel]

end A305069

/-!
# A305070: a(n) = 378*n^2 - 54*n (n>=1).

The programs for A305070, the canonical program `A305070.P13019323945714558940` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305070 has offset 1).

The definition of A305070 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `378*(n+1)²-54*(n+1)` (program `A305070.P13019323945714558940`, by `A305070.P13019323945714558940.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305070.P5325490182740440184

`ogf((324+432x)/(1-3x+3x^2-x^3))`
-/

namespace A305070.P5325490182740440184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [324, 432] [1, -3, 3, -1] n

end

end A305070.P5325490182740440184

namespace A305070

/-- `ogf((324+432x)/(1-3x+3x^2-x^3))` -/
def P5325490182740440184.Spec : Prop :=
  ∀ n, P5325490182740440184.a n = A305070 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5325490182740440184.correct : P5325490182740440184.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A305070, Nat.add_sub_cancel, A305070.P5325490182740440184.a, A305070.P13019323945714558940.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A305070

/-! ## A305070.P13019323945714558940

`378*(n+1)²-54*(n+1)`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305070

/-- `378*(n+1)²-54*(n+1)` -/
def P13019323945714558940.Spec : Prop :=
  ∀ n, P13019323945714558940.a n = A305070 (n + 1)

theorem P13019323945714558940.correct : P13019323945714558940.Spec := by
  intro n
  simp only [A305070, Nat.add_sub_cancel]

end A305070

/-! ## A305070.P17352860746796893511

`54*(7*A000290(n+1)-(n+1))`
-/

namespace A305070.P17352860746796893511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  54 * (7 * A000290 (n + 1) - (n + 1 : ℤ))

end

end A305070.P17352860746796893511

namespace A305070

/-- `54*(7*A000290(n+1)-(n+1))` -/
def P17352860746796893511.Spec : Prop :=
  ∀ n, P17352860746796893511.a n = A305070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17352860746796893511.correct : P17352860746796893511.Spec := by
  intro n
  simp only [A305070, Nat.add_sub_cancel, A305070.P17352860746796893511.a, A305070.P13019323945714558940.a, A000290, A000290.P12206242496348924484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305070

/-! ## A305070.P845606765615551039

`9*(A017053(n)-n)*A017053(n)`
-/

namespace A305070.P845606765615551039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * (A017053 n - (n : ℤ)) * A017053 n

end

end A305070.P845606765615551039

namespace A305070

/-- `9*(A017053(n)-n)*A017053(n)` -/
def P845606765615551039.Spec : Prop :=
  ∀ n, P845606765615551039.a n = A305070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P845606765615551039.correct : P845606765615551039.Spec := by
  intro n
  simp only [A305070, Nat.add_sub_cancel, A305070.P845606765615551039.a, A305070.P13019323945714558940.a, A017053, A017053.P7458143650627556555.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305070

/-! ## A305070.P8352928611423773021

`3*(7*n+6)*A008600(n+1)`
-/

namespace A305070.P8352928611423773021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (7 * n + 6) : ℤ) * A008600 (n + 1)

end

end A305070.P8352928611423773021

namespace A305070

/-- `3*(7*n+6)*A008600(n+1)` -/
def P8352928611423773021.Spec : Prop :=
  ∀ n, P8352928611423773021.a n = A305070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8352928611423773021.correct : P8352928611423773021.Spec := by
  intro n
  simp only [A305070, Nat.add_sub_cancel, A305070.P8352928611423773021.a, A305070.P13019323945714558940.a, A008600, A008600.P8081908058967824863.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305070

/-! ## A305070.P10904180467131089183

`12*(A000217(A004771(n))-A000217(n+1))`
-/

namespace A305070.P10904180467131089183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * (A000217 (A004771 n).toNat - A000217 (n + 1))

end

end A305070.P10904180467131089183

namespace A305070

/-- `12*(A000217(A004771(n))-A000217(n+1))` -/
def P10904180467131089183.Spec : Prop :=
  ∀ n, P10904180467131089183.a n = A305070 (n + 1)

end A305070

/-! ## A305070.P7553891269590608734

`3*A316466(3*(n+1))`
-/

namespace A305070.P7553891269590608734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A316466 (3 * (n + 1))

end

end A305070.P7553891269590608734

namespace A305070

/-- `3*A316466(3*(n+1))` -/
def P7553891269590608734.Spec : Prop :=
  ∀ n, P7553891269590608734.a n = A305070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7553891269590608734.correct : P7553891269590608734.Spec := by
  intro n
  simp only [A305070, Nat.add_sub_cancel, A305070.P7553891269590608734.a, A305070.P13019323945714558940.a, A316466, A316466.P14248741323085177896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305070

/-! ## A305070.P1355507874481438438

`3*4*A218471(3*(n+1))`
-/

namespace A305070.P1355507874481438438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (4 * A218471 (3 * (n + 1)))

end

end A305070.P1355507874481438438

namespace A305070

/-- `3*4*A218471(3*(n+1))` -/
def P1355507874481438438.Spec : Prop :=
  ∀ n, P1355507874481438438.a n = A305070 (n + 1)

end A305070

/-! ## A305070.P11476200174097230168

`A008585(A017041(2*n+1))*9*(n+1)`
-/

namespace A305070.P11476200174097230168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 (A017041 (2 * n + 1)).toNat * (9 * (n + 1) : ℤ)

end

end A305070.P11476200174097230168

namespace A305070

/-- `A008585(A017041(2*n+1))*9*(n+1)` -/
def P11476200174097230168.Spec : Prop :=
  ∀ n, P11476200174097230168.a n = A305070 (n + 1)

end A305070

/-!
# A305071: a(n) = 972*n^2 - 270*n (n>=1).

The programs for A305071, the canonical program `A305071.P10479033954878364053` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305071 has offset 1).

The definition of A305071 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `972*(n+1)²-270*(n+1)` (program `A305071.P10479033954878364053`, by `A305071.P10479033954878364053.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305071.P10479033954878364053

`972*(n+1)²-270*(n+1)`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305071

/-- `972*(n+1)²-270*(n+1)` -/
def P10479033954878364053.Spec : Prop :=
  ∀ n, P10479033954878364053.a n = A305071 (n + 1)

theorem P10479033954878364053.correct : P10479033954878364053.Spec := by
  intro n
  simp only [A305071, Nat.add_sub_cancel]

end A305071

/-! ## A305071.P7947201040491927467

`9*A304503(2*n+1)`
-/

namespace A305071.P7947201040491927467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A304503 (2 * n + 1)

end

end A305071.P7947201040491927467

namespace A305071

/-- `9*A304503(2*n+1)` -/
def P7947201040491927467.Spec : Prop :=
  ∀ n, P7947201040491927467.a n = A305071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7947201040491927467.correct : P7947201040491927467.Spec := by
  intro n
  simp only [A305071, Nat.add_sub_cancel, A305071.P7947201040491927467.a, A305071.P10479033954878364053.a, A304503, A304503.P4104484190920118502.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305071

/-! ## A305071.P3956576905471399209

`18*A051866(3*(n+1))`
-/

namespace A305071.P3956576905471399209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * A051866 (3 * (n + 1))

end

end A305071.P3956576905471399209

namespace A305071

/-- `18*A051866(3*(n+1))` -/
def P3956576905471399209.Spec : Prop :=
  ∀ n, P3956576905471399209.a n = A305071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3956576905471399209.correct : P3956576905471399209.Spec := by
  intro n
  simp only [A305071, Nat.add_sub_cancel, A305071.P3956576905471399209.a, A305071.P10479033954878364053.a, A051866, A051866.P7037994286834974710.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305071

/-! ## A305071.P8123723624712467720

`A008600(n+1)*A298035(3*(n+1))`
-/

namespace A305071.P8123723624712467720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008600 (n + 1) * A298035 (3 * (n + 1))

end

end A305071.P8123723624712467720

namespace A305071

/-- `A008600(n+1)*A298035(3*(n+1))` -/
def P8123723624712467720.Spec : Prop :=
  ∀ n, P8123723624712467720.a n = A305071 (n + 1)

end A305071

/-! ## A305071.P17240748723038188451

`A008585(3*(n+1))*A008585(A017545(3*n+2))`
-/

namespace A305071.P17240748723038188451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 (3 * (n + 1)) * A008585 (A017545 (3 * n + 2)).toNat

end

end A305071.P17240748723038188451

namespace A305071

/-- `A008585(3*(n+1))*A008585(A017545(3*n+2))` -/
def P17240748723038188451.Spec : Prop :=
  ∀ n, P17240748723038188451.a n = A305071 (n + 1)

end A305071

/-! ## A305071.P17081481069511021193

`∑[A305548(A044102(2*n+1)-10)]`
-/

namespace A305071.P17081481069511021193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305548 (A044102 (2 * n + 1) - 10).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305071.P17081481069511021193

namespace A305071

/-- `∑[A305548(A044102(2*n+1)-10)]` -/
def P17081481069511021193.Spec : Prop :=
  ∀ n, P17081481069511021193.a n = A305071 (n + 1)

end A305071

/-!
# A305072: a(n) = 144*n^2 - 24*n (n>=1).

The programs for A305072, the canonical program `A305072.P165285397883766145` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305072 has offset 1).

The definition of A305072 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `144*(n+1)²-24*(n+1)` (program `A305072.P165285397883766145`, by `A305072.P165285397883766145.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305072.P1754243637333217346

`ogf((120+168x)/(1-3x+3x^2-x^3))`
-/

namespace A305072.P1754243637333217346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [120, 168] [1, -3, 3, -1] n

end

end A305072.P1754243637333217346

namespace A305072

/-- `ogf((120+168x)/(1-3x+3x^2-x^3))` -/
def P1754243637333217346.Spec : Prop :=
  ∀ n, P1754243637333217346.a n = A305072 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1754243637333217346.correct : P1754243637333217346.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A305072, Nat.add_sub_cancel, A305072.P1754243637333217346.a, A305072.P165285397883766145.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A305072

/-! ## A305072.P165285397883766145

`144*(n+1)²-24*(n+1)`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305072

/-- `144*(n+1)²-24*(n+1)` -/
def P165285397883766145.Spec : Prop :=
  ∀ n, P165285397883766145.a n = A305072 (n + 1)

theorem P165285397883766145.correct : P165285397883766145.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel]

end A305072

/-! ## A305072.P3907658965782652825

`xor(1, (12*n+11)²)`
-/

namespace A305072.P3907658965782652825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 ((12 * n + 11) ^ 2)

end

end A305072.P3907658965782652825

namespace A305072

/-- `xor(1, (12*n+11)²)` -/
def P3907658965782652825.Spec : Prop :=
  ∀ n, (P3907658965782652825.a n : ℤ) = A305072 (n + 1)

end A305072

/-! ## A305072.P8510569999203512923

`∑[lcm(24, 12*n+5)]`
-/

namespace A305072.P8510569999203512923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 24 (12 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305072.P8510569999203512923

namespace A305072

/-- `∑[lcm(24, 12*n+5)]` -/
def P8510569999203512923.Spec : Prop :=
  ∀ n, (P8510569999203512923.a n : ℤ) = A305072 (n + 1)

end A305072

/-! ## A305072.P1046664912368451902

`and((12*n+11)², -4)`
-/

namespace A305072.P1046664912368451902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((12 * n + 11) ^ 2 : ℤ) (-4)

end

end A305072.P1046664912368451902

namespace A305072

/-- `and((12*n+11)², -4)` -/
def P1046664912368451902.Spec : Prop :=
  ∀ n, P1046664912368451902.a n = A305072 (n + 1)

end A305072

/-! ## A305072.P1232029262273674680

`8*C(6*(n+1), 2)`
-/

namespace A305072.P1232029262273674680
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.choose (6 * (n + 1)) 2

end

end A305072.P1232029262273674680

namespace A305072

/-- `8*C(6*(n+1), 2)` -/
def P1232029262273674680.Spec : Prop :=
  ∀ n, (P1232029262273674680.a n : ℤ) = A305072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1232029262273674680.correct : P1232029262273674680.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel, A305072.P1232029262273674680.a, A305072.P165285397883766145.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A305072

/-! ## A305072.P9526343464832515738

`24*∑[a(n-1)+12]` with `a(0)=5`
-/

namespace A305072.P9526343464832515738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) + 12

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  24 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A305072.P9526343464832515738

namespace A305072

/-- `24*∑[a(n-1)+12]` -/
def P9526343464832515738.Spec : Prop :=
  ∀ n, (P9526343464832515738.a n : ℤ) = A305072 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9526343464832515738.correct : P9526343464832515738.Spec := by
  sequence_tactic Tactics.keepers_merged [A305072] [A305072.P9526343464832515738.f1, A305072.P9526343464832515738.a, A305072.P165285397883766145.a] []

end A305072

/-! ## A305072.P7250718815802365421

`∑[24*A017581(n)]`
-/

namespace A305072.P7250718815802365421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  24 * A017581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305072.P7250718815802365421

namespace A305072

/-- `∑[24*A017581(n)]` -/
def P7250718815802365421.Spec : Prop :=
  ∀ n, P7250718815802365421.a n = A305072 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7250718815802365421.correct : P7250718815802365421.Spec := by
  sequence_tactic Tactics.window7_closers_references [A305072] [A305072.P7250718815802365421.f1, A305072.P7250718815802365421.a, A305072.P165285397883766145.a] [A017581, A017581.P8854877261644846518.a]

end A305072

/-! ## A305072.P299143676509334589

`4*A291582(n+1)`
-/

namespace A305072.P299143676509334589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A291582 (n + 1)

end

end A305072.P299143676509334589

namespace A305072

/-- `4*A291582(n+1)` -/
def P299143676509334589.Spec : Prop :=
  ∀ n, P299143676509334589.a n = A305072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P299143676509334589.correct : P299143676509334589.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel, A305072.P299143676509334589.a, A305072.P165285397883766145.a, A291582, A291582.P5457921454360212602.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305072

/-! ## A305072.P5548233909298686187

`4*(n+1)*A209876(n+1)`
-/

namespace A305072.P5548233909298686187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n + 1 : ℤ) * A209876 (n + 1))

end

end A305072.P5548233909298686187

namespace A305072

/-- `4*(n+1)*A209876(n+1)` -/
def P5548233909298686187.Spec : Prop :=
  ∀ n, P5548233909298686187.a n = A305072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5548233909298686187.correct : P5548233909298686187.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel, A305072.P5548233909298686187.a, A305072.P165285397883766145.a, A209876, A209876.P240243196379828847.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305072

/-! ## A305072.P8599327198372582701

`6*4*(n+1)*A016969(n)`
-/

namespace A305072.P8599327198372582701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * ((4 * (n + 1) : ℤ) * A016969 n)

end

end A305072.P8599327198372582701

namespace A305072

/-- `6*4*(n+1)*A016969(n)` -/
def P8599327198372582701.Spec : Prop :=
  ∀ n, P8599327198372582701.a n = A305072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8599327198372582701.correct : P8599327198372582701.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel, A305072.P8599327198372582701.a, A305072.P165285397883766145.a, A016969, A016969.P9377817521032485226.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305072

/-! ## A305072.P201964804045386324

`(12*n+10)*A008594(n+1)`
-/

namespace A305072.P201964804045386324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * n + 10 : ℤ) * A008594 (n + 1)

end

end A305072.P201964804045386324

namespace A305072

/-- `(12*n+10)*A008594(n+1)` -/
def P201964804045386324.Spec : Prop :=
  ∀ n, P201964804045386324.a n = A305072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P201964804045386324.correct : P201964804045386324.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel, A305072.P201964804045386324.a, A305072.P165285397883766145.a, A008594, A008594.P9877215682521385096.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305072

/-! ## A305072.P4593666710262718581

`2*(n+1)*Δ[(2*A016777(n))²]`
-/

namespace A305072.P4593666710262718581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A016777 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) * (f1 (n + 1) - f1 n)

end

end A305072.P4593666710262718581

namespace A305072

/-- `2*(n+1)*Δ[(2*A016777(n))²]` -/
def P4593666710262718581.Spec : Prop :=
  ∀ n, P4593666710262718581.a n = A305072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4593666710262718581.correct : P4593666710262718581.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel, A305072.P4593666710262718581.f1, A305072.P4593666710262718581.a, A305072.P165285397883766145.a, A016777, A016777.P9931792138852554157.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305072

/-! ## A305072.P3662013106415066745

`(A017641(n)+2)*A017641(n)`
-/

namespace A305072.P3662013106415066745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A017641 n + 2) * A017641 n

end

end A305072.P3662013106415066745

namespace A305072

/-- `(A017641(n)+2)*A017641(n)` -/
def P3662013106415066745.Spec : Prop :=
  ∀ n, P3662013106415066745.a n = A305072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3662013106415066745.correct : P3662013106415066745.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel, A305072.P3662013106415066745.a, A305072.P165285397883766145.a, A017641, A017641.P7179824184075428685.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305072

/-! ## A305072.P1199384733579689974

`∑[A158543(n+1)-A158546(n)]`
-/

namespace A305072.P1199384733579689974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158543 (n + 1) - A158546 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305072.P1199384733579689974

namespace A305072

/-- `∑[A158543(n+1)-A158546(n)]` -/
def P1199384733579689974.Spec : Prop :=
  ∀ n, P1199384733579689974.a n = A305072 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1199384733579689974.correct : P1199384733579689974.Spec := by
  sequence_tactic Tactics.window7_closers_references [A305072] [A305072.P1199384733579689974.f1, A305072.P1199384733579689974.a, A305072.P165285397883766145.a] [A158543, A158543.P17864952982196229554.a, A158546, A158546.P11562335720534390101.a]

end A305072

/-! ## A305072.P17894462153036541760

`lcm(A037239(n+1), A291582(n+1))`
-/

namespace A305072.P17894462153036541760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A037239 (n + 1)) (A291582 (n + 1))

end

end A305072.P17894462153036541760

namespace A305072

/-- `lcm(A037239(n+1), A291582(n+1))` -/
def P17894462153036541760.Spec : Prop :=
  ∀ n, (P17894462153036541760.a n : ℤ) = A305072 (n + 1)

end A305072

/-! ## A305072.P7605639968951101844

`(A017655(n)-A017653(n))/A017653(n)`
-/

namespace A305072.P7605639968951101844
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017655 n - A017653 n : ℚ) / (A017653 n : ℚ)

end

end A305072.P7605639968951101844

namespace A305072

/-- `(A017655(n)-A017653(n))/A017653(n)` -/
def P7605639968951101844.Spec : Prop :=
  ∀ n, P7605639968951101844.a n = (A305072 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7605639968951101844.correct : P7605639968951101844.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel, A305072.P7605639968951101844.a, A305072.P165285397883766145.a, A017653, A017653.P10378373051193972998.a, A017655, A017655.P17498876050136259958.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305072

/-! ## A305072.P14380933747118107030

`Δ[(n+1)*A068628(n+1)]`
-/

namespace A305072.P14380933747118107030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A068628 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A305072.P14380933747118107030

namespace A305072

/-- `Δ[(n+1)*A068628(n+1)]` -/
def P14380933747118107030.Spec : Prop :=
  ∀ n, P14380933747118107030.a n = A305072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14380933747118107030.correct : P14380933747118107030.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel, A305072.P14380933747118107030.f1, A305072.P14380933747118107030.a, A305072.P165285397883766145.a, A068628, A068628.P15942527218144271604.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305072

/-! ## A305072.P15460717376714216037

`A008588(n+1)*A017617(2*n+1)`
-/

namespace A305072.P15460717376714216037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 (n + 1) * A017617 (2 * n + 1)

end

end A305072.P15460717376714216037

namespace A305072

/-- `A008588(n+1)*A017617(2*n+1)` -/
def P15460717376714216037.Spec : Prop :=
  ∀ n, P15460717376714216037.a n = A305072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15460717376714216037.correct : P15460717376714216037.Spec := by
  intro n
  simp only [A305072, Nat.add_sub_cancel, A305072.P15460717376714216037.a, A305072.P165285397883766145.a, A008588, A008588.P12386450284809463491.a, A017617, A017617.P15573883131522867575.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305072

/-! ## A305072.P13994513714792230233

`A017233(2*n+1)*A022144(n+1)`
-/

namespace A305072.P13994513714792230233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017233 (2 * n + 1) * A022144 (n + 1)

end

end A305072.P13994513714792230233

namespace A305072

/-- `A017233(2*n+1)*A022144(n+1)` -/
def P13994513714792230233.Spec : Prop :=
  ∀ n, P13994513714792230233.a n = A305072 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13994513714792230233.correct : P13994513714792230233.Spec := by
  sequence_tactic Tactics.window7_closers_references [A305072] [A305072.P13994513714792230233.a, A305072.P165285397883766145.a] [A017233, A017233.P12949994042344701827.a, A022144, A022144.P3637304218834470582.a]

end A305072

/-!
# A305073: a(n) = 288*n^2 - 96*n (n>=1).

The programs for A305073, the canonical program `A305073.P2127987445775996738` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305073 has offset 1).

The definition of A305073 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `288*(n+1)²-96*(n+1)` (program `A305073.P2127987445775996738`, by `A305073.P2127987445775996738.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305073.P15863787361720293839

`ogf((192+384x)/(1-3x+3x^2-x^3))`
-/

namespace A305073.P15863787361720293839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [192, 384] [1, -3, 3, -1] n

end

end A305073.P15863787361720293839

namespace A305073

/-- `ogf((192+384x)/(1-3x+3x^2-x^3))` -/
def P15863787361720293839.Spec : Prop :=
  ∀ n, P15863787361720293839.a n = A305073 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15863787361720293839.correct : P15863787361720293839.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A305073, Nat.add_sub_cancel, A305073.P15863787361720293839.a, A305073.P2127987445775996738.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A305073

/-! ## A305073.P2127987445775996738

`288*(n+1)²-96*(n+1)`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305073

/-- `288*(n+1)²-96*(n+1)` -/
def P2127987445775996738.Spec : Prop :=
  ∀ n, P2127987445775996738.a n = A305073 (n + 1)

theorem P2127987445775996738.correct : P2127987445775996738.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel]

end A305073

/-! ## A305073.P1964570128269139178

`64*C(3*(n+1), 2)`
-/

namespace A305073.P1964570128269139178
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  64 * Nat.choose (3 * (n + 1)) 2

end

end A305073.P1964570128269139178

namespace A305073

/-- `64*C(3*(n+1), 2)` -/
def P1964570128269139178.Spec : Prop :=
  ∀ n, (P1964570128269139178.a n : ℤ) = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1964570128269139178.correct : P1964570128269139178.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P1964570128269139178.a, A305073.P2127987445775996738.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P16906977872377054529

`64*∑[A017197(n)]`
-/

namespace A305073.P16906977872377054529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017197 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  64 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A305073.P16906977872377054529

namespace A305073

/-- `64*∑[A017197(n)]` -/
def P16906977872377054529.Spec : Prop :=
  ∀ n, P16906977872377054529.a n = A305073 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16906977872377054529.correct : P16906977872377054529.Spec := by
  sequence_tactic Tactics.window7_closers_references [A305073] [A305073.P16906977872377054529.f1, A305073.P16906977872377054529.a, A305073.P2127987445775996738.a] [A017197, A017197.P8201470797211874866.a]

end A305073

/-! ## A305073.P13040382652398368556

`2*(A017642(n)-4)`
-/

namespace A305073.P13040382652398368556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A017642 n - 4)

end

end A305073.P13040382652398368556

namespace A305073

/-- `2*(A017642(n)-4)` -/
def P13040382652398368556.Spec : Prop :=
  ∀ n, P13040382652398368556.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13040382652398368556.correct : P13040382652398368556.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P13040382652398368556.a, A305073.P2127987445775996738.a, A017642, A017642.P329126741911215366.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P17256492379659091834

`8*(A016970(n)-1)`
-/

namespace A305073.P17256492379659091834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (A016970 n - 1)

end

end A305073.P17256492379659091834

namespace A305073

/-- `8*(A016970(n)-1)` -/
def P17256492379659091834.Spec : Prop :=
  ∀ n, P17256492379659091834.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17256492379659091834.correct : P17256492379659091834.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P17256492379659091834.a, A305073.P2127987445775996738.a, A016970, A016970.P15900235009038966583.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P1184647995774708544

`64*A000217(3*n+2)`
-/

namespace A305073.P1184647995774708544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  64 * A000217 (3 * n + 2)

end

end A305073.P1184647995774708544

namespace A305073

/-- `64*A000217(3*n+2)` -/
def P1184647995774708544.Spec : Prop :=
  ∀ n, P1184647995774708544.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1184647995774708544.correct : P1184647995774708544.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P1184647995774708544.a, A305073.P2127987445775996738.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P10751876711130642893

`4*6*(n+1)*A017617(n)`
-/

namespace A305073.P10751876711130642893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (6 * (n + 1)) : ℤ) * A017617 n

end

end A305073.P10751876711130642893

namespace A305073

/-- `4*6*(n+1)*A017617(n)` -/
def P10751876711130642893.Spec : Prop :=
  ∀ n, P10751876711130642893.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10751876711130642893.correct : P10751876711130642893.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P10751876711130642893.a, A305073.P2127987445775996738.a, A017617, A017617.P15573883131522867575.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P3543163874863898698

`2*(12*n+8)*A008594(n+1)`
-/

namespace A305073.P3543163874863898698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (12 * n + 8) : ℤ) * A008594 (n + 1)

end

end A305073.P3543163874863898698

namespace A305073

/-- `2*(12*n+8)*A008594(n+1)` -/
def P3543163874863898698.Spec : Prop :=
  ∀ n, P3543163874863898698.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3543163874863898698.correct : P3543163874863898698.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P3543163874863898698.a, A305073.P2127987445775996738.a, A008594, A008594.P9877215682521385096.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P6426074700528248314

`(A051062(n+1)+A051062(n))*A017233(n)`
-/

namespace A305073.P6426074700528248314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A051062 (n + 1) + A051062 n) * A017233 n

end

end A305073.P6426074700528248314

namespace A305073

/-- `(A051062(n+1)+A051062(n))*A017233(n)` -/
def P6426074700528248314.Spec : Prop :=
  ∀ n, P6426074700528248314.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6426074700528248314.correct : P6426074700528248314.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P6426074700528248314.a, A305073.P2127987445775996738.a, A017233, A017233.P12949994042344701827.a, A051062, A051062.P11177069363644223625.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P15328026480296863125

`(n+1)*Δ[A017546(n)]`
-/

namespace A305073.P15328026480296863125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017546 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A305073.P15328026480296863125

namespace A305073

/-- `(n+1)*Δ[A017546(n)]` -/
def P15328026480296863125.Spec : Prop :=
  ∀ n, P15328026480296863125.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15328026480296863125.correct : P15328026480296863125.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P15328026480296863125.f1, A305073.P15328026480296863125.a, A305073.P2127987445775996738.a, A017546, A017546.P10402567773459972920.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P10690444548400395730

`(n+1)*Δ[A017545(n)²]`
-/

namespace A305073.P10690444548400395730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017545 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A305073.P10690444548400395730

namespace A305073

/-- `(n+1)*Δ[A017545(n)²]` -/
def P10690444548400395730.Spec : Prop :=
  ∀ n, P10690444548400395730.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10690444548400395730.correct : P10690444548400395730.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P10690444548400395730.f1, A305073.P10690444548400395730.a, A305073.P2127987445775996738.a, A017545, A017545.P14965093399951293214.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P3224570846173362230

`Δ[A016921(n)²]*4*(n+1)`
-/

namespace A305073.P3224570846173362230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (4 * (n + 1) : ℤ)

end

end A305073.P3224570846173362230

namespace A305073

/-- `Δ[A016921(n)²]*4*(n+1)` -/
def P3224570846173362230.Spec : Prop :=
  ∀ n, P3224570846173362230.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3224570846173362230.correct : P3224570846173362230.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P3224570846173362230.f1, A305073.P3224570846173362230.a, A305073.P2127987445775996738.a, A016921, A016921.P18318603358862595186.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P10753912044010531386

`2*A008590(n+1)*A019557(n+1)`
-/

namespace A305073.P10753912044010531386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A008590 (n + 1) * A019557 (n + 1))

end

end A305073.P10753912044010531386

namespace A305073

/-- `2*A008590(n+1)*A019557(n+1)` -/
def P10753912044010531386.Spec : Prop :=
  ∀ n, P10753912044010531386.a n = A305073 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10753912044010531386.correct : P10753912044010531386.Spec := by
  sequence_tactic Tactics.window7_closers_references [A305073] [A305073.P10753912044010531386.a, A305073.P2127987445775996738.a] [A008590, A008590.P15621076316638553644.a, A019557, A019557.P16325923297682815725.a]

end A305073

/-! ## A305073.P11868366564700696236

`2*A019557(n+1)*A022144(n+1)`
-/

namespace A305073.P11868366564700696236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A019557 (n + 1) * A022144 (n + 1))

end

end A305073.P11868366564700696236

namespace A305073

/-- `2*A019557(n+1)*A022144(n+1)` -/
def P11868366564700696236.Spec : Prop :=
  ∀ n, P11868366564700696236.a n = A305073 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11868366564700696236.correct : P11868366564700696236.Spec := by
  sequence_tactic Tactics.window7_closers_references [A305073] [A305073.P11868366564700696236.a, A305073.P2127987445775996738.a] [A019557, A019557.P16325923297682815725.a, A022144, A022144.P3637304218834470582.a]

end A305073

/-! ## A305073.P14413616973295059108

`(A051062(n+1)+A051062(n))*A122709(n+1)`
-/

namespace A305073.P14413616973295059108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A051062 (n + 1) + A051062 n) * A122709 (n + 1)

end

end A305073.P14413616973295059108

namespace A305073

/-- `(A051062(n+1)+A051062(n))*A122709(n+1)` -/
def P14413616973295059108.Spec : Prop :=
  ∀ n, P14413616973295059108.a n = A305073 (n + 1)

end A305073

/-! ## A305073.P15442324312626909191

`(A298035(n+1)+A063122(n+2))*A022144(n+1)`
-/

namespace A305073.P15442324312626909191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A298035 (n + 1) + A063122 (n + 2)) * A022144 (n + 1)

end

end A305073.P15442324312626909191

namespace A305073

/-- `(A298035(n+1)+A063122(n+2))*A022144(n+1)` -/
def P15442324312626909191.Spec : Prop :=
  ∀ n, P15442324312626909191.a n = A305073 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15442324312626909191.correct : P15442324312626909191.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A305073] [A305073.P15442324312626909191.a, A305073.P2127987445775996738.a] [A022144, A022144.P3637304218834470582.a, A063122, A063122.P9875994719519979661.a, A298035, A298035.P9501168717441895006.a]

end A305073

/-! ## A305073.P7425814847044899146

`Δ[(4*n)²*A008458(n+1)]`
-/

namespace A305073.P7425814847044899146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * n) ^ 2 : ℤ) * A008458 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A305073.P7425814847044899146

namespace A305073

/-- `Δ[(4*n)²*A008458(n+1)]` -/
def P7425814847044899146.Spec : Prop :=
  ∀ n, P7425814847044899146.a n = A305073 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7425814847044899146.correct : P7425814847044899146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305073] [A305073.P7425814847044899146.f1, A305073.P7425814847044899146.a, A305073.P2127987445775996738.a] [A008458, A008458.P7339383310184415644.a]

end A305073

/-! ## A305073.P3380429118423284985

`12*(n+1)*A017569(2*n+1)`
-/

namespace A305073.P3380429118423284985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * (n + 1) : ℤ) * A017569 (2 * n + 1)

end

end A305073.P3380429118423284985

namespace A305073

/-- `12*(n+1)*A017569(2*n+1)` -/
def P3380429118423284985.Spec : Prop :=
  ∀ n, P3380429118423284985.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3380429118423284985.correct : P3380429118423284985.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P3380429118423284985.a, A305073.P2127987445775996738.a, A017569, A017569.P14340039372117997380.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305073

/-! ## A305073.P9236524210968519750

`A008598(n+1)*A017197(2*n+1)`
-/

namespace A305073.P9236524210968519750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008598 (n + 1) * A017197 (2 * n + 1)

end

end A305073.P9236524210968519750

namespace A305073

/-- `A008598(n+1)*A017197(2*n+1)` -/
def P9236524210968519750.Spec : Prop :=
  ∀ n, P9236524210968519750.a n = A305073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9236524210968519750.correct : P9236524210968519750.Spec := by
  intro n
  simp only [A305073, Nat.add_sub_cancel, A305073.P9236524210968519750.a, A305073.P2127987445775996738.a, A008598, A008598.P6226039880973179911.a, A017197, A017197.P8201470797211874866.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305073

/-!
# A305074: a(n) = 20*n - 8 (n>=1).

The programs for A305074, the canonical program `A305074.P9440456111715766458` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305074 has offset 1).

The definition of A305074 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `20*(n+1)-8` (program `A305074.P9440456111715766458`, by `A305074.P9440456111715766458.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305074.P9440456111715766458

`20*(n+1)-8`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305074

/-- `20*(n+1)-8` -/
def P9440456111715766458.Spec : Prop :=
  ∀ n, P9440456111715766458.a n = A305074 (n + 1)

theorem P9440456111715766458.correct : P9440456111715766458.Spec := by
  intro n
  simp only [A305074, Nat.add_sub_cancel]

end A305074

/-!
# A305075: a(n) = 32*n - 24 (n>=1).

The programs for A305075, the canonical program `A305075.P8646303328831969502` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305075 has offset 1).

The definition of A305075 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `32*(n+1)-24` (program `A305075.P8646303328831969502`, by `A305075.P8646303328831969502.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A305075.P8646303328831969502

`32*(n+1)-24`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305075

/-- `32*(n+1)-24` -/
def P8646303328831969502.Spec : Prop :=
  ∀ n, P8646303328831969502.a n = A305075 (n + 1)

theorem P8646303328831969502.correct : P8646303328831969502.Spec := by
  intro n
  simp only [A305075, Nat.add_sub_cancel]

end A305075

/-!
# A305077: Partial sums of absolute values of A076191.

The programs for A305077, the canonical program `A305077.P4696874048755374241` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305077 has offset 1).

The definition of A305077 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A305077.P5632928379819278227

`∑[abs(Δ[∑{e}[1+n, #]])]`
-/

namespace A305077.P5632928379819278227
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305077.P5632928379819278227

namespace A305077

/-- `∑[abs(Δ[∑{e}[1+n, #]])]` -/
def P5632928379819278227.Spec : Prop :=
  ∀ n, P5632928379819278227.a n = A305077 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P5632928379819278227.correct : P5632928379819278227.Spec := by
  intro n
  simp only [A305077, Nat.add_sub_cancel, A305077.P5632928379819278227.f3, A305077.P5632928379819278227.f2, A305077.P5632928379819278227.f1, A305077.P5632928379819278227.a, A305077.P4696874048755374241.f2, A305077.P4696874048755374241.f3, A305077.P4696874048755374241.f1, A305077.P4696874048755374241.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A305077

/-! ## A305077.P4696874048755374241

`∑[abs(∑{e}[n+2, #]-∑{e}[n+1, #])]`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305077

/-- `∑[abs(∑{e}[n+2, #]-∑{e}[n+1, #])]` -/
def P4696874048755374241.Spec : Prop :=
  ∀ n, P4696874048755374241.a n = A305077 (n + 1)

theorem P4696874048755374241.correct : P4696874048755374241.Spec := by
  intro n
  simp only [A305077, Nat.add_sub_cancel]

end A305077

/-! ## A305077.P11368135524026862736

`∑[abs(A076191(1+n))]`
-/

namespace A305077.P11368135524026862736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A076191 (1 + n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305077.P11368135524026862736

namespace A305077

/-- `∑[abs(A076191(1+n))]` -/
def P11368135524026862736.Spec : Prop :=
  ∀ n, P11368135524026862736.a n = A305077 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11368135524026862736.correct : P11368135524026862736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A305077] [A305077.P11368135524026862736.f1, A305077.P11368135524026862736.a, A305077.P4696874048755374241.f2, A305077.P4696874048755374241.f3, A305077.P4696874048755374241.f1, A305077.P4696874048755374241.a] [A076191, A076191.P10842715607879630508.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a]

end A305077

/-! ## A305077.P1037839689022426498

`∑[abs(Δ[A001222(1+n)])]`
-/

namespace A305077.P1037839689022426498
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305077.P1037839689022426498

namespace A305077

/-- `∑[abs(Δ[A001222(1+n)])]` -/
def P1037839689022426498.Spec : Prop :=
  ∀ n, P1037839689022426498.a n = A305077 (n + 1)

end A305077

/-! ## A305077.P15701684060365081696

`∑[A000196(Δ[A001222(n+1)]²)]`
-/

namespace A305077.P15701684060365081696
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 ((f2 (n + 1) - f2 n) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305077.P15701684060365081696

namespace A305077

/-- `∑[A000196(Δ[A001222(n+1)]²)]` -/
def P15701684060365081696.Spec : Prop :=
  ∀ n, P15701684060365081696.a n = A305077 (n + 1)

end A305077

/-! ## A305077.P8416814725507276150

`∑[abs(Δ[A073093(n+1)])]`
-/

namespace A305077.P8416814725507276150
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A305077.P8416814725507276150

namespace A305077

/-- `∑[abs(Δ[A073093(n+1)])]` -/
def P8416814725507276150.Spec : Prop :=
  ∀ n, P8416814725507276150.a n = A305077 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8416814725507276150.correct : P8416814725507276150.Spec := by
  intro n
  simp only [A305077, Nat.add_sub_cancel, A305077.P8416814725507276150.f2, A305077.P8416814725507276150.f1, A305077.P8416814725507276150.a, A305077.P4696874048755374241.f2, A305077.P4696874048755374241.f3, A305077.P4696874048755374241.f1, A305077.P4696874048755374241.a, A073093, A073093.P258081957281391684.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A305077

/-!
# A305078: Heinz numbers of connected integer partitions.

The programs for A305078, there is no canonical definition to state claims against.
-/

/-! ## A305078.P2065872771306839708

`A328336(2+n)`
-/

namespace A305078.P2065872771306839708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328336 (2 + n)

end

end A305078.P2065872771306839708

/-! ## A305078.P1140028866223717661

`A337694(2+n)`
-/

namespace A305078.P1140028866223717661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337694 (2 + n)

end

end A305078.P1140028866223717661

/-! ## A305078.P16312343859517567100

`eq[1, A305079(n+1)]+1`
-/

namespace A305078.P16312343859517567100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305079 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A305078.P16312343859517567100

/-! ## A305078.P2702569585520785546

`lt[A305079(n+2), 2]+2`
-/

namespace A305078.P2702569585520785546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305079 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A305078.P2702569585520785546

/-! ## A305078.P2044643820464458993

`lt[A327512(2+n), 3]+2`
-/

namespace A305078.P2044643820464458993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327512 (2 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A305078.P2044643820464458993

/-! ## A305078.P8139528474450021518

`lt[n, A327656(n+2)]+2`
-/

namespace A305078.P8139528474450021518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327656 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2

end

end A305078.P8139528474450021518

/-! ## A305078.P14251060524921150289

`comp[A327529(n+1)-C(2, n)]`
-/

namespace A305078.P14251060524921150289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327529 (n + 1) - (Nat.choose 2 n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A305078.P14251060524921150289

/-! ## A305078.P11093533215963739542

`∪[A007484(n), A318978(n+1)]`
-/

namespace A305078.P11093533215963739542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007484 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318978 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A305078.P11093533215963739542

/-! ## A305078.P17196524733481436914

`∪[A318978(n+1), A014210(n)]`
-/

namespace A305078.P17196524733481436914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318978 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014210 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A305078.P17196524733481436914

/-!
# A305079: Number of connected components of the integer partition with Heinz number n.

The programs for A305079, there is no canonical definition to state claims against.
-/

/-! ## A305079.P14019409334240397870

`A305501(A064989(n+1))+A007814(n+1)`
-/

namespace A305079.P14019409334240397870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305501 (A064989 (n + 1)).toNat + A007814 (n + 1)

end

end A305079.P14019409334240397870

/-! ## A305079.P6015271416090809031

`A305501(A064989(n+1))+1-A088705(n+1)`
-/

namespace A305079.P6015271416090809031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305501 (A064989 (n + 1)).toNat + 1 - A088705 (n + 1)

end

end A305079.P6015271416090809031

/-! ## A305079.P11384655445560299519

`A028310(A001222(A327512(n+1)))%A033492(n+1)`
-/

namespace A305079.P11384655445560299519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028310 (A001222 (A327512 (n + 1)).toNat).toNat) (A033492 (n + 1))

end

end A305079.P11384655445560299519

/-! ## A305079.P2037082155725130101

`A327406(n+1)+A139352(Δ[A000695(n)])`
-/

namespace A305079.P2037082155725130101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327406 (n + 1) + A139352 (f1 (n + 1) - f1 n).toNat

end

end A305079.P2037082155725130101

/-! ## A305079.P3859136977786942352

`A327406(n+1)+A007814(A328617(n+1))`
-/

namespace A305079.P3859136977786942352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327406 (n + 1) + A007814 (A328617 (n + 1)).toNat

end

end A305079.P3859136977786942352

/-! ## A305079.P6563222791021962006

`∑{e}[A327389(n+1), #]`
-/

namespace A305079.P6563222791021962006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327389 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A305079.P6563222791021962006

/-! ## A305079.P12519383515954751103

`A001222(A327389(n+1))`
-/

namespace A305079.P12519383515954751103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A327389 (n + 1)).toNat

end

end A305079.P12519383515954751103

/-! ## A305079.P15758810346024797528

`abs(A305052(n+1))`
-/

namespace A305079.P15758810346024797528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A305052 (n + 1)|

end

end A305079.P15758810346024797528

/-! ## A305079.P14157512857645583516

`A057428(n)*A305052(n+1)`
-/

namespace A305079.P14157512857645583516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n * A305052 (n + 1)

end

end A305079.P14157512857645583516

/-!
# A305080: Number of connected strict integer partitions of n with pairwise indivisible and squarefree parts.

The programs for A305080, there is no canonical definition to state claims against.
-/

/-! ## A305080.P3828246160166588621

`A125250(gcd(A075328(n), A221586(n)))`
-/

namespace A305080.P3828246160166588621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125250 (Int.gcd (A075328 n) (A221586 n))

end

end A305080.P3828246160166588621

/-! ## A305080.P3699680456192924113

`A037800(A152660(n+3))^A037800(n+2)`
-/

namespace A305080.P3699680456192924113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037800 (A152660 (n + 3)).toNat : ℚ) ^ (A037800 (n + 2) : ℤ)

end

end A305080.P3699680456192924113

/-! ## A305080.P8697439214207567958

`A049419(A136625(n))-A004526(A049419(n+1))`
-/

namespace A305080.P8697439214207567958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049419 (A136625 n).toNat - A004526 (A049419 (n + 1)).toNat

end

end A305080.P8697439214207567958

/-! ## A305080.P16937692472390839210

`gcd(A102679(A251765(n)), A302050(n+1))`
-/

namespace A305080.P16937692472390839210
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A102679 (A251765 n).toNat) (A302050 (n + 1))

end

end A305080.P16937692472390839210

/-! ## A305080.P2799518523891612866

`A168049(A280542(n+1))^A322044(A145033(n))`
-/

namespace A305080.P2799518523891612866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168049 (A280542 (n + 1)).toNat : ℚ) ^ (A322044 (A145033 n).toNat : ℤ)

end

end A305080.P2799518523891612866

/-!
# A305081: Heinz numbers of z-trees. Heinz numbers of connected integer partitions with pairwise indivisible parts and z-density -1.

The programs for A305081, there is no canonical definition to state claims against.
-/

/-! ## A305081.P3859347076263463611

`A329559(comp[A349303(n)²])`
-/

namespace A305081.P3859347076263463611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349303 n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329559 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A305081.P3859347076263463611

/-! ## A305081.P5087938246377489887

`filter[A305103(n+1), A378442(#)]`
-/

namespace A305081.P5087938246377489887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305103 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A378442 (f1 j).toNat = 1) n)

end

end A305081.P5087938246377489887

/-! ## A305081.P9164658734803995624

`∩[A069899(n+1), A305103(n+1)]`
-/

namespace A305081.P9164658734803995624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069899 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305103 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A305081.P9164658734803995624

/-! ## A305081.P6445542057853261730

`∩[A081306(n+1), A305103(n+1)]`
-/

namespace A305081.P6445542057853261730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081306 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305103 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A305081.P6445542057853261730

/-! ## A305081.P16038793397578793417

`∩[A305103(n+1), A316476(n+1)]`
-/

namespace A305081.P16038793397578793417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305103 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316476 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A305081.P16038793397578793417

/-!
# A305082: G.f.: Sum_{k>=1} x^k/(1-x^k) * Product_{k>=1} (1+x^k).

The programs for A305082, there is no canonical definition to state claims against.
-/

/-! ## A305082.P11591447276921371693

`A090867(n)+A067588(n)`
-/

namespace A305082.P11591447276921371693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090867 n + A067588 n

end

end A305082.P11591447276921371693

/-! ## A305082.P6186935527087297673

`A067588(n)+A116680(n)+2*A341496(n)`
-/

namespace A305082.P6186935527087297673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067588 n + (A116680 n + 2 * A341496 n)

end

end A305082.P6186935527087297673

/-! ## A305082.P9593290732018104144

`A067588(n)+A067588(n)-(A116680(n)+A116676(n))`
-/

namespace A305082.P9593290732018104144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067588 n + (A067588 n - (A116680 n + A116676 n))

end

end A305082.P9593290732018104144

/-! ## A305082.P716140984745443895

`A067588(n)+A341494(n)+A341495(n)`
-/

namespace A305082.P716140984745443895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067588 n + (A341494 n + A341495 n)

end

end A305082.P716140984745443895

/-! ## A305082.P17473887093457396601

`A067588(n)+A341496(n)+A341497(n)`
-/

namespace A305082.P17473887093457396601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067588 n + (A341496 n + A341497 n)

end

end A305082.P17473887093457396601

/-! ## A305082.P1715523162243864178

`A067588(n)+2*A341497(n)-A116680(n)`
-/

namespace A305082.P1715523162243864178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067588 n + (2 * A341497 n - A116680 n)

end

end A305082.P1715523162243864178

/-!
# A305083: Number of n X n 0..1 arrays with every element unequal to 1, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305083, there is no canonical definition to state claims against.
-/

/-! ## A305083.P2399177224538121172

`A305089(∑[4*n]+1)`
-/

namespace A305083.P2399177224538121172
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305089 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A305083.P2399177224538121172

/-! ## A305083.P9508065754553202263

`record[A305089(Δ[A235355(n)])]`
-/

namespace A305083.P9508065754553202263
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305089 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305083.P9508065754553202263

/-! ## A305083.P4985397459116954544

`record[A305089(A330613(n+1))]`
-/

namespace A305083.P4985397459116954544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305089 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305083.P4985397459116954544

/-! ## A305083.P2631362682946966062

`record[A003982(n)*A305089(n+1)]`
-/

namespace A305083.P2631362682946966062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A305089 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305083.P2631362682946966062

/-!
# A305084: Number of nX3 0..1 arrays with every element unequal to 1, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305084, there is no canonical definition to state claims against.
-/

/-! ## A305084.P10145663208209045881

`A305089(∑[n+2]+4)`
-/

namespace A305084.P10145663208209045881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305089 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A305084.P10145663208209045881

/-! ## A305084.P16908090234182948894

`record[A010054(n)*A305089(n+3)]`
-/

namespace A305084.P16908090234182948894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A305089 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305084.P16908090234182948894

/-! ## A305084.P14952225904300076027

`record[gcd(A109754(n+2), A305089(n+5))]`
-/

namespace A305084.P14952225904300076027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A109754 (n + 2)) (A305089 (n + 5))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305084.P14952225904300076027

/-!
# A305085: Number of nX4 0..1 arrays with every element unequal to 1, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305085, there is no canonical definition to state claims against.
-/

/-! ## A305085.P5893813713592802923

`A305089(∑[n+3]+7)`
-/

namespace A305085.P5893813713592802923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305089 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A305085.P5893813713592802923

/-!
# A305086: Number of nX5 0..1 arrays with every element unequal to 1, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305086, there is no canonical definition to state claims against.
-/

/-! ## A305086.P11553395819658978523

`A305089(A374005(n+1))`
-/

namespace A305086.P11553395819658978523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305089 (A374005 (n + 1)).toNat

end

end A305086.P11553395819658978523

/-!
# A305087: Number of nX6 0..1 arrays with every element unequal to 1, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305087, there is no canonical definition to state claims against.
-/

/-! ## A305087.P984235988176461693

`A305089(A374007(n+1))`
-/

namespace A305087.P984235988176461693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305089 (A374007 (n + 1)).toNat

end

end A305087.P984235988176461693

/-!
# A305088: Number of nX7 0..1 arrays with every element unequal to 1, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305088, there is no canonical definition to state claims against.
-/

/-! ## A305088.P6066500613461703967

`A305089(A374008(n+1))`
-/

namespace A305088.P6066500613461703967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305089 (A374008 (n + 1)).toNat

end

end A305088.P6066500613461703967

/-!
# A305089: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 1, 2, 3, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305089, there is no canonical definition to state claims against.
-/

/-! ## A305089.P2677509058285999322

`A316740(n+1)-A186034(A022167(n))`
-/

namespace A305089.P2677509058285999322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316740 (n + 1) - A186034 (A022167 n).toNat

end

end A305089.P2677509058285999322

/-! ## A305089.P6104053045623202708

`A316740(n+1)-A037800(A188910(n+1))`
-/

namespace A305089.P6104053045623202708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316740 (n + 1) - A037800 (A188910 (n + 1)).toNat

end

end A305089.P6104053045623202708

/-! ## A305089.P1161752749916861806

`A316740(n+1)-A037800(A189111(n+1))`
-/

namespace A305089.P1161752749916861806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316740 (n + 1) - A037800 (A189111 (n + 1)).toNat

end

end A305089.P1161752749916861806

/-! ## A305089.P4183674356385950918

`A316740(n+1)+A178798(A008292(n+1))`
-/

namespace A305089.P4183674356385950918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316740 (n + 1) + A178798 (A008292 (n + 1)).toNat

end

end A305089.P4183674356385950918

/-! ## A305089.P2951875427967065759

`xor(A010051(A014342(2*n+5)), A316740(n+1))`
-/

namespace A305089.P2951875427967065759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010051 (A014342 (2 * n + 5)).toNat) (A316740 (n + 1))

end

end A305089.P2951875427967065759

/-!
# A305090: Number of n X n 0..1 arrays with every element unequal to 1, 2, 4, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305090, there is no canonical definition to state claims against.
-/

/-! ## A305090.P5455813120046995412

`A305097(∑[4*n]+1)`
-/

namespace A305090.P5455813120046995412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A305090.P5455813120046995412

/-! ## A305090.P14938683844249240697

`record[A305097(Δ[A235355(n)])]`
-/

namespace A305090.P14938683844249240697
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305090.P14938683844249240697

/-! ## A305090.P684090436117394668

`record[A305097(A272267(n+1))]`
-/

namespace A305090.P684090436117394668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (A272267 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305090.P684090436117394668

/-! ## A305090.P235243855681944289

`record[A305097(A330613(n+1))]`
-/

namespace A305090.P235243855681944289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305090.P235243855681944289

/-!
# A305091: Number of n X 2 0..1 arrays with every element unequal to 1, 2, 4, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305091, the canonical program `A305091.P17680255567806590091` is in `Seq.B000.C045`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A305091 has offset 1).

The definition of A305091 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 270 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A305091.P17680255567806590091

`a(n-1)+a(n-2)+8*a(n-3)-16*a(n-5)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=10, a(4)=27, a(5)=109`

The canonical program, it is in `Seq.B000.C045`.
-/

namespace A305091

/-- `a(n-1)+a(n-2)+8*a(n-3)-16*a(n-5)` -/
def P17680255567806590091.Spec : Prop :=
  ∀ n, P17680255567806590091.a n = A305091 (n + 1)

theorem P17680255567806590091.correct : P17680255567806590091.Spec := by
  intro n
  simp only [A305091, Nat.add_sub_cancel]

end A305091

/-! ## A305091.P12231443991530233917

`A305097(2+∑[n+1])`
-/

namespace A305091.P12231443991530233917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A305091.P12231443991530233917

namespace A305091

/-- `A305097(2+∑[n+1])` -/
def P12231443991530233917.Spec : Prop :=
  ∀ n, P12231443991530233917.a n = A305091 (n + 1)

end A305091

/-! ## A305091.P16638075804317308267

`record[A305097(A286246(n+1)+1)]`
-/

namespace A305091.P16638075804317308267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (A286246 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305091.P16638075804317308267

namespace A305091

/-- `record[A305097(A286246(n+1)+1)]` -/
def P16638075804317308267.Spec : Prop :=
  ∀ n, P16638075804317308267.a n = A305091 (n + 1)

end A305091

/-! ## A305091.P12068703743752161229

`record[A010054(n)*A305097(n+2)]`
-/

namespace A305091.P12068703743752161229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A305097 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305091.P12068703743752161229

namespace A305091

/-- `record[A010054(n)*A305097(n+2)]` -/
def P12068703743752161229.Spec : Prop :=
  ∀ n, P12068703743752161229.a n = A305091 (n + 1)

end A305091

/-! ## A305091.P6698704094325467052

`A316757(∑[n+1]+2)`
-/

namespace A305091.P6698704094325467052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316757 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A305091.P6698704094325467052

namespace A305091

/-- `A316757(∑[n+1]+2)` -/
def P6698704094325467052.Spec : Prop :=
  ∀ n, P6698704094325467052.a n = A305091 (n + 1)

end A305091

/-!
# A305092: Number of nX3 0..1 arrays with every element unequal to 1, 2, 4, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305092, there is no canonical definition to state claims against.
-/

/-! ## A305092.P10792307492227605117

`A305097(∑[n+2]+4)`
-/

namespace A305092.P10792307492227605117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A305092.P10792307492227605117

/-! ## A305092.P7411517181030002935

`record[A010054(n)*A305097(n+3)]`
-/

namespace A305092.P7411517181030002935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A305097 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305092.P7411517181030002935

/-! ## A305092.P11781702356871317488

`record[gcd(A264909(n), A305097(n+4))]`
-/

namespace A305092.P11781702356871317488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A264909 n) (A305097 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A305092.P11781702356871317488

/-!
# A305093: Number of nX4 0..1 arrays with every element unequal to 1, 2, 4, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305093, there is no canonical definition to state claims against.
-/

/-! ## A305093.P16651698335066618856

`A305097(∑[n+3]+7)`
-/

namespace A305093.P16651698335066618856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A305093.P16651698335066618856

/-!
# A305094: Number of nX5 0..1 arrays with every element unequal to 1, 2, 4, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305094, there is no canonical definition to state claims against.
-/

/-! ## A305094.P17673642217589391049

`A305097(A167499(n+3))`
-/

namespace A305094.P17673642217589391049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (A167499 (n + 3)).toNat

end

end A305094.P17673642217589391049

/-! ## A305094.P11422201468098792541

`A305097(A374005(n+1))`
-/

namespace A305094.P11422201468098792541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (A374005 (n + 1)).toNat

end

end A305094.P11422201468098792541

/-!
# A305095: Number of nX6 0..1 arrays with every element unequal to 1, 2, 4, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305095, there is no canonical definition to state claims against.
-/

/-! ## A305095.P13506265240882587145

`A305097(A166136(n+4))`
-/

namespace A305095.P13506265240882587145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (A166136 (n + 4)).toNat

end

end A305095.P13506265240882587145

/-! ## A305095.P1836479891441883876

`A305097(A374007(n+1))`
-/

namespace A305095.P1836479891441883876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (A374007 (n + 1)).toNat

end

end A305095.P1836479891441883876

/-!
# A305096: Number of nX7 0..1 arrays with every element unequal to 1, 2, 4, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305096, there is no canonical definition to state claims against.
-/

/-! ## A305096.P7471780607890773841

`A305097(A167487(n+5))`
-/

namespace A305096.P7471780607890773841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (A167487 (n + 5)).toNat

end

end A305096.P7471780607890773841

/-! ## A305096.P5802168364904281170

`A305097(A374008(n+1))`
-/

namespace A305096.P5802168364904281170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305097 (A374008 (n + 1)).toNat

end

end A305096.P5802168364904281170

/-!
# A305097: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 1, 2, 4, 6 or 7 king-move adjacent elements, with upper left element zero.

The programs for A305097, there is no canonical definition to state claims against.
-/

/-! ## A305097.P7769091052073802858

`A316757(n+1)-A347689(A309876(n))`
-/

namespace A305097.P7769091052073802858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316757 (n + 1) - A347689 (A309876 n).toNat

end

end A305097.P7769091052073802858

/-! ## A305097.P324150513620028330

`A316757(n+1)-A316867(A260340(n)²)`
-/

namespace A305097.P324150513620028330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316757 (n + 1) - A316867 (A260340 n ^ 2).toNat

end

end A305097.P324150513620028330

/-! ## A305097.P17950284023888990511

`A316757(n+1)-A363806(A233862(n+1))`
-/

namespace A305097.P17950284023888990511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316757 (n + 1) - A363806 (A233862 (n + 1)).toNat

end

end A305097.P17950284023888990511

/-! ## A305097.P3928055574995213993

`A316757(n+1)+A178798(A008292(n+1))`
-/

namespace A305097.P3928055574995213993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316757 (n + 1) + A178798 (A008292 (n + 1)).toNat

end

end A305097.P3928055574995213993

/-! ## A305097.P1655694288897520384

`A308590(A301615(n+1))`
-/

namespace A305097.P1655694288897520384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308590 (A301615 (n + 1)).toNat

end

end A305097.P1655694288897520384

/-!
# A305098: Triangle read by rows: T(0,0) = 1; T(n,k) = -T(n-1,k) + 2 T(n-2,k-1) for k = 0..floor(n/2); T(n,k)=0 for n or k < 0.

The programs for A305098, there is no canonical definition to state claims against.
-/

/-! ## A305098.P16907710288399333806

`A303872(A091018(n))`
-/

namespace A305098.P16907710288399333806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303872 (A091018 n).toNat

end

end A305098.P16907710288399333806

/-! ## A305098.P2633181858680380970

`Δ[A053615(n)]*A128099(n)`
-/

namespace A305098.P2633181858680380970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053615 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A128099 n

end

end A305098.P2633181858680380970

/-! ## A305098.P1691358566843996619

`Δ[dr(A196199(n))]*A128099(n)`
-/

namespace A305098.P1691358566843996619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A196199 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A128099 n

end

end A305098.P1691358566843996619

/-! ## A305098.P6215136393686346364

`Δ[A004738(n+1)]*A128099(n)`
-/

namespace A305098.P6215136393686346364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004738 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A128099 n

end

end A305098.P6215136393686346364

/-! ## A305098.P2880018067527702888

`A014995(A055086(n))*A128099(n)`
-/

namespace A305098.P2880018067527702888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014995 (A055086 n).toNat * A128099 n

end

end A305098.P2880018067527702888

/-! ## A305098.P11770444158834094197

`A014995(A082375(n))*A128099(n)`
-/

namespace A305098.P11770444158834094197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014995 (A082375 n).toNat * A128099 n

end

end A305098.P11770444158834094197

/-! ## A305098.P6953832967000416173

`A055975(A152204(n))*A128099(n)`
-/

namespace A305098.P6953832967000416173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055975 (A152204 n).toNat * A128099 n

end

end A305098.P6953832967000416173

/-! ## A305098.P18216634460945364071

`A013609(A091018(n))*A033999(A055086(n))`
-/

namespace A305098.P18216634460945364071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 (A091018 n).toNat * A033999 (A055086 n).toNat

end

end A305098.P18216634460945364071

/-!
# A305099: Least prime m such that either prime(n)# - m is prime or prime(n)# + m is prime, where p# denotes the product of all primes <= p.

The programs for A305099, there is no canonical definition to state claims against.
-/

/-! ## A305099.P980516869082219092

`A180101(A278487(n+2))`
-/

namespace A305099.P980516869082219092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180101 (A278487 (n + 2)).toNat

end

end A305099.P980516869082219092

/-! ## A305099.P16558986141307524380

`A094343(n+1)%(A153722(n+1)+1)`
-/

namespace A305099.P16558986141307524380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094343 (n + 1)) (A153722 (n + 1) + 1)

end

end A305099.P16558986141307524380

/-! ## A305099.P5062450972183038215

`A000040(record[A329288(n+1)]-(char[1]-1))`
-/

namespace A305099.P5062450972183038215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329288 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) - 1)).toNat

end

end A305099.P5062450972183038215

/-! ## A305099.P1340849274944414459

`A094343(n+1)-A151672(A074496(n))`
-/

namespace A305099.P1340849274944414459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094343 (n + 1) - A151672 (A074496 n).toNat

end

end A305099.P1340849274944414459

/-! ## A305099.P4302695792193176452

`A094343(n+1)%A048647(A141808(n+1))`
-/

namespace A305099.P4302695792193176452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094343 (n + 1)) (A048647 (A141808 (n + 1)).toNat)

end

end A305099.P4302695792193176452

