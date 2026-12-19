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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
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
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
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
# A295800: Numbers that have exactly three representations as a sum of seven positive squares.

The programs for A295800, there is no canonical definition to state claims against.
-/

/-! ## A295800.P14345551025898601988

`eq[3, A025431(n)]`
-/

namespace A295800.P14345551025898601988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025431 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A295800.P14345551025898601988

/-! ## A295800.P7683846972719855792

`eq[3, A243148(A133263(n)+5)]`
-/

namespace A295800.P7683846972719855792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (A133263 n + 5).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A295800.P7683846972719855792

/-! ## A295800.P17190932240357976259

`A335224(n+4)+A214127(n)`
-/

namespace A295800.P17190932240357976259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335224 (n + 4) + A214127 n

end

end A295800.P17190932240357976259

/-! ## A295800.P14084003100176757887

`eq[A000177(n)+3, A025422(n)]`
-/

namespace A295800.P14084003100176757887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000177 n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A295800.P14084003100176757887

/-! ## A295800.P15156066216941479455

`lt[(A174146(A025431(n)+1)+2)%5, 1]`
-/

namespace A295800.P15156066216941479455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A174146 (A025431 n + 1).toNat + 2) 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A295800.P15156066216941479455

/-!
# A295801: Numbers that have exactly four representations as a sum of seven positive squares.

The programs for A295801, there is no canonical definition to state claims against.
-/

/-! ## A295801.P17976985070894548892

`eq[4, A025431(n)]`
-/

namespace A295801.P17976985070894548892
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025431 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A295801.P17976985070894548892

/-! ## A295801.P139024846106234427

`eq[4, A243148(A133263(n)+5)]`
-/

namespace A295801.P139024846106234427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (A133263 n + 5).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A295801.P139024846106234427

/-! ## A295801.P6254353163273983688

`eq[A000177(n)+4, A025422(n)]`
-/

namespace A295801.P6254353163273983688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000177 n + 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A295801.P6254353163273983688

/-! ## A295801.P3551635516300300068

`lt[A257656(A025431(n)+1), -1]`
-/

namespace A295801.P3551635516300300068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257656 (A025431 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A295801.P3551635516300300068

/-! ## A295801.P16397408026886937623

`eq[A020705(A000177(n)), A025422(n)]`
-/

namespace A295801.P16397408026886937623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020705 (A000177 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A295801.P16397408026886937623

/-!
# A295805: Numbers that have exactly eight representations as a sum of seven positive squares.

The programs for A295805, there is no canonical definition to state claims against.
-/

/-! ## A295805.P16974952949421618954

`eq[8, A025431(n)]`
-/

namespace A295805.P16974952949421618954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025431 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A295805.P16974952949421618954

/-! ## A295805.P13188626017565411723

`eq[A000177(n)+8, A025422(n)]`
-/

namespace A295805.P13188626017565411723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000177 n + 8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A295805.P13188626017565411723

/-! ## A295805.P1080042859982266156

`lt[A014025(A025431(n)), A000007(n)]`
-/

namespace A295805.P1080042859982266156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014025 (A025431 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A295805.P1080042859982266156

/-! ## A295805.P16012740233679459863

`lt[A014025(A025431(n)), A014108(n)]`
-/

namespace A295805.P16012740233679459863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014025 (A025431 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014108 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A295805.P16012740233679459863

/-! ## A295805.P1673566990933990925

`lt[A014025(A025431(n)), A178333(n)]`
-/

namespace A295805.P1673566990933990925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014025 (A025431 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178333 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A295805.P1673566990933990925

/-!
# A295808: G.f. A(x) satisfies: A(x)^3 = 1+x + x*(A(x)^4 + A(x)^8).

The programs for A295808, there is no canonical definition to state claims against.
-/

/-! ## A295808.P3182466949705068451

`A306229(C(2*n, n+2)+(n+1)*a(n-1))` with `a(0)=1`
-/

namespace A295808.P3182466949705068451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A306229 ((Nat.choose (2 * n) (n + 2) : ℤ) + (n + 1 : ℤ) * a (n - 1)).toNat

end

end A295808.P3182466949705068451

/-! ## A295808.P8900875438956122179

`A132278(∑[ceil(3^(n-1))]+2^n-ceil(2^(n-1)+3^(n-1)))`
-/

namespace A295808.P8900875438956122179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132278 (∑ j ∈ Finset.range (n + 1), f1 j + (2 ^ n : ℤ) - ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉).toNat

end

end A295808.P8900875438956122179

/-!
# A295809: G.f. A(x) satisfies: A(x)^3 = 1+x + x*(A(x)^2 + A(x)^7).

The programs for A295809, there is no canonical definition to state claims against.
-/

/-! ## A295809.P934440246923340098

`A210736(n)+A002265(A162475(n))`
-/

namespace A295809.P934440246923340098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210736 n + A002265 (A162475 n).toNat

end

end A295809.P934440246923340098

/-! ## A295809.P6726348655382742313

`A036726(n)-A105518(A330663(n))`
-/

namespace A295809.P6726348655382742313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036726 n - A105518 (A330663 n).toNat

end

end A295809.P6726348655382742313

/-!
# A295810: G.f. A(x) satisfies: A(x)^3 = 1+x + x*(A(x)^5 + A(x)^7).

The programs for A295810, there is no canonical definition to state claims against.
-/

/-! ## A295810.P5071340156830732108

`A289494(4*A064063(n))`
-/

namespace A295810.P5071340156830732108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289494 (4 * A064063 n).toNat

end

end A295810.P5071340156830732108

/-! ## A295810.P10086090625211483043

`A002266(6*A077054(n))`
-/

namespace A295810.P10086090625211483043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (6 * A077054 n).toNat

end

end A295810.P10086090625211483043

/-!
# A295811: G.f. A(x) satisfies: [x^(n-1)] A(x)^(n^2) = 2*n * [x^(n-2)] A(x)^(n^2) for n>=2, with A(0) = 1.

The programs for A295811, there is no canonical definition to state claims against.
-/

/-! ## A295811.P8228428432105216850

`A089349(n!)`
-/

namespace A295811.P8228428432105216850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089349 (Nat.factorial n)

end

end A295811.P8228428432105216850

/-!
# A295812: G.f. A(x) satisfies: G(A(x)) = exp(x), where G(x) equals the e.g.f. of A296170.

The programs for A295812, there is no canonical definition to state claims against.
-/

/-! ## A295812.P14648884752822852506

`A113960(n!)`
-/

namespace A295812.P14648884752822852506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113960 (Nat.factorial n)

end

end A295812.P14648884752822852506

/-!
# A295819: Number of nonnegative solutions to (x,y) = 1 and x^2 + y^2 = n.

The programs for A295819, the canonical program `A295819.P6024646367920702223` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295819 has offset 0).

The definition of A295819 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295819.P6024646367920702223

`A000089(C(8, 2+4*n)+n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A295819

/-- `A000089(C(8, 2+4*n)+n)` -/
def P6024646367920702223.Spec : Prop :=
  ∀ n, P6024646367920702223.a n = A295819 n

theorem P6024646367920702223.correct : P6024646367920702223.Spec := by
  intro n
  simp only [A295819]

end A295819

/-! ## A295819.P18292124183416908077

`a(and(4, n-1))+A000089(n)` with `a(0)=0, a(1)=2, a(2)=1`
-/

namespace A295819.P18292124183416908077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1] fun n a =>
  a (Int.land 4 ((n : ℤ) - 1)).toNat + A000089 n

end

end A295819.P18292124183416908077

namespace A295819

/-- `a(and(4, n-1))+A000089(n)` -/
def P18292124183416908077.Spec : Prop :=
  ∀ n, P18292124183416908077.a n = A295819 n

end A295819

/-! ## A295819.P6949184305575968307

`Δ[A295820(floor(n-n/(n+1)))]`
-/

namespace A295819.P6949184305575968307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295820 ⌊(n : ℚ) - (n : ℚ) / (n + 1 : ℚ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295819.P6949184305575968307

namespace A295819

/-- `Δ[A295820(floor(n-n/(n+1)))]` -/
def P6949184305575968307.Spec : Prop :=
  ∀ n, P6949184305575968307.a n = A295819 n

end A295819

/-! ## A295819.P7535309045647386498

`A295820(n)-A295820(A057428(n)+n)`
-/

namespace A295819.P7535309045647386498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295820 n - A295820 (A057428 n + (n : ℤ)).toNat

end

end A295819.P7535309045647386498

namespace A295819

/-- `A295820(n)-A295820(A057428(n)+n)` -/
def P7535309045647386498.Spec : Prop :=
  ∀ n, P7535309045647386498.a n = A295819 n

end A295819

/-! ## A295819.P14611489904452208567

`A295820(n)-A295820(n-A057427(n))`
-/

namespace A295819.P14611489904452208567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295820 n - A295820 ((n : ℤ) - A057427 n).toNat

end

end A295819.P14611489904452208567

namespace A295819

/-- `A295820(n)-A295820(n-A057427(n))` -/
def P14611489904452208567.Spec : Prop :=
  ∀ n, P14611489904452208567.a n = A295819 n

end A295819

/-!
# A295820: Number of nonnegative solutions to (x,y) = 1 and x^2 + y^2 <= n.

The programs for A295820, the canonical program `A295820.P16692635017392490781` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295820 has offset 0).

The definition of A295820 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A295819, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A295820.P16692635017392490781

`a(n-1)+A295819(n)` with `a(0)=0`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A295820

/-- `a(n-1)+A295819(n)` -/
def P16692635017392490781.Spec : Prop :=
  ∀ n, P16692635017392490781.a n = A295820 n

theorem P16692635017392490781.correct : P16692635017392490781.Spec := by
  intro n
  simp only [A295820]

end A295820

/-! ## A295820.P3616193019844191570

`∑[A295819(n)]`
-/

namespace A295820.P3616193019844191570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295819 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295820.P3616193019844191570

namespace A295820

/-- `∑[A295819(n)]` -/
def P3616193019844191570.Spec : Prop :=
  ∀ n, P3616193019844191570.a n = A295820 n

end A295820

/-! ## A295820.P6122485354194964769

`ceil(A305117(n)+sin(n)²)`
-/

namespace A295820.P6122485354194964769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A305117 n : ℝ) + Real.sin (n : ℝ) ^ 2⌉

end

end A295820.P6122485354194964769

namespace A295820

/-- `ceil(A305117(n)+sin(n)²)` -/
def P6122485354194964769.Spec : Prop :=
  ∀ n, P6122485354194964769.a n = A295820 n

end A295820

/-! ## A295820.P2015091487467427144

`A000089(n)+a(n-1)` with `a(0)=0, a(1)=2`
-/

namespace A295820.P2015091487467427144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  A000089 n + a (n - 1)

end

end A295820.P2015091487467427144

namespace A295820

/-- `A000089(n)+a(n-1)` -/
def P2015091487467427144.Spec : Prop :=
  ∀ n, P2015091487467427144.a n = A295820 n

end A295820

/-! ## A295820.P3278412496561842037

`A305117(n)+A057427(n)`
-/

namespace A295820.P3278412496561842037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305117 n + A057427 n

end

end A295820.P3278412496561842037

namespace A295820

/-- `A305117(n)+A057427(n)` -/
def P3278412496561842037.Spec : Prop :=
  ∀ n, P3278412496561842037.a n = A295820 n

end A295820

/-! ## A295820.P17959452540217196741

`A305117(n)-A057428(n)`
-/

namespace A295820.P17959452540217196741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305117 n - A057428 n

end

end A295820.P17959452540217196741

namespace A295820

/-- `A305117(n)-A057428(n)` -/
def P17959452540217196741.Spec : Prop :=
  ∀ n, P17959452540217196741.a n = A295820 n

end A295820

/-! ## A295820.P8684990116924302272

`A305117(n)+n/A028310(n)`
-/

namespace A295820.P8684990116924302272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A305117 n : ℚ) + (n : ℚ) / (A028310 n : ℚ)

end

end A295820.P8684990116924302272

namespace A295820

/-- `A305117(n)+n/A028310(n)` -/
def P8684990116924302272.Spec : Prop :=
  ∀ n, P8684990116924302272.a n = (A295820 n : ℚ)

end A295820

/-! ## A295820.P16492858088268473798

`A305117(n)+A000040(n+1)%2`
-/

namespace A295820.P16492858088268473798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305117 n + Int.tmod (A000040 (n + 1)) 2

end

end A295820.P16492858088268473798

namespace A295820

/-- `A305117(n)+A000040(n+1)%2` -/
def P16492858088268473798.Spec : Prop :=
  ∀ n, P16492858088268473798.a n = A295820 n

end A295820

/-! ## A295820.P11346204188916858768

`A305117(n)+A001248(n+1)%2`
-/

namespace A295820.P11346204188916858768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305117 n + Int.tmod (A001248 (n + 1)) 2

end

end A295820.P11346204188916858768

namespace A295820

/-- `A305117(n)+A001248(n+1)%2` -/
def P11346204188916858768.Spec : Prop :=
  ∀ n, P11346204188916858768.a n = A295820 n

end A295820

/-! ## A295820.P16865729336209053634

`ceil(A305117(n)+n/A124255(n+2))`
-/

namespace A295820.P16865729336209053634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A305117 n : ℚ) + (n : ℚ) / (A124255 (n + 2) : ℚ)⌉

end

end A295820.P16865729336209053634

namespace A295820

/-- `ceil(A305117(n)+n/A124255(n+2))` -/
def P16865729336209053634.Spec : Prop :=
  ∀ n, P16865729336209053634.a n = A295820 n

end A295820

/-! ## A295820.P18053656615655659114

`A305117(n)+A178334(A178334(n))`
-/

namespace A295820.P18053656615655659114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305117 n + A178334 (A178334 n).toNat

end

end A295820.P18053656615655659114

namespace A295820

/-- `A305117(n)+A178334(A178334(n))` -/
def P18053656615655659114.Spec : Prop :=
  ∀ n, P18053656615655659114.a n = A295820 n

end A295820

/-! ## A295820.P12339800203981379759

`A305117(n)+A057979(A305117(n+1))`
-/

namespace A295820.P12339800203981379759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305117 n + A057979 (A305117 (n + 1)).toNat

end

end A295820.P12339800203981379759

namespace A295820

/-- `A305117(n)+A057979(A305117(n+1))` -/
def P12339800203981379759.Spec : Prop :=
  ∀ n, P12339800203981379759.a n = A295820 n

end A295820

/-! ## A295820.P14971614021664956464

`A305117(n)+A226874(Δ[A305117(n+1)])`
-/

namespace A295820.P14971614021664956464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305117 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305117 n + A226874 (f1 (n + 1) - f1 n).toNat

end

end A295820.P14971614021664956464

namespace A295820

/-- `A305117(n)+A226874(Δ[A305117(n+1)])` -/
def P14971614021664956464.Spec : Prop :=
  ∀ n, P14971614021664956464.a n = A295820 n

end A295820

/-! ## A295820.P11876705494955867334

`A001615(A020639(n+1))+A305117(n)-A020639(n+1)`
-/

namespace A295820.P11876705494955867334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (A020639 (n + 1)).toNat + (A305117 n - A020639 (n + 1))

end

end A295820.P11876705494955867334

namespace A295820

/-- `A001615(A020639(n+1))+A305117(n)-A020639(n+1)` -/
def P11876705494955867334.Spec : Prop :=
  ∀ n, P11876705494955867334.a n = A295820 n

end A295820

/-! ## A295820.P17334184608779533180

`A182659(A305117(n))`
-/

namespace A295820.P17334184608779533180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182659 (A305117 n).toNat

end

end A295820.P17334184608779533180

namespace A295820

/-- `A182659(A305117(n))` -/
def P17334184608779533180.Spec : Prop :=
  ∀ n, P17334184608779533180.a n = A295820 n

end A295820

/-!
# A295821: Number of coprime pairs (a,b) with -n <= a <= n, -2 <= b <= 2.

The programs for A295821, the canonical program `A295821.P622849444107819813` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295821 has offset 0).

The definition of A295821 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295821.P622849444107819813

`ogf((2+10x+2x^2-2x^3)/(1-x-x^2+x^3))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295821

/-- `ogf((2+10x+2x^2-2x^3)/(1-x-x^2+x^3))` -/
def P622849444107819813.Spec : Prop :=
  ∀ n, P622849444107819813.a n = A295821 n

theorem P622849444107819813.correct : P622849444107819813.Spec := by
  intro n
  simp only [A295821]

end A295821

/-! ## A295821.P977102927958073928

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=2, a(1)=12, a(2)=16, a(3)=24`
-/

namespace A295821.P977102927958073928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 12, 16, 24] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 3)

end

end A295821.P977102927958073928

namespace A295821

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P977102927958073928.Spec : Prop :=
  ∀ n, P977102927958073928.a n = A295821 n

/-- Found by the tactic `generating_function`. -/
theorem P977102927958073928.correct : P977102927958073928.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295821, Nat.add_sub_cancel, A295821.P977102927958073928.a, A295821.P622849444107819813.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A295821

/-! ## A295821.P14184592308498567070

`a(n-2)+12` with `a(0)=2, a(1)=12, a(2)=16`
-/

namespace A295821.P14184592308498567070
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 12, 16] fun n a =>
  a (n - 2) + 12

end

end A295821.P14184592308498567070

namespace A295821

/-- `a(n-2)+12` -/
def P14184592308498567070.Spec : Prop :=
  ∀ n, (P14184592308498567070.a n : ℤ) = A295821 n

/-- Found by the tactic `generating_function`. -/
theorem P14184592308498567070.correct : P14184592308498567070.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295821, Nat.add_sub_cancel, A295821.P14184592308498567070.a, A295821.P622849444107819813.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A295821

/-! ## A295821.P660520049388891374

`∑[abs(a(n-2))]` with `a(0)=2, a(1)=10, a(2)=4, a(3)=8`
-/

namespace A295821.P660520049388891374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 10, 4, 8] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295821.P660520049388891374

namespace A295821

/-- `∑[abs(a(n-2))]` -/
def P660520049388891374.Spec : Prop :=
  ∀ n, (P660520049388891374.a n : ℤ) = A295821 n

/-- Found by the tactic `keepers_merged`. -/
theorem P660520049388891374.correct : P660520049388891374.Spec := by
  sequence_tactic Tactics.keepers_merged [A295821] [A295821.P660520049388891374.f1, A295821.P660520049388891374.a, A295821.P622849444107819813.a] []

end A295821

/-! ## A295821.P15008889504120788164

`∑[12-a(n-1)]` with `a(0)=2, a(1)=10, a(2)=4`
-/

namespace A295821.P15008889504120788164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 10, 4] fun n f1 =>
  12 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295821.P15008889504120788164

namespace A295821

/-- `∑[12-a(n-1)]` -/
def P15008889504120788164.Spec : Prop :=
  ∀ n, P15008889504120788164.a n = A295821 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15008889504120788164.correct : P15008889504120788164.Spec := by
  sequence_tactic Tactics.keepers_merged [A295821] [A295821.P15008889504120788164.f1, A295821.P15008889504120788164.a, A295821.P622849444107819813.a] []

end A295821

/-! ## A295821.P8177473957011339472

`record[lcm(3, n+3)-1+n]`
-/

namespace A295821.P8177473957011339472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 3 (n + 3) : ℤ) - 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295821.P8177473957011339472

namespace A295821

/-- `record[lcm(3, n+3)-1+n]` -/
def P8177473957011339472.Spec : Prop :=
  ∀ n, P8177473957011339472.a n = A295821 n

end A295821

/-! ## A295821.P3744552203205473535

`∑[8/gcd(2, n)]/ceil(acot(n))`
-/

namespace A295821.P3744552203205473535
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  8 / (Nat.gcd 2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) / (⌈SequenceMachineLib.acot (n : ℝ)⌉ : ℚ)

end

end A295821.P3744552203205473535

namespace A295821

/-- `∑[8/gcd(2, n)]/ceil(acot(n))` -/
def P3744552203205473535.Spec : Prop :=
  ∀ n, P3744552203205473535.a n = (A295821 n : ℚ)

end A295821

/-! ## A295821.P4626322076696309642

`∑[2*a(2*and(1, n))]` with `a(0)=2, a(1)=10`
-/

namespace A295821.P4626322076696309642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 10] fun n f1 =>
  2 * f1 (2 * Nat.land 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295821.P4626322076696309642

namespace A295821

/-- `∑[2*a(2*and(1, n))]` -/
def P4626322076696309642.Spec : Prop :=
  ∀ n, (P4626322076696309642.a n : ℤ) = A295821 n

end A295821

/-! ## A295821.P10173160967982251381

`record[(n+2)*4^(n²%3)]`
-/

namespace A295821.P10173160967982251381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * 4 ^ (n ^ 2 % 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295821.P10173160967982251381

namespace A295821

/-- `record[(n+2)*4^(n²%3)]` -/
def P10173160967982251381.Spec : Prop :=
  ∀ n, (P10173160967982251381.a n : ℤ) = A295821 n

end A295821

/-! ## A295821.P9780060723577485589

`and(ceil(sin(n)²)-5, 6*(n+1))`
-/

namespace A295821.P9780060723577485589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (⌈Real.sin (n : ℝ) ^ 2⌉ - 5) (6 * (n + 1) : ℤ)

end

end A295821.P9780060723577485589

namespace A295821

/-- `and(ceil(sin(n)²)-5, 6*(n+1))` -/
def P9780060723577485589.Spec : Prop :=
  ∀ n, P9780060723577485589.a n = A295821 n

end A295821

/-! ## A295821.P16227648955537991001

`A291092(n+1)+A092899(n)`
-/

namespace A295821.P16227648955537991001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291092 (n + 1) + A092899 n

end

end A295821.P16227648955537991001

namespace A295821

/-- `A291092(n+1)+A092899(n)` -/
def P16227648955537991001.Spec : Prop :=
  ∀ n, P16227648955537991001.a n = A295821 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16227648955537991001.correct : P16227648955537991001.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295821, Nat.add_sub_cancel, A295821.P16227648955537991001.a, A295821.P622849444107819813.a, A092899, A092899.P10684306202148465692.a, A291092, A291092.P3905251018578009270.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 10, 2, -2] [1, -1, -1, 1] [1] [1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 8] [1, -1] [1, 0, -1] [1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 2, 3, 6] [1, -1, -1, 1] [1] [1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A295821

/-! ## A295821.P12033011081924501246

`A153284(n+1)+A091998(n+1)`
-/

namespace A295821.P12033011081924501246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153284 (n + 1) + A091998 (n + 1)

end

end A295821.P12033011081924501246

namespace A295821

/-- `A153284(n+1)+A091998(n+1)` -/
def P12033011081924501246.Spec : Prop :=
  ∀ n, P12033011081924501246.a n = A295821 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12033011081924501246.correct : P12033011081924501246.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295821] [A295821.P12033011081924501246.a, A295821.P622849444107819813.a] [A091998, A091998.P7604830975372506493.a, A153284, A153284.P14108489124334691388.a]

end A295821

/-! ## A295821.P2081132583753781472

`A273669(n+1)+A114637(n+1)`
-/

namespace A295821.P2081132583753781472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273669 (n + 1) + A114637 (n + 1)

end

end A295821.P2081132583753781472

namespace A295821

/-- `A273669(n+1)+A114637(n+1)` -/
def P2081132583753781472.Spec : Prop :=
  ∀ n, P2081132583753781472.a n = A295821 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2081132583753781472.correct : P2081132583753781472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295821, Nat.add_sub_cancel, A295821.P2081132583753781472.a, A295821.P622849444107819813.a, A114637, A114637.P14184851687716568581.a, A273669, A273669.P5696104243905990867.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 10, 2, -2] [1, -1, -1, 1] [1] [1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [2, 7, 1] [1, -1, -1, 1] [1] [1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 3, -2] [1, -2, 1] [1, 1] [1, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A295821

/-! ## A295821.P5738834797517147894

`A306277(n+1)+A171463(n+1)`
-/

namespace A295821.P5738834797517147894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306277 (n + 1) + A171463 (n + 1)

end

end A295821.P5738834797517147894

namespace A295821

/-- `A306277(n+1)+A171463(n+1)` -/
def P5738834797517147894.Spec : Prop :=
  ∀ n, P5738834797517147894.a n = A295821 n

end A295821

/-! ## A295821.P17524074100011386574

`(A007310(n+1)+1)*A040000(n)`
-/

namespace A295821.P17524074100011386574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007310 (n + 1) + 1) * A040000 n

end

end A295821.P17524074100011386574

namespace A295821

/-- `(A007310(n+1)+1)*A040000(n)` -/
def P17524074100011386574.Spec : Prop :=
  ∀ n, P17524074100011386574.a n = A295821 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17524074100011386574.correct : P17524074100011386574.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295821] [A295821.P17524074100011386574.a, A295821.P622849444107819813.a] [A007310, A007310.P9946423629536973135.a, A040000, A040000.P13981935369101830614.a]

end A295821

/-! ## A295821.P1392645895994929980

`(A004277(n+1)-A004277(n))*A047238(n+2)`
-/

namespace A295821.P1392645895994929980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004277 (n + 1) - A004277 n) * A047238 (n + 2)

end

end A295821.P1392645895994929980

namespace A295821

/-- `(A004277(n+1)-A004277(n))*A047238(n+2)` -/
def P1392645895994929980.Spec : Prop :=
  ∀ n, P1392645895994929980.a n = A295821 n

end A295821

/-! ## A295821.P3618136642562868730

`2*A103517(A007494(n))`
-/

namespace A295821.P3618136642562868730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A103517 (A007494 n).toNat

end

end A295821.P3618136642562868730

namespace A295821

/-- `2*A103517(A007494(n))` -/
def P3618136642562868730.Spec : Prop :=
  ∀ n, P3618136642562868730.a n = A295821 n

end A295821

/-! ## A295821.P12335371754017421917

`A118286(A103517(n))`
-/

namespace A295821.P12335371754017421917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118286 (A103517 n).toNat

end

end A295821.P12335371754017421917

namespace A295821

/-- `A118286(A103517(n))` -/
def P12335371754017421917.Spec : Prop :=
  ∀ n, P12335371754017421917.a n = A295821 n

end A295821

/-! ## A295821.P2645521518590766555

`A103517(2*n)+A103517(A052928(n+1))`
-/

namespace A295821.P2645521518590766555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (2 * n) + A103517 (A052928 (n + 1)).toNat

end

end A295821.P2645521518590766555

namespace A295821

/-- `A103517(2*n)+A103517(A052928(n+1))` -/
def P2645521518590766555.Spec : Prop :=
  ∀ n, P2645521518590766555.a n = A295821 n

end A295821

/-! ## A295821.P8670341691335246340

`2*A265283(3*n)`
-/

namespace A295821.P8670341691335246340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A265283 (3 * n)

end

end A295821.P8670341691335246340

namespace A295821

/-- `2*A265283(3*n)` -/
def P8670341691335246340.Spec : Prop :=
  ∀ n, P8670341691335246340.a n = A295821 n

end A295821

/-!
# A295822: Number of coprime pairs (a,b) with -n <= a <= n, -3 <= b <= 3.

The programs for A295822, there is no canonical definition to state claims against.
-/

/-! ## A295822.P1245173407101774864

`(n+3-abs(1-n))*A090169(n+1)`
-/

namespace A295822.P1245173407101774864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 3 : ℤ) - |1 - (n : ℤ)|) * A090169 (n + 1)

end

end A295822.P1245173407101774864

/-! ## A295822.P5704095853800747780

`A019442(A049637(n))`
-/

namespace A295822.P5704095853800747780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019442 (A049637 n).toNat

end

end A295822.P5704095853800747780

/-! ## A295822.P3437639366116460665

`Δ[A130824(∑[A090169(n)])]`
-/

namespace A295822.P3437639366116460665
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090169 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130824 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295822.P3437639366116460665

/-! ## A295822.P12297678097623246721

`2*A049702(A046691(n+2))`
-/

namespace A295822.P12297678097623246721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049702 (A046691 (n + 2)).toNat

end

end A295822.P12297678097623246721

/-! ## A295822.P2532462151614151685

`2*A049702(A167614(n+2))`
-/

namespace A295822.P2532462151614151685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049702 (A167614 (n + 2)).toNat

end

end A295822.P2532462151614151685

/-! ## A295822.P4125627082782381403

`2*A040000(n)*A090169(n+1)`
-/

namespace A295822.P4125627082782381403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A040000 n * A090169 (n + 1))

end

end A295822.P4125627082782381403

/-! ## A295822.P6447655988761237319

`A310556(2*n+1)-2*A004525(2*n+1)`
-/

namespace A295822.P6447655988761237319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310556 (2 * n + 1) - 2 * A004525 (2 * n + 1)

end

end A295822.P6447655988761237319

/-! ## A295822.P5187037836575819917

`A008620(A212160(n))*A040002(n)`
-/

namespace A295822.P5187037836575819917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (A212160 n).toNat * A040002 n

end

end A295822.P5187037836575819917

/-! ## A295822.P7320612956734285032

`A005843(A090169(n+1))*A040000(n)`
-/

namespace A295822.P7320612956734285032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A090169 (n + 1)).toNat * A040000 n

end

end A295822.P7320612956734285032

/-! ## A295822.P15985585543574136902

`2*A090169(n+1)*A020639(A008458(n))`
-/

namespace A295822.P15985585543574136902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A090169 (n + 1) * A020639 (A008458 n).toNat

end

end A295822.P15985585543574136902

/-!
# A295824: Numbers k such that (44*10^k - 161)/9 is prime.

The programs for A295824, there is no canonical definition to state claims against.
-/

/-! ## A295824.P10853902779667290551

`A119803(A145156(n+1))`
-/

namespace A295824.P10853902779667290551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119803 (A145156 (n + 1)).toNat

end

end A295824.P10853902779667290551

/-! ## A295824.P17072801703863863364

`A362851(A041593(n+1))`
-/

namespace A295824.P17072801703863863364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362851 (A041593 (n + 1)).toNat

end

end A295824.P17072801703863863364

/-!
# A295828: Expansion of Product_{k>=1} 1/(1 - x^k)^(2*k*(2*k-1)).

The programs for A295828, there is no canonical definition to state claims against.
-/

/-! ## A295828.P17347379856369054215

`∑{#}[n, A278767(#)*A278767(n-#)]`
-/

namespace A295828.P17347379856369054215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A278767 k * A278767 (n - k)

end

end A295828.P17347379856369054215

/-! ## A295828.P5619325474709969082

`A076436(A052965(n))`
-/

namespace A295828.P5619325474709969082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076436 (A052965 n).toNat

end

end A295828.P5619325474709969082

/-!
# A295829: Unitary pseudoperfect numbers that equal to the sum of a subset of their aliquot unitary divisors in a single way.

The programs for A295829, there is no canonical definition to state claims against.
-/

/-! ## A295829.P3288350311637366937

`eq[2, A349542(n)]`
-/

namespace A295829.P3288350311637366937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349542 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A295829.P3288350311637366937

/-! ## A295829.P29507367709668671

`lt[A010885(n), A329684(A349542(n))]`
-/

namespace A295829.P29507367709668671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010885 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 (A349542 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A295829.P29507367709668671

/-! ## A295829.P17994705740215688714

`lt[A329684(n), A329684(A349542(n))]`
-/

namespace A295829.P17994705740215688714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 (A349542 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A295829.P17994705740215688714

/-! ## A295829.P13012734247120310912

`∩[A295830(n+1), A360681(n+1)]`
-/

namespace A295829.P13012734247120310912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295830 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360681 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295829.P13012734247120310912

/-! ## A295829.P9470199535739815447

`∩[A335937(n+1), A360681(n+1)]`
-/

namespace A295829.P9470199535739815447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335937 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360681 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295829.P9470199535739815447

/-!
# A295831: Expansion of Product_{k>=1} ((1 + x^(2*k))/(1 - x^(2*k-1)))^k.

The programs for A295831, there is no canonical definition to state claims against.
-/

/-! ## A295831.P117896254356152152

`A276571(A000009(n)*A266108(n))`
-/

namespace A295831.P117896254356152152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276571 (A000009 n * A266108 n).toNat

end

end A295831.P117896254356152152

/-! ## A295831.P7823826635047679733

`A342528(n)-A175402(A270339(n+1))`
-/

namespace A295831.P7823826635047679733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342528 n - A175402 (A270339 (n + 1)).toNat

end

end A295831.P7823826635047679733

/-! ## A295831.P16277556164501493584

`A328335(A107742(n))`
-/

namespace A295831.P16277556164501493584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328335 (A107742 n).toNat

end

end A295831.P16277556164501493584

/-! ## A295831.P97366052767303967

`A158037(A158510(n+1))`
-/

namespace A295831.P97366052767303967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158037 (A158510 (n + 1)).toNat

end

end A295831.P97366052767303967

/-! ## A295831.P12420372854776213565

`A306202(Δ[A002865(2*n+1)])`
-/

namespace A295831.P12420372854776213565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306202 (f1 (n + 1) - f1 n).toNat

end

end A295831.P12420372854776213565

/-!
# A295832: Expansion of Product_{k>=1} ((1 + x^(2*k-1))/(1 - x^(2*k)))^k.

The programs for A295832, there is no canonical definition to state claims against.
-/

/-! ## A295832.P5457609804375134060

`A090035(n)-record[A166865(n+1)]`
-/

namespace A295832.P5457609804375134060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166865 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090035 n - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295832.P5457609804375134060

/-! ## A295832.P16034814777947459909

`A048881(A153438(n))+A028247(n+1)`
-/

namespace A295832.P16034814777947459909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (A153438 n).toNat + A028247 (n + 1)

end

end A295832.P16034814777947459909

/-! ## A295832.P8515597091362236167

`A097873(A024501(n))`
-/

namespace A295832.P8515597091362236167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097873 (A024501 n).toNat

end

end A295832.P8515597091362236167

/-! ## A295832.P17834108739130443780

`A247973(A023613(n))`
-/

namespace A295832.P17834108739130443780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247973 (A023613 n).toNat

end

end A295832.P17834108739130443780

/-! ## A295832.P5154557374380246693

`A056556(A246975(n))`
-/

namespace A295832.P5154557374380246693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (A246975 n).toNat

end

end A295832.P5154557374380246693

/-!
# A295835: Numbers k == 3 (mod 4) such that 2^((k-1)/2), 3^((k-1)/2) and 5^((k-1)/2) are congruent to 1 (mod k).

The programs for A295835, the canonical program `A295835.P12833890992126827010` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295835 has offset 1).

The definition of A295835 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4932 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295835.P12833890992126827010

`p?[20*(n+1)-n²%12]`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295835

/-- `p?[20*(n+1)-n²%12]` -/
def P12833890992126827010.Spec : Prop :=
  ∀ n, P12833890992126827010.a n = A295835 (n + 1)

theorem P12833890992126827010.correct : P12833890992126827010.Spec := by
  intro n
  simp only [A295835, Nat.add_sub_cancel]

end A295835

/-! ## A295835.P11463229724053423470

`∩[A134517(n+1), A141180(n+1)]`
-/

namespace A295835.P11463229724053423470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134517 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P11463229724053423470

namespace A295835

/-- `∩[A134517(n+1), A141180(n+1)]` -/
def P11463229724053423470.Spec : Prop :=
  ∀ n, (P11463229724053423470.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P6405415152536300830

`∩[A007522(n+1), A141302(n+1)]`
-/

namespace A295835.P6405415152536300830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007522 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141302 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P6405415152536300830

namespace A295835

/-- `∩[A007522(n+1), A141302(n+1)]` -/
def P6405415152536300830.Spec : Prop :=
  ∀ n, (P6405415152536300830.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P3633478609326813761

`∩[A045382(n+1), A141302(n+1)]`
-/

namespace A295835.P3633478609326813761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141302 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P3633478609326813761

namespace A295835

/-- `∩[A045382(n+1), A141302(n+1)]` -/
def P3633478609326813761.Spec : Prop :=
  ∀ n, (P3633478609326813761.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P5111585045324911853

`∩[A068231(n+1), A141180(n+1)]`
-/

namespace A295835.P5111585045324911853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068231 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P5111585045324911853

namespace A295835

/-- `∩[A068231(n+1), A141180(n+1)]` -/
def P5111585045324911853.Spec : Prop :=
  ∀ n, (P5111585045324911853.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P17935175524438642030

`∩[A141123(n+1), A141180(n+1)]`
-/

namespace A295835.P17935175524438642030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141123 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P17935175524438642030

namespace A295835

/-- `∩[A141123(n+1), A141180(n+1)]` -/
def P17935175524438642030.Spec : Prop :=
  ∀ n, (P17935175524438642030.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P6295788724171772077

`∩[A141171(n+1), A141180(n+1)]`
-/

namespace A295835.P6295788724171772077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141171 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P6295788724171772077

namespace A295835

/-- `∩[A141171(n+1), A141180(n+1)]` -/
def P6295788724171772077.Spec : Prop :=
  ∀ n, (P6295788724171772077.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P14878613663772577545

`∩[A141180(n+1), A141187(n+1)]`
-/

namespace A295835.P14878613663772577545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141187 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P14878613663772577545

namespace A295835

/-- `∩[A141180(n+1), A141187(n+1)]` -/
def P14878613663772577545.Spec : Prop :=
  ∀ n, (P14878613663772577545.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P9834719439327647047

`∩[A007522(n+1), A141785(n+1)]`
-/

namespace A295835.P9834719439327647047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007522 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P9834719439327647047

namespace A295835

/-- `∩[A007522(n+1), A141785(n+1)]` -/
def P9834719439327647047.Spec : Prop :=
  ∀ n, (P9834719439327647047.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P14469880369927932458

`∩[A045382(n+1), A141785(n+1)]`
-/

namespace A295835.P14469880369927932458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045382 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P14469880369927932458

namespace A295835

/-- `∩[A045382(n+1), A141785(n+1)]` -/
def P14469880369927932458.Spec : Prop :=
  ∀ n, (P14469880369927932458.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P13306560543995152376

`∩[A130063(n+1), A141785(n+1)]`
-/

namespace A295835.P13306560543995152376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130063 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P13306560543995152376

namespace A295835

/-- `∩[A130063(n+1), A141785(n+1)]` -/
def P13306560543995152376.Spec : Prop :=
  ∀ n, (P13306560543995152376.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P17010680929982064440

`∩[A134517(n+1), A141785(n+1)]`
-/

namespace A295835.P17010680929982064440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134517 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P17010680929982064440

namespace A295835

/-- `∩[A134517(n+1), A141785(n+1)]` -/
def P17010680929982064440.Spec : Prop :=
  ∀ n, (P17010680929982064440.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P9066945036473542002

`∩[A072936(n+1), A141302(n+1)]`
-/

namespace A295835.P9066945036473542002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072936 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141302 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P9066945036473542002

namespace A295835

/-- `∩[A072936(n+1), A141302(n+1)]` -/
def P9066945036473542002.Spec : Prop :=
  ∀ n, (P9066945036473542002.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P15203474915506573819

`∩[A014663(n+1), A141302(n+1)]`
-/

namespace A295835.P15203474915506573819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014663 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141302 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P15203474915506573819

namespace A295835

/-- `∩[A014663(n+1), A141302(n+1)]` -/
def P15203474915506573819.Spec : Prop :=
  ∀ n, (P15203474915506573819.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P3441758524854853648

`∩[A053032(n+1), A134517(n+1)]`
-/

namespace A295835.P3441758524854853648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053032 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134517 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P3441758524854853648

namespace A295835

/-- `∩[A053032(n+1), A134517(n+1)]` -/
def P3441758524854853648.Spec : Prop :=
  ∀ n, (P3441758524854853648.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P10022403062799158474

`∩[A112860(n+1), A134517(n+1)]`
-/

namespace A295835.P10022403062799158474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112860 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134517 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P10022403062799158474

namespace A295835

/-- `∩[A112860(n+1), A134517(n+1)]` -/
def P10022403062799158474.Spec : Prop :=
  ∀ n, (P10022403062799158474.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P16745285582551195901

`∩[A134517(n+1), A385192(n+1)]`
-/

namespace A295835.P16745285582551195901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134517 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385192 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P16745285582551195901

namespace A295835

/-- `∩[A134517(n+1), A385192(n+1)]` -/
def P16745285582551195901.Spec : Prop :=
  ∀ n, (P16745285582551195901.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P18231286601673315522

`∩[A040098(n+1), A141302(n+1)]`
-/

namespace A295835.P18231286601673315522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141302 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P18231286601673315522

namespace A295835

/-- `∩[A040098(n+1), A141302(n+1)]` -/
def P18231286601673315522.Spec : Prop :=
  ∀ n, (P18231286601673315522.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P6668220835631419626

`∩[A040107(n+1), A141302(n+1)]`
-/

namespace A295835.P6668220835631419626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040107 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141302 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P6668220835631419626

namespace A295835

/-- `∩[A040107(n+1), A141302(n+1)]` -/
def P6668220835631419626.Spec : Prop :=
  ∀ n, (P6668220835631419626.a n : ℤ) = A295835 (n + 1)

end A295835

/-! ## A295835.P5552506541275717393

`∩[A141180(n+1), A332516(n+1)]`
-/

namespace A295835.P5552506541275717393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332516 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295835.P5552506541275717393

namespace A295835

/-- `∩[A141180(n+1), A332516(n+1)]` -/
def P5552506541275717393.Spec : Prop :=
  ∀ n, (P5552506541275717393.a n : ℤ) = A295835 (n + 1)

end A295835

/-!
# A295836: Expansion of e.g.f. 1/(1 - x - x/((1 - x^2)^(1/2) - x/((1 - x^3)^(1/3) - x/((1 - x^4)^(1/4) - ...)))), a continued fraction.

The programs for A295836, there is no canonical definition to state claims against.
-/

/-! ## A295836.P9244206231474508040

`A391623(A000262(n+1)-A100886(n))`
-/

namespace A295836.P9244206231474508040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391623 (A000262 (n + 1) - A100886 n).toNat

end

end A295836.P9244206231474508040

/-!
# A295838: Largest value corresponding to a string of n printable ASCII characters.

The programs for A295838, the canonical program `A295838.P6490368146394209147` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295838 has offset 0).

The definition of A295838 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295838.P1029686387817075303

`ogf(126x/(1-257x+256x^2))`
-/

namespace A295838.P1029686387817075303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 126] [1, -257, 256] n

end

end A295838.P1029686387817075303

namespace A295838

/-- `ogf(126x/(1-257x+256x^2))` -/
def P1029686387817075303.Spec : Prop :=
  ∀ n, P1029686387817075303.a n = A295838 n

/-- Found by the tactic `generating_function`. -/
theorem P1029686387817075303.correct : P1029686387817075303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295838, Nat.add_sub_cancel, A295838.P1029686387817075303.a, A295838.P6490368146394209147.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295838

/-! ## A295838.P12318254879440333903

`42/85*(256^n-1)`
-/

namespace A295838.P12318254879440333903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (42 : ℚ) / 85 * ((256 ^ n : ℤ) - 1 : ℚ)

end

end A295838.P12318254879440333903

namespace A295838

/-- `42/85*(256^n-1)` -/
def P12318254879440333903.Spec : Prop :=
  ∀ n, P12318254879440333903.a n = (A295838 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12318254879440333903.correct : P12318254879440333903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A295838, Nat.add_sub_cancel, A295838.P12318254879440333903.a, A295838.P6490368146394209147.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A295838, Nat.add_sub_cancel, A295838.P12318254879440333903.a, A295838.P6490368146394209147.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A295838

/-! ## A295838.P6490368146394209147

`256*a(n-1)+126` with `a(0)=0`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295838

/-- `256*a(n-1)+126` -/
def P6490368146394209147.Spec : Prop :=
  ∀ n, (P6490368146394209147.a n : ℤ) = A295838 n

theorem P6490368146394209147.correct : P6490368146394209147.Spec := by
  intro n
  simp only [A295838]

end A295838

/-! ## A295838.P3544546767691881760

`record[∑[A077959(A008576(n))]]`
-/

namespace A295838.P3544546767691881760
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077959 (A008576 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295838.P3544546767691881760

namespace A295838

/-- `record[∑[A077959(A008576(n))]]` -/
def P3544546767691881760.Spec : Prop :=
  ∀ n, P3544546767691881760.a n = A295838 n

end A295838

/-!
# A295839: a(n) is the number of ways of inserting parentheses into the expression i^i^i^...^i with n i's such that the result is a real value.

The programs for A295839, there is no canonical definition to state claims against.
-/

/-! ## A295839.P10864495179243527206

`and(A007598(n), A052938(A124532(n)))`
-/

namespace A295839.P10864495179243527206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007598 n) (A052938 (A124532 n).toNat)

end

end A295839.P10864495179243527206

/-! ## A295839.P15699765873504328312

`and(A007598(n), A317533(A000108(n)))`
-/

namespace A295839.P15699765873504328312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007598 n) (A317533 (A000108 n).toNat)

end

end A295839.P15699765873504328312

/-! ## A295839.P10753915631600567358

`A030433(A326293(n))%A113340(2*(n+1))`
-/

namespace A295839.P10753915631600567358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030433 (A326293 n).toNat) (A113340 (2 * (n + 1)))

end

end A295839.P10753915631600567358

/-!
# A295840: Number of n X n 0..1 arrays with each 1 adjacent to 1 or 2 king-move neighboring 1's.

The programs for A295840, there is no canonical definition to state claims against.
-/

/-! ## A295840.P10625857457118107609

`A295847(∑[4*n]+1)`
-/

namespace A295840.P10625857457118107609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295847 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A295840.P10625857457118107609

/-! ## A295840.P10714100518707263307

`record[A003982(n)*A295847(n+1)]`
-/

namespace A295840.P10714100518707263307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A295847 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295840.P10714100518707263307

/-! ## A295840.P3385659060697525744

`record[A077606(n+1)*A295847(n+1)]`
-/

namespace A295840.P3385659060697525744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077606 (n + 1) * A295847 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295840.P3385659060697525744

/-!
# A295841: Number of n X 2 0..1 arrays with each 1 adjacent to 1 or 2 king-move neighboring 1s.

The programs for A295841, the canonical program `A295841.P2228889654049131557` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295841 has offset 1).

The definition of A295841 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 207 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295841.P13851211728700504367

`ogf((2+5x-2x^2-8x^3)/(1-3x+x^2-6x^3+8x^4))`
-/

namespace A295841.P13851211728700504367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 5, -2, -8] [1, -3, 1, -6, 8] n

end

end A295841.P13851211728700504367

namespace A295841

/-- `ogf((2+5x-2x^2-8x^3)/(1-3x+x^2-6x^3+8x^4))` -/
def P13851211728700504367.Spec : Prop :=
  ∀ n, P13851211728700504367.a n = A295841 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13851211728700504367.correct : P13851211728700504367.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295841, Nat.add_sub_cancel, A295841.P13851211728700504367.a, A295841.P2228889654049131557.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295841

/-! ## A295841.P2228889654049131557

`3*a(n-1)-a(n-2)+6*a(n-3)-8*a(n-4)` with `a(0)=2, a(1)=11, a(2)=29, a(3)=80`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295841

/-- `3*a(n-1)-a(n-2)+6*a(n-3)-8*a(n-4)` -/
def P2228889654049131557.Spec : Prop :=
  ∀ n, P2228889654049131557.a n = A295841 (n + 1)

theorem P2228889654049131557.correct : P2228889654049131557.Spec := by
  intro n
  simp only [A295841, Nat.add_sub_cancel]

end A295841

/-! ## A295841.P469856462482617370

`A295847(∑[n+1]+2)`
-/

namespace A295841.P469856462482617370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295847 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A295841.P469856462482617370

namespace A295841

/-- `A295847(∑[n+1]+2)` -/
def P469856462482617370.Spec : Prop :=
  ∀ n, P469856462482617370.a n = A295841 (n + 1)

end A295841

/-! ## A295841.P5028081703008458419

`record[A295847(A133263(A007599(n)))]`
-/

namespace A295841.P5028081703008458419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295847 (A133263 (A007599 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295841.P5028081703008458419

namespace A295841

/-- `record[A295847(A133263(A007599(n)))]` -/
def P5028081703008458419.Spec : Prop :=
  ∀ n, P5028081703008458419.a n = A295841 (n + 1)

end A295841

/-! ## A295841.P3739195970971869793

`record[A295847(A133263(A008611(n)))]`
-/

namespace A295841.P3739195970971869793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295847 (A133263 (A008611 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295841.P3739195970971869793

namespace A295841

/-- `record[A295847(A133263(A008611(n)))]` -/
def P3739195970971869793.Spec : Prop :=
  ∀ n, P3739195970971869793.a n = A295841 (n + 1)

end A295841

/-!
# A295842: Number of n X 3 0..1 arrays with each 1 adjacent to 1 or 2 king-move neighboring 1s.

The programs for A295842, the canonical program `A295842.P5797932291500305580` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295842 has offset 1).

The definition of A295842 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 152 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295842.P5797932291500305580

`ogf((4+13x-16x^2-26x^3-3x^4+11x^6+7x^7+2x^8)/(1-4x-x^2-12x^3+30x^4-3x^5+6x^6-6x^7-5x^8-2x^9))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295842

/-- `ogf((4+13x-16x^2-26x^3-3x^4+11x^6+7x^7+2x^8)/(1-4x-x^2-12x^3+30x^4-3x^5+6x^6-6x^7-5x^8-2x^9))` -/
def P5797932291500305580.Spec : Prop :=
  ∀ n, P5797932291500305580.a n = A295842 (n + 1)

theorem P5797932291500305580.correct : P5797932291500305580.Spec := by
  intro n
  simp only [A295842, Nat.add_sub_cancel]

end A295842

/-! ## A295842.P11841952310004499894

`A295847(∑[n+2]+4)`
-/

namespace A295842.P11841952310004499894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295847 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A295842.P11841952310004499894

namespace A295842

/-- `A295847(∑[n+2]+4)` -/
def P11841952310004499894.Spec : Prop :=
  ∀ n, P11841952310004499894.a n = A295842 (n + 1)

end A295842

/-!
# A295843: Number of nX4 0..1 arrays with each 1 adjacent to 1 or 2 king-move neighboring 1s.

The programs for A295843, there is no canonical definition to state claims against.
-/

/-! ## A295843.P11141431917304205997

`A295847(A374004(n+1))`
-/

namespace A295843.P11141431917304205997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295847 (A374004 (n + 1)).toNat

end

end A295843.P11141431917304205997

/-! ## A295843.P14548001942878358136

`A295847(A141214(n+1))`
-/

namespace A295843.P14548001942878358136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295847 (A141214 (n + 1)).toNat

end

end A295843.P14548001942878358136

/-!
# A295844: Number of nX5 0..1 arrays with each 1 adjacent to 1 or 2 king-move neighboring 1s.

The programs for A295844, there is no canonical definition to state claims against.
-/

/-! ## A295844.P7542112961585735966

`A295847(A374005(n+1))`
-/

namespace A295844.P7542112961585735966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295847 (A374005 (n + 1)).toNat

end

end A295844.P7542112961585735966

/-!
# A295845: Number of n X 6 0..1 arrays with each 1 adjacent to 1 or 2 king-move neighboring 1's.

The programs for A295845, there is no canonical definition to state claims against.
-/

/-! ## A295845.P11822294735821304985

`A295847(A374007(n+1))`
-/

namespace A295845.P11822294735821304985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295847 (A374007 (n + 1)).toNat

end

end A295845.P11822294735821304985

/-!
# A295846: Number of nX7 0..1 arrays with each 1 adjacent to 1 or 2 king-move neighboring 1s.

The programs for A295846, there is no canonical definition to state claims against.
-/

/-! ## A295846.P9744448625415222783

`A295847(A374008(n+1))`
-/

namespace A295846.P9744448625415222783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295847 (A374008 (n + 1)).toNat

end

end A295846.P9744448625415222783

/-!
# A295847: T(n,k)=Number of nXk 0..1 arrays with each 1 adjacent to 1 or 2 king-move neighboring 1s.

The programs for A295847, there is no canonical definition to state claims against.
-/

/-! ## A295847.P2769848661522784037

`A334966(A218765(n+1))+A081579(n)`
-/

namespace A295847.P2769848661522784037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334966 (A218765 (n + 1)).toNat + A081579 n

end

end A295847.P2769848661522784037

/-!
# A295848: Number of nonnegative solutions to (x,y,z) = 1 and x^2 + y^2 + z^2 = n.

The programs for A295848, there is no canonical definition to state claims against.
-/

/-! ## A295848.P7823508109633118583

`Δ[A295849(A004273(n)-n)]`
-/

namespace A295848.P7823508109633118583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 (A004273 n - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295848.P7823508109633118583

/-! ## A295848.P417667016897775195

`A295849(n)-A295849(A057428(n)+n)`
-/

namespace A295848.P417667016897775195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 n - A295849 (A057428 n + (n : ℤ)).toNat

end

end A295848.P417667016897775195

/-! ## A295848.P9382750600100184541

`A295849(n)-A295849(A004273(n)-n)`
-/

namespace A295848.P9382750600100184541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 n - A295849 (A004273 n - (n : ℤ)).toNat

end

end A295848.P9382750600100184541

/-! ## A295848.P12596785856716233523

`Δ[A295849(A008486(n)-(A005843(n)+1))]`
-/

namespace A295848.P12596785856716233523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 (A008486 n - (A005843 n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295848.P12596785856716233523

/-! ## A295848.P2542068065213719524

`Δ[A295849(A008486(n)-A317439(n+1))]`
-/

namespace A295848.P2542068065213719524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 (A008486 n - A317439 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295848.P2542068065213719524

/-! ## A295848.P8054913664554442694

`A295849(n)-A295849(A008486(n)-A317439(n+1))`
-/

namespace A295848.P8054913664554442694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 n - A295849 (A008486 n - A317439 (n + 1)).toNat

end

end A295848.P8054913664554442694

/-! ## A295848.P17999922583539826349

`Δ[A295849(A057428(n)+n)]`
-/

namespace A295848.P17999922583539826349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 (A057428 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295848.P17999922583539826349

/-! ## A295848.P2843282432012644733

`Δ[A295849(n-A057428(n)²)]`
-/

namespace A295848.P2843282432012644733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 ((n : ℤ) - A057428 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295848.P2843282432012644733

/-! ## A295848.P135140056785513131

`Δ[A295849(A004526(A004273(n)))]`
-/

namespace A295848.P135140056785513131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 (A004526 (A004273 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295848.P135140056785513131

/-! ## A295848.P13939778255151836663

`A295849(n)-A295849(log2(A011782(n)))`
-/

namespace A295848.P13939778255151836663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 n - A295849 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A295848.P13939778255151836663

/-! ## A295848.P14038403255602229520

`A295849(n)-A295849(val(A011782(n), 2))`
-/

namespace A295848.P14038403255602229520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 n - A295849 (SequenceMachineLib.valuation (A011782 n).toNat 2)

end

end A295848.P14038403255602229520

/-! ## A295848.P15840878930139684274

`Δ[A295849(log2(A011782(n)))]`
-/

namespace A295848.P15840878930139684274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295848.P15840878930139684274

/-! ## A295848.P1085616152851951352

`Δ[A295849(val(A011782(n), 2))]`
-/

namespace A295848.P1085616152851951352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 (SequenceMachineLib.valuation (A011782 n).toNat 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295848.P1085616152851951352

/-! ## A295848.P14780054379021509046

`Δ[A295849(A051162(C(n, 2)))]`
-/

namespace A295848.P14780054379021509046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295849 (A051162 (Nat.choose n 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295848.P14780054379021509046

/-!
# A295849: Number of nonnegative solutions to gcd(x,y,z) = 1 and x^2 + y^2 + z^2 <= n.

The programs for A295849, there is no canonical definition to state claims against.
-/

/-! ## A295849.P14780596965247599690

`a(n-1)+A295848(n)` with `a(0)=0`
-/

namespace A295849.P14780596965247599690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + A295848 n

end

end A295849.P14780596965247599690

/-! ## A295849.P10609828846655742724

`∑[A295848(n)]`
-/

namespace A295849.P10609828846655742724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295848 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295849.P10609828846655742724

/-! ## A295849.P1557887626347280774

`A295848(n)-(A000007(n)-a(n-1))` with `a(0)=0`
-/

namespace A295849.P1557887626347280774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A295848 n - (A000007 n - a (n - 1))

end

end A295849.P1557887626347280774

/-!
# A295850: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = 0, a(2) = 2, a(3) = 1.

The programs for A295850, the canonical program `A295850.P6142610044031938681` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295850 has offset 0).

The definition of A295850 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295850.P6142610044031938681`, by `A295850.P6142610044031938681.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295850.P7743884755614485807

`ogf((2x^2-x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295850.P7743884755614485807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, -1] [1, -1, -3, 2, 2] n

end

end A295850.P7743884755614485807

namespace A295850

/-- `ogf((2x^2-x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P7743884755614485807.Spec : Prop :=
  ∀ n, P7743884755614485807.a n = A295850 n

/-- Found by the tactic `generating_function`. -/
theorem P7743884755614485807.correct : P7743884755614485807.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295850, Nat.add_sub_cancel, A295850.P7743884755614485807.a, A295850.P6142610044031938681.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295850

/-! ## A295850.P6142610044031938681

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295850

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P6142610044031938681.Spec : Prop :=
  ∀ n, P6142610044031938681.a n = A295850 n

theorem P6142610044031938681.correct : P6142610044031938681.Spec := by
  intro n
  simp only [A295850]

end A295850

/-! ## A295850.P16081100022841238858

`A000032(n-2)+2*a(n-2)` with `a(0)=0, a(1)=0`
-/

namespace A295850.P16081100022841238858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  A000032 (n - 2) + 2 * a (n - 2)

end

end A295850.P16081100022841238858

namespace A295850

/-- `A000032(n-2)+2*a(n-2)` -/
def P16081100022841238858.Spec : Prop :=
  ∀ n, P16081100022841238858.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16081100022841238858.correct : P16081100022841238858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P16081100022841238858.a, A295850.P6142610044031938681.a] [A000032, A000032.P8352177345629330861.a]

end A295850

/-! ## A295850.P13265491966914008591

`A295730(n)+A077957(n)`
-/

namespace A295850.P13265491966914008591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 n + A077957 n

end

end A295850.P13265491966914008591

namespace A295850

/-- `A295730(n)+A077957(n)` -/
def P13265491966914008591.Spec : Prop :=
  ∀ n, P13265491966914008591.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13265491966914008591.correct : P13265491966914008591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P13265491966914008591.a, A295850.P6142610044031938681.a] [A077957, A077957.P5207507075211113912.a, A295730, A295730.P16489745520247904694.a]

end A295850

/-! ## A295850.P6436333515509388596

`A295724(n)-A295725(n)`
-/

namespace A295850.P6436333515509388596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n - A295725 n

end

end A295850.P6436333515509388596

namespace A295850

/-- `A295724(n)-A295725(n)` -/
def P6436333515509388596.Spec : Prop :=
  ∀ n, P6436333515509388596.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6436333515509388596.correct : P6436333515509388596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P6436333515509388596.a, A295850.P6142610044031938681.a] [A295724, A295724.P6874627718881574676.a, A295725, A295725.P15870256712798276768.a]

end A295850

/-! ## A295850.P15077163460555188866

`A295727(n+2)-A016116(n)`
-/

namespace A295850.P15077163460555188866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 (n + 2) - A016116 n

end

end A295850.P15077163460555188866

namespace A295850

/-- `A295727(n+2)-A016116(n)` -/
def P15077163460555188866.Spec : Prop :=
  ∀ n, P15077163460555188866.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15077163460555188866.correct : P15077163460555188866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P15077163460555188866.a, A295850.P6142610044031938681.a] [A016116, A016116.P661627231399665482.a, A295727, A295727.P3336808629913119030.a]

end A295850

/-! ## A295850.P12725480362552057858

`A005672(n+1)+Δ[A005672(n)]`
-/

namespace A295850.P12725480362552057858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (f1 (n + 1) - f1 n)

end

end A295850.P12725480362552057858

namespace A295850

/-- `A005672(n+1)+Δ[A005672(n)]` -/
def P12725480362552057858.Spec : Prop :=
  ∀ n, P12725480362552057858.a n = A295850 n

end A295850

/-! ## A295850.P14425090776950533616

`A000032(n+1)-A164073(n+1)`
-/

namespace A295850.P14425090776950533616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) - A164073 (n + 1)

end

end A295850.P14425090776950533616

namespace A295850

/-- `A000032(n+1)-A164073(n+1)` -/
def P14425090776950533616.Spec : Prop :=
  ∀ n, P14425090776950533616.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14425090776950533616.correct : P14425090776950533616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P14425090776950533616.a, A295850.P6142610044031938681.a] [A000032, A000032.P8352177345629330861.a, A164073, A164073.P6166109323877883918.a]

end A295850

/-! ## A295850.P16547017697761875962

`A000204(n+1)-A164073(n+1)`
-/

namespace A295850.P16547017697761875962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) - A164073 (n + 1)

end

end A295850.P16547017697761875962

namespace A295850

/-- `A000204(n+1)-A164073(n+1)` -/
def P16547017697761875962.Spec : Prop :=
  ∀ n, P16547017697761875962.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16547017697761875962.correct : P16547017697761875962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P16547017697761875962.a, A295850.P6142610044031938681.a] [A000204, A000204.P16665566879852712575.a, A164073, A164073.P6166109323877883918.a]

end A295850

/-! ## A295850.P8179641609423371259

`A000032(n+1)-A072946(n+1)/2`
-/

namespace A295850.P8179641609423371259
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (n + 1) : ℚ) - (A072946 (n + 1) : ℚ) / 2

end

end A295850.P8179641609423371259

namespace A295850

/-- `A000032(n+1)-A072946(n+1)/2` -/
def P8179641609423371259.Spec : Prop :=
  ∀ n, P8179641609423371259.a n = (A295850 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8179641609423371259.correct : P8179641609423371259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P8179641609423371259.a, A295850.P6142610044031938681.a] [A000032, A000032.P8352177345629330861.a, A072946, A072946.P5008411836977411716.a]

end A295850

/-! ## A295850.P1433392354807868979

`A295727(n)+A295728(n)-A005672(n)`
-/

namespace A295850.P1433392354807868979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 n + (A295728 n - A005672 n)

end

end A295850.P1433392354807868979

namespace A295850

/-- `A295727(n)+A295728(n)-A005672(n)` -/
def P1433392354807868979.Spec : Prop :=
  ∀ n, P1433392354807868979.a n = A295850 n

end A295850

/-! ## A295850.P9989186845989366664

`A295728(n)+A295730(n)-A295733(n)`
-/

namespace A295850.P9989186845989366664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n + (A295730 n - A295733 n)

end

end A295850.P9989186845989366664

namespace A295850

/-- `A295728(n)+A295730(n)-A295733(n)` -/
def P9989186845989366664.Spec : Prop :=
  ∀ n, P9989186845989366664.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9989186845989366664.correct : P9989186845989366664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P9989186845989366664.a, A295850.P6142610044031938681.a] [A295728, A295728.P2238248468902708364.a, A295730, A295730.P16489745520247904694.a, A295733, A295733.P3338413264248857186.a]

end A295850

/-! ## A295850.P9552115730818164767

`A295725(n+1)+A005672(n)+A000045(n)`
-/

namespace A295850.P9552115730818164767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295725 (n + 1) + (A005672 n + A000045 n)

end

end A295850.P9552115730818164767

namespace A295850

/-- `A295725(n+1)+A005672(n)+A000045(n)` -/
def P9552115730818164767.Spec : Prop :=
  ∀ n, P9552115730818164767.a n = A295850 n

end A295850

/-! ## A295850.P3856549046523590806

`A005672(n+1)+A005672(n)-A295725(n)`
-/

namespace A295850.P3856549046523590806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A005672 n - A295725 n)

end

end A295850.P3856549046523590806

namespace A295850

/-- `A005672(n+1)+A005672(n)-A295725(n)` -/
def P3856549046523590806.Spec : Prop :=
  ∀ n, P3856549046523590806.a n = A295850 n

end A295850

/-! ## A295850.P7064069897570330615

`A295729(n)-A028892(n)`
-/

namespace A295850.P7064069897570330615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n - A028892 n

end

end A295850.P7064069897570330615

namespace A295850

/-- `A295729(n)-A028892(n)` -/
def P7064069897570330615.Spec : Prop :=
  ∀ n, P7064069897570330615.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7064069897570330615.correct : P7064069897570330615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P7064069897570330615.a, A295850.P6142610044031938681.a] [A028892, A028892.P5173531447932648388.a, A295729, A295729.P6866657277444082549.a]

end A295850

/-! ## A295850.P10885186126779282679

`A295858(n)-2*A028892(n)`
-/

namespace A295850.P10885186126779282679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295858 n - 2 * A028892 n

end

end A295850.P10885186126779282679

namespace A295850

/-- `A295858(n)-2*A028892(n)` -/
def P10885186126779282679.Spec : Prop :=
  ∀ n, P10885186126779282679.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10885186126779282679.correct : P10885186126779282679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P10885186126779282679.a, A295850.P6142610044031938681.a] [A028892, A028892.P5173531447932648388.a, A295858, A295858.P17207784706792691384.a]

end A295850

/-! ## A295850.P6508971265781477130

`(A295737(n+1)+A000045(n+1))/2`
-/

namespace A295850.P6508971265781477130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295737 (n + 1) + A000045 (n + 1) : ℚ) / 2

end

end A295850.P6508971265781477130

namespace A295850

/-- `(A295737(n+1)+A000045(n+1))/2` -/
def P6508971265781477130.Spec : Prop :=
  ∀ n, P6508971265781477130.a n = (A295850 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6508971265781477130.correct : P6508971265781477130.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295850] [A295850.P6508971265781477130.a, A295850.P6142610044031938681.a] [A000045, A000045.P11838749114346432762.a, A295737, A295737.P8369836296426354131.a]

end A295850

/-! ## A295850.P15072734571000266137

`A295729(n)+A295729(n)-A295858(n)`
-/

namespace A295850.P15072734571000266137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + (A295729 n - A295858 n)

end

end A295850.P15072734571000266137

namespace A295850

/-- `A295729(n)+A295729(n)-A295858(n)` -/
def P15072734571000266137.Spec : Prop :=
  ∀ n, P15072734571000266137.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15072734571000266137.correct : P15072734571000266137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P15072734571000266137.a, A295850.P6142610044031938681.a] [A295729, A295729.P6866657277444082549.a, A295858, A295858.P17207784706792691384.a]

end A295850

/-! ## A295850.P314143732185648004

`A000032(n)+A295721(n)-A000032(n+1)`
-/

namespace A295850.P314143732185648004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A295721 n - A000032 (n + 1))

end

end A295850.P314143732185648004

namespace A295850

/-- `A000032(n)+A295721(n)-A000032(n+1)` -/
def P314143732185648004.Spec : Prop :=
  ∀ n, P314143732185648004.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P314143732185648004.correct : P314143732185648004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P314143732185648004.a, A295850.P6142610044031938681.a] [A000032, A000032.P8352177345629330861.a, A295721, A295721.P3379632860584706296.a]

end A295850

/-! ## A295850.P6115455034375642334

`A295733(n+1)+A000045(n)-A295730(n)`
-/

namespace A295850.P6115455034375642334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + (A000045 n - A295730 n)

end

end A295850.P6115455034375642334

namespace A295850

/-- `A295733(n+1)+A000045(n)-A295730(n)` -/
def P6115455034375642334.Spec : Prop :=
  ∀ n, P6115455034375642334.a n = A295850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6115455034375642334.correct : P6115455034375642334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295850] [A295850.P6115455034375642334.a, A295850.P6142610044031938681.a] [A000045, A000045.P11838749114346432762.a, A295730, A295730.P16489745520247904694.a, A295733, A295733.P3338413264248857186.a]

end A295850

/-!
# A295851: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = -1, a(2) = 2, a(3) = 1.

The programs for A295851, the canonical program `A295851.P15027967394644258020` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295851 has offset 0).

The definition of A295851 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295851.P15027967394644258020`, by `A295851.P15027967394644258020.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295851.P10694817028317043573

`ogf((-x+3x^2+2x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295851.P10694817028317043573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 3, 2] [1, -1, -3, 2, 2] n

end

end A295851.P10694817028317043573

namespace A295851

/-- `ogf((-x+3x^2+2x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P10694817028317043573.Spec : Prop :=
  ∀ n, P10694817028317043573.a n = A295851 n

/-- Found by the tactic `generating_function`. -/
theorem P10694817028317043573.correct : P10694817028317043573.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295851, Nat.add_sub_cancel, A295851.P10694817028317043573.a, A295851.P15027967394644258020.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295851

/-! ## A295851.P15027967394644258020

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=-1, a(2)=2, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295851

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P15027967394644258020.Spec : Prop :=
  ∀ n, P15027967394644258020.a n = A295851 n

theorem P15027967394644258020.correct : P15027967394644258020.Spec := by
  intro n
  simp only [A295851]

end A295851

/-! ## A295851.P14087934624505571439

`A000045(1+n)+2*a(n-2)` with `a(0)=0, a(1)=-1`
-/

namespace A295851.P14087934624505571439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -1] fun n a =>
  A000045 (1 + n) + 2 * a (n - 2)

end

end A295851.P14087934624505571439

namespace A295851

/-- `A000045(1+n)+2*a(n-2)` -/
def P14087934624505571439.Spec : Prop :=
  ∀ n, P14087934624505571439.a n = A295851 n

end A295851

/-! ## A295851.P15509012498721727191

`A295731(n)+A077957(n)`
-/

namespace A295851.P15509012498721727191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 n + A077957 n

end

end A295851.P15509012498721727191

namespace A295851

/-- `A295731(n)+A077957(n)` -/
def P15509012498721727191.Spec : Prop :=
  ∀ n, P15509012498721727191.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15509012498721727191.correct : P15509012498721727191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P15509012498721727191.a, A295851.P15027967394644258020.a] [A077957, A077957.P5207507075211113912.a, A295731, A295731.P5536216358514769439.a]

end A295851

/-! ## A295851.P12714989301645272660

`A295733(n+1)+Δ[A000045(n)]`
-/

namespace A295851.P12714989301645272660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + (f1 (n + 1) - f1 n)

end

end A295851.P12714989301645272660

namespace A295851

/-- `A295733(n+1)+Δ[A000045(n)]` -/
def P12714989301645272660.Spec : Prop :=
  ∀ n, P12714989301645272660.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12714989301645272660.correct : P12714989301645272660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P12714989301645272660.f1, A295851.P12714989301645272660.a, A295851.P15027967394644258020.a] [A000045, A000045.P11838749114346432762.a, A295733, A295733.P3338413264248857186.a]

end A295851

/-! ## A295851.P14483960476189116642

`A295730(n+1)+A295725(n+1)`
-/

namespace A295851.P14483960476189116642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + A295725 (n + 1)

end

end A295851.P14483960476189116642

namespace A295851

/-- `A295730(n+1)+A295725(n+1)` -/
def P14483960476189116642.Spec : Prop :=
  ∀ n, P14483960476189116642.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14483960476189116642.correct : P14483960476189116642.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P14483960476189116642.a, A295851.P15027967394644258020.a] [A295725, A295725.P15870256712798276768.a, A295730, A295730.P16489745520247904694.a]

end A295851

/-! ## A295851.P3033038361675137185

`A391682(n+1)-A164073(n+1)`
-/

namespace A295851.P3033038361675137185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391682 (n + 1) - A164073 (n + 1)

end

end A295851.P3033038361675137185

namespace A295851

/-- `A391682(n+1)-A164073(n+1)` -/
def P3033038361675137185.Spec : Prop :=
  ∀ n, P3033038361675137185.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3033038361675137185.correct : P3033038361675137185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P3033038361675137185.a, A295851.P15027967394644258020.a] [A164073, A164073.P6166109323877883918.a, A391682, A391682.P17425857161429332564.a]

end A295851

/-! ## A295851.P1724237045878299815

`A079289(n+2)-A016116(n+3)`
-/

namespace A295851.P1724237045878299815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079289 (n + 2) - A016116 (n + 3)

end

end A295851.P1724237045878299815

namespace A295851

/-- `A079289(n+2)-A016116(n+3)` -/
def P1724237045878299815.Spec : Prop :=
  ∀ n, P1724237045878299815.a n = A295851 n

end A295851

/-! ## A295851.P17530920275169824868

`A020701(n)-3*A016116(n+1)`
-/

namespace A295851.P17530920275169824868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n - 3 * A016116 (n + 1)

end

end A295851.P17530920275169824868

namespace A295851

/-- `A020701(n)-3*A016116(n+1)` -/
def P17530920275169824868.Spec : Prop :=
  ∀ n, P17530920275169824868.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17530920275169824868.correct : P17530920275169824868.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P17530920275169824868.a, A295851.P15027967394644258020.a] [A016116, A016116.P661627231399665482.a, A020701, A020701.P3023773977330208485.a]

end A295851

/-! ## A295851.P11712199716095252638

`A295728(n)+A295729(n)-A005672(n)`
-/

namespace A295851.P11712199716095252638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n + (A295729 n - A005672 n)

end

end A295851.P11712199716095252638

namespace A295851

/-- `A295728(n)+A295729(n)-A005672(n)` -/
def P11712199716095252638.Spec : Prop :=
  ∀ n, P11712199716095252638.a n = A295851 n

end A295851

/-! ## A295851.P4705455485218581857

`A295728(n)+A295730(n)-A295725(n)`
-/

namespace A295851.P4705455485218581857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n + (A295730 n - A295725 n)

end

end A295851.P4705455485218581857

namespace A295851

/-- `A295728(n)+A295730(n)-A295725(n)` -/
def P4705455485218581857.Spec : Prop :=
  ∀ n, P4705455485218581857.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4705455485218581857.correct : P4705455485218581857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P4705455485218581857.a, A295851.P15027967394644258020.a] [A295725, A295725.P15870256712798276768.a, A295728, A295728.P2238248468902708364.a, A295730, A295730.P16489745520247904694.a]

end A295851

/-! ## A295851.P10609501733626325116

`A295735(n)+A295725(n+1)+A000045(n)`
-/

namespace A295851.P10609501733626325116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A295725 (n + 1) + A000045 n

end

end A295851.P10609501733626325116

namespace A295851

/-- `A295735(n)+A295725(n+1)+A000045(n)` -/
def P10609501733626325116.Spec : Prop :=
  ∀ n, P10609501733626325116.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10609501733626325116.correct : P10609501733626325116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P10609501733626325116.a, A295851.P15027967394644258020.a] [A000045, A000045.P11838749114346432762.a, A295725, A295725.P15870256712798276768.a, A295735, A295735.P14099339525112978363.a]

end A295851

/-! ## A295851.P6542432733719096812

`A005672(n+1)+A295726(n)-A005672(n)`
-/

namespace A295851.P6542432733719096812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295726 n - A005672 n)

end

end A295851.P6542432733719096812

namespace A295851

/-- `A005672(n+1)+A295726(n)-A005672(n)` -/
def P6542432733719096812.Spec : Prop :=
  ∀ n, P6542432733719096812.a n = A295851 n

end A295851

/-! ## A295851.P5473321356856520764

`A000045(n+1)+A295733(n+1)-A000045(n)`
-/

namespace A295851.P5473321356856520764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A295733 (n + 1) - A000045 n)

end

end A295851.P5473321356856520764

namespace A295851

/-- `A000045(n+1)+A295733(n+1)-A000045(n)` -/
def P5473321356856520764.Spec : Prop :=
  ∀ n, P5473321356856520764.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5473321356856520764.correct : P5473321356856520764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P5473321356856520764.a, A295851.P15027967394644258020.a] [A000045, A000045.P11838749114346432762.a, A295733, A295733.P3338413264248857186.a]

end A295851

/-! ## A295851.P16127973341150444944

`A295727(n+1)+A295737(n+1)-A000045(n)`
-/

namespace A295851.P16127973341150444944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 (n + 1) + (A295737 (n + 1) - A000045 n)

end

end A295851.P16127973341150444944

namespace A295851

/-- `A295727(n+1)+A295737(n+1)-A000045(n)` -/
def P16127973341150444944.Spec : Prop :=
  ∀ n, P16127973341150444944.a n = A295851 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16127973341150444944.correct : P16127973341150444944.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295851] [A295851.P16127973341150444944.a, A295851.P15027967394644258020.a] [A000045, A000045.P11838749114346432762.a, A295727, A295727.P3336808629913119030.a, A295737, A295737.P8369836296426354131.a]

end A295851

/-! ## A295851.P16977766181466134105

`A295718(n+1)+A295736(n+1)-A295718(n)`
-/

namespace A295851.P16977766181466134105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295718 (n + 1) + (A295736 (n + 1) - A295718 n)

end

end A295851.P16977766181466134105

namespace A295851

/-- `A295718(n+1)+A295736(n+1)-A295718(n)` -/
def P16977766181466134105.Spec : Prop :=
  ∀ n, P16977766181466134105.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16977766181466134105.correct : P16977766181466134105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P16977766181466134105.a, A295851.P15027967394644258020.a] [A295718, A295718.P8205418940995138743.a, A295736, A295736.P6165838987960836245.a]

end A295851

/-! ## A295851.P14127756839522143160

`A295730(n+1)+A295737(n+1)-A295729(n)`
-/

namespace A295851.P14127756839522143160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A295737 (n + 1) - A295729 n)

end

end A295851.P14127756839522143160

namespace A295851

/-- `A295730(n+1)+A295737(n+1)-A295729(n)` -/
def P14127756839522143160.Spec : Prop :=
  ∀ n, P14127756839522143160.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14127756839522143160.correct : P14127756839522143160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P14127756839522143160.a, A295851.P15027967394644258020.a] [A295729, A295729.P6866657277444082549.a, A295730, A295730.P16489745520247904694.a, A295737, A295737.P8369836296426354131.a]

end A295851

/-! ## A295851.P12171254599490501888

`2*A295726(n)-A295735(n)`
-/

namespace A295851.P12171254599490501888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295726 n - A295735 n

end

end A295851.P12171254599490501888

namespace A295851

/-- `2*A295726(n)-A295735(n)` -/
def P12171254599490501888.Spec : Prop :=
  ∀ n, P12171254599490501888.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12171254599490501888.correct : P12171254599490501888.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P12171254599490501888.a, A295851.P15027967394644258020.a] [A295726, A295726.P14168090925821926102.a, A295735, A295735.P14099339525112978363.a]

end A295851

/-! ## A295851.P1525656639121512162

`A295735(n+1)-Δ[A028892(n+1)]`
-/

namespace A295851.P1525656639121512162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) - (f1 (n + 1) - f1 n)

end

end A295851.P1525656639121512162

namespace A295851

/-- `A295735(n+1)-Δ[A028892(n+1)]` -/
def P1525656639121512162.Spec : Prop :=
  ∀ n, P1525656639121512162.a n = A295851 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1525656639121512162.correct : P1525656639121512162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295851] [A295851.P1525656639121512162.f1, A295851.P1525656639121512162.a, A295851.P15027967394644258020.a] [A028892, A028892.P5173531447932648388.a, A295735, A295735.P14099339525112978363.a]

end A295851

/-! ## A295851.P7300102116043100600

`A295735(n)+A005672(n+1)-A295725(n)`
-/

namespace A295851.P7300102116043100600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A005672 (n + 1) - A295725 n

end

end A295851.P7300102116043100600

namespace A295851

/-- `A295735(n)+A005672(n+1)-A295725(n)` -/
def P7300102116043100600.Spec : Prop :=
  ∀ n, P7300102116043100600.a n = A295851 n

end A295851

/-!
# A295852: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -1, a(1) = -1, a(2) = 2, a(3) = 1.

The programs for A295852, the canonical program `A295852.P3131694768448593333` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295852 has offset 0).

The definition of A295852 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295852.P3131694768448593333`, by `A295852.P3131694768448593333.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295852.P13916140484938761579

`ogf((-1+6x^2)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295852.P13916140484938761579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 0, 6] [1, -1, -3, 2, 2] n

end

end A295852.P13916140484938761579

namespace A295852

/-- `ogf((-1+6x^2)/(1-x-3x^2+2x^3+2x^4))` -/
def P13916140484938761579.Spec : Prop :=
  ∀ n, P13916140484938761579.a n = A295852 n

/-- Found by the tactic `generating_function`. -/
theorem P13916140484938761579.correct : P13916140484938761579.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295852, Nat.add_sub_cancel, A295852.P13916140484938761579.a, A295852.P3131694768448593333.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295852

/-! ## A295852.P3131694768448593333

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-1, a(1)=-1, a(2)=2, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295852

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P3131694768448593333.Spec : Prop :=
  ∀ n, P3131694768448593333.a n = A295852 n

theorem P3131694768448593333.correct : P3131694768448593333.Spec := by
  intro n
  simp only [A295852]

end A295852

/-! ## A295852.P15286923515884952761

`A295861(n)+A077957(n)`
-/

namespace A295852.P15286923515884952761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295861 n + A077957 n

end

end A295852.P15286923515884952761

namespace A295852

/-- `A295861(n)+A077957(n)` -/
def P15286923515884952761.Spec : Prop :=
  ∀ n, P15286923515884952761.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15286923515884952761.correct : P15286923515884952761.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P15286923515884952761.a, A295852.P3131694768448593333.a] [A077957, A077957.P5207507075211113912.a, A295861, A295861.P7273878213640617369.a]

end A295852

/-! ## A295852.P17033200943580935465

`A295861(n)+abs(A077966(n))`
-/

namespace A295852.P17033200943580935465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295861 n + |A077966 n|

end

end A295852.P17033200943580935465

namespace A295852

/-- `A295861(n)+abs(A077966(n))` -/
def P17033200943580935465.Spec : Prop :=
  ∀ n, P17033200943580935465.a n = A295852 n

end A295852

/-! ## A295852.P11953615585040185149

`A295861(n)+Δ[A060546(n)]`
-/

namespace A295852.P11953615585040185149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295861 n + (f1 (n + 1) - f1 n)

end

end A295852.P11953615585040185149

namespace A295852

/-- `A295861(n)+Δ[A060546(n)]` -/
def P11953615585040185149.Spec : Prop :=
  ∀ n, P11953615585040185149.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11953615585040185149.correct : P11953615585040185149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P11953615585040185149.f1, A295852.P11953615585040185149.a, A295852.P3131694768448593333.a] [A060546, A060546.P1654444225821562750.a, A295861, A295861.P7273878213640617369.a, A016116, A016116.P661627231399665482.a]

end A295852

/-! ## A295852.P15685316535995035795

`A295732(n+1)-A295725(n)`
-/

namespace A295852.P15685316535995035795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 (n + 1) - A295725 n

end

end A295852.P15685316535995035795

namespace A295852

/-- `A295732(n+1)-A295725(n)` -/
def P15685316535995035795.Spec : Prop :=
  ∀ n, P15685316535995035795.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15685316535995035795.correct : P15685316535995035795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P15685316535995035795.a, A295852.P3131694768448593333.a] [A295725, A295725.P15870256712798276768.a, A295732, A295732.P11054702197522957929.a]

end A295852

/-! ## A295852.P4924320609253428467

`A152163(n)+2*A295729(n)`
-/

namespace A295852.P4924320609253428467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + 2 * A295729 n

end

end A295852.P4924320609253428467

namespace A295852

/-- `A152163(n)+2*A295729(n)` -/
def P4924320609253428467.Spec : Prop :=
  ∀ n, P4924320609253428467.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4924320609253428467.correct : P4924320609253428467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P4924320609253428467.a, A295852.P3131694768448593333.a] [A152163, A152163.P15912959983015136417.a, A295729, A295729.P6866657277444082549.a]

end A295852

/-! ## A295852.P9301468471476554876

`A028892(n+5)-A000032(n)`
-/

namespace A295852.P9301468471476554876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 5) - A000032 n

end

end A295852.P9301468471476554876

namespace A295852

/-- `A028892(n+5)-A000032(n)` -/
def P9301468471476554876.Spec : Prop :=
  ∀ n, P9301468471476554876.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9301468471476554876.correct : P9301468471476554876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P9301468471476554876.a, A295852.P3131694768448593333.a] [A000032, A000032.P8352177345629330861.a, A028892, A028892.P5173531447932648388.a]

end A295852

/-! ## A295852.P902164973227209633

`A295733(n+1)+A005672(n+1)`
-/

namespace A295852.P902164973227209633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + A005672 (n + 1)

end

end A295852.P902164973227209633

namespace A295852

/-- `A295733(n+1)+A005672(n+1)` -/
def P902164973227209633.Spec : Prop :=
  ∀ n, P902164973227209633.a n = A295852 n

end A295852

/-! ## A295852.P8942299886749636775

`A295735(n+1)+A295725(n+1)`
-/

namespace A295852.P8942299886749636775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) + A295725 (n + 1)

end

end A295852.P8942299886749636775

namespace A295852

/-- `A295735(n+1)+A295725(n+1)` -/
def P8942299886749636775.Spec : Prop :=
  ∀ n, P8942299886749636775.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8942299886749636775.correct : P8942299886749636775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P8942299886749636775.a, A295852.P3131694768448593333.a] [A295725, A295725.P15870256712798276768.a, A295735, A295735.P14099339525112978363.a]

end A295852

/-! ## A295852.P3672137629878299621

`A295736(n+1)+A295727(n+1)`
-/

namespace A295852.P3672137629878299621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295736 (n + 1) + A295727 (n + 1)

end

end A295852.P3672137629878299621

namespace A295852

/-- `A295736(n+1)+A295727(n+1)` -/
def P3672137629878299621.Spec : Prop :=
  ∀ n, P3672137629878299621.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3672137629878299621.correct : P3672137629878299621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P3672137629878299621.a, A295852.P3131694768448593333.a] [A295727, A295727.P3336808629913119030.a, A295736, A295736.P6165838987960836245.a]

end A295852

/-! ## A295852.P8909147762446725301

`A295723(n+2)-A295718(n+1)`
-/

namespace A295852.P8909147762446725301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 (n + 2) - A295718 (n + 1)

end

end A295852.P8909147762446725301

namespace A295852

/-- `A295723(n+2)-A295718(n+1)` -/
def P8909147762446725301.Spec : Prop :=
  ∀ n, P8909147762446725301.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8909147762446725301.correct : P8909147762446725301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P8909147762446725301.a, A295852.P3131694768448593333.a] [A295718, A295718.P8205418940995138743.a, A295723, A295723.P13283734477630448909.a]

end A295852

/-! ## A295852.P11018850444371164758

`A295737(n+1)+2*A005672(n)`
-/

namespace A295852.P11018850444371164758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295737 (n + 1) + 2 * A005672 n

end

end A295852.P11018850444371164758

namespace A295852

/-- `A295737(n+1)+2*A005672(n)` -/
def P11018850444371164758.Spec : Prop :=
  ∀ n, P11018850444371164758.a n = A295852 n

end A295852

/-! ## A295852.P5909567049349028801

`A295729(n)+A295726(n)-A005672(n)`
-/

namespace A295852.P5909567049349028801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A295726 n - A005672 n

end

end A295852.P5909567049349028801

namespace A295852

/-- `A295729(n)+A295726(n)-A005672(n)` -/
def P5909567049349028801.Spec : Prop :=
  ∀ n, P5909567049349028801.a n = A295852 n

end A295852

/-! ## A295852.P14198943761133196980

`A295735(n)+A295729(n)-A295725(n)`
-/

namespace A295852.P14198943761133196980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A295729 n - A295725 n

end

end A295852.P14198943761133196980

namespace A295852

/-- `A295735(n)+A295729(n)-A295725(n)` -/
def P14198943761133196980.Spec : Prop :=
  ∀ n, P14198943761133196980.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14198943761133196980.correct : P14198943761133196980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P14198943761133196980.a, A295852.P3131694768448593333.a] [A295725, A295725.P15870256712798276768.a, A295729, A295729.P6866657277444082549.a, A295735, A295735.P14099339525112978363.a]

end A295852

/-! ## A295852.P4743269661441045784

`A295730(n+1)+A295737(n+1)-A005672(n+1)`
-/

namespace A295852.P4743269661441045784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A295737 (n + 1) - A005672 (n + 1))

end

end A295852.P4743269661441045784

namespace A295852

/-- `A295730(n+1)+A295737(n+1)-A005672(n+1)` -/
def P4743269661441045784.Spec : Prop :=
  ∀ n, P4743269661441045784.a n = A295852 n

end A295852

/-! ## A295852.P12508413736988073658

`A295726(n+1)+A295737(n+1)-A295728(n+1)`
-/

namespace A295852.P12508413736988073658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295726 (n + 1) + (A295737 (n + 1) - A295728 (n + 1))

end

end A295852.P12508413736988073658

namespace A295852

/-- `A295726(n+1)+A295737(n+1)-A295728(n+1)` -/
def P12508413736988073658.Spec : Prop :=
  ∀ n, P12508413736988073658.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12508413736988073658.correct : P12508413736988073658.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P12508413736988073658.a, A295852.P3131694768448593333.a] [A295726, A295726.P14168090925821926102.a, A295728, A295728.P2238248468902708364.a, A295737, A295737.P8369836296426354131.a]

end A295852

/-! ## A295852.P3587827807843716210

`A295722(n)-2*A005672(n)`
-/

namespace A295852.P3587827807843716210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295722 n - 2 * A005672 n

end

end A295852.P3587827807843716210

namespace A295852

/-- `A295722(n)-2*A005672(n)` -/
def P3587827807843716210.Spec : Prop :=
  ∀ n, P3587827807843716210.a n = A295852 n

end A295852

/-! ## A295852.P9218052511649991171

`(A295853(n)+A295851(n))/2`
-/

namespace A295852.P9218052511649991171
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295853 n + A295851 n : ℚ) / 2

end

end A295852.P9218052511649991171

namespace A295852

/-- `(A295853(n)+A295851(n))/2` -/
def P9218052511649991171.Spec : Prop :=
  ∀ n, P9218052511649991171.a n = (A295852 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9218052511649991171.correct : P9218052511649991171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P9218052511649991171.a, A295852.P3131694768448593333.a] [A295851, A295851.P15027967394644258020.a, A295853, A295853.P14331219239172909358.a]

end A295852

/-! ## A295852.P11896481235687257992

`A295729(n)+A295722(n)-A295735(n+1)`
-/

namespace A295852.P11896481235687257992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A295722 n - A295735 (n + 1)

end

end A295852.P11896481235687257992

namespace A295852

/-- `A295729(n)+A295722(n)-A295735(n+1)` -/
def P11896481235687257992.Spec : Prop :=
  ∀ n, P11896481235687257992.a n = A295852 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11896481235687257992.correct : P11896481235687257992.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295852] [A295852.P11896481235687257992.a, A295852.P3131694768448593333.a] [A295722, A295722.P4852131437209648384.a, A295729, A295729.P6866657277444082549.a, A295735, A295735.P14099339525112978363.a]

end A295852

/-!
# A295853: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -2, a(1) = -1, a(2) = 2, a(3) = 1.

The programs for A295853, the canonical program `A295853.P14331219239172909358` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295853 has offset 0).

The definition of A295853 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295853.P14331219239172909358`, by `A295853.P14331219239172909358.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295853.P15802219944665014624

`ogf((-2+x+9x^2-2x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295853.P15802219944665014624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-2, 1, 9, -2] [1, -1, -3, 2, 2] n

end

end A295853.P15802219944665014624

namespace A295853

/-- `ogf((-2+x+9x^2-2x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P15802219944665014624.Spec : Prop :=
  ∀ n, P15802219944665014624.a n = A295853 n

/-- Found by the tactic `generating_function`. -/
theorem P15802219944665014624.correct : P15802219944665014624.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295853, Nat.add_sub_cancel, A295853.P15802219944665014624.a, A295853.P14331219239172909358.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295853

/-! ## A295853.P14331219239172909358

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-2, a(1)=-1, a(2)=2, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295853

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P14331219239172909358.Spec : Prop :=
  ∀ n, P14331219239172909358.a n = A295853 n

theorem P14331219239172909358.correct : P14331219239172909358.Spec := by
  intro n
  simp only [A295853]

end A295853

/-! ## A295853.P3399016251487204398

`A295856(n)+∑[A295860(n)]`
-/

namespace A295853.P3399016251487204398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295860 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295856 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295853.P3399016251487204398

namespace A295853

/-- `A295856(n)+∑[A295860(n)]` -/
def P3399016251487204398.Spec : Prop :=
  ∀ n, P3399016251487204398.a n = A295853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3399016251487204398.correct : P3399016251487204398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295853] [A295853.P3399016251487204398.f1, A295853.P3399016251487204398.a, A295853.P14331219239172909358.a] [A295856, A295856.P16363189496221070720.a, A295860, A295860.P3988941888924118526.a]

end A295853

/-! ## A295853.P9072135909710065676

`A295733(n+1)+A295729(n)`
-/

namespace A295853.P9072135909710065676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + A295729 n

end

end A295853.P9072135909710065676

namespace A295853

/-- `A295733(n+1)+A295729(n)` -/
def P9072135909710065676.Spec : Prop :=
  ∀ n, P9072135909710065676.a n = A295853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9072135909710065676.correct : P9072135909710065676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295853] [A295853.P9072135909710065676.a, A295853.P14331219239172909358.a] [A295729, A295729.P6866657277444082549.a, A295733, A295733.P3338413264248857186.a]

end A295853

/-! ## A295853.P16789173005033167418

`A295736(n+1)+A005672(n+2)`
-/

namespace A295853.P16789173005033167418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295736 (n + 1) + A005672 (n + 2)

end

end A295853.P16789173005033167418

namespace A295853

/-- `A295736(n+1)+A005672(n+2)` -/
def P16789173005033167418.Spec : Prop :=
  ∀ n, P16789173005033167418.a n = A295853 n

end A295853

/-! ## A295853.P7537311384124612706

`A295731(n)+A295856(n)-A212804(n)`
-/

namespace A295853.P7537311384124612706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 n + (A295856 n - A212804 n)

end

end A295853.P7537311384124612706

namespace A295853

/-- `A295731(n)+A295856(n)-A212804(n)` -/
def P7537311384124612706.Spec : Prop :=
  ∀ n, P7537311384124612706.a n = A295853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7537311384124612706.correct : P7537311384124612706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295853] [A295853.P7537311384124612706.a, A295853.P14331219239172909358.a] [A212804, A212804.P11720252403142705008.a, A295731, A295731.P5536216358514769439.a, A295856, A295856.P16363189496221070720.a]

end A295853

/-! ## A295853.P3602756606632734061

`A295729(n)+A295731(n)-A295725(n)`
-/

namespace A295853.P3602756606632734061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + (A295731 n - A295725 n)

end

end A295853.P3602756606632734061

namespace A295853

/-- `A295729(n)+A295731(n)-A295725(n)` -/
def P3602756606632734061.Spec : Prop :=
  ∀ n, P3602756606632734061.a n = A295853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3602756606632734061.correct : P3602756606632734061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295853] [A295853.P3602756606632734061.a, A295853.P14331219239172909358.a] [A295725, A295725.P15870256712798276768.a, A295729, A295729.P6866657277444082549.a, A295731, A295731.P5536216358514769439.a]

end A295853

/-! ## A295853.P753053276398794681

`A295859(n)+A295859(n)-A295860(n)`
-/

namespace A295853.P753053276398794681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295859 n + (A295859 n - A295860 n)

end

end A295853.P753053276398794681

namespace A295853

/-- `A295859(n)+A295859(n)-A295860(n)` -/
def P753053276398794681.Spec : Prop :=
  ∀ n, P753053276398794681.a n = A295853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P753053276398794681.correct : P753053276398794681.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295853] [A295853.P753053276398794681.a, A295853.P14331219239172909358.a] [A295859, A295859.P6355076545925341904.a, A295860, A295860.P3988941888924118526.a]

end A295853

/-! ## A295853.P16970266015709660045

`A295737(n+1)+A295730(n)+A005672(n)`
-/

namespace A295853.P16970266015709660045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295737 (n + 1) + (A295730 n + A005672 n)

end

end A295853.P16970266015709660045

namespace A295853

/-- `A295737(n+1)+A295730(n)+A005672(n)` -/
def P16970266015709660045.Spec : Prop :=
  ∀ n, P16970266015709660045.a n = A295853 n

end A295853

/-! ## A295853.P8973928428017125960

`A295728(n+1)+A295737(n+1)-A000045(n)`
-/

namespace A295853.P8973928428017125960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 (n + 1) + (A295737 (n + 1) - A000045 n)

end

end A295853.P8973928428017125960

namespace A295853

/-- `A295728(n+1)+A295737(n+1)-A000045(n)` -/
def P8973928428017125960.Spec : Prop :=
  ∀ n, P8973928428017125960.a n = A295853 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8973928428017125960.correct : P8973928428017125960.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295853] [A295853.P8973928428017125960.a, A295853.P14331219239172909358.a] [A000045, A000045.P11838749114346432762.a, A295728, A295728.P2238248468902708364.a, A295737, A295737.P8369836296426354131.a]

end A295853

/-! ## A295853.P6840521981293103387

`A295724(n+1)+A295737(n+1)-A000045(n+1)`
-/

namespace A295853.P6840521981293103387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (n + 1) + (A295737 (n + 1) - A000045 (n + 1))

end

end A295853.P6840521981293103387

namespace A295853

/-- `A295724(n+1)+A295737(n+1)-A000045(n+1)` -/
def P6840521981293103387.Spec : Prop :=
  ∀ n, P6840521981293103387.a n = A295853 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6840521981293103387.correct : P6840521981293103387.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295853] [A295853.P6840521981293103387.a, A295853.P14331219239172909358.a] [A000045, A000045.P11838749114346432762.a, A295724, A295724.P6874627718881574676.a, A295737, A295737.P8369836296426354131.a]

end A295853

/-! ## A295853.P18033105018032203802

`A295735(n+1)+A295737(n+1)-A005672(n+1)`
-/

namespace A295853.P18033105018032203802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) + (A295737 (n + 1) - A005672 (n + 1))

end

end A295853.P18033105018032203802

namespace A295853

/-- `A295735(n+1)+A295737(n+1)-A005672(n+1)` -/
def P18033105018032203802.Spec : Prop :=
  ∀ n, P18033105018032203802.a n = A295853 n

end A295853

/-! ## A295853.P13832701855078628439

`A295731(n+1)+A295737(n+1)-A295730(n+1)`
-/

namespace A295853.P13832701855078628439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 (n + 1) + (A295737 (n + 1) - A295730 (n + 1))

end

end A295853.P13832701855078628439

namespace A295853

/-- `A295731(n+1)+A295737(n+1)-A295730(n+1)` -/
def P13832701855078628439.Spec : Prop :=
  ∀ n, P13832701855078628439.a n = A295853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13832701855078628439.correct : P13832701855078628439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295853] [A295853.P13832701855078628439.a, A295853.P14331219239172909358.a] [A295730, A295730.P16489745520247904694.a, A295731, A295731.P5536216358514769439.a, A295737, A295737.P8369836296426354131.a]

end A295853

/-! ## A295853.P13082123932918752479

`2*A295859(n)-A295860(n)`
-/

namespace A295853.P13082123932918752479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295859 n - A295860 n

end

end A295853.P13082123932918752479

namespace A295853

/-- `2*A295859(n)-A295860(n)` -/
def P13082123932918752479.Spec : Prop :=
  ∀ n, P13082123932918752479.a n = A295853 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13082123932918752479.correct : P13082123932918752479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295853] [A295853.P13082123932918752479.a, A295853.P14331219239172909358.a] [A295859, A295859.P6355076545925341904.a, A295860, A295860.P3988941888924118526.a]

end A295853

/-!
# A295854: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -2, a(1) = -2, a(2) = 2, a(3) = 1.

The programs for A295854, the canonical program `A295854.P13142592100955173430` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295854 has offset 0).

The definition of A295854 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295854.P13142592100955173430`, by `A295854.P13142592100955173430.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295854.P6210770813151344145

`ogf((-2+10x^2+x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295854.P6210770813151344145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-2, 0, 10, 1] [1, -1, -3, 2, 2] n

end

end A295854.P6210770813151344145

namespace A295854

/-- `ogf((-2+10x^2+x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P6210770813151344145.Spec : Prop :=
  ∀ n, P6210770813151344145.a n = A295854 n

/-- Found by the tactic `generating_function`. -/
theorem P6210770813151344145.correct : P6210770813151344145.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295854, Nat.add_sub_cancel, A295854.P6210770813151344145.a, A295854.P13142592100955173430.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295854

/-! ## A295854.P13142592100955173430

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-2, a(1)=-2, a(2)=2, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295854

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P13142592100955173430.Spec : Prop :=
  ∀ n, P13142592100955173430.a n = A295854 n

theorem P13142592100955173430.correct : P13142592100955173430.Spec := by
  intro n
  simp only [A295854]

end A295854

/-! ## A295854.P4591184819856304257

`2*A295852(n)-A295850(n)`
-/

namespace A295854.P4591184819856304257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295852 n - A295850 n

end

end A295854.P4591184819856304257

namespace A295854

/-- `2*A295852(n)-A295850(n)` -/
def P4591184819856304257.Spec : Prop :=
  ∀ n, P4591184819856304257.a n = A295854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4591184819856304257.correct : P4591184819856304257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295854] [A295854.P4591184819856304257.a, A295854.P13142592100955173430.a] [A295850, A295850.P6142610044031938681.a, A295852, A295852.P3131694768448593333.a]

end A295854

/-! ## A295854.P18389592907558682363

`A295853(n)+A295857(n)-A295723(n)`
-/

namespace A295854.P18389592907558682363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295853 n + (A295857 n - A295723 n)

end

end A295854.P18389592907558682363

namespace A295854

/-- `A295853(n)+A295857(n)-A295723(n)` -/
def P18389592907558682363.Spec : Prop :=
  ∀ n, P18389592907558682363.a n = A295854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18389592907558682363.correct : P18389592907558682363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295854] [A295854.P18389592907558682363.a, A295854.P13142592100955173430.a] [A295723, A295723.P13283734477630448909.a, A295853, A295853.P14331219239172909358.a, A295857, A295857.P1054551064563261168.a]

end A295854

/-! ## A295854.P8511011067621902988

`A295851(n)+A295853(n)-A295850(n)`
-/

namespace A295854.P8511011067621902988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295851 n + (A295853 n - A295850 n)

end

end A295854.P8511011067621902988

namespace A295854

/-- `A295851(n)+A295853(n)-A295850(n)` -/
def P8511011067621902988.Spec : Prop :=
  ∀ n, P8511011067621902988.a n = A295854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8511011067621902988.correct : P8511011067621902988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295854] [A295854.P8511011067621902988.a, A295854.P13142592100955173430.a] [A295850, A295850.P6142610044031938681.a, A295851, A295851.P15027967394644258020.a, A295853, A295853.P14331219239172909358.a]

end A295854

/-! ## A295854.P14906032450702049645

`A295853(n)+A295858(n)-A295860(n)`
-/

namespace A295854.P14906032450702049645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295853 n + (A295858 n - A295860 n)

end

end A295854.P14906032450702049645

namespace A295854

/-- `A295853(n)+A295858(n)-A295860(n)` -/
def P14906032450702049645.Spec : Prop :=
  ∀ n, P14906032450702049645.a n = A295854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14906032450702049645.correct : P14906032450702049645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295854] [A295854.P14906032450702049645.a, A295854.P13142592100955173430.a] [A295853, A295853.P14331219239172909358.a, A295858, A295858.P17207784706792691384.a, A295860, A295860.P3988941888924118526.a]

end A295854

/-! ## A295854.P5288042572281872663

`A295853(n)+A295861(n)-A295858(n)`
-/

namespace A295854.P5288042572281872663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295853 n + (A295861 n - A295858 n)

end

end A295854.P5288042572281872663

namespace A295854

/-- `A295853(n)+A295861(n)-A295858(n)` -/
def P5288042572281872663.Spec : Prop :=
  ∀ n, P5288042572281872663.a n = A295854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5288042572281872663.correct : P5288042572281872663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295854] [A295854.P5288042572281872663.a, A295854.P13142592100955173430.a] [A295853, A295853.P14331219239172909358.a, A295858, A295858.P17207784706792691384.a, A295861, A295861.P7273878213640617369.a]

end A295854

/-! ## A295854.P14844087230236900569

`A295737(n+1)+A295731(n)+A005672(n)`
-/

namespace A295854.P14844087230236900569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295737 (n + 1) + (A295731 n + A005672 n)

end

end A295854.P14844087230236900569

namespace A295854

/-- `A295737(n+1)+A295731(n)+A005672(n)` -/
def P14844087230236900569.Spec : Prop :=
  ∀ n, P14844087230236900569.a n = A295854 n

end A295854

/-! ## A295854.P11633928632086741166

`A295737(n+1)+A295735(n)+A295730(n)`
-/

namespace A295854.P11633928632086741166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295737 (n + 1) + (A295735 n + A295730 n)

end

end A295854.P11633928632086741166

namespace A295854

/-- `A295737(n+1)+A295735(n)+A295730(n)` -/
def P11633928632086741166.Spec : Prop :=
  ∀ n, P11633928632086741166.a n = A295854 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11633928632086741166.correct : P11633928632086741166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295854] [A295854.P11633928632086741166.a, A295854.P13142592100955173430.a] [A295730, A295730.P16489745520247904694.a, A295735, A295735.P14099339525112978363.a, A295737, A295737.P8369836296426354131.a]

end A295854

/-! ## A295854.P62551033256902016

`A295730(n+1)+A295736(n+1)+A005672(n)`
-/

namespace A295854.P62551033256902016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A295736 (n + 1) + A005672 n)

end

end A295854.P62551033256902016

namespace A295854

/-- `A295730(n+1)+A295736(n+1)+A005672(n)` -/
def P62551033256902016.Spec : Prop :=
  ∀ n, P62551033256902016.a n = A295854 n

end A295854

/-! ## A295854.P12548397497008254213

`A295733(n+1)+A295733(n+1)+A005672(n)`
-/

namespace A295854.P12548397497008254213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + (A295733 (n + 1) + A005672 n)

end

end A295854.P12548397497008254213

namespace A295854

/-- `A295733(n+1)+A295733(n+1)+A005672(n)` -/
def P12548397497008254213.Spec : Prop :=
  ∀ n, P12548397497008254213.a n = A295854 n

end A295854

/-! ## A295854.P10466072250770642480

`A005672(n+1)+A295737(n+1)+A295732(n)`
-/

namespace A295854.P10466072250770642480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295737 (n + 1) + A295732 n)

end

end A295854.P10466072250770642480

namespace A295854

/-- `A005672(n+1)+A295737(n+1)+A295732(n)` -/
def P10466072250770642480.Spec : Prop :=
  ∀ n, P10466072250770642480.a n = A295854 n

end A295854

/-!
# A295855: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 1, a(1) = -2, a(2) = 2, a(3) = 1.

The programs for A295855, the canonical program `A295855.P17380542629378723310` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295855 has offset 0).

The definition of A295855 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295855.P17380542629378723310`, by `A295855.P17380542629378723310.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295855.P14914339263340674040

`ogf((1-3x+x^2+7x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295855.P14914339263340674040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 1, 7] [1, -1, -3, 2, 2] n

end

end A295855.P14914339263340674040

namespace A295855

/-- `ogf((1-3x+x^2+7x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P14914339263340674040.Spec : Prop :=
  ∀ n, P14914339263340674040.a n = A295855 n

/-- Found by the tactic `generating_function`. -/
theorem P14914339263340674040.correct : P14914339263340674040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295855, Nat.add_sub_cancel, A295855.P14914339263340674040.a, A295855.P17380542629378723310.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295855

/-! ## A295855.P17380542629378723310

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=-2, a(2)=2, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295855

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P17380542629378723310.Spec : Prop :=
  ∀ n, P17380542629378723310.a n = A295855 n

theorem P17380542629378723310.correct : P17380542629378723310.Spec := by
  intro n
  simp only [A295855]

end A295855

/-! ## A295855.P13578261044614144150

`2*A295726(n)-A295730(n)`
-/

namespace A295855.P13578261044614144150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295726 n - A295730 n

end

end A295855.P13578261044614144150

namespace A295855

/-- `2*A295726(n)-A295730(n)` -/
def P13578261044614144150.Spec : Prop :=
  ∀ n, P13578261044614144150.a n = A295855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13578261044614144150.correct : P13578261044614144150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295855] [A295855.P13578261044614144150.a, A295855.P17380542629378723310.a] [A295726, A295726.P14168090925821926102.a, A295730, A295730.P16489745520247904694.a]

end A295855

/-! ## A295855.P7552635209322036418

`A152163(n)+A295729(n)+A295728(n)`
-/

namespace A295855.P7552635209322036418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + (A295729 n + A295728 n)

end

end A295855.P7552635209322036418

namespace A295855

/-- `A152163(n)+A295729(n)+A295728(n)` -/
def P7552635209322036418.Spec : Prop :=
  ∀ n, P7552635209322036418.a n = A295855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7552635209322036418.correct : P7552635209322036418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295855] [A295855.P7552635209322036418.a, A295855.P17380542629378723310.a] [A152163, A152163.P15912959983015136417.a, A295728, A295728.P2238248468902708364.a, A295729, A295729.P6866657277444082549.a]

end A295855

/-! ## A295855.P10005177018700505131

`A152163(n)+A295850(n)+A295735(n)`
-/

namespace A295855.P10005177018700505131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n + (A295850 n + A295735 n)

end

end A295855.P10005177018700505131

namespace A295855

/-- `A152163(n)+A295850(n)+A295735(n)` -/
def P10005177018700505131.Spec : Prop :=
  ∀ n, P10005177018700505131.a n = A295855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10005177018700505131.correct : P10005177018700505131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295855] [A295855.P10005177018700505131.a, A295855.P17380542629378723310.a] [A152163, A152163.P15912959983015136417.a, A295735, A295735.P14099339525112978363.a, A295850, A295850.P6142610044031938681.a]

end A295855

/-! ## A295855.P10943125493591695660

`A118658(n)+A295851(n)-A016116(n)`
-/

namespace A295855.P10943125493591695660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 n + (A295851 n - A016116 n)

end

end A295855.P10943125493591695660

namespace A295855

/-- `A118658(n)+A295851(n)-A016116(n)` -/
def P10943125493591695660.Spec : Prop :=
  ∀ n, P10943125493591695660.a n = A295855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10943125493591695660.correct : P10943125493591695660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295855] [A295855.P10943125493591695660.a, A295855.P17380542629378723310.a] [A016116, A016116.P661627231399665482.a, A118658, A118658.P8652943087803871292.a, A295851, A295851.P15027967394644258020.a]

end A295855

/-! ## A295855.P2391998892925810033

`A295726(n)+A295728(n)-A005672(n)`
-/

namespace A295855.P2391998892925810033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295726 n + (A295728 n - A005672 n)

end

end A295855.P2391998892925810033

namespace A295855

/-- `A295726(n)+A295728(n)-A005672(n)` -/
def P2391998892925810033.Spec : Prop :=
  ∀ n, P2391998892925810033.a n = A295855 n

end A295855

/-! ## A295855.P13536994102072500462

`A295728(n)+A295735(n)-A295725(n)`
-/

namespace A295855.P13536994102072500462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n + (A295735 n - A295725 n)

end

end A295855.P13536994102072500462

namespace A295855

/-- `A295728(n)+A295735(n)-A295725(n)` -/
def P13536994102072500462.Spec : Prop :=
  ∀ n, P13536994102072500462.a n = A295855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13536994102072500462.correct : P13536994102072500462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295855] [A295855.P13536994102072500462.a, A295855.P17380542629378723310.a] [A295725, A295725.P15870256712798276768.a, A295728, A295728.P2238248468902708364.a, A295735, A295735.P14099339525112978363.a]

end A295855

/-! ## A295855.P14185814520309953892

`A295735(n)+A295856(n)-A295727(n)`
-/

namespace A295855.P14185814520309953892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + (A295856 n - A295727 n)

end

end A295855.P14185814520309953892

namespace A295855

/-- `A295735(n)+A295856(n)-A295727(n)` -/
def P14185814520309953892.Spec : Prop :=
  ∀ n, P14185814520309953892.a n = A295855 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14185814520309953892.correct : P14185814520309953892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295855] [A295855.P14185814520309953892.a, A295855.P17380542629378723310.a] [A295727, A295727.P3336808629913119030.a, A295735, A295735.P14099339525112978363.a, A295856, A295856.P16363189496221070720.a]

end A295855

/-!
# A295856: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = 0, a(2) = 3, a(3) = 1.

The programs for A295856, the canonical program `A295856.P16363189496221070720` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295856 has offset 0).

The definition of A295856 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295856.P16363189496221070720`, by `A295856.P16363189496221070720.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295856.P14211122791292500180

`ogf((3x^2-2x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295856.P14211122791292500180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, -2] [1, -1, -3, 2, 2] n

end

end A295856.P14211122791292500180

namespace A295856

/-- `ogf((3x^2-2x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P14211122791292500180.Spec : Prop :=
  ∀ n, P14211122791292500180.a n = A295856 n

/-- Found by the tactic `generating_function`. -/
theorem P14211122791292500180.correct : P14211122791292500180.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295856, Nat.add_sub_cancel, A295856.P14211122791292500180.a, A295856.P16363189496221070720.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295856

/-! ## A295856.P16363189496221070720

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295856

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P16363189496221070720.Spec : Prop :=
  ∀ n, P16363189496221070720.a n = A295856 n

theorem P16363189496221070720.correct : P16363189496221070720.Spec := by
  intro n
  simp only [A295856]

end A295856

/-! ## A295856.P2887721505399034943

`A295729(n)+A077957(n)`
-/

namespace A295856.P2887721505399034943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A077957 n

end

end A295856.P2887721505399034943

namespace A295856

/-- `A295729(n)+A077957(n)` -/
def P2887721505399034943.Spec : Prop :=
  ∀ n, P2887721505399034943.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2887721505399034943.correct : P2887721505399034943.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P2887721505399034943.a, A295856.P16363189496221070720.a] [A077957, A077957.P5207507075211113912.a, A295729, A295729.P6866657277444082549.a]

end A295856

/-! ## A295856.P13660510054185599132

`A000285(n)-A143095(n)`
-/

namespace A295856.P13660510054185599132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n - A143095 n

end

end A295856.P13660510054185599132

namespace A295856

/-- `A000285(n)-A143095(n)` -/
def P13660510054185599132.Spec : Prop :=
  ∀ n, P13660510054185599132.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13660510054185599132.correct : P13660510054185599132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P13660510054185599132.a, A295856.P16363189496221070720.a] [A000285, A000285.P4375140302630972773.a, A143095, A143095.P12742843081317708221.a]

end A295856

/-! ## A295856.P471102246813768214

`A295857(n)-A295734(n)`
-/

namespace A295856.P471102246813768214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 n - A295734 n

end

end A295856.P471102246813768214

namespace A295856

/-- `A295857(n)-A295734(n)` -/
def P471102246813768214.Spec : Prop :=
  ∀ n, P471102246813768214.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P471102246813768214.correct : P471102246813768214.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P471102246813768214.a, A295856.P16363189496221070720.a] [A295734, A295734.P3626441159553712081.a, A295857, A295857.P1054551064563261168.a]

end A295856

/-! ## A295856.P17532306151896446679

`A295734(n+1)+A000045(n)`
-/

namespace A295856.P17532306151896446679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295734 (n + 1) + A000045 n

end

end A295856.P17532306151896446679

namespace A295856

/-- `A295734(n+1)+A000045(n)` -/
def P17532306151896446679.Spec : Prop :=
  ∀ n, P17532306151896446679.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17532306151896446679.correct : P17532306151896446679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P17532306151896446679.a, A295856.P16363189496221070720.a] [A000045, A000045.P11838749114346432762.a, A295734, A295734.P3626441159553712081.a]

end A295856

/-! ## A295856.P14537089905708583978

`A295725(n+1)+A295723(n)`
-/

namespace A295856.P14537089905708583978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295725 (n + 1) + A295723 n

end

end A295856.P14537089905708583978

namespace A295856

/-- `A295725(n+1)+A295723(n)` -/
def P14537089905708583978.Spec : Prop :=
  ∀ n, P14537089905708583978.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14537089905708583978.correct : P14537089905708583978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P14537089905708583978.a, A295856.P16363189496221070720.a] [A295723, A295723.P13283734477630448909.a, A295725, A295725.P15870256712798276768.a]

end A295856

/-! ## A295856.P10054023273060847677

`A000285(n)-A135530(n+1)`
-/

namespace A295856.P10054023273060847677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n - A135530 (n + 1)

end

end A295856.P10054023273060847677

namespace A295856

/-- `A000285(n)-A135530(n+1)` -/
def P10054023273060847677.Spec : Prop :=
  ∀ n, P10054023273060847677.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10054023273060847677.correct : P10054023273060847677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P10054023273060847677.a, A295856.P16363189496221070720.a] [A000285, A000285.P4375140302630972773.a, A135530, A135530.P18265954216865428694.a]

end A295856

/-! ## A295856.P10092098217405757137

`A295717(n)-A164073(n+1)`
-/

namespace A295856.P10092098217405757137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295717 n - A164073 (n + 1)

end

end A295856.P10092098217405757137

namespace A295856

/-- `A295717(n)-A164073(n+1)` -/
def P10092098217405757137.Spec : Prop :=
  ∀ n, P10092098217405757137.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10092098217405757137.correct : P10092098217405757137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P10092098217405757137.a, A295856.P16363189496221070720.a] [A164073, A164073.P6166109323877883918.a, A295717, A295717.P13414992717580965932.a]

end A295856

/-! ## A295856.P12312801411458066703

`A295728(n+1)-A295725(n+2)`
-/

namespace A295856.P12312801411458066703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 (n + 1) - A295725 (n + 2)

end

end A295856.P12312801411458066703

namespace A295856

/-- `A295728(n+1)-A295725(n+2)` -/
def P12312801411458066703.Spec : Prop :=
  ∀ n, P12312801411458066703.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12312801411458066703.correct : P12312801411458066703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P12312801411458066703.a, A295856.P16363189496221070720.a] [A295725, A295725.P15870256712798276768.a, A295728, A295728.P2238248468902708364.a]

end A295856

/-! ## A295856.P17767636048987853778

`A005672(n+3)-A295727(n+1)`
-/

namespace A295856.P17767636048987853778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 3) - A295727 (n + 1)

end

end A295856.P17767636048987853778

namespace A295856

/-- `A005672(n+3)-A295727(n+1)` -/
def P17767636048987853778.Spec : Prop :=
  ∀ n, P17767636048987853778.a n = A295856 n

end A295856

/-! ## A295856.P16044851352622967256

`A295730(n+1)-2*A295725(n)`
-/

namespace A295856.P16044851352622967256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) - 2 * A295725 n

end

end A295856.P16044851352622967256

namespace A295856

/-- `A295730(n+1)-2*A295725(n)` -/
def P16044851352622967256.Spec : Prop :=
  ∀ n, P16044851352622967256.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16044851352622967256.correct : P16044851352622967256.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P16044851352622967256.a, A295856.P16363189496221070720.a] [A295725, A295725.P15870256712798276768.a, A295730, A295730.P16489745520247904694.a]

end A295856

/-! ## A295856.P7109734183395840416

`A295724(n)+A295728(n)-A295737(n)`
-/

namespace A295856.P7109734183395840416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n + (A295728 n - A295737 n)

end

end A295856.P7109734183395840416

namespace A295856

/-- `A295724(n)+A295728(n)-A295737(n)` -/
def P7109734183395840416.Spec : Prop :=
  ∀ n, P7109734183395840416.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7109734183395840416.correct : P7109734183395840416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P7109734183395840416.a, A295856.P16363189496221070720.a] [A295724, A295724.P6874627718881574676.a, A295728, A295728.P2238248468902708364.a, A295737, A295737.P8369836296426354131.a]

end A295856

/-! ## A295856.P5565677479715293912

`A005672(n+1)+A295725(n+1)+A000045(n)`
-/

namespace A295856.P5565677479715293912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295725 (n + 1) + A000045 n)

end

end A295856.P5565677479715293912

namespace A295856

/-- `A005672(n+1)+A295725(n+1)+A000045(n)` -/
def P5565677479715293912.Spec : Prop :=
  ∀ n, P5565677479715293912.a n = A295856 n

end A295856

/-! ## A295856.P9774501563783491535

`A005672(n+1)+A005672(n+1)-A295725(n)`
-/

namespace A295856.P9774501563783491535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A005672 (n + 1) - A295725 n)

end

end A295856.P9774501563783491535

namespace A295856

/-- `A005672(n+1)+A005672(n+1)-A295725(n)` -/
def P9774501563783491535.Spec : Prop :=
  ∀ n, P9774501563783491535.a n = A295856 n

end A295856

/-! ## A295856.P5633688824899677205

`A295730(n+1)+A295737(n+1)-A295731(n)`
-/

namespace A295856.P5633688824899677205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A295737 (n + 1) - A295731 n)

end

end A295856.P5633688824899677205

namespace A295856

/-- `A295730(n+1)+A295737(n+1)-A295731(n)` -/
def P5633688824899677205.Spec : Prop :=
  ∀ n, P5633688824899677205.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5633688824899677205.correct : P5633688824899677205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P5633688824899677205.a, A295856.P16363189496221070720.a] [A295730, A295730.P16489745520247904694.a, A295731, A295731.P5536216358514769439.a, A295737, A295737.P8369836296426354131.a]

end A295856

/-! ## A295856.P8288868353642236999

`A000045(n+1)+A295737(n+1)-A005672(n+1)`
-/

namespace A295856.P8288868353642236999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A295737 (n + 1) - A005672 (n + 1))

end

end A295856.P8288868353642236999

namespace A295856

/-- `A000045(n+1)+A295737(n+1)-A005672(n+1)` -/
def P8288868353642236999.Spec : Prop :=
  ∀ n, P8288868353642236999.a n = A295856 n

end A295856

/-! ## A295856.P8465921079270678570

`A295723(n+1)+A295737(n+1)-A295724(n+1)`
-/

namespace A295856.P8465921079270678570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 (n + 1) + (A295737 (n + 1) - A295724 (n + 1))

end

end A295856.P8465921079270678570

namespace A295856

/-- `A295723(n+1)+A295737(n+1)-A295724(n+1)` -/
def P8465921079270678570.Spec : Prop :=
  ∀ n, P8465921079270678570.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8465921079270678570.correct : P8465921079270678570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P8465921079270678570.a, A295856.P16363189496221070720.a] [A295723, A295723.P13283734477630448909.a, A295724, A295724.P6874627718881574676.a, A295737, A295737.P8369836296426354131.a]

end A295856

/-! ## A295856.P2670924218827910071

`A295737(n+1)+A295737(n+1)-A295736(n+1)`
-/

namespace A295856.P2670924218827910071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295737 (n + 1) + (A295737 (n + 1) - A295736 (n + 1))

end

end A295856.P2670924218827910071

namespace A295856

/-- `A295737(n+1)+A295737(n+1)-A295736(n+1)` -/
def P2670924218827910071.Spec : Prop :=
  ∀ n, P2670924218827910071.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2670924218827910071.correct : P2670924218827910071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P2670924218827910071.a, A295856.P16363189496221070720.a] [A295736, A295736.P6165838987960836245.a, A295737, A295737.P8369836296426354131.a]

end A295856

/-! ## A295856.P4472072973204641294

`A295734(n+1)+A000071(n+2)-A000071(n+1)`
-/

namespace A295856.P4472072973204641294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295734 (n + 1) + (A000071 (n + 2) - A000071 (n + 1))

end

end A295856.P4472072973204641294

namespace A295856

/-- `A295734(n+1)+A000071(n+2)-A000071(n+1)` -/
def P4472072973204641294.Spec : Prop :=
  ∀ n, P4472072973204641294.a n = A295856 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4472072973204641294.correct : P4472072973204641294.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295856] [A295856.P4472072973204641294.a, A295856.P16363189496221070720.a] [A000071, A000071.P17543778731970887199.a, A295734, A295734.P3626441159553712081.a, A000045, A000045.P11838749114346432762.a]

end A295856

/-!
# A295857: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = 0, a(2) = 2, a(3) = 3.

The programs for A295857, the canonical program `A295857.P1054551064563261168` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295857 has offset 0).

The definition of A295857 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295857.P1054551064563261168`, by `A295857.P1054551064563261168.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295857.P10539104463125695727

`ogf((2x^2+x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295857.P10539104463125695727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 1] [1, -1, -3, 2, 2] n

end

end A295857.P10539104463125695727

namespace A295857

/-- `ogf((2x^2+x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P10539104463125695727.Spec : Prop :=
  ∀ n, P10539104463125695727.a n = A295857 n

/-- Found by the tactic `generating_function`. -/
theorem P10539104463125695727.correct : P10539104463125695727.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295857, Nat.add_sub_cancel, A295857.P10539104463125695727.a, A295857.P1054551064563261168.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295857

/-! ## A295857.P1054551064563261168

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295857

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P1054551064563261168.Spec : Prop :=
  ∀ n, P1054551064563261168.a n = A295857 n

theorem P1054551064563261168.correct : P1054551064563261168.Spec := by
  intro n
  simp only [A295857]

end A295857

/-! ## A295857.P10892284916742544625

`∑[A212804(n)]+2*a(n-2)` with `a(0)=0, a(1)=0`
-/

namespace A295857.P10892284916742544625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 2)

end

end A295857.P10892284916742544625

namespace A295857

/-- `∑[A212804(n)]+2*a(n-2)` -/
def P10892284916742544625.Spec : Prop :=
  ∀ n, P10892284916742544625.a n = A295857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10892284916742544625.correct : P10892284916742544625.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295857] [A295857.P10892284916742544625.f1, A295857.P10892284916742544625.a, A295857.P1054551064563261168.a] [A212804, A212804.P11720252403142705008.a]

end A295857

/-! ## A295857.P14009446960461602742

`A000045(1+n)+2*a(n-2)` with `a(0)=0, a(1)=0`
-/

namespace A295857.P14009446960461602742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  A000045 (1 + n) + 2 * a (n - 2)

end

end A295857.P14009446960461602742

namespace A295857

/-- `A000045(1+n)+2*a(n-2)` -/
def P14009446960461602742.Spec : Prop :=
  ∀ n, P14009446960461602742.a n = A295857 n

end A295857

/-! ## A295857.P10721783110969472766

`A295726(n)+A000045(n)`
-/

namespace A295857.P10721783110969472766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295726 n + A000045 n

end

end A295857.P10721783110969472766

namespace A295857

/-- `A295726(n)+A000045(n)` -/
def P10721783110969472766.Spec : Prop :=
  ∀ n, P10721783110969472766.a n = A295857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10721783110969472766.correct : P10721783110969472766.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295857] [A295857.P10721783110969472766.a, A295857.P1054551064563261168.a] [A000045, A000045.P11838749114346432762.a, A295726, A295726.P14168090925821926102.a]

end A295857

/-! ## A295857.P10824362891451534246

`A295731(n)+A016116(n)`
-/

namespace A295857.P10824362891451534246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 n + A016116 n

end

end A295857.P10824362891451534246

namespace A295857

/-- `A295731(n)+A016116(n)` -/
def P10824362891451534246.Spec : Prop :=
  ∀ n, P10824362891451534246.a n = A295857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10824362891451534246.correct : P10824362891451534246.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295857] [A295857.P10824362891451534246.a, A295857.P1054551064563261168.a] [A016116, A016116.P661627231399665482.a, A295731, A295731.P5536216358514769439.a]

end A295857

/-! ## A295857.P5763602689385767939

`A295858(n)+A118658(n)`
-/

namespace A295857.P5763602689385767939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295858 n + A118658 n

end

end A295857.P5763602689385767939

namespace A295857

/-- `A295858(n)+A118658(n)` -/
def P5763602689385767939.Spec : Prop :=
  ∀ n, P5763602689385767939.a n = A295857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5763602689385767939.correct : P5763602689385767939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295857] [A295857.P5763602689385767939.a, A295857.P1054551064563261168.a] [A118658, A118658.P8652943087803871292.a, A295858, A295858.P17207784706792691384.a]

end A295857

/-! ## A295857.P11842097891776531909

`A295856(n)+A295734(n)`
-/

namespace A295857.P11842097891776531909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295856 n + A295734 n

end

end A295857.P11842097891776531909

namespace A295857

/-- `A295856(n)+A295734(n)` -/
def P11842097891776531909.Spec : Prop :=
  ∀ n, P11842097891776531909.a n = A295857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11842097891776531909.correct : P11842097891776531909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295857] [A295857.P11842097891776531909.a, A295857.P1054551064563261168.a] [A295734, A295734.P3626441159553712081.a, A295856, A295856.P16363189496221070720.a]

end A295857

/-! ## A295857.P9790103463724125236

`A295724(n)+A005672(n+1)`
-/

namespace A295857.P9790103463724125236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n + A005672 (n + 1)

end

end A295857.P9790103463724125236

namespace A295857

/-- `A295724(n)+A005672(n+1)` -/
def P9790103463724125236.Spec : Prop :=
  ∀ n, P9790103463724125236.a n = A295857 n

end A295857

/-! ## A295857.P6483151661414232289

`A391682(n+1)-A060546(n)`
-/

namespace A295857.P6483151661414232289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391682 (n + 1) - A060546 n

end

end A295857.P6483151661414232289

namespace A295857

/-- `A391682(n+1)-A060546(n)` -/
def P6483151661414232289.Spec : Prop :=
  ∀ n, P6483151661414232289.a n = A295857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6483151661414232289.correct : P6483151661414232289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295857] [A295857.P6483151661414232289.a, A295857.P1054551064563261168.a] [A060546, A060546.P1654444225821562750.a, A391682, A391682.P17425857161429332564.a, A016116, A016116.P661627231399665482.a]

end A295857

/-! ## A295857.P16536103987987926042

`A005672(n)+A295728(n)+A295727(n)`
-/

namespace A295857.P16536103987987926042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295728 n + A295727 n)

end

end A295857.P16536103987987926042

namespace A295857

/-- `A005672(n)+A295728(n)+A295727(n)` -/
def P16536103987987926042.Spec : Prop :=
  ∀ n, P16536103987987926042.a n = A295857 n

end A295857

/-! ## A295857.P12386662558240442606

`A000032(n)+A295858(n)-A000045(n)`
-/

namespace A295857.P12386662558240442606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A295858 n - A000045 n)

end

end A295857.P12386662558240442606

namespace A295857

/-- `A000032(n)+A295858(n)-A000045(n)` -/
def P12386662558240442606.Spec : Prop :=
  ∀ n, P12386662558240442606.a n = A295857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12386662558240442606.correct : P12386662558240442606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295857] [A295857.P12386662558240442606.a, A295857.P1054551064563261168.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A295858, A295858.P17207784706792691384.a]

end A295857

/-! ## A295857.P3446314212695967569

`A295724(n)-(A005672(n)-A295724(n))`
-/

namespace A295857.P3446314212695967569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n - (A005672 n - A295724 n)

end

end A295857.P3446314212695967569

namespace A295857

/-- `A295724(n)-(A005672(n)-A295724(n))` -/
def P3446314212695967569.Spec : Prop :=
  ∀ n, P3446314212695967569.a n = A295857 n

end A295857

/-! ## A295857.P740887463477514118

`A295734(n+1)+A295734(n)+A000045(n)`
-/

namespace A295857.P740887463477514118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295734 (n + 1) + (A295734 n + A000045 n)

end

end A295857.P740887463477514118

namespace A295857

/-- `A295734(n+1)+A295734(n)+A000045(n)` -/
def P740887463477514118.Spec : Prop :=
  ∀ n, P740887463477514118.a n = A295857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P740887463477514118.correct : P740887463477514118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295857] [A295857.P740887463477514118.a, A295857.P1054551064563261168.a] [A000045, A000045.P11838749114346432762.a, A295734, A295734.P3626441159553712081.a]

end A295857

/-! ## A295857.P7042903040462380827

`A000045(n+1)+A295731(n)-A005672(n)`
-/

namespace A295857.P7042903040462380827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A295731 n - A005672 n)

end

end A295857.P7042903040462380827

namespace A295857

/-- `A000045(n+1)+A295731(n)-A005672(n)` -/
def P7042903040462380827.Spec : Prop :=
  ∀ n, P7042903040462380827.a n = A295857 n

end A295857

/-! ## A295857.P4121168682871180906

`A005672(n+1)+A295717(n)-A295718(n)`
-/

namespace A295857.P4121168682871180906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295717 n - A295718 n)

end

end A295857.P4121168682871180906

namespace A295857

/-- `A005672(n+1)+A295717(n)-A295718(n)` -/
def P4121168682871180906.Spec : Prop :=
  ∀ n, P4121168682871180906.a n = A295857 n

end A295857

/-! ## A295857.P16133006547229488123

`A295730(n+1)+A005672(n)-A295725(n)`
-/

namespace A295857.P16133006547229488123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A005672 n - A295725 n)

end

end A295857.P16133006547229488123

namespace A295857

/-- `A295730(n+1)+A005672(n)-A295725(n)` -/
def P16133006547229488123.Spec : Prop :=
  ∀ n, P16133006547229488123.a n = A295857 n

end A295857

/-! ## A295857.P10402424935530249690

`A295730(n+1)+A295729(n)-A295730(n)`
-/

namespace A295857.P10402424935530249690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A295729 n - A295730 n)

end

end A295857.P10402424935530249690

namespace A295857

/-- `A295730(n+1)+A295729(n)-A295730(n)` -/
def P10402424935530249690.Spec : Prop :=
  ∀ n, P10402424935530249690.a n = A295857 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10402424935530249690.correct : P10402424935530249690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295857] [A295857.P10402424935530249690.a, A295857.P1054551064563261168.a] [A295729, A295729.P6866657277444082549.a, A295730, A295730.P16489745520247904694.a]

end A295857

/-! ## A295857.P16359545914936215607

`A295724(n+1)-Δ[A131577(A110654(n+1))]`
-/

namespace A295857.P16359545914936215607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A110654 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (n + 1) - (f1 (n + 1) - f1 n)

end

end A295857.P16359545914936215607

namespace A295857

/-- `A295724(n+1)-Δ[A131577(A110654(n+1))]` -/
def P16359545914936215607.Spec : Prop :=
  ∀ n, P16359545914936215607.a n = A295857 n

end A295857

/-! ## A295857.P3300451805227807163

`A005672(n+1)+A005672(n+1)+A005672(n)`
-/

namespace A295857.P3300451805227807163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A005672 (n + 1) + A005672 n)

end

end A295857.P3300451805227807163

namespace A295857

/-- `A005672(n+1)+A005672(n+1)+A005672(n)` -/
def P3300451805227807163.Spec : Prop :=
  ∀ n, P3300451805227807163.a n = A295857 n

end A295857

/-!
# A295858: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -2, a(1) = 0, a(2) = 0, a(3) = 1.

The programs for A295858, the canonical program `A295858.P17207784706792691384` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295858 has offset 0).

The definition of A295858 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295858.P17207784706792691384`, by `A295858.P17207784706792691384.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295858.P11461288654946314080

`ogf((-2+2x+6x^2-3x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295858.P11461288654946314080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-2, 2, 6, -3] [1, -1, -3, 2, 2] n

end

end A295858.P11461288654946314080

namespace A295858

/-- `ogf((-2+2x+6x^2-3x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P11461288654946314080.Spec : Prop :=
  ∀ n, P11461288654946314080.a n = A295858 n

/-- Found by the tactic `generating_function`. -/
theorem P11461288654946314080.correct : P11461288654946314080.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295858, Nat.add_sub_cancel, A295858.P11461288654946314080.a, A295858.P17207784706792691384.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295858

/-! ## A295858.P17207784706792691384

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-2, a(1)=0, a(2)=0, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295858

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P17207784706792691384.Spec : Prop :=
  ∀ n, P17207784706792691384.a n = A295858 n

theorem P17207784706792691384.correct : P17207784706792691384.Spec := by
  intro n
  simp only [A295858]

end A295858

/-! ## A295858.P6800206225287029591

`A295729(n)+A028892(n)`
-/

namespace A295858.P6800206225287029591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A028892 n

end

end A295858.P6800206225287029591

namespace A295858

/-- `A295729(n)+A028892(n)` -/
def P6800206225287029591.Spec : Prop :=
  ∀ n, P6800206225287029591.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6800206225287029591.correct : P6800206225287029591.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P6800206225287029591.a, A295858.P17207784706792691384.a] [A028892, A028892.P5173531447932648388.a, A295729, A295729.P6866657277444082549.a]

end A295858

/-! ## A295858.P664408031612010023

`A295857(n)-A118658(n)`
-/

namespace A295858.P664408031612010023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 n - A118658 n

end

end A295858.P664408031612010023

namespace A295858

/-- `A295857(n)-A118658(n)` -/
def P664408031612010023.Spec : Prop :=
  ∀ n, P664408031612010023.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P664408031612010023.correct : P664408031612010023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P664408031612010023.a, A295858.P17207784706792691384.a] [A118658, A118658.P8652943087803871292.a, A295857, A295857.P1054551064563261168.a]

end A295858

/-! ## A295858.P12746628209715257031

`A295850(n)+2*A028892(n)`
-/

namespace A295858.P12746628209715257031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295850 n + 2 * A028892 n

end

end A295858.P12746628209715257031

namespace A295858

/-- `A295850(n)+2*A028892(n)` -/
def P12746628209715257031.Spec : Prop :=
  ∀ n, P12746628209715257031.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12746628209715257031.correct : P12746628209715257031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P12746628209715257031.a, A295858.P17207784706792691384.a] [A028892, A028892.P5173531447932648388.a, A295850, A295850.P6142610044031938681.a]

end A295858

/-! ## A295858.P14342635723181113011

`2*A295730(n)-A005672(n)`
-/

namespace A295858.P14342635723181113011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295730 n - A005672 n

end

end A295858.P14342635723181113011

namespace A295858

/-- `2*A295730(n)-A005672(n)` -/
def P14342635723181113011.Spec : Prop :=
  ∀ n, P14342635723181113011.a n = A295858 n

end A295858

/-! ## A295858.P1344814429700823030

`A000045(n)+A295857(n)-A000032(n)`
-/

namespace A295858.P1344814429700823030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A295857 n - A000032 n)

end

end A295858.P1344814429700823030

namespace A295858

/-- `A000045(n)+A295857(n)-A000032(n)` -/
def P1344814429700823030.Spec : Prop :=
  ∀ n, P1344814429700823030.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1344814429700823030.correct : P1344814429700823030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P1344814429700823030.a, A295858.P17207784706792691384.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A295857, A295857.P1054551064563261168.a]

end A295858

/-! ## A295858.P5646530465924669224

`A000045(n)+A295721(n)-A295718(n)`
-/

namespace A295858.P5646530465924669224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A295721 n - A295718 n)

end

end A295858.P5646530465924669224

namespace A295858

/-- `A000045(n)+A295721(n)-A295718(n)` -/
def P5646530465924669224.Spec : Prop :=
  ∀ n, P5646530465924669224.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5646530465924669224.correct : P5646530465924669224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P5646530465924669224.a, A295858.P17207784706792691384.a] [A000045, A000045.P11838749114346432762.a, A295718, A295718.P8205418940995138743.a, A295721, A295721.P3379632860584706296.a]

end A295858

/-! ## A295858.P9735596616367169497

`A295726(n)+A295730(n)-A295728(n)`
-/

namespace A295858.P9735596616367169497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295726 n + (A295730 n - A295728 n)

end

end A295858.P9735596616367169497

namespace A295858

/-- `A295726(n)+A295730(n)-A295728(n)` -/
def P9735596616367169497.Spec : Prop :=
  ∀ n, P9735596616367169497.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9735596616367169497.correct : P9735596616367169497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P9735596616367169497.a, A295858.P17207784706792691384.a] [A295726, A295726.P14168090925821926102.a, A295728, A295728.P2238248468902708364.a, A295730, A295730.P16489745520247904694.a]

end A295858

/-! ## A295858.P2951287743256733062

`A295729(n)+A295729(n)-A295850(n)`
-/

namespace A295858.P2951287743256733062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + (A295729 n - A295850 n)

end

end A295858.P2951287743256733062

namespace A295858

/-- `A295729(n)+A295729(n)-A295850(n)` -/
def P2951287743256733062.Spec : Prop :=
  ∀ n, P2951287743256733062.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2951287743256733062.correct : P2951287743256733062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P2951287743256733062.a, A295858.P17207784706792691384.a] [A295729, A295729.P6866657277444082549.a, A295850, A295850.P6142610044031938681.a]

end A295858

/-! ## A295858.P16707251087725779499

`A295723(n)+A295730(n)-A000045(n+1)`
-/

namespace A295858.P16707251087725779499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n + (A295730 n - A000045 (n + 1))

end

end A295858.P16707251087725779499

namespace A295858

/-- `A295723(n)+A295730(n)-A000045(n+1)` -/
def P16707251087725779499.Spec : Prop :=
  ∀ n, P16707251087725779499.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16707251087725779499.correct : P16707251087725779499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P16707251087725779499.a, A295858.P17207784706792691384.a] [A000045, A000045.P11838749114346432762.a, A295723, A295723.P13283734477630448909.a, A295730, A295730.P16489745520247904694.a]

end A295858

/-! ## A295858.P2557399394757738524

`A005672(n+1)+A295731(n)-A295728(n)`
-/

namespace A295858.P2557399394757738524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295731 n - A295728 n)

end

end A295858.P2557399394757738524

namespace A295858

/-- `A005672(n+1)+A295731(n)-A295728(n)` -/
def P2557399394757738524.Spec : Prop :=
  ∀ n, P2557399394757738524.a n = A295858 n

end A295858

/-! ## A295858.P1905146477895057797

`A295730(n+1)+A295727(n)-A000045(n+1)`
-/

namespace A295858.P1905146477895057797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A295727 n - A000045 (n + 1))

end

end A295858.P1905146477895057797

namespace A295858

/-- `A295730(n+1)+A295727(n)-A000045(n+1)` -/
def P1905146477895057797.Spec : Prop :=
  ∀ n, P1905146477895057797.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1905146477895057797.correct : P1905146477895057797.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P1905146477895057797.a, A295858.P17207784706792691384.a] [A000045, A000045.P11838749114346432762.a, A295727, A295727.P3336808629913119030.a, A295730, A295730.P16489745520247904694.a]

end A295858

/-! ## A295858.P17112937607060068325

`A295728(n+1)+A005672(n)-A295727(n+1)`
-/

namespace A295858.P17112937607060068325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 (n + 1) + (A005672 n - A295727 (n + 1))

end

end A295858.P17112937607060068325

namespace A295858

/-- `A295728(n+1)+A005672(n)-A295727(n+1)` -/
def P17112937607060068325.Spec : Prop :=
  ∀ n, P17112937607060068325.a n = A295858 n

end A295858

/-! ## A295858.P3512275435110604066

`A295732(n+1)-A295728(n)`
-/

namespace A295858.P3512275435110604066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 (n + 1) - A295728 n

end

end A295858.P3512275435110604066

namespace A295858

/-- `A295732(n+1)-A295728(n)` -/
def P3512275435110604066.Spec : Prop :=
  ∀ n, P3512275435110604066.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3512275435110604066.correct : P3512275435110604066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P3512275435110604066.a, A295858.P17207784706792691384.a] [A295728, A295728.P2238248468902708364.a, A295732, A295732.P11054702197522957929.a]

end A295858

/-! ## A295858.P81002047058627615

`2*A295729(n)-A295850(n)`
-/

namespace A295858.P81002047058627615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295729 n - A295850 n

end

end A295858.P81002047058627615

namespace A295858

/-- `2*A295729(n)-A295850(n)` -/
def P81002047058627615.Spec : Prop :=
  ∀ n, P81002047058627615.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P81002047058627615.correct : P81002047058627615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P81002047058627615.a, A295858.P17207784706792691384.a] [A295729, A295729.P6866657277444082549.a, A295850, A295850.P6142610044031938681.a]

end A295858

/-! ## A295858.P6254714136488427368

`(A295861(n)+A295860(n))/2`
-/

namespace A295858.P6254714136488427368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295861 n + A295860 n : ℚ) / 2

end

end A295858.P6254714136488427368

namespace A295858

/-- `(A295861(n)+A295860(n))/2` -/
def P6254714136488427368.Spec : Prop :=
  ∀ n, P6254714136488427368.a n = (A295858 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6254714136488427368.correct : P6254714136488427368.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P6254714136488427368.a, A295858.P17207784706792691384.a] [A295860, A295860.P3988941888924118526.a, A295861, A295861.P7273878213640617369.a]

end A295858

/-! ## A295858.P2649757473384401780

`A295719(n)-3*A000045(n+1)`
-/

namespace A295858.P2649757473384401780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295719 n - 3 * A000045 (n + 1)

end

end A295858.P2649757473384401780

namespace A295858

/-- `A295719(n)-3*A000045(n+1)` -/
def P2649757473384401780.Spec : Prop :=
  ∀ n, P2649757473384401780.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2649757473384401780.correct : P2649757473384401780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P2649757473384401780.a, A295858.P17207784706792691384.a] [A000045, A000045.P11838749114346432762.a, A295719, A295719.P13434384281620773853.a]

end A295858

/-! ## A295858.P8846214543451424085

`A295735(n)+A295729(n)-A295728(n)`
-/

namespace A295858.P8846214543451424085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A295729 n - A295728 n

end

end A295858.P8846214543451424085

namespace A295858

/-- `A295735(n)+A295729(n)-A295728(n)` -/
def P8846214543451424085.Spec : Prop :=
  ∀ n, P8846214543451424085.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8846214543451424085.correct : P8846214543451424085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P8846214543451424085.a, A295858.P17207784706792691384.a] [A295728, A295728.P2238248468902708364.a, A295729, A295729.P6866657277444082549.a, A295735, A295735.P14099339525112978363.a]

end A295858

/-! ## A295858.P15233793623286655881

`A295732(n)+A295729(n)-A295735(n)`
-/

namespace A295858.P15233793623286655881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 n + A295729 n - A295735 n

end

end A295858.P15233793623286655881

namespace A295858

/-- `A295732(n)+A295729(n)-A295735(n)` -/
def P15233793623286655881.Spec : Prop :=
  ∀ n, P15233793623286655881.a n = A295858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15233793623286655881.correct : P15233793623286655881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295858] [A295858.P15233793623286655881.a, A295858.P17207784706792691384.a] [A295729, A295729.P6866657277444082549.a, A295732, A295732.P11054702197522957929.a, A295735, A295735.P14099339525112978363.a]

end A295858

/-!
# A295859: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -2, a(1) = 0, a(2) = 1, a(3) = 1.

The programs for A295859, the canonical program `A295859.P6355076545925341904` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295859 has offset 0).

The definition of A295859 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295859.P6355076545925341904`, by `A295859.P6355076545925341904.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295859.P5865488854873976650

`ogf((-2+2x+7x^2-4x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295859.P5865488854873976650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-2, 2, 7, -4] [1, -1, -3, 2, 2] n

end

end A295859.P5865488854873976650

namespace A295859

/-- `ogf((-2+2x+7x^2-4x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P5865488854873976650.Spec : Prop :=
  ∀ n, P5865488854873976650.a n = A295859 n

/-- Found by the tactic `generating_function`. -/
theorem P5865488854873976650.correct : P5865488854873976650.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295859, Nat.add_sub_cancel, A295859.P5865488854873976650.a, A295859.P6355076545925341904.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295859

/-! ## A295859.P6355076545925341904

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-2, a(1)=0, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295859

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P6355076545925341904.Spec : Prop :=
  ∀ n, P6355076545925341904.a n = A295859 n

theorem P6355076545925341904.correct : P6355076545925341904.Spec := by
  intro n
  simp only [A295859]

end A295859

/-! ## A295859.P5610763491547186684

`A295851(n)+Δ[A152163(n)]`
-/

namespace A295859.P5610763491547186684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152163 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295851 n + (f1 (n + 1) - f1 n)

end

end A295859.P5610763491547186684

namespace A295859

/-- `A295851(n)+Δ[A152163(n)]` -/
def P5610763491547186684.Spec : Prop :=
  ∀ n, P5610763491547186684.a n = A295859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5610763491547186684.correct : P5610763491547186684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295859] [A295859.P5610763491547186684.f1, A295859.P5610763491547186684.a, A295859.P6355076545925341904.a] [A152163, A152163.P15912959983015136417.a, A295851, A295851.P15027967394644258020.a]

end A295859

/-! ## A295859.P14930692957516177845

`2*A295730(n)-A295725(n)`
-/

namespace A295859.P14930692957516177845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295730 n - A295725 n

end

end A295859.P14930692957516177845

namespace A295859

/-- `2*A295730(n)-A295725(n)` -/
def P14930692957516177845.Spec : Prop :=
  ∀ n, P14930692957516177845.a n = A295859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14930692957516177845.correct : P14930692957516177845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295859] [A295859.P14930692957516177845.a, A295859.P6355076545925341904.a] [A295725, A295725.P15870256712798276768.a, A295730, A295730.P16489745520247904694.a]

end A295859

/-! ## A295859.P14830221891413996487

`A295733(n+1)+Δ[Δ[A000045(n)]]`
-/

namespace A295859.P14830221891413996487
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + (f1 (n + 1) - f1 n)

end

end A295859.P14830221891413996487

namespace A295859

/-- `A295733(n+1)+Δ[Δ[A000045(n)]]` -/
def P14830221891413996487.Spec : Prop :=
  ∀ n, P14830221891413996487.a n = A295859 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14830221891413996487.correct : P14830221891413996487.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295859] [A295859.P14830221891413996487.f2, A295859.P14830221891413996487.f1, A295859.P14830221891413996487.a, A295859.P6355076545925341904.a] [A000045, A000045.P11838749114346432762.a, A295733, A295733.P3338413264248857186.a]

end A295859

/-! ## A295859.P14044717825547733884

`A022310(n)-A153893(A110654(n))`
-/

namespace A295859.P14044717825547733884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022310 n - A153893 (A110654 n).toNat

end

end A295859.P14044717825547733884

namespace A295859

/-- `A022310(n)-A153893(A110654(n))` -/
def P14044717825547733884.Spec : Prop :=
  ∀ n, P14044717825547733884.a n = A295859 n

end A295859

/-! ## A295859.P950929875088098070

`A295729(n)+A295730(n)-A005672(n)`
-/

namespace A295859.P950929875088098070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + (A295730 n - A005672 n)

end

end A295859.P950929875088098070

namespace A295859

/-- `A295729(n)+A295730(n)-A005672(n)` -/
def P950929875088098070.Spec : Prop :=
  ∀ n, P950929875088098070.a n = A295859 n

end A295859

/-! ## A295859.P8981004923269134843

`A295729(n)+A295729(n)-A005672(n+1)`
-/

namespace A295859.P8981004923269134843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + (A295729 n - A005672 (n + 1))

end

end A295859.P8981004923269134843

namespace A295859

/-- `A295729(n)+A295729(n)-A005672(n+1)` -/
def P8981004923269134843.Spec : Prop :=
  ∀ n, P8981004923269134843.a n = A295859 n

end A295859

/-! ## A295859.P10157330525718489933

`A295724(n+1)+A295718(n)-A295718(n+1)`
-/

namespace A295859.P10157330525718489933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (n + 1) + (A295718 n - A295718 (n + 1))

end

end A295859.P10157330525718489933

namespace A295859

/-- `A295724(n+1)+A295718(n)-A295718(n+1)` -/
def P10157330525718489933.Spec : Prop :=
  ∀ n, P10157330525718489933.a n = A295859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10157330525718489933.correct : P10157330525718489933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295859] [A295859.P10157330525718489933.a, A295859.P6355076545925341904.a] [A295718, A295718.P8205418940995138743.a, A295724, A295724.P6874627718881574676.a]

end A295859

/-! ## A295859.P13325964598671947389

`A005672(n+1)+A295728(n+1)-A295727(n+1)`
-/

namespace A295859.P13325964598671947389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295728 (n + 1) - A295727 (n + 1))

end

end A295859.P13325964598671947389

namespace A295859

/-- `A005672(n+1)+A295728(n+1)-A295727(n+1)` -/
def P13325964598671947389.Spec : Prop :=
  ∀ n, P13325964598671947389.a n = A295859 n

end A295859

/-! ## A295859.P16438553955845193663

`A295728(n+1)+A295733(n+1)-A295730(n+1)`
-/

namespace A295859.P16438553955845193663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 (n + 1) + (A295733 (n + 1) - A295730 (n + 1))

end

end A295859.P16438553955845193663

namespace A295859

/-- `A295728(n+1)+A295733(n+1)-A295730(n+1)` -/
def P16438553955845193663.Spec : Prop :=
  ∀ n, P16438553955845193663.a n = A295859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16438553955845193663.correct : P16438553955845193663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295859] [A295859.P16438553955845193663.a, A295859.P6355076545925341904.a] [A295728, A295728.P2238248468902708364.a, A295730, A295730.P16489745520247904694.a, A295733, A295733.P3338413264248857186.a]

end A295859

/-! ## A295859.P12658676833746135801

`A295728(n+1)+A295728(n+1)-A295850(n+1)`
-/

namespace A295859.P12658676833746135801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 (n + 1) + (A295728 (n + 1) - A295850 (n + 1))

end

end A295859.P12658676833746135801

namespace A295859

/-- `A295728(n+1)+A295728(n+1)-A295850(n+1)` -/
def P12658676833746135801.Spec : Prop :=
  ∀ n, P12658676833746135801.a n = A295859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12658676833746135801.correct : P12658676833746135801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295859] [A295859.P12658676833746135801.a, A295859.P6355076545925341904.a] [A295728, A295728.P2238248468902708364.a, A295850, A295850.P6142610044031938681.a]

end A295859

/-! ## A295859.P4397488367314829753

`A295731(n)+A295729(n)-A295735(n)`
-/

namespace A295859.P4397488367314829753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 n + A295729 n - A295735 n

end

end A295859.P4397488367314829753

namespace A295859

/-- `A295731(n)+A295729(n)-A295735(n)` -/
def P4397488367314829753.Spec : Prop :=
  ∀ n, P4397488367314829753.a n = A295859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4397488367314829753.correct : P4397488367314829753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295859] [A295859.P4397488367314829753.a, A295859.P6355076545925341904.a] [A295729, A295729.P6866657277444082549.a, A295731, A295731.P5536216358514769439.a, A295735, A295735.P14099339525112978363.a]

end A295859

/-! ## A295859.P3598423585622689305

`A295729(n)+A295723(n)-A000045(n+1)`
-/

namespace A295859.P3598423585622689305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A295723 n - A000045 (n + 1)

end

end A295859.P3598423585622689305

namespace A295859

/-- `A295729(n)+A295723(n)-A000045(n+1)` -/
def P3598423585622689305.Spec : Prop :=
  ∀ n, P3598423585622689305.a n = A295859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3598423585622689305.correct : P3598423585622689305.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295859] [A295859.P3598423585622689305.a, A295859.P6355076545925341904.a] [A000045, A000045.P11838749114346432762.a, A295723, A295723.P13283734477630448909.a, A295729, A295729.P6866657277444082549.a]

end A295859

/-! ## A295859.P8715374514593246701

`A295731(n+1)-(A295737(n)+A000045(n))`
-/

namespace A295859.P8715374514593246701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 (n + 1) - (A295737 n + A000045 n)

end

end A295859.P8715374514593246701

namespace A295859

/-- `A295731(n+1)-(A295737(n)+A000045(n))` -/
def P8715374514593246701.Spec : Prop :=
  ∀ n, P8715374514593246701.a n = A295859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8715374514593246701.correct : P8715374514593246701.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295859] [A295859.P8715374514593246701.a, A295859.P6355076545925341904.a] [A000045, A000045.P11838749114346432762.a, A295731, A295731.P5536216358514769439.a, A295737, A295737.P8369836296426354131.a]

end A295859

/-! ## A295859.P6705195024329137873

`A295735(n+1)+A000045(n)-A295727(n+1)`
-/

namespace A295859.P6705195024329137873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) + A000045 n - A295727 (n + 1)

end

end A295859.P6705195024329137873

namespace A295859

/-- `A295735(n+1)+A000045(n)-A295727(n+1)` -/
def P6705195024329137873.Spec : Prop :=
  ∀ n, P6705195024329137873.a n = A295859 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6705195024329137873.correct : P6705195024329137873.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295859] [A295859.P6705195024329137873.a, A295859.P6355076545925341904.a] [A000045, A000045.P11838749114346432762.a, A295727, A295727.P3336808629913119030.a, A295735, A295735.P14099339525112978363.a]

end A295859

/-! ## A295859.P10801661945417964339

`A000045(n+1)+A295861(n)-A295860(n+1)`
-/

namespace A295859.P10801661945417964339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A295861 n - A295860 (n + 1))

end

end A295859.P10801661945417964339

namespace A295859

/-- `A000045(n+1)+A295861(n)-A295860(n+1)` -/
def P10801661945417964339.Spec : Prop :=
  ∀ n, P10801661945417964339.a n = A295859 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10801661945417964339.correct : P10801661945417964339.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295859] [A295859.P10801661945417964339.a, A295859.P6355076545925341904.a] [A000045, A000045.P11838749114346432762.a, A295860, A295860.P3988941888924118526.a, A295861, A295861.P7273878213640617369.a]

end A295859

/-! ## A295859.P1319300729365993436

`(A295860(n)+A295853(n))/2`
-/

namespace A295859.P1319300729365993436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295860 n + A295853 n : ℚ) / 2

end

end A295859.P1319300729365993436

namespace A295859

/-- `(A295860(n)+A295853(n))/2` -/
def P1319300729365993436.Spec : Prop :=
  ∀ n, P1319300729365993436.a n = (A295859 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1319300729365993436.correct : P1319300729365993436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295859] [A295859.P1319300729365993436.a, A295859.P6355076545925341904.a] [A295853, A295853.P14331219239172909358.a, A295860, A295860.P3988941888924118526.a]

end A295859

/-! ## A295859.P16548899302173277231

`2*A295728(n+1)-A295850(n+1)`
-/

namespace A295859.P16548899302173277231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295728 (n + 1) - A295850 (n + 1)

end

end A295859.P16548899302173277231

namespace A295859

/-- `2*A295728(n+1)-A295850(n+1)` -/
def P16548899302173277231.Spec : Prop :=
  ∀ n, P16548899302173277231.a n = A295859 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16548899302173277231.correct : P16548899302173277231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295859] [A295859.P16548899302173277231.a, A295859.P6355076545925341904.a] [A295728, A295728.P2238248468902708364.a, A295850, A295850.P6142610044031938681.a]

end A295859

/-! ## A295859.P9400049619400635971

`A295722(n)-(A295728(n)+A005672(n))`
-/

namespace A295859.P9400049619400635971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295722 n - (A295728 n + A005672 n)

end

end A295859.P9400049619400635971

namespace A295859

/-- `A295722(n)-(A295728(n)+A005672(n))` -/
def P9400049619400635971.Spec : Prop :=
  ∀ n, P9400049619400635971.a n = A295859 n

end A295859

/-!
# A295860: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -2, a(1) = 1, a(2) = 0, a(3) = 1.

The programs for A295860, the canonical program `A295860.P3988941888924118526` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295860 has offset 0).

The definition of A295860 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295860.P3988941888924118526`, by `A295860.P3988941888924118526.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295860.P11576947946202546126

`ogf((-2+3x+5x^2-6x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295860.P11576947946202546126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-2, 3, 5, -6] [1, -1, -3, 2, 2] n

end

end A295860.P11576947946202546126

namespace A295860

/-- `ogf((-2+3x+5x^2-6x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P11576947946202546126.Spec : Prop :=
  ∀ n, P11576947946202546126.a n = A295860 n

/-- Found by the tactic `generating_function`. -/
theorem P11576947946202546126.correct : P11576947946202546126.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295860, Nat.add_sub_cancel, A295860.P11576947946202546126.a, A295860.P3988941888924118526.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295860

/-! ## A295860.P3988941888924118526

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-2, a(1)=1, a(2)=0, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295860

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P3988941888924118526.Spec : Prop :=
  ∀ n, P3988941888924118526.a n = A295860 n

theorem P3988941888924118526.correct : P3988941888924118526.Spec := by
  intro n
  simp only [A295860]

end A295860

/-! ## A295860.P14067159320032737425

`A295727(n)+A028892(n)`
-/

namespace A295860.P14067159320032737425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 n + A028892 n

end

end A295860.P14067159320032737425

namespace A295860

/-- `A295727(n)+A028892(n)` -/
def P14067159320032737425.Spec : Prop :=
  ∀ n, P14067159320032737425.a n = A295860 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14067159320032737425.correct : P14067159320032737425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295860] [A295860.P14067159320032737425.a, A295860.P3988941888924118526.a] [A028892, A028892.P5173531447932648388.a, A295727, A295727.P3336808629913119030.a]

end A295860

/-! ## A295860.P12407810720313671139

`A187890(n+1)-A051032(n+1)`
-/

namespace A295860.P12407810720313671139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187890 (n + 1) - A051032 (n + 1)

end

end A295860.P12407810720313671139

namespace A295860

/-- `A187890(n+1)-A051032(n+1)` -/
def P12407810720313671139.Spec : Prop :=
  ∀ n, P12407810720313671139.a n = A295860 n

end A295860

/-! ## A295860.P13287437639002445164

`A295723(n)-A118658(n)`
-/

namespace A295860.P13287437639002445164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n - A118658 n

end

end A295860.P13287437639002445164

namespace A295860

/-- `A295723(n)-A118658(n)` -/
def P13287437639002445164.Spec : Prop :=
  ∀ n, P13287437639002445164.a n = A295860 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13287437639002445164.correct : P13287437639002445164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295860] [A295860.P13287437639002445164.a, A295860.P3988941888924118526.a] [A118658, A118658.P8652943087803871292.a, A295723, A295723.P13283734477630448909.a]

end A295860

/-! ## A295860.P3162010986601268361

`A295723(n)-2*A212804(n)`
-/

namespace A295860.P3162010986601268361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n - 2 * A212804 n

end

end A295860.P3162010986601268361

namespace A295860

/-- `A295723(n)-2*A212804(n)` -/
def P3162010986601268361.Spec : Prop :=
  ∀ n, P3162010986601268361.a n = A295860 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3162010986601268361.correct : P3162010986601268361.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295860] [A295860.P3162010986601268361.a, A295860.P3988941888924118526.a] [A212804, A212804.P11720252403142705008.a, A295723, A295723.P13283734477630448909.a]

end A295860

/-! ## A295860.P3433838961205421429

`A295723(n)-Δ[2*A000045(n)]`
-/

namespace A295860.P3433838961205421429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n - (f1 (n + 1) - f1 n)

end

end A295860.P3433838961205421429

namespace A295860

/-- `A295723(n)-Δ[2*A000045(n)]` -/
def P3433838961205421429.Spec : Prop :=
  ∀ n, P3433838961205421429.a n = A295860 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3433838961205421429.correct : P3433838961205421429.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295860] [A295860.P3433838961205421429.f1, A295860.P3433838961205421429.a, A295860.P3988941888924118526.a] [A000045, A000045.P11838749114346432762.a, A295723, A295723.P13283734477630448909.a]

end A295860

/-! ## A295860.P13335179642421010106

`A000045(n)+A295723(n)-A000032(n)`
-/

namespace A295860.P13335179642421010106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A295723 n - A000032 n)

end

end A295860.P13335179642421010106

namespace A295860

/-- `A000045(n)+A295723(n)-A000032(n)` -/
def P13335179642421010106.Spec : Prop :=
  ∀ n, P13335179642421010106.a n = A295860 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13335179642421010106.correct : P13335179642421010106.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295860] [A295860.P13335179642421010106.a, A295860.P3988941888924118526.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A295723, A295723.P13283734477630448909.a]

end A295860

/-! ## A295860.P14037500514754798187

`A295727(n)+A295730(n)-A005672(n+1)`
-/

namespace A295860.P14037500514754798187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 n + (A295730 n - A005672 (n + 1))

end

end A295860.P14037500514754798187

namespace A295860

/-- `A295727(n)+A295730(n)-A005672(n+1)` -/
def P14037500514754798187.Spec : Prop :=
  ∀ n, P14037500514754798187.a n = A295860 n

end A295860

/-! ## A295860.P13583615893946567930

`A005672(n+1)+A295730(n)-A295728(n)`
-/

namespace A295860.P13583615893946567930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295730 n - A295728 n)

end

end A295860.P13583615893946567930

namespace A295860

/-- `A005672(n+1)+A295730(n)-A295728(n)` -/
def P13583615893946567930.Spec : Prop :=
  ∀ n, P13583615893946567930.a n = A295860 n

end A295860

/-! ## A295860.P6081200610933376288

`2*A295730(n)-A295735(n)`
-/

namespace A295860.P6081200610933376288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295730 n - A295735 n

end

end A295860.P6081200610933376288

namespace A295860

/-- `2*A295730(n)-A295735(n)` -/
def P6081200610933376288.Spec : Prop :=
  ∀ n, P6081200610933376288.a n = A295860 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6081200610933376288.correct : P6081200610933376288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295860] [A295860.P6081200610933376288.a, A295860.P3988941888924118526.a] [A295730, A295730.P16489745520247904694.a, A295735, A295735.P14099339525112978363.a]

end A295860

/-! ## A295860.P15911647875013983906

`A005672(n)+A295729(n)-A295728(n)`
-/

namespace A295860.P15911647875013983906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295729 n - A295728 n)

end

end A295860.P15911647875013983906

namespace A295860

/-- `A005672(n)+A295729(n)-A295728(n)` -/
def P15911647875013983906.Spec : Prop :=
  ∀ n, P15911647875013983906.a n = A295860 n

end A295860

/-! ## A295860.P15374275551689734470

`2*A295858(n)-A295861(n)`
-/

namespace A295860.P15374275551689734470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295858 n - A295861 n

end

end A295860.P15374275551689734470

namespace A295860

/-- `2*A295858(n)-A295861(n)` -/
def P15374275551689734470.Spec : Prop :=
  ∀ n, P15374275551689734470.a n = A295860 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15374275551689734470.correct : P15374275551689734470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295860] [A295860.P15374275551689734470.a, A295860.P3988941888924118526.a] [A295858, A295858.P17207784706792691384.a, A295861, A295861.P7273878213640617369.a]

end A295860

/-! ## A295860.P6034795087354003580

`A295735(n+1)-(A295728(n)+A005672(n))`
-/

namespace A295860.P6034795087354003580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) - (A295728 n + A005672 n)

end

end A295860.P6034795087354003580

namespace A295860

/-- `A295735(n+1)-(A295728(n)+A005672(n))` -/
def P6034795087354003580.Spec : Prop :=
  ∀ n, P6034795087354003580.a n = A295860 n

end A295860

/-! ## A295860.P10301632377625315982

`A295729(n+1)-(A295737(n)+A000045(n+1))`
-/

namespace A295860.P10301632377625315982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 (n + 1) - (A295737 n + A000045 (n + 1))

end

end A295860.P10301632377625315982

namespace A295860

/-- `A295729(n+1)-(A295737(n)+A000045(n+1))` -/
def P10301632377625315982.Spec : Prop :=
  ∀ n, P10301632377625315982.a n = A295860 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10301632377625315982.correct : P10301632377625315982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295860] [A295860.P10301632377625315982.a, A295860.P3988941888924118526.a] [A000045, A000045.P11838749114346432762.a, A295729, A295729.P6866657277444082549.a, A295737, A295737.P8369836296426354131.a]

end A295860

/-!
# A295861: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -2, a(1) = -1, a(2) = 0, a(3) = 1.

The programs for A295861, the canonical program `A295861.P7273878213640617369` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295861 has offset 0).

The definition of A295861 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295861.P7273878213640617369`, by `A295861.P7273878213640617369.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295861.P826942626457699142

`ogf((-2+x+7x^2)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295861.P826942626457699142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-2, 1, 7] [1, -1, -3, 2, 2] n

end

end A295861.P826942626457699142

namespace A295861

/-- `ogf((-2+x+7x^2)/(1-x-3x^2+2x^3+2x^4))` -/
def P826942626457699142.Spec : Prop :=
  ∀ n, P826942626457699142.a n = A295861 n

/-- Found by the tactic `generating_function`. -/
theorem P826942626457699142.correct : P826942626457699142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295861, Nat.add_sub_cancel, A295861.P826942626457699142.a, A295861.P7273878213640617369.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295861

/-! ## A295861.P7273878213640617369

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-2, a(1)=-1, a(2)=0, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295861

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P7273878213640617369.Spec : Prop :=
  ∀ n, P7273878213640617369.a n = A295861 n

theorem P7273878213640617369.correct : P7273878213640617369.Spec := by
  intro n
  simp only [A295861]

end A295861

/-! ## A295861.P9352491515078710507

`A295852(n)-A077957(n)`
-/

namespace A295861.P9352491515078710507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295852 n - A077957 n

end

end A295861.P9352491515078710507

namespace A295861

/-- `A295852(n)-A077957(n)` -/
def P9352491515078710507.Spec : Prop :=
  ∀ n, P9352491515078710507.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9352491515078710507.correct : P9352491515078710507.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P9352491515078710507.a, A295861.P7273878213640617369.a] [A077957, A077957.P5207507075211113912.a, A295852, A295852.P3131694768448593333.a]

end A295861

/-! ## A295861.P5382126157768459400

`A022120(n)-A164682(n+1)`
-/

namespace A295861.P5382126157768459400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022120 n - A164682 (n + 1)

end

end A295861.P5382126157768459400

namespace A295861

/-- `A022120(n)-A164682(n+1)` -/
def P5382126157768459400.Spec : Prop :=
  ∀ n, P5382126157768459400.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5382126157768459400.correct : P5382126157768459400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P5382126157768459400.a, A295861.P7273878213640617369.a] [A022120, A022120.P5426568397649837323.a, A164682, A164682.P417368197949800820.a, A000045, A000045.P11838749114346432762.a]

end A295861

/-! ## A295861.P3363983520811638920

`A295732(n+1)-A212804(n)`
-/

namespace A295861.P3363983520811638920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 (n + 1) - A212804 n

end

end A295861.P3363983520811638920

namespace A295861

/-- `A295732(n+1)-A212804(n)` -/
def P3363983520811638920.Spec : Prop :=
  ∀ n, P3363983520811638920.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3363983520811638920.correct : P3363983520811638920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P3363983520811638920.a, A295861.P7273878213640617369.a] [A212804, A212804.P11720252403142705008.a, A295732, A295732.P11054702197522957929.a]

end A295861

/-! ## A295861.P3583983916994377903

`2*A295858(n)-A295860(n)`
-/

namespace A295861.P3583983916994377903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295858 n - A295860 n

end

end A295861.P3583983916994377903

namespace A295861

/-- `2*A295858(n)-A295860(n)` -/
def P3583983916994377903.Spec : Prop :=
  ∀ n, P3583983916994377903.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3583983916994377903.correct : P3583983916994377903.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P3583983916994377903.a, A295861.P7273878213640617369.a] [A295858, A295858.P17207784706792691384.a, A295860, A295860.P3988941888924118526.a]

end A295861

/-! ## A295861.P3863425611836297577

`A295732(n+1)-Δ[A000045(n)]`
-/

namespace A295861.P3863425611836297577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 (n + 1) - (f1 (n + 1) - f1 n)

end

end A295861.P3863425611836297577

namespace A295861

/-- `A295732(n+1)-Δ[A000045(n)]` -/
def P3863425611836297577.Spec : Prop :=
  ∀ n, P3863425611836297577.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3863425611836297577.correct : P3863425611836297577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P3863425611836297577.f1, A295861.P3863425611836297577.a, A295861.P7273878213640617369.a] [A000045, A000045.P11838749114346432762.a, A295732, A295732.P11054702197522957929.a]

end A295861

/-! ## A295861.P16230501811625163799

`A295731(n+1)-A295727(n+1)`
-/

namespace A295861.P16230501811625163799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 (n + 1) - A295727 (n + 1)

end

end A295861.P16230501811625163799

namespace A295861

/-- `A295731(n+1)-A295727(n+1)` -/
def P16230501811625163799.Spec : Prop :=
  ∀ n, P16230501811625163799.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16230501811625163799.correct : P16230501811625163799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P16230501811625163799.a, A295861.P7273878213640617369.a] [A295727, A295727.P3336808629913119030.a, A295731, A295731.P5536216358514769439.a]

end A295861

/-! ## A295861.P9664860372585208716

`A295730(n)+A295731(n)-A005672(n)`
-/

namespace A295861.P9664860372585208716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 n + (A295731 n - A005672 n)

end

end A295861.P9664860372585208716

namespace A295861

/-- `A295730(n)+A295731(n)-A005672(n)` -/
def P9664860372585208716.Spec : Prop :=
  ∀ n, P9664860372585208716.a n = A295861 n

end A295861

/-! ## A295861.P5079564960044816796

`A295732(n)+A295729(n)-A005672(n)`
-/

namespace A295861.P5079564960044816796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 n + A295729 n - A005672 n

end

end A295861.P5079564960044816796

namespace A295861

/-- `A295732(n)+A295729(n)-A005672(n)` -/
def P5079564960044816796.Spec : Prop :=
  ∀ n, P5079564960044816796.a n = A295861 n

end A295861

/-! ## A295861.P4660654953013033192

`A295731(n)+A295729(n)-A005672(n+1)`
-/

namespace A295861.P4660654953013033192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 n + A295729 n - A005672 (n + 1)

end

end A295861.P4660654953013033192

namespace A295861

/-- `A295731(n)+A295729(n)-A005672(n+1)` -/
def P4660654953013033192.Spec : Prop :=
  ∀ n, P4660654953013033192.a n = A295861 n

end A295861

/-! ## A295861.P6902147146274636224

`A295732(n+1)+A000045(n)-A000045(n+1)`
-/

namespace A295861.P6902147146274636224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 (n + 1) + (A000045 n - A000045 (n + 1))

end

end A295861.P6902147146274636224

namespace A295861

/-- `A295732(n+1)+A000045(n)-A000045(n+1)` -/
def P6902147146274636224.Spec : Prop :=
  ∀ n, P6902147146274636224.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6902147146274636224.correct : P6902147146274636224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P6902147146274636224.a, A295861.P7273878213640617369.a] [A000045, A000045.P11838749114346432762.a, A295732, A295732.P11054702197522957929.a]

end A295861

/-! ## A295861.P16152066685339245502

`A295730(n+1)+A295729(n)-A000045(n+1)`
-/

namespace A295861.P16152066685339245502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A295729 n - A000045 (n + 1))

end

end A295861.P16152066685339245502

namespace A295861

/-- `A295730(n+1)+A295729(n)-A000045(n+1)` -/
def P16152066685339245502.Spec : Prop :=
  ∀ n, P16152066685339245502.a n = A295861 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16152066685339245502.correct : P16152066685339245502.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295861] [A295861.P16152066685339245502.a, A295861.P7273878213640617369.a] [A000045, A000045.P11838749114346432762.a, A295729, A295729.P6866657277444082549.a, A295730, A295730.P16489745520247904694.a]

end A295861

/-! ## A295861.P873156483392930265

`A295860(n+1)+A295859(n)-A000045(n+1)`
-/

namespace A295861.P873156483392930265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295860 (n + 1) + (A295859 n - A000045 (n + 1))

end

end A295861.P873156483392930265

namespace A295861

/-- `A295860(n+1)+A295859(n)-A000045(n+1)` -/
def P873156483392930265.Spec : Prop :=
  ∀ n, P873156483392930265.a n = A295861 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P873156483392930265.correct : P873156483392930265.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295861] [A295861.P873156483392930265.a, A295861.P7273878213640617369.a] [A000045, A000045.P11838749114346432762.a, A295859, A295859.P6355076545925341904.a, A295860, A295860.P3988941888924118526.a]

end A295861

/-! ## A295861.P15703776235085611826

`A295723(n+1)+A295723(n)-A295718(n+1)`
-/

namespace A295861.P15703776235085611826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 (n + 1) + (A295723 n - A295718 (n + 1))

end

end A295861.P15703776235085611826

namespace A295861

/-- `A295723(n+1)+A295723(n)-A295718(n+1)` -/
def P15703776235085611826.Spec : Prop :=
  ∀ n, P15703776235085611826.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15703776235085611826.correct : P15703776235085611826.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P15703776235085611826.a, A295861.P7273878213640617369.a] [A295718, A295718.P8205418940995138743.a, A295723, A295723.P13283734477630448909.a]

end A295861

/-! ## A295861.P18371409662789881215

`A005672(n+1)+A295735(n+1)-A000045(n+1)`
-/

namespace A295861.P18371409662789881215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295735 (n + 1) - A000045 (n + 1))

end

end A295861.P18371409662789881215

namespace A295861

/-- `A005672(n+1)+A295735(n+1)-A000045(n+1)` -/
def P18371409662789881215.Spec : Prop :=
  ∀ n, P18371409662789881215.a n = A295861 n

end A295861

/-! ## A295861.P5284938484329806365

`A005672(n+1)+A079284(n+1)-A295718(n+1)`
-/

namespace A295861.P5284938484329806365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A079284 (n + 1) - A295718 (n + 1))

end

end A295861.P5284938484329806365

namespace A295861

/-- `A005672(n+1)+A079284(n+1)-A295718(n+1)` -/
def P5284938484329806365.Spec : Prop :=
  ∀ n, P5284938484329806365.a n = A295861 n

end A295861

/-! ## A295861.P277080137575107493

`2*A295731(n)-A295735(n)`
-/

namespace A295861.P277080137575107493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295731 n - A295735 n

end

end A295861.P277080137575107493

namespace A295861

/-- `2*A295731(n)-A295735(n)` -/
def P277080137575107493.Spec : Prop :=
  ∀ n, P277080137575107493.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P277080137575107493.correct : P277080137575107493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P277080137575107493.a, A295861.P7273878213640617369.a] [A295731, A295731.P5536216358514769439.a, A295735, A295735.P14099339525112978363.a]

end A295861

/-! ## A295861.P1215929237473224071

`A295728(n+3)-A295717(n+1)`
-/

namespace A295861.P1215929237473224071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 (n + 3) - A295717 (n + 1)

end

end A295861.P1215929237473224071

namespace A295861

/-- `A295728(n+3)-A295717(n+1)` -/
def P1215929237473224071.Spec : Prop :=
  ∀ n, P1215929237473224071.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1215929237473224071.correct : P1215929237473224071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P1215929237473224071.a, A295861.P7273878213640617369.a] [A295717, A295717.P13414992717580965932.a, A295728, A295728.P2238248468902708364.a]

end A295861

/-! ## A295861.P992167041046787046

`A295735(n+1)+A295729(n)-A295723(n)`
-/

namespace A295861.P992167041046787046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) + A295729 n - A295723 n

end

end A295861.P992167041046787046

namespace A295861

/-- `A295735(n+1)+A295729(n)-A295723(n)` -/
def P992167041046787046.Spec : Prop :=
  ∀ n, P992167041046787046.a n = A295861 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P992167041046787046.correct : P992167041046787046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295861] [A295861.P992167041046787046.a, A295861.P7273878213640617369.a] [A295723, A295723.P13283734477630448909.a, A295729, A295729.P6866657277444082549.a, A295735, A295735.P14099339525112978363.a]

end A295861

/-!
# A295862: Solution of the complementary equation a(n) = a(n-1) + a(n-2) + b(n), where a(0) = 1, a(1) = 3, b(0) = 2, b(1) = 4, b(2) = 5, and (a(n)) and (b(n)) are increasing complementary sequences.

The programs for A295862, there is no canonical definition to state claims against.
-/

/-! ## A295862.P8115463353220025978

`A000027(A294548(n)+n-A000045(n))+1-A212804(n)`
-/

namespace A295862.P8115463353220025978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (A294548 n + ((n : ℤ) - A000045 n)).toNat + 1 - A212804 n

end

end A295862.P8115463353220025978

/-! ## A295862.P14203334670113546559

`A295964(n)+A023443(A212804(n))`
-/

namespace A295862.P14203334670113546559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295964 n + A023443 (A212804 n).toNat

end

end A295862.P14203334670113546559

/-! ## A295862.P10938489719308669019

`A295956(n)+A024000(A212804(n))`
-/

namespace A295862.P10938489719308669019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295956 n + A024000 (A212804 n).toNat

end

end A295862.P10938489719308669019

/-!
# A295863: Number of ordered pairs of length-n mutually overlapping binary strings.

The programs for A295863, there is no canonical definition to state claims against.
-/

/-! ## A295863.P6604698518741844624

`A108248(A169797(n+1))`
-/

namespace A295863.P6604698518741844624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108248 (A169797 (n + 1)).toNat

end

end A295863.P6604698518741844624

/-!
# A295864: a(n) = hypergeom([-n, -n], [1], 1) * n! / (floor(n/2)!)^2.

The programs for A295864, the canonical program `A295864.P828657620155617513` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295864 has offset 0).

The definition of A295864 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295864.P828657620155617513

`A000984(n)*A056040(n)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A295864

/-- `A000984(n)*A056040(n)` -/
def P828657620155617513.Spec : Prop :=
  ∀ n, P828657620155617513.a n = A295864 n

theorem P828657620155617513.correct : P828657620155617513.Spec := by
  intro n
  simp only [A295864]

end A295864

/-! ## A295864.P9235226504283830058

`(2*n)!/(n!*floor(n/2)!²)`
-/

namespace A295864.P9235226504283830058
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n) : ℚ) / (Nat.factorial n * Nat.factorial ⌊(n : ℚ) / 2⌋.toNat ^ 2 : ℚ)

end

end A295864.P9235226504283830058

namespace A295864

/-- `(2*n)!/(n!*floor(n/2)!²)` -/
def P9235226504283830058.Spec : Prop :=
  ∀ n, P9235226504283830058.a n = (A295864 n : ℚ)

end A295864

/-! ## A295864.P15078117760767469439

`C(2*n, n)*A056040(n)`
-/

namespace A295864.P15078117760767469439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n) n : ℤ) * A056040 n

end

end A295864.P15078117760767469439

namespace A295864

/-- `C(2*n, n)*A056040(n)` -/
def P15078117760767469439.Spec : Prop :=
  ∀ n, P15078117760767469439.a n = A295864 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15078117760767469439.correct : P15078117760767469439.Spec := by
  sequence_tactic Tactics.offset_window_closers [A295864] [A295864.P15078117760767469439.a, A295864.P828657620155617513.a] []

end A295864

/-! ## A295864.P6370942788085702552

`record[A081668(n)]*A056040(n)`
-/

namespace A295864.P6370942788085702552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081668 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A056040 n

end

end A295864.P6370942788085702552

namespace A295864

/-- `record[A081668(n)]*A056040(n)` -/
def P6370942788085702552.Spec : Prop :=
  ∀ n, P6370942788085702552.a n = A295864 n

end A295864

/-! ## A295864.P6671154139561946181

`record[A089849(n)]*A056040(n)`
-/

namespace A295864.P6671154139561946181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089849 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A056040 n

end

end A295864.P6671154139561946181

namespace A295864

/-- `record[A089849(n)]*A056040(n)` -/
def P6671154139561946181.Spec : Prop :=
  ∀ n, P6671154139561946181.a n = A295864 n

end A295864

/-! ## A295864.P10406532159781076912

`record[A126869(n)]*A056040(n)`
-/

namespace A295864.P10406532159781076912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A056040 n

end

end A295864.P10406532159781076912

namespace A295864

/-- `record[A126869(n)]*A056040(n)` -/
def P10406532159781076912.Spec : Prop :=
  ∀ n, P10406532159781076912.a n = A295864 n

end A295864

/-! ## A295864.P17429981968880176286

`record[A126930(n)]*A056040(n)`
-/

namespace A295864.P17429981968880176286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126930 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A056040 n

end

end A295864.P17429981968880176286

namespace A295864

/-- `record[A126930(n)]*A056040(n)` -/
def P17429981968880176286.Spec : Prop :=
  ∀ n, P17429981968880176286.a n = A295864 n

end A295864

/-! ## A295864.P16088496718728862314

`A001405(2*n)*A056040(n)`
-/

namespace A295864.P16088496718728862314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 (2 * n) * A056040 n

end

end A295864.P16088496718728862314

namespace A295864

/-- `A001405(2*n)*A056040(n)` -/
def P16088496718728862314.Spec : Prop :=
  ∀ n, P16088496718728862314.a n = A295864 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16088496718728862314.correct : P16088496718728862314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295864] [A295864.P16088496718728862314.a, A295864.P828657620155617513.a] [A000984, A000984.P7946844122574426130.a, A001405, A001405.P5205018418992951678.a, A056040, A056040.P782074390748687976.a]

end A295864

/-! ## A295864.P10715615222154657836

`A056040(2*n)*A056040(n)`
-/

namespace A295864.P10715615222154657836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (2 * n) * A056040 n

end

end A295864.P10715615222154657836

namespace A295864

/-- `A056040(2*n)*A056040(n)` -/
def P10715615222154657836.Spec : Prop :=
  ∀ n, P10715615222154657836.a n = A295864 n

end A295864

/-! ## A295864.P7800014465050034270

`(A275329(n)-A057977(n))*A000984(n)`
-/

namespace A295864.P7800014465050034270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A275329 n - A057977 n) * A000984 n

end

end A295864.P7800014465050034270

namespace A295864

/-- `(A275329(n)-A057977(n))*A000984(n)` -/
def P7800014465050034270.Spec : Prop :=
  ∀ n, P7800014465050034270.a n = A295864 n

end A295864

/-! ## A295864.P14496424930411392117

`A000984(n)*A008619(n)*A057977(n)`
-/

namespace A295864.P14496424930411392117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n * A008619 n * A057977 n

end

end A295864.P14496424930411392117

namespace A295864

/-- `A000984(n)*A008619(n)*A057977(n)` -/
def P14496424930411392117.Spec : Prop :=
  ∀ n, P14496424930411392117.a n = A295864 n

end A295864

/-! ## A295864.P9981508633212049723

`A000984(n)/A180000(n)*A003418(n)`
-/

namespace A295864.P9981508633212049723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000984 n : ℚ) / (A180000 n : ℚ) * (A003418 n : ℚ)

end

end A295864.P9981508633212049723

namespace A295864

/-- `A000984(n)/A180000(n)*A003418(n)` -/
def P9981508633212049723.Spec : Prop :=
  ∀ n, P9981508633212049723.a n = (A295864 n : ℚ)

end A295864

/-! ## A295864.P17246551153865087571

`A000984(n)*A003418(n)/A180000(n)`
-/

namespace A295864.P17246551153865087571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000984 n * A003418 n : ℚ) / (A180000 n : ℚ)

end

end A295864.P17246551153865087571

namespace A295864

/-- `A000984(n)*A003418(n)/A180000(n)` -/
def P17246551153865087571.Spec : Prop :=
  ∀ n, P17246551153865087571.a n = (A295864 n : ℚ)

end A295864

/-!
# A295865: Numbers k, the smallest of at least 4 consecutive numbers x, for which phi(x) <= phi(x+1).

The programs for A295865, there is no canonical definition to state claims against.
-/

/-! ## A295865.P14667985689832599252

`eq[A109606(2*(n+1)), A136548(A008619(n))]`
-/

namespace A295865.P14667985689832599252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136548 (A008619 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A295865.P14667985689832599252

/-!
# A295866: Number of decimal digits in the number of partitions of n.

The programs for A295866, there is no canonical definition to state claims against.
-/

/-! ## A295866.P926271110573403317

`A055642(A000041(n))`
-/

namespace A295866.P926271110573403317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A000041 n).toNat

end

end A295866.P926271110573403317

/-! ## A295866.P8837754402109098188

`fp[A072212(n+1)]+1`
-/

namespace A295866.P8837754402109098188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072212 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A295866.P8837754402109098188

/-! ## A295866.P14096849944560692571

`∑{digits}[A000041(n), C(#, #)]`
-/

namespace A295866.P14096849944560692571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => Nat.choose x x).sum

end

end A295866.P14096849944560692571

/-! ## A295866.P8644070434977716439

`∑{digits}[∑[A002865(n)], C(#, #)]`
-/

namespace A295866.P8644070434977716439
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => Nat.choose x x).sum

end

end A295866.P8644070434977716439

/-! ## A295866.P10865846278074620481

`∑{digits}[A000041(n), A052307(#)]`
-/

namespace A295866.P10865846278074620481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A052307 x).sum

end

end A295866.P10865846278074620481

/-! ## A295866.P3423743469631294786

`∑{digits}[A000041(n), A053632(#)]`
-/

namespace A295866.P3423743469631294786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A053632 x).sum

end

end A295866.P3423743469631294786

/-! ## A295866.P11710196350105055243

`∑{digits}[A000041(n), A114295(#)]`
-/

namespace A295866.P11710196350105055243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A114295 x).sum

end

end A295866.P11710196350105055243

/-! ## A295866.P2118644845455667350

`∑{digits}[A000041(n), A136522(#)]`
-/

namespace A295866.P2118644845455667350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A136522 x).sum

end

end A295866.P2118644845455667350

/-! ## A295866.P14607427394029818637

`∑{digits}[A000041(n), A178401(#)]`
-/

namespace A295866.P14607427394029818637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A178401 x).sum

end

end A295866.P14607427394029818637

/-! ## A295866.P17818086978823426277

`∑{digits}[A000041(n), A350514(#)]`
-/

namespace A295866.P17818086978823426277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A350514 x).sum

end

end A295866.P17818086978823426277

/-! ## A295866.P9999522003191490484

`∑{digits}[A000065(n), A366426(#)]`
-/

namespace A295866.P9999522003191490484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A366426 x).sum

end

end A295866.P9999522003191490484

/-! ## A295866.P15814219532685431229

`∑{digits}[A000041(n), A394211(#)]`
-/

namespace A295866.P15814219532685431229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A394211 x).sum

end

end A295866.P15814219532685431229

/-! ## A295866.P17150199811382434689

`∑{digits}[A000041(n), A000041(A036640(#))]`
-/

namespace A295866.P17150199811382434689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000041 (A036640 x).toNat).sum

end

end A295866.P17150199811382434689

/-! ## A295866.P11986564791706104974

`∑{digits}[A000041(n), A000041(A057814(#))]`
-/

namespace A295866.P11986564791706104974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000041 (A057814 x).toNat).sum

end

end A295866.P11986564791706104974

/-! ## A295866.P8719662529808280517

`∑{digits}[A000041(n), A000041(A129175(#))]`
-/

namespace A295866.P8719662529808280517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000041 (A129175 x).toNat).sum

end

end A295866.P8719662529808280517

/-! ## A295866.P5221928819585696717

`∑{digits}[A000041(n), A000041(A247049(#))]`
-/

namespace A295866.P5221928819585696717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000041 (A247049 x).toNat).sum

end

end A295866.P5221928819585696717

/-! ## A295866.P7622190480351524920

`∑{digits}[A000065(n), A000009(A326592(#))]`
-/

namespace A295866.P7622190480351524920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000009 (A326592 x).toNat).sum

end

end A295866.P7622190480351524920

/-! ## A295866.P4479550502337271017

`∑{digits}[A000065(n), A000009(A326593(#))]`
-/

namespace A295866.P4479550502337271017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000065 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000009 (A326593 x).toNat).sum

end

end A295866.P4479550502337271017

/-! ## A295866.P12790501721336888855

`fp[A097984(n+1)+1]+1`
-/

namespace A295866.P12790501721336888855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097984 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A295866.P12790501721336888855

/-!
# A295867: Numbers of the form A000217(n)*A007494(n) that are divisible by 3.

The programs for A295867, the canonical program `A295867.P8913751111726183930` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295867 has offset 0).

The definition of A295867 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8334 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295867.P8913751111726183930

`A000217(A047248(n+1))*A007494(A047248(n+1))`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A295867

/-- `A000217(A047248(n+1))*A007494(A047248(n+1))` -/
def P8913751111726183930.Spec : Prop :=
  ∀ n, P8913751111726183930.a n = A295867 n

theorem P8913751111726183930.correct : P8913751111726183930.Spec := by
  intro n
  simp only [A295867]

end A295867

/-! ## A295867.P3878750547130740649

`∩[3*n, ∑[n]*A007494(n)]`
-/

namespace A295867.P3878750547130740649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) * A007494 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295867.P3878750547130740649

namespace A295867

/-- `∩[3*n, ∑[n]*A007494(n)]` -/
def P3878750547130740649.Spec : Prop :=
  ∀ n, (P3878750547130740649.a n : ℤ) = A295867 n

end A295867

/-!
# A295868: Initial digit of the number of partitions of n.

The programs for A295868, there is no canonical definition to state claims against.
-/

/-! ## A295868.P4057582399285680463

`A000030(A000041(n))`
-/

namespace A295868.P4057582399285680463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 (A000041 n).toNat

end

end A295868.P4057582399285680463

/-! ## A295868.P4862362251578290303

`A004089(n)%10`
-/

namespace A295868.P4862362251578290303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004089 n) 10

end

end A295868.P4862362251578290303

/-! ## A295868.P12721009345523246028

`A004086(A092885(n))%10`
-/

namespace A295868.P12721009345523246028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004086 (A092885 n).toNat) 10

end

end A295868.P12721009345523246028

/-! ## A295868.P4683376736195774013

`A004086(A213598(n))%10`
-/

namespace A295868.P4683376736195774013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004086 (A213598 n).toNat) 10

end

end A295868.P4683376736195774013

/-! ## A295868.P4004191507653940359

`A004086(A330643(n))%10`
-/

namespace A295868.P4004191507653940359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004086 (A330643 n).toNat) 10

end

end A295868.P4004191507653940359

/-!
# A295869: Numbers not divisible by 2, 3 or 5 (A007775) with digital root 8.

The programs for A295869, the canonical program `A295869.P6397127444826271320` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295869 has offset 1).

The definition of A295869 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295869.P5704630994788737107

`ogf((17+36x+18x^2+18x^3+x^4)/(1-x-x^4+x^5))`
-/

namespace A295869.P5704630994788737107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [17, 36, 18, 18, 1] [1, -1, 0, 0, -1, 1] n

end

end A295869.P5704630994788737107

namespace A295869

/-- `ogf((17+36x+18x^2+18x^3+x^4)/(1-x-x^4+x^5))` -/
def P5704630994788737107.Spec : Prop :=
  ∀ n, P5704630994788737107.a n = A295869 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5704630994788737107.correct : P5704630994788737107.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295869, Nat.add_sub_cancel, A295869.P5704630994788737107.a, A295869.P6397127444826271320.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295869

/-! ## A295869.P6397127444826271320

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=17, a(1)=53, a(2)=71, a(3)=89, a(4)=107`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295869

/-- `a(n-1)+a(n-4)-a(n-5)` -/
def P6397127444826271320.Spec : Prop :=
  ∀ n, P6397127444826271320.a n = A295869 (n + 1)

theorem P6397127444826271320.correct : P6397127444826271320.Spec := by
  intro n
  simp only [A295869, Nat.add_sub_cancel]

end A295869

/-! ## A295869.P8656594810104803805

`A301628(1+n)+10`
-/

namespace A295869.P8656594810104803805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301628 (1 + n) + 10

end

end A295869.P8656594810104803805

namespace A295869

/-- `A301628(1+n)+10` -/
def P8656594810104803805.Spec : Prop :=
  ∀ n, P8656594810104803805.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P12600613106495773025

`18*(A110655(n)+n+1)-1`
-/

namespace A295869.P12600613106495773025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * (A110655 n + (n + 1 : ℤ)) - 1

end

end A295869.P12600613106495773025

namespace A295869

/-- `18*(A110655(n)+n+1)-1` -/
def P12600613106495773025.Spec : Prop :=
  ∀ n, P12600613106495773025.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P4138124267260056017

`3*6*A047207(n+2)-1`
-/

namespace A295869.P4138124267260056017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (6 * A047207 (n + 2)) - 1

end

end A295869.P4138124267260056017

namespace A295869

/-- `3*6*A047207(n+2)-1` -/
def P4138124267260056017.Spec : Prop :=
  ∀ n, P4138124267260056017.a n = A295869 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4138124267260056017.correct : P4138124267260056017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295869] [A295869.P4138124267260056017.a, A295869.P6397127444826271320.a] [A047207, A047207.P5182596554560112218.a]

end A295869

/-! ## A295869.P9057529674713712594

`3*3*A045572(n+2)-10`
-/

namespace A295869.P9057529674713712594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (3 * A045572 (n + 2)) - 10

end

end A295869.P9057529674713712594

namespace A295869

/-- `3*3*A045572(n+2)-10` -/
def P9057529674713712594.Spec : Prop :=
  ∀ n, P9057529674713712594.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P8339980835411547653

`A239129(A047207(n+2))`
-/

namespace A295869.P8339980835411547653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239129 (A047207 (n + 2)).toNat

end

end A295869.P8339980835411547653

namespace A295869

/-- `A239129(A047207(n+2))` -/
def P8339980835411547653.Spec : Prop :=
  ∀ n, P8339980835411547653.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P17405993903337664421

`A017257(A045572(n+2)-2)`
-/

namespace A295869.P17405993903337664421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017257 (A045572 (n + 2) - 2).toNat

end

end A295869.P17405993903337664421

namespace A295869

/-- `A017257(A045572(n+2)-2)` -/
def P17405993903337664421.Spec : Prop :=
  ∀ n, P17405993903337664421.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P1295717885486181449

`filter[A017257(n), A162289(#)]`
-/

namespace A295869.P1295717885486181449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017257 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162289 (f1 j).toNat = 1) n)

end

end A295869.P1295717885486181449

namespace A295869

/-- `filter[A017257(n), A162289(#)]` -/
def P1295717885486181449.Spec : Prop :=
  ∀ n, P1295717885486181449.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P18058902819378078453

`filter[A239129(n+1), A011558(#)]`
-/

namespace A295869.P18058902819378078453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239129 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A295869.P18058902819378078453

namespace A295869

/-- `filter[A239129(n+1), A011558(#)]` -/
def P18058902819378078453.Spec : Prop :=
  ∀ n, P18058902819378078453.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P16819354322370971220

`filter[A239129(n+1), A162289(#)]`
-/

namespace A295869.P16819354322370971220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239129 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162289 (f1 j).toNat = 1) n)

end

end A295869.P16819354322370971220

namespace A295869

/-- `filter[A239129(n+1), A162289(#)]` -/
def P16819354322370971220.Spec : Prop :=
  ∀ n, P16819354322370971220.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P8296303244618531618

`filter[A017257(2*n+1), A011558(#)]`
-/

namespace A295869.P8296303244618531618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017257 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A295869.P8296303244618531618

namespace A295869

/-- `filter[A017257(2*n+1), A011558(#)]` -/
def P8296303244618531618.Spec : Prop :=
  ∀ n, P8296303244618531618.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P17803438848987891528

`filter[A373864(2*n+1), A011558(#)]`
-/

namespace A295869.P17803438848987891528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373864 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A295869.P17803438848987891528

namespace A295869

/-- `filter[A373864(2*n+1), A011558(#)]` -/
def P17803438848987891528.Spec : Prop :=
  ∀ n, P17803438848987891528.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P6305935264820760871

`filter[A373864(2*n+1), A162289(#)]`
-/

namespace A295869.P6305935264820760871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373864 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162289 (f1 j).toNat = 1) n)

end

end A295869.P6305935264820760871

namespace A295869

/-- `filter[A373864(2*n+1), A162289(#)]` -/
def P6305935264820760871.Spec : Prop :=
  ∀ n, P6305935264820760871.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P6244105036744396140

`filter[A274406(n+2), A162289(#)]`
-/

namespace A295869.P6244105036744396140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274406 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162289 (f1 j).toNat = 1) n)

end

end A295869.P6244105036744396140

namespace A295869

/-- `filter[A274406(n+2), A162289(#)]` -/
def P6244105036744396140.Spec : Prop :=
  ∀ n, P6244105036744396140.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P16190229905979567476

`filter[A056020(2*(n+1)), A162289(#)]`
-/

namespace A295869.P16190229905979567476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056020 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162289 (f1 j).toNat = 1) n)

end

end A295869.P16190229905979567476

namespace A295869

/-- `filter[A056020(2*(n+1)), A162289(#)]` -/
def P16190229905979567476.Spec : Prop :=
  ∀ n, P16190229905979567476.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P10105538318771214462

`filter[A166524(2*(n+1)), A162289(#)]`
-/

namespace A295869.P10105538318771214462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166524 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162289 (f1 j).toNat = 1) n)

end

end A295869.P10105538318771214462

namespace A295869

/-- `filter[A166524(2*(n+1)), A162289(#)]` -/
def P10105538318771214462.Spec : Prop :=
  ∀ n, P10105538318771214462.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P14002907571952983110

`filter[A168409(2*n+1), A162289(#)]`
-/

namespace A295869.P14002907571952983110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168409 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162289 (f1 j).toNat = 1) n)

end

end A295869.P14002907571952983110

namespace A295869

/-- `filter[A168409(2*n+1), A162289(#)]` -/
def P14002907571952983110.Spec : Prop :=
  ∀ n, P14002907571952983110.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P15985139619870323264

`filter[A253195(2*(n+1)), A162289(#)]`
-/

namespace A295869.P15985139619870323264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253195 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A162289 (f1 j).toNat = 1) n)

end

end A295869.P15985139619870323264

namespace A295869

/-- `filter[A253195(2*(n+1)), A162289(#)]` -/
def P15985139619870323264.Spec : Prop :=
  ∀ n, P15985139619870323264.a n = A295869 (n + 1)

end A295869

/-! ## A295869.P1512786913251770371

`∩[A017257(n), A070884(n)]`
-/

namespace A295869.P1512786913251770371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017257 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070884 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295869.P1512786913251770371

namespace A295869

/-- `∩[A017257(n), A070884(n)]` -/
def P1512786913251770371.Spec : Prop :=
  ∀ n, (P1512786913251770371.a n : ℤ) = A295869 (n + 1)

end A295869

/-!
# A295870: a(n) = binomial(3n,n)*CQC(n), where CQC(n) = A005721(n) = A005190(2n) is a central quadrinomial coefficient.

The programs for A295870, the canonical program `A295870.P251264712576434082` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295870 has offset 0).

The definition of A295870 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295870.P251264712576434082

`A005809(n)*A005721(n)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A295870

/-- `A005809(n)*A005721(n)` -/
def P251264712576434082.Spec : Prop :=
  ∀ n, P251264712576434082.a n = A295870 n

theorem P251264712576434082.correct : P251264712576434082.Spec := by
  intro n
  simp only [A295870]

end A295870

/-! ## A295870.P8362186116372073398

`A005190(2*n)*A005809(n)`
-/

namespace A295870.P8362186116372073398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005190 (2 * n) * A005809 n

end

end A295870.P8362186116372073398

namespace A295870

/-- `A005190(2*n)*A005809(n)` -/
def P8362186116372073398.Spec : Prop :=
  ∀ n, P8362186116372073398.a n = A295870 n

end A295870

/-! ## A295870.P7495051907550365567

`A005809(n)*A008287(A033580(n))`
-/

namespace A295870.P7495051907550365567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005809 n * A008287 (A033580 n).toNat

end

end A295870.P7495051907550365567

namespace A295870

/-- `A005809(n)*A008287(A033580(n))` -/
def P7495051907550365567.Spec : Prop :=
  ∀ n, P7495051907550365567.a n = A295870 n

end A295870

/-! ## A295870.P16616757855898477180

`A005809(n)*A163269(A167614(n+1)+1)`
-/

namespace A295870.P16616757855898477180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005809 n * A163269 (A167614 (n + 1) + 1).toNat

end

end A295870.P16616757855898477180

namespace A295870

/-- `A005809(n)*A163269(A167614(n+1)+1)` -/
def P16616757855898477180.Spec : Prop :=
  ∀ n, P16616757855898477180.a n = A295870 n

end A295870

/-! ## A295870.P4310158961214467558

`A005809(n)*A008287(2*n*A016777(n))`
-/

namespace A295870.P4310158961214467558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005809 n * A008287 (2 * ((n : ℤ) * A016777 n)).toNat

end

end A295870.P4310158961214467558

namespace A295870

/-- `A005809(n)*A008287(2*n*A016777(n))` -/
def P4310158961214467558.Spec : Prop :=
  ∀ n, P4310158961214467558.a n = A295870 n

end A295870

/-!
# A295871: a(n) = numerator(hypergeom([-n, 1/2], [1], 1)*hypergeom([-floor(n/2), (-1)^n/2], [1], 1)).

The programs for A295871, there is no canonical definition to state claims against.
-/

/-! ## A295871.P8071211987208659621

`∏[abs(1-2*n)]/A095987(n)²`
-/

namespace A295871.P8071211987208659621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (2 * n : ℤ)|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A095987 n ^ 2 : ℚ)

end

end A295871.P8071211987208659621

/-! ## A295871.P6693037452042308026

`A001790(n)*A163590(n)`
-/

namespace A295871.P6693037452042308026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 n * A163590 n

end

end A295871.P6693037452042308026

/-! ## A295871.P7393691678744329344

`sqrt(A038534(n))*A163590(n)`
-/

namespace A295871.P7393691678744329344
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A038534 n : ℝ) * (A163590 n : ℝ)

end

end A295871.P7393691678744329344

/-! ## A295871.P10852465415960180491

`A163590(n)*A180955(∑[n])`
-/

namespace A295871.P10852465415960180491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163590 n * A180955 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A295871.P10852465415960180491

/-! ## A295871.P7824220871749154965

`A036069(2*n)*A163590(n)`
-/

namespace A295871.P7824220871749154965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036069 (2 * n) * A163590 n

end

end A295871.P7824220871749154965

/-!
# A295873: Number of permutations of length n which avoid the patterns 1342, 2413, 3124 and 3142.

The programs for A295873, the canonical program `A295873.P12902730147949224050` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295873 has offset 0).

The definition of A295873 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295873.P13566076136930009679

`ogf((1-6x+11x^2-6x^3+x^4)/(1-7x+16x^2-14x^3+5x^4-x^5))`
-/

namespace A295873.P13566076136930009679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 11, -6, 1] [1, -7, 16, -14, 5, -1] n

end

end A295873.P13566076136930009679

namespace A295873

/-- `ogf((1-6x+11x^2-6x^3+x^4)/(1-7x+16x^2-14x^3+5x^4-x^5))` -/
def P13566076136930009679.Spec : Prop :=
  ∀ n, P13566076136930009679.a n = A295873 n

/-- Found by the tactic `generating_function`. -/
theorem P13566076136930009679.correct : P13566076136930009679.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295873, Nat.add_sub_cancel, A295873.P13566076136930009679.a, A295873.P12902730147949224050.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295873

/-! ## A295873.P12902730147949224050

`7*a(n-1)-16*a(n-2)+14*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=6, a(4)=20`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295873

/-- `7*a(n-1)-16*a(n-2)+14*a(n-3)-5*a(n-4)+a(n-5)` -/
def P12902730147949224050.Spec : Prop :=
  ∀ n, P12902730147949224050.a n = A295873 n

theorem P12902730147949224050.correct : P12902730147949224050.Spec := by
  intro n
  simp only [A295873]

end A295873

/-! ## A295873.P3888968027903221990

`A060384(∑[2*A113300(n)])`
-/

namespace A295873.P3888968027903221990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A113300 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060384 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A295873.P3888968027903221990

namespace A295873

/-- `A060384(∑[2*A113300(n)])` -/
def P3888968027903221990.Spec : Prop :=
  ∀ n, P3888968027903221990.a n = A295873 n

end A295873

/-! ## A295873.P6918931088756645707

`A138999(A395808(n)+A149955(n))`
-/

namespace A295873.P6918931088756645707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138999 (A395808 n + A149955 n).toNat

end

end A295873.P6918931088756645707

namespace A295873

/-- `A138999(A395808(n)+A149955(n))` -/
def P6918931088756645707.Spec : Prop :=
  ∀ n, P6918931088756645707.a n = A295873 n

end A295873

/-!
# A295875: Let p = A295895(n) = parity of the binary weight of A005940(1+n). If A005940(1+n) is a square or twice a square (in A028982) then a(n) = 1 - p, otherwise a(n) = p.

The programs for A295875, the canonical program `A295875.P17529281261708969201` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295875 has offset 0).

The definition of A295875 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295875.P17529281261708969201

`A295297(A005940(1+n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A295875

/-- `A295297(A005940(1+n))` -/
def P17529281261708969201.Spec : Prop :=
  ∀ n, P17529281261708969201.a n = A295875 n

theorem P17529281261708969201.correct : P17529281261708969201.Spec := by
  intro n
  simp only [A295875]

end A295875

/-! ## A295875.P14317628116761079368

`and(1, A324348(n))`
-/

namespace A295875.P14317628116761079368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A324348 n)

end

end A295875.P14317628116761079368

namespace A295875

/-- `and(1, A324348(n))` -/
def P14317628116761079368.Spec : Prop :=
  ∀ n, P14317628116761079368.a n = A295875 n

end A295875

/-! ## A295875.P10987891741541148

`xor(A295895(n), A295896(n))`
-/

namespace A295875.P10987891741541148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A295895 n) (A295896 n)

end

end A295875.P10987891741541148

namespace A295875

/-- `xor(A295895(n), A295896(n))` -/
def P10987891741541148.Spec : Prop :=
  ∀ n, P10987891741541148.a n = A295875 n

end A295875

/-! ## A295875.P13206874105712699046

`and(1, A324055(n)+A295894(n))`
-/

namespace A295875.P13206874105712699046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A324055 n + A295894 n)

end

end A295875.P13206874105712699046

namespace A295875

/-- `and(1, A324055(n)+A295894(n))` -/
def P13206874105712699046.Spec : Prop :=
  ∀ n, P13206874105712699046.a n = A295875 n

end A295875

/-! ## A295875.P9286921236138390240

`(A007528(n+1)*(A324348(n)+1)-1)²%4`
-/

namespace A295875.P9286921236138390240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A007528 (n + 1) * (A324348 n + 1) - 1) ^ 2) 4

end

end A295875.P9286921236138390240

namespace A295875

/-- `(A007528(n+1)*(A324348(n)+1)-1)²%4` -/
def P9286921236138390240.Spec : Prop :=
  ∀ n, P9286921236138390240.a n = A295875 n

end A295875

/-! ## A295875.P2338052813209531823

`(A115591(n+1)*(A324348(n)+1)-1)²%4`
-/

namespace A295875.P2338052813209531823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A115591 (n + 1) * (A324348 n + 1) - 1) ^ 2) 4

end

end A295875.P2338052813209531823

namespace A295875

/-- `(A115591(n+1)*(A324348(n)+1)-1)²%4` -/
def P2338052813209531823.Spec : Prop :=
  ∀ n, P2338052813209531823.a n = A295875 n

end A295875

/-! ## A295875.P3632611198291814341

`(A324695(n+1)*(A324348(n)+1)-1)²%4`
-/

namespace A295875.P3632611198291814341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A324695 (n + 1) * (A324348 n + 1) - 1) ^ 2) 4

end

end A295875.P3632611198291814341

namespace A295875

/-- `(A324695(n+1)*(A324348(n)+1)-1)²%4` -/
def P3632611198291814341.Spec : Prop :=
  ∀ n, P3632611198291814341.a n = A295875 n

end A295875

/-! ## A295875.P7999052905172093629

`(A003309(n+4)*(A324348(n)+1)-1)²%4`
-/

namespace A295875.P7999052905172093629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((A003309 (n + 4) * (A324348 n + 1) - 1) ^ 2) 4

end

end A295875.P7999052905172093629

namespace A295875

/-- `(A003309(n+4)*(A324348(n)+1)-1)²%4` -/
def P7999052905172093629.Spec : Prop :=
  ∀ n, P7999052905172093629.a n = A295875 n

end A295875

/-! ## A295875.P6129055542113091772

`A000035(A295896(n)+A295894(n))`
-/

namespace A295875.P6129055542113091772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A295896 n + A295894 n).toNat

end

end A295875.P6129055542113091772

namespace A295875

/-- `A000035(A295896(n)+A295894(n))` -/
def P6129055542113091772.Spec : Prop :=
  ∀ n, P6129055542113091772.a n = A295875 n

end A295875

/-!
# A295876: Restricted growth sequence transform of A023900, Product_{p|n} (1-p).

The programs for A295876, there is no canonical definition to state claims against.
-/

/-! ## A295876.P5114707539361245502

`A285329(A393923(n+1))+1`
-/

namespace A295876.P5114707539361245502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285329 (A393923 (n + 1)).toNat + 1

end

end A295876.P5114707539361245502

/-! ## A295876.P6112681577540880765

`A285329((n+1)^3)+1`
-/

namespace A295876.P6112681577540880765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285329 ((n + 1) ^ 3) + 1

end

end A295876.P6112681577540880765

/-!
# A295877: Restricted growth sequence transform of A173557, Product_{p|n} (p-1).

The programs for A295877, there is no canonical definition to state claims against.
-/

/-! ## A295877.P4846612839501858522

`A286610(A007947(n+1))%A000053(n+2)`
-/

namespace A295877.P4846612839501858522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A286610 (A007947 (n + 1)).toNat) (A000053 (n + 2))

end

end A295877.P4846612839501858522

/-! ## A295877.P1338071044495317116

`A286610(A007947(n+1)%A126269(n+3))`
-/

namespace A295877.P1338071044495317116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286610 (Int.tmod (A007947 (n + 1)) (A126269 (n + 3))).toNat

end

end A295877.P1338071044495317116

/-! ## A295877.P5872635799773126444

`A286610(A007947(n+1))^A014963(A025747(n))`
-/

namespace A295877.P5872635799773126444
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A286610 (A007947 (n + 1)).toNat : ℚ) ^ (A014963 (A025747 n).toNat : ℤ)

end

end A295877.P5872635799773126444

/-! ## A295877.P2447884477983160422

`A286610(∏{p}[A212714(2*(n+1)), #])`
-/

namespace A295877.P2447884477983160422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212714 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286610 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A295877.P2447884477983160422

/-!
# A295878: Multiplicative with a(p^(2e)) = 1, a(p^(2e-1)) = prime(e).

The programs for A295878, the canonical program `A295878.P12559335493611426634` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295878 has offset 1).

The definition of A295878 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295878.P11242360992485224168

`A181819(A071975(n+1))`
-/

namespace A295878.P11242360992485224168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181819 (A071975 (n + 1)).toNat

end

end A295878.P11242360992485224168

namespace A295878

/-- `A181819(A071975(n+1))` -/
def P11242360992485224168.Spec : Prop :=
  ∀ n, P11242360992485224168.a n = A295878 (n + 1)

end A295878

/-! ## A295878.P12654259853934068702

`A319521(A181819(1+n))`
-/

namespace A295878.P12654259853934068702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319521 (A181819 (1 + n)).toNat

end

end A295878.P12654259853934068702

namespace A295878

/-- `A319521(A181819(1+n))` -/
def P12654259853934068702.Spec : Prop :=
  ∀ n, P12654259853934068702.a n = A295878 (n + 1)

end A295878

/-! ## A295878.P12559335493611426634

`∏{e}[A071975(n+1), A000040(#)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A295878

/-- `∏{e}[A071975(n+1), A000040(#)]` -/
def P12559335493611426634.Spec : Prop :=
  ∀ n, P12559335493611426634.a n = A295878 (n + 1)

theorem P12559335493611426634.correct : P12559335493611426634.Spec := by
  intro n
  simp only [A295878, Nat.add_sub_cancel]

end A295878

/-! ## A295878.P16385122391834225439

`∏{e}[A071975(n+1), A002200(#)]`
-/

namespace A295878.P16385122391834225439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A002200 (Nat.factorization (f1 n).natAbs p)

end

end A295878.P16385122391834225439

namespace A295878

/-- `∏{e}[A071975(n+1), A002200(#)]` -/
def P16385122391834225439.Spec : Prop :=
  ∀ n, P16385122391834225439.a n = A295878 (n + 1)

end A295878

/-! ## A295878.P6135379579968677471

`∏{e}[A071975(n+1), A329147(#)]`
-/

namespace A295878.P6135379579968677471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A329147 (Nat.factorization (f1 n).natAbs p)

end

end A295878.P6135379579968677471

namespace A295878

/-- `∏{e}[A071975(n+1), A329147(#)]` -/
def P6135379579968677471.Spec : Prop :=
  ∀ n, P6135379579968677471.a n = A295878 (n + 1)

end A295878

/-! ## A295878.P13294776281263968695

`∏{e}[n+1, A323091(#*(#+6)+1)]`
-/

namespace A295878.P13294776281263968695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A323091 (Nat.factorization (f1 n) p * (Nat.factorization (f1 n) p + 6) + 1)

end

end A295878.P13294776281263968695

namespace A295878

/-- `∏{e}[n+1, A323091(#*(#+6)+1)]` -/
def P13294776281263968695.Spec : Prop :=
  ∀ n, P13294776281263968695.a n = A295878 (n + 1)

end A295878

/-! ## A295878.P9284994092808799632

`∏{e}[n+1, A118382(A266206(#)-2)]`
-/

namespace A295878.P9284994092808799632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A118382 (A266206 (Nat.factorization (f1 n) p) - 2).toNat

end

end A295878.P9284994092808799632

namespace A295878

/-- `∏{e}[n+1, A118382(A266206(#)-2)]` -/
def P9284994092808799632.Spec : Prop :=
  ∀ n, P9284994092808799632.a n = A295878 (n + 1)

end A295878

/-! ## A295878.P15450836461798987369

`∏{e}[n+1, A000120(A019427(#²)²)]`
-/

namespace A295878.P15450836461798987369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A000120 (A019427 (Nat.factorization (f1 n) p ^ 2) ^ 2).toNat

end

end A295878.P15450836461798987369

namespace A295878

/-- `∏{e}[n+1, A000120(A019427(#²)²)]` -/
def P15450836461798987369.Spec : Prop :=
  ∀ n, P15450836461798987369.a n = A295878 (n + 1)

end A295878

/-! ## A295878.P11800013256265589821

`(∏{e}[n+1, ceil(2/#)]*∏{e}[n+1, #^(#%2)])%A206734(n+1)²`
-/

namespace A295878.P11800013256265589821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∏ p ∈ Nat.primeFactors (f1 n), ⌈2 / (Nat.factorization (f1 n) p : ℚ)⌉) * ((∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p ^ (Nat.factorization (f2 n) p % 2) : ℕ) : ℤ)) (A206734 (n + 1) ^ 2)

end

end A295878.P11800013256265589821

namespace A295878

/-- `(∏{e}[n+1, ceil(2/#)]*∏{e}[n+1, #^(#%2)])%A206734(n+1)²` -/
def P11800013256265589821.Spec : Prop :=
  ∀ n, P11800013256265589821.a n = A295878 (n + 1)

end A295878

/-! ## A295878.P3972193472420909264

`A061389(A350389(n+1)²)`
-/

namespace A295878.P3972193472420909264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061389 (A350389 (n + 1) ^ 2).toNat

end

end A295878.P3972193472420909264

namespace A295878

/-- `A061389(A350389(n+1)²)` -/
def P3972193472420909264.Spec : Prop :=
  ∀ n, P3972193472420909264.a n = A295878 (n + 1)

end A295878

/-! ## A295878.P4004735151712880406

`A368470(A372379(A350389(n+1)²))`
-/

namespace A295878.P4004735151712880406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368470 (A372379 (A350389 (n + 1) ^ 2).toNat).toNat

end

end A295878.P4004735151712880406

namespace A295878

/-- `A368470(A372379(A350389(n+1)²))` -/
def P4004735151712880406.Spec : Prop :=
  ∀ n, P4004735151712880406.a n = A295878 (n + 1)

end A295878

/-!
# A295879: Multiplicative with a(p) = 1, a(p^e) = prime(e-1) if e > 1.

The programs for A295879, the canonical program `A295879.P2428859057809124454` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295879 has offset 1).

The definition of A295879 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295879.P2428859057809124454

`A181819(A003557(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A295879

/-- `A181819(A003557(n+1))` -/
def P2428859057809124454.Spec : Prop :=
  ∀ n, P2428859057809124454.a n = A295879 (n + 1)

theorem P2428859057809124454.correct : P2428859057809124454.Spec := by
  intro n
  simp only [A295879, Nat.add_sub_cancel]

end A295879

/-! ## A295879.P3457424030153011366

`A064989(A181819(n+1))`
-/

namespace A295879.P3457424030153011366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A181819 (n + 1)).toNat

end

end A295879.P3457424030153011366

namespace A295879

/-- `A064989(A181819(n+1))` -/
def P3457424030153011366.Spec : Prop :=
  ∀ n, P3457424030153011366.a n = A295879 (n + 1)

end A295879

/-! ## A295879.P5578566828348601104

`∏{e}[1+n, A005180(#)]`
-/

namespace A295879.P5578566828348601104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A005180 (Nat.factorization (f1 n) p)

end

end A295879.P5578566828348601104

namespace A295879

/-- `∏{e}[1+n, A005180(#)]` -/
def P5578566828348601104.Spec : Prop :=
  ∀ n, P5578566828348601104.a n = A295879 (n + 1)

end A295879

/-! ## A295879.P3544859172915795486

`∏{e}[1+n, A008578(#)]`
-/

namespace A295879.P3544859172915795486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A008578 (Nat.factorization (f1 n) p)

end

end A295879.P3544859172915795486

namespace A295879

/-- `∏{e}[1+n, A008578(#)]` -/
def P3544859172915795486.Spec : Prop :=
  ∀ n, P3544859172915795486.a n = A295879 (n + 1)

end A295879

/-! ## A295879.P11207405089914505051

`∏{e}[n+1, A015919(#)]`
-/

namespace A295879.P11207405089914505051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A015919 (Nat.factorization (f1 n) p)

end

end A295879.P11207405089914505051

namespace A295879

/-- `∏{e}[n+1, A015919(#)]` -/
def P11207405089914505051.Spec : Prop :=
  ∀ n, P11207405089914505051.a n = A295879 (n + 1)

end A295879

/-! ## A295879.P13946775233500596778

`∏{e}[n+1, A064555(#)]`
-/

namespace A295879.P13946775233500596778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A064555 (Nat.factorization (f1 n) p)

end

end A295879.P13946775233500596778

namespace A295879

/-- `∏{e}[n+1, A064555(#)]` -/
def P13946775233500596778.Spec : Prop :=
  ∀ n, P13946775233500596778.a n = A295879 (n + 1)

end A295879

/-! ## A295879.P12641130573036917857

`∏{e}[n+1, A158611(#+1)]`
-/

namespace A295879.P12641130573036917857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A158611 (Nat.factorization (f1 n) p + 1)

end

end A295879.P12641130573036917857

namespace A295879

/-- `∏{e}[n+1, A158611(#+1)]` -/
def P12641130573036917857.Spec : Prop :=
  ∀ n, P12641130573036917857.a n = A295879 (n + 1)

end A295879

/-! ## A295879.P17117600395632353870

`∏{e}[A003557(n+1), A000040(#)]`
-/

namespace A295879.P17117600395632353870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A000040 (Nat.factorization (f1 n).natAbs p)

end

end A295879.P17117600395632353870

namespace A295879

/-- `∏{e}[A003557(n+1), A000040(#)]` -/
def P17117600395632353870.Spec : Prop :=
  ∀ n, P17117600395632353870.a n = A295879 (n + 1)

end A295879

/-! ## A295879.P16633167182244049170

`∏{e}[A003557(n+1), A216886(#)]`
-/

namespace A295879.P16633167182244049170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A216886 (Nat.factorization (f1 n).natAbs p)

end

end A295879.P16633167182244049170

namespace A295879

/-- `∏{e}[A003557(n+1), A216886(#)]` -/
def P16633167182244049170.Spec : Prop :=
  ∀ n, P16633167182244049170.a n = A295879 (n + 1)

end A295879

/-! ## A295879.P5861355469242621316

`A295878(A003557(A003557(n+1)²))`
-/

namespace A295879.P5861355469242621316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295878 (A003557 (A003557 (n + 1) ^ 2).toNat).toNat

end

end A295879.P5861355469242621316

namespace A295879

/-- `A295878(A003557(A003557(n+1)²))` -/
def P5861355469242621316.Spec : Prop :=
  ∀ n, P5861355469242621316.a n = A295879 (n + 1)

end A295879

/-!
# A295881: Reversing binary representation of the deficiency of n, A033879(n).

The programs for A295881, the canonical program `A295881.P4822389694980892212` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295881 has offset 1).

The definition of A295881 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295881.P4822389694980892212

`xor(2*A033880(n+1), A033880(n+1))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A295881

/-- `xor(2*A033880(n+1), A033880(n+1))` -/
def P4822389694980892212.Spec : Prop :=
  ∀ n, P4822389694980892212.a n = A295881 (n + 1)

theorem P4822389694980892212.correct : P4822389694980892212.Spec := by
  intro n
  simp only [A295881, Nat.add_sub_cancel]

end A295881

/-! ## A295881.P11507102548632677568

`xor(2*A235796(n+1)+1, A235796(n+1))`
-/

namespace A295881.P11507102548632677568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * A235796 (n + 1) + 1) (A235796 (n + 1))

end

end A295881.P11507102548632677568

namespace A295881

/-- `xor(2*A235796(n+1)+1, A235796(n+1))` -/
def P11507102548632677568.Spec : Prop :=
  ∀ n, P11507102548632677568.a n = A295881 (n + 1)

end A295881

/-! ## A295881.P2492793078378594315

`xor(A235796(n+1)+A033879(n+1), A235796(n+1))`
-/

namespace A295881.P2492793078378594315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A235796 (n + 1) + A033879 (n + 1)) (A235796 (n + 1))

end

end A295881.P2492793078378594315

namespace A295881

/-- `xor(A235796(n+1)+A033879(n+1), A235796(n+1))` -/
def P2492793078378594315.Spec : Prop :=
  ∀ n, P2492793078378594315.a n = A295881 (n + 1)

end A295881

/-! ## A295881.P14917860270944828235

`xor(A033880(n+1)-A033879(n+1), A033880(n+1))`
-/

namespace A295881.P14917860270944828235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A033880 (n + 1) - A033879 (n + 1)) (A033880 (n + 1))

end

end A295881.P14917860270944828235

namespace A295881

/-- `xor(A033880(n+1)-A033879(n+1), A033880(n+1))` -/
def P14917860270944828235.Spec : Prop :=
  ∀ n, P14917860270944828235.a n = A295881 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14917860270944828235.correct : P14917860270944828235.Spec := by
  intro n
  simp only [A295881, Nat.add_sub_cancel, A295881.P14917860270944828235.a, A295881.P4822389694980892212.a, A033879, A033879.P5965131822542929609.a, A033880, A033880.P6005875780263802708.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001065, A001065.P4097147489331274860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A295881

/-! ## A295881.P3815135660681422383

`xor(A235796(n+1)-A033880(n+1), A235796(n+1))`
-/

namespace A295881.P3815135660681422383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A235796 (n + 1) - A033880 (n + 1)) (A235796 (n + 1))

end

end A295881.P3815135660681422383

namespace A295881

/-- `xor(A235796(n+1)-A033880(n+1), A235796(n+1))` -/
def P3815135660681422383.Spec : Prop :=
  ∀ n, P3815135660681422383.a n = A295881 (n + 1)

end A295881

/-!
# A295883: Number of exponents that are 3 in the prime factorization of n.

The programs for A295883, the canonical program `A295883.P17471904832755178086` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295883 has offset 1).

The definition of A295883 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A295659, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A295883.P17471904832755178086

`A295659(n+1)-A295884(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A295883

/-- `A295659(n+1)-A295884(n+1)` -/
def P17471904832755178086.Spec : Prop :=
  ∀ n, P17471904832755178086.a n = A295883 (n + 1)

theorem P17471904832755178086.correct : P17471904832755178086.Spec := by
  intro n
  simp only [A295883, Nat.add_sub_cancel]

end A295883

/-! ## A295883.P14195698401938715944

`∑{e}[n+1, C(3, #)%3]`
-/

namespace A295883.P14195698401938715944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.choose 3 (Nat.factorization (f1 n) p) % 3

end

end A295883.P14195698401938715944

namespace A295883

/-- `∑{e}[n+1, C(3, #)%3]` -/
def P14195698401938715944.Spec : Prop :=
  ∀ n, (P14195698401938715944.a n : ℤ) = A295883 (n + 1)

end A295883

/-! ## A295883.P15968998734926727060

`∑{e}[n+1, and(4, #!)/4]`
-/

namespace A295883.P15968998734926727060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), (Nat.land 4 (Nat.factorial (Nat.factorization (f1 n) p)) : ℚ) / 4

end

end A295883.P15968998734926727060

namespace A295883

/-- `∑{e}[n+1, and(4, #!)/4]` -/
def P15968998734926727060.Spec : Prop :=
  ∀ n, P15968998734926727060.a n = (A295883 (n + 1) : ℚ)

end A295883

/-! ## A295883.P6662460795129803776

`val(A295878(n+1), 3)`
-/

namespace A295883.P6662460795129803776
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A295878 (n + 1)).toNat 3

end

end A295883.P6662460795129803776

namespace A295883

/-- `val(A295878(n+1), 3)` -/
def P6662460795129803776.Spec : Prop :=
  ∀ n, (P6662460795129803776.a n : ℤ) = A295883 (n + 1)

end A295883

/-! ## A295883.P6859548360672460544

`val(A295879(n+1), 3)`
-/

namespace A295883.P6859548360672460544
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A295879 (n + 1)).toNat 3

end

end A295883.P6859548360672460544

namespace A295883

/-- `val(A295879(n+1), 3)` -/
def P6859548360672460544.Spec : Prop :=
  ∀ n, (P6859548360672460544.a n : ℤ) = A295883 (n + 1)

end A295883

/-! ## A295883.P3666672474065450812

`val(A181819(n+1), 5)`
-/

namespace A295883.P3666672474065450812
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A181819 (n + 1)).toNat 5

end

end A295883.P3666672474065450812

namespace A295883

/-- `val(A181819(n+1), 5)` -/
def P3666672474065450812.Spec : Prop :=
  ∀ n, (P3666672474065450812.a n : ℤ) = A295883 (n + 1)

end A295883

/-! ## A295883.P11186025944577246055

`val(∏{e}[n+1, A000040(#)], 5)`
-/

namespace A295883.P11186025944577246055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f1 n), A000040 (Nat.factorization (f1 n) p)).toNat 5

end

end A295883.P11186025944577246055

namespace A295883

/-- `val(∏{e}[n+1, A000040(#)], 5)` -/
def P11186025944577246055.Spec : Prop :=
  ∀ n, (P11186025944577246055.a n : ℤ) = A295883 (n + 1)

end A295883

/-! ## A295883.P12049280093594845612

`A007949(A295878(n+1))`
-/

namespace A295883.P12049280093594845612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A295878 (n + 1)).toNat

end

end A295883.P12049280093594845612

namespace A295883

/-- `A007949(A295878(n+1))` -/
def P12049280093594845612.Spec : Prop :=
  ∀ n, P12049280093594845612.a n = A295883 (n + 1)

end A295883

/-! ## A295883.P8838150833734844312

`A286852(A062378(n+1))`
-/

namespace A295883.P8838150833734844312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286852 (A062378 (n + 1)).toNat

end

end A295883.P8838150833734844312

namespace A295883

/-- `A286852(A062378(n+1))` -/
def P8838150833734844312.Spec : Prop :=
  ∀ n, P8838150833734844312.a n = A295883 (n + 1)

end A295883

/-! ## A295883.P16369411043508224485

`A366124(A385007(n+1))`
-/

namespace A295883.P16369411043508224485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366124 (A385007 (n + 1)).toNat

end

end A295883.P16369411043508224485

namespace A295883

/-- `A366124(A385007(n+1))` -/
def P16369411043508224485.Spec : Prop :=
  ∀ n, P16369411043508224485.a n = A295883 (n + 1)

end A295883

/-! ## A295883.P4243294468674973704

`val(∏{e}[(1+n)², #+1], 7)`
-/

namespace A295883.P4243294468674973704
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1)) 7

end

end A295883.P4243294468674973704

namespace A295883

/-- `val(∏{e}[(1+n)², #+1], 7)` -/
def P4243294468674973704.Spec : Prop :=
  ∀ n, (P4243294468674973704.a n : ℤ) = A295883 (n + 1)

end A295883

/-! ## A295883.P6829860984889079172

`∑{e}[∑[2*n+1], val(#+1, 7)]`
-/

namespace A295883.P6829860984889079172
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (Nat.factorization (f1 n) p + 1) 7

end

end A295883.P6829860984889079172

namespace A295883

/-- `∑{e}[∑[2*n+1], val(#+1, 7)]` -/
def P6829860984889079172.Spec : Prop :=
  ∀ n, (P6829860984889079172.a n : ℤ) = A295883 (n + 1)

end A295883

/-! ## A295883.P10422645028812197826

`A295884(A380396(n+1)²)`
-/

namespace A295883.P10422645028812197826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295884 (A380396 (n + 1) ^ 2).toNat

end

end A295883.P10422645028812197826

namespace A295883

/-- `A295884(A380396(n+1)²)` -/
def P10422645028812197826.Spec : Prop :=
  ∀ n, P10422645028812197826.a n = A295883 (n + 1)

end A295883

/-! ## A295883.P14518188187211638456

`val(A000005((n+1)²), 7)`
-/

namespace A295883.P14518188187211638456
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000005 ((n + 1) ^ 2)).toNat 7

end

end A295883.P14518188187211638456

namespace A295883

/-- `val(A000005((n+1)²), 7)` -/
def P14518188187211638456.Spec : Prop :=
  ∀ n, (P14518188187211638456.a n : ℤ) = A295883 (n + 1)

end A295883

/-! ## A295883.P13228365895502958715

`A214411(A000005((n+1)²))`
-/

namespace A295883.P13228365895502958715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214411 (A000005 ((n + 1) ^ 2)).toNat

end

end A295883.P13228365895502958715

namespace A295883

/-- `A214411(A000005((n+1)²))` -/
def P13228365895502958715.Spec : Prop :=
  ∀ n, P13228365895502958715.a n = A295883 (n + 1)

end A295883

/-! ## A295883.P13403932944257968359

`and(A042827(n), A318673(n+1))`
-/

namespace A295883.P13403932944257968359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A042827 n) (A318673 (n + 1))

end

end A295883.P13403932944257968359

namespace A295883

/-- `and(A042827(n), A318673(n+1))` -/
def P13403932944257968359.Spec : Prop :=
  ∀ n, P13403932944257968359.a n = A295883 (n + 1)

end A295883

/-! ## A295883.P17450054337545538475

`A094388(n)%A115568(n+1)`
-/

namespace A295883.P17450054337545538475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A094388 n) (A115568 (n + 1))

end

end A295883.P17450054337545538475

namespace A295883

/-- `A094388(n)%A115568(n+1)` -/
def P17450054337545538475.Spec : Prop :=
  ∀ n, P17450054337545538475.a n = A295883 (n + 1)

end A295883

/-! ## A295883.P1954835745546113846

`A307456(A307408(n+1))%A307427(n+1)`
-/

namespace A295883.P1954835745546113846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A307456 (A307408 (n + 1)).toNat) (A307427 (n + 1))

end

end A295883.P1954835745546113846

namespace A295883

/-- `A307456(A307408(n+1))%A307427(n+1)` -/
def P1954835745546113846.Spec : Prop :=
  ∀ n, P1954835745546113846.a n = A295883 (n + 1)

end A295883

/-!
# A295884: Number of exponents larger than 3 in the prime factorization of n.

The programs for A295884, the canonical program `A295884.P5953786868987589474` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295884 has offset 1).

The definition of A295884 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295884.P6881617851064324842

`A001221(A008835(n+1))`
-/

namespace A295884.P6881617851064324842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A008835 (n + 1)).toNat

end

end A295884.P6881617851064324842

namespace A295884

/-- `A001221(A008835(n+1))` -/
def P6881617851064324842.Spec : Prop :=
  ∀ n, P6881617851064324842.a n = A295884 (n + 1)

end A295884

/-! ## A295884.P13390301774732122543

`A001221(A053164(n+1))`
-/

namespace A295884.P13390301774732122543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A053164 (n + 1)).toNat

end

end A295884.P13390301774732122543

namespace A295884

/-- `A001221(A053164(n+1))` -/
def P13390301774732122543.Spec : Prop :=
  ∀ n, P13390301774732122543.a n = A295884 (n + 1)

end A295884

/-! ## A295884.P5953786868987589474

`A056170(A062378(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A295884

/-- `A056170(A062378(n+1))` -/
def P5953786868987589474.Spec : Prop :=
  ∀ n, P5953786868987589474.a n = A295884 (n + 1)

theorem P5953786868987589474.correct : P5953786868987589474.Spec := by
  intro n
  simp only [A295884, Nat.add_sub_cancel]

end A295884

/-! ## A295884.P13042322752059309617

`A295659(n+1)-A295883(n+1)`
-/

namespace A295884.P13042322752059309617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295659 (n + 1) - A295883 (n + 1)

end

end A295884.P13042322752059309617

namespace A295884

/-- `A295659(n+1)-A295883(n+1)` -/
def P13042322752059309617.Spec : Prop :=
  ∀ n, P13042322752059309617.a n = A295884 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13042322752059309617.correct : P13042322752059309617.Spec := by
  intro n
  simp only [A295884, Nat.add_sub_cancel, A295884.P13042322752059309617.a, A295884.P5953786868987589474.a, A056170, A056170.P910878729848546389.a, A062378, A062378.P530133715863786862.a, A295659, A295659.P13397304505922019688.a, A295883, A295883.P17471904832755178086.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A003557, A003557.P6364735403900941810.a, A053150, A053150.P12506958821739849534.a, A056169, A056169.P17430176249366647977.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A000189, A000189.P4125001561914309349.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A050985, A050985.P12411912326700818488.f1, A050985.P12411912326700818488.a, A055231, A055231.P8962300905713718501.a, A053149, A053149.P4125189005957149122.a, A071773, A071773.P10551485978970375506.a, A073185, A073185.P13146702220439815820.a, A210826, A210826.P14118798819261351682.f1, A210826.P14118798819261351682.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A295884

/-! ## A295884.P3820671808323408746

`A056170(A003557(A003557(n+1)))`
-/

namespace A295884.P3820671808323408746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A003557 (A003557 (n + 1)).toNat).toNat

end

end A295884.P3820671808323408746

namespace A295884

/-- `A056170(A003557(A003557(n+1)))` -/
def P3820671808323408746.Spec : Prop :=
  ∀ n, P3820671808323408746.a n = A295884 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3820671808323408746.correct : P3820671808323408746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295884] [A295884.P3820671808323408746.a, A295884.P5953786868987589474.a] [A003557, A003557.P6364735403900941810.a, A056170, A056170.P910878729848546389.a, A062378, A062378.P530133715863786862.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A056169, A056169.P17430176249366647977.a, A055231, A055231.P8962300905713718501.a, A071773, A071773.P10551485978970375506.a]

end A295884

/-! ## A295884.P6263718395115402167

`∑{e}[n+1, floor(log2(sqrt(#)))]`
-/

namespace A295884.P6263718395115402167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ⌊Real.logb 2 (Real.sqrt (Nat.factorization (f1 n) p : ℝ))⌋

end

end A295884.P6263718395115402167

namespace A295884

/-- `∑{e}[n+1, floor(log2(sqrt(#)))]` -/
def P6263718395115402167.Spec : Prop :=
  ∀ n, P6263718395115402167.a n = A295884 (n + 1)

end A295884

/-! ## A295884.P2914488224528354596

`val(A253139(n+1), 5)`
-/

namespace A295884.P2914488224528354596
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A253139 (n + 1)).toNat 5

end

end A295884.P2914488224528354596

namespace A295884

/-- `val(A253139(n+1), 5)` -/
def P2914488224528354596.Spec : Prop :=
  ∀ n, (P2914488224528354596.a n : ℤ) = A295884 (n + 1)

end A295884

/-! ## A295884.P6094569862135539427

`A001222(∏{e}[n+1, floor(sqrt(#))])`
-/

namespace A295884.P6094569862135539427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f1 n), Nat.sqrt (Nat.factorization (f1 n) p))

end

end A295884.P6094569862135539427

namespace A295884

/-- `A001222(∏{e}[n+1, floor(sqrt(#))])` -/
def P6094569862135539427.Spec : Prop :=
  ∀ n, P6094569862135539427.a n = A295884 (n + 1)

end A295884

/-! ## A295884.P4885651519382071361

`A056170(A000188(n+1))`
-/

namespace A295884.P4885651519382071361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A000188 (n + 1)).toNat

end

end A295884.P4885651519382071361

namespace A295884

/-- `A056170(A000188(n+1))` -/
def P4885651519382071361.Spec : Prop :=
  ∀ n, P4885651519382071361.a n = A295884 (n + 1)

end A295884

/-! ## A295884.P14742885190434750762

`A295659(A003557(n+1))`
-/

namespace A295884.P14742885190434750762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295659 (A003557 (n + 1)).toNat

end

end A295884.P14742885190434750762

namespace A295884

/-- `A295659(A003557(n+1))` -/
def P14742885190434750762.Spec : Prop :=
  ∀ n, P14742885190434750762.a n = A295884 (n + 1)

end A295884

/-! ## A295884.P9447786663552357751

`A048493(n)%A008835(n+1)`
-/

namespace A295884.P9447786663552357751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048493 n) (A008835 (n + 1))

end

end A295884.P9447786663552357751

namespace A295884

/-- `A048493(n)%A008835(n+1)` -/
def P9447786663552357751.Spec : Prop :=
  ∀ n, P9447786663552357751.a n = A295884 (n + 1)

end A295884

/-! ## A295884.P8985596011699745602

`A048482(n)%A008835(n+1)`
-/

namespace A295884.P8985596011699745602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A048482 n) (A008835 (n + 1))

end

end A295884.P8985596011699745602

namespace A295884

/-- `A048482(n)%A008835(n+1)` -/
def P8985596011699745602.Spec : Prop :=
  ∀ n, P8985596011699745602.a n = A295884 (n + 1)

end A295884

/-! ## A295884.P10211006430487254573

`gcd(A032441(n), A061200(n+1))-1`
-/

namespace A295884.P10211006430487254573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A032441 n) (A061200 (n + 1)) : ℤ) - 1

end

end A295884.P10211006430487254573

namespace A295884

/-- `gcd(A032441(n), A061200(n+1))-1` -/
def P10211006430487254573.Spec : Prop :=
  ∀ n, P10211006430487254573.a n = A295884 (n + 1)

end A295884

/-! ## A295884.P2552864327577328081

`A014963(∏{p}[n-∑[n], #])%A318497(n+1)`
-/

namespace A295884.P2552864327577328081
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014963 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)) (A318497 (n + 1))

end

end A295884.P2552864327577328081

namespace A295884

/-- `A014963(∏{p}[n-∑[n], #])%A318497(n+1)` -/
def P2552864327577328081.Spec : Prop :=
  ∀ n, P2552864327577328081.a n = A295884 (n + 1)

end A295884

/-!
# A295885: Filter combining sum of proper divisors (A001065) and cototient (A051953) of n.

The programs for A295885, there is no canonical definition to state claims against.
-/

/-! ## A295885.P15179967868496210470

`A289207(A305895(1+n))+1`
-/

namespace A295885.P15179967868496210470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A305895 (1 + n)).toNat + 1

end

end A295885.P15179967868496210470

/-! ## A295885.P15226287332838854624

`A305895(1+n)+A057428(n)`
-/

namespace A295885.P15226287332838854624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (1 + n) + A057428 n

end

end A295885.P15226287332838854624

/-! ## A295885.P12201161161095619637

`A305895(1+n)-A057427(n)`
-/

namespace A295885.P12201161161095619637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (1 + n) - A057427 n

end

end A295885.P12201161161095619637

/-! ## A295885.P8206263168086919769

`A361021(n+1)-A130130(n)`
-/

namespace A295885.P8206263168086919769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361021 (n + 1) - A130130 n

end

end A295885.P8206263168086919769

/-! ## A295885.P9030184422771278533

`A305895(n+1)+A000007(n)-1`
-/

namespace A295885.P9030184422771278533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) + (A000007 n - 1)

end

end A295885.P9030184422771278533

/-! ## A295885.P4507643238951565785

`A305895(n+1)-char[A300232(n+1)]`
-/

namespace A295885.P4507643238951565785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300232 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A295885.P4507643238951565785

/-! ## A295885.P5477523089225298479

`A305895(n+1)-char[A305890(n+1)]`
-/

namespace A295885.P5477523089225298479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A295885.P5477523089225298479

/-! ## A295885.P10983880635821655715

`A305895(n+1)-char[A305894(n+1)]`
-/

namespace A295885.P10983880635821655715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305894 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A295885.P10983880635821655715

/-! ## A295885.P7035489396589971409

`A305895(n+1)-char[A305897(n+1)]`
-/

namespace A295885.P7035489396589971409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305897 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A295885.P7035489396589971409

/-! ## A295885.P6664171751670639533

`A305895(n+1)-char[A305900(n+1)]`
-/

namespace A295885.P6664171751670639533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A295885.P6664171751670639533

/-! ## A295885.P2712504285505957721

`A305895(n+1)-char[A305901(n+1)]`
-/

namespace A295885.P2712504285505957721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A295885.P2712504285505957721

/-! ## A295885.P17589992674185805126

`A305895(n+1)-char[A305902(n+1)]`
-/

namespace A295885.P17589992674185805126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305902 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A295885.P17589992674185805126

/-! ## A295885.P10749138567827862437

`A305895(n+1)-char[A305903(n+1)]`
-/

namespace A295885.P10749138567827862437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A295885.P10749138567827862437

/-! ## A295885.P2834793628735380576

`A305895(n+1)-A043545(2*n)`
-/

namespace A295885.P2834793628735380576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) - A043545 (2 * n)

end

end A295885.P2834793628735380576

/-! ## A295885.P11097677961321485874

`A305895(n+1)-char[A328628(n)]`
-/

namespace A295885.P11097677961321485874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328628 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305895 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A295885.P11097677961321485874

/-! ## A295885.P10328836769953405758

`A327931(n+1)-A046079(p?[A069782(n+1)])`
-/

namespace A295885.P10328836769953405758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327931 (n + 1) - A046079 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A295885.P10328836769953405758

/-! ## A295885.P2421369251798691531

`A327931(n+1)-A046079(p?[A002858(n+1)])`
-/

namespace A295885.P2421369251798691531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327931 (n + 1) - A046079 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A295885.P2421369251798691531

/-! ## A295885.P15077755121067446047

`A327931(n+1)+A008683(6*A061068(n+1))`
-/

namespace A295885.P15077755121067446047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327931 (n + 1) + A008683 (6 * A061068 (n + 1)).toNat

end

end A295885.P15077755121067446047

/-! ## A295885.P1279801192872327764

`A327931(n+1)+A073424(A000124(n))-1`
-/

namespace A295885.P1279801192872327764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327931 (n + 1) + (A073424 (A000124 n).toNat - 1)

end

end A295885.P1279801192872327764

/-! ## A295885.P7954556468394554662

`A300235(n+1)+A057428(n²)`
-/

namespace A295885.P7954556468394554662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300235 (n + 1) + A057428 (n ^ 2)

end

end A295885.P7954556468394554662

/-!
# A295886: Filter-sequence combining A003557(n) and A023900(n).

The programs for A295886, there is no canonical definition to state claims against.
-/

/-! ## A295886.P9418793957956421541

`A318893(n+1)%A120764(n)`
-/

namespace A295886.P9418793957956421541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A318893 (n + 1)) (A120764 n)

end

end A295886.P9418793957956421541

/-! ## A295886.P13295112734011629905

`A318893(n+1)+A185017(A005897(n))`
-/

namespace A295886.P13295112734011629905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318893 (n + 1) + A185017 (A005897 n).toNat

end

end A295886.P13295112734011629905

/-! ## A295886.P12650039095005770864

`A318893(n+1)+A000007(A347446(n))`
-/

namespace A295886.P12650039095005770864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318893 (n + 1) + A000007 (A347446 n).toNat

end

end A295886.P12650039095005770864

/-! ## A295886.P10332199617591849267

`A318893(n+1)+A000007(A329341(n+1))`
-/

namespace A295886.P10332199617591849267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318893 (n + 1) + A000007 (A329341 (n + 1)).toNat

end

end A295886.P10332199617591849267

/-!
# A295887: Filter sequence combining A003557(n) and A173557(n); the restricted growth sequence transform of A291756.

The programs for A295887, there is no canonical definition to state claims against.
-/

/-! ## A295887.P17054812157513073228

`A006368(A026741(n+1)%A323065(n+1))`
-/

namespace A295887.P17054812157513073228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006368 (Int.tmod (A026741 (n + 1)) (A323065 (n + 1))).toNat

end

end A295887.P17054812157513073228

/-! ## A295887.P18281191247992087893

`A318839(n+1)+A289057(A320246(2*n))`
-/

namespace A295887.P18281191247992087893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318839 (n + 1) + A289057 (A320246 (2 * n)).toNat

end

end A295887.P18281191247992087893

/-! ## A295887.P16167499456953380339

`A001511(∪[A280088(2*n+1), A167104(n)])`
-/

namespace A295887.P16167499456953380339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280088 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167104 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A295887.P16167499456953380339

/-! ## A295887.P13089114397473616205

`A006368(A187829(n+1)/A000034(n))`
-/

namespace A295887.P13089114397473616205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006368 (SequenceMachineLib.roundAway ((A187829 (n + 1) : ℚ) / (A000034 n : ℚ))).toNat

end

end A295887.P13089114397473616205

/-! ## A295887.P3683924203986169009

`A106466(A187829(n+1)+A004524(n)-1)`
-/

namespace A295887.P3683924203986169009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106466 (A187829 (n + 1) + (A004524 n - 1)).toNat

end

end A295887.P3683924203986169009

/-!
# A295888: Filter combining prime signature of n (A101296) with Dedekind's psi (A001615).

The programs for A295888, there is no canonical definition to state claims against.
-/

/-! ## A295888.P9468758841180554976

`A323372(A291769(n)%A248753(n+1))`
-/

namespace A295888.P9468758841180554976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323372 (Int.tmod (A291769 n) (A248753 (n + 1))).toNat

end

end A295888.P9468758841180554976

/-! ## A295888.P4485885186465867908

`A323372(A291769(n))+A000035(A033547(n))`
-/

namespace A295888.P4485885186465867908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323372 (A291769 n).toNat + A000035 (A033547 n).toNat

end

end A295888.P4485885186465867908

/-! ## A295888.P18325115673296594509

`A008833(A088050(n+1))*A323372(A291769(n))`
-/

namespace A295888.P18325115673296594509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008833 (A088050 (n + 1)).toNat * A323372 (A291769 n).toNat

end

end A295888.P18325115673296594509

/-! ## A295888.P2473202541841677201

`A291769(A323372(n+1))-A008833(A088050(n+1))`
-/

namespace A295888.P2473202541841677201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291769 (A323372 (n + 1)).toNat - A008833 (A088050 (n + 1)).toNat

end

end A295888.P2473202541841677201

/-!
# A295889: a(n) = 1 if binary weights of n and 3n have the same parity, 0 otherwise.

The programs for A295889, the canonical program `A295889.P9945374899946900535` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295889 has offset 0).

The definition of A295889 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295889.P16800113806041609450

`1-A295890(n)`
-/

namespace A295889.P16800113806041609450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A295890 n

end

end A295889.P16800113806041609450

namespace A295889

/-- `1-A295890(n)` -/
def P16800113806041609450.Spec : Prop :=
  ∀ n, P16800113806041609450.a n = A295889 n

/-- Found by the tactic `unfold_references`. -/
theorem P16800113806041609450.correct : P16800113806041609450.Spec := by
  intro n
  simp only [A295889, Nat.add_sub_cancel, A295889.P16800113806041609450.a, A295889.P9945374899946900535.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A295890, A295890.P8084053589707736800.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A295889

/-! ## A295889.P9945374899946900535

`A000035(1+A000120(n)+A000120(3*n))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A295889

/-- `A000035(1+A000120(n)+A000120(3*n))` -/
def P9945374899946900535.Spec : Prop :=
  ∀ n, P9945374899946900535.a n = A295889 n

theorem P9945374899946900535.correct : P9945374899946900535.Spec := by
  intro n
  simp only [A295889]

end A295889

/-! ## A295889.P7324562992271150454

`(n%2+a(∑[char[or(2, n)]]))%2` with `a(0)=1`
-/

namespace A295889.P7324562992271150454
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n % 2 + a (∑ j ∈ Finset.range (n + 1), f1 j)) % 2

end

end A295889.P7324562992271150454

namespace A295889

/-- `(n%2+a(∑[char[or(2, n)]]))%2` -/
def P7324562992271150454.Spec : Prop :=
  ∀ n, (P7324562992271150454.a n : ℤ) = A295889 n

end A295889

/-! ## A295889.P520040458375247109

`log2(gcd(2, A007302(n)))`
-/

namespace A295889.P520040458375247109
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A007302 n) : ℝ)

end

end A295889.P520040458375247109

namespace A295889

/-- `log2(gcd(2, A007302(n)))` -/
def P520040458375247109.Spec : Prop :=
  ∀ n, P520040458375247109.a n = (A295889 n : ℝ)

end A295889

/-! ## A295889.P12119957511617884952

`col(gcd(4, A334913(n)))`
-/

namespace A295889.P12119957511617884952
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Int.gcd 4 (A334913 n))

end

end A295889.P12119957511617884952

namespace A295889

/-- `col(gcd(4, A334913(n)))` -/
def P12119957511617884952.Spec : Prop :=
  ∀ n, (P12119957511617884952.a n : ℤ) = A295889 n

end A295889

/-! ## A295889.P15487707739455082639

`A295890(4*n+1)`
-/

namespace A295889.P15487707739455082639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295890 (4 * n + 1)

end

end A295889.P15487707739455082639

namespace A295889

/-- `A295890(4*n+1)` -/
def P15487707739455082639.Spec : Prop :=
  ∀ n, P15487707739455082639.a n = A295889 n

end A295889

/-! ## A295889.P1220191675094914733

`(A379658(n)+1)%2`
-/

namespace A295889.P1220191675094914733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A379658 n + 1) 2

end

end A295889.P1220191675094914733

namespace A295889

/-- `(A379658(n)+1)%2` -/
def P1220191675094914733.Spec : Prop :=
  ∀ n, P1220191675094914733.a n = A295889 n

end A295889

/-! ## A295889.P4635304722501926971

`and(1, A240388(n)+1)`
-/

namespace A295889.P4635304722501926971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A240388 n + 1)

end

end A295889.P4635304722501926971

namespace A295889

/-- `and(1, A240388(n)+1)` -/
def P4635304722501926971.Spec : Prop :=
  ∀ n, P4635304722501926971.a n = A295889 n

end A295889

/-! ## A295889.P2428006374411517154

`xor(1, A295890(2*n))`
-/

namespace A295889.P2428006374411517154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A295890 (2 * n))

end

end A295889.P2428006374411517154

namespace A295889

/-- `xor(1, A295890(2*n))` -/
def P2428006374411517154.Spec : Prop :=
  ∀ n, P2428006374411517154.a n = A295889 n

end A295889

/-! ## A295889.P2289411978641147269

`1-a(A053646(n))` with `a(0)=1`
-/

namespace A295889.P2289411978641147269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (A053646 n).toNat

end

end A295889.P2289411978641147269

namespace A295889

/-- `1-a(A053646(n))` -/
def P2289411978641147269.Spec : Prop :=
  ∀ n, P2289411978641147269.a n = A295889 n

end A295889

/-! ## A295889.P11977138173427899332

`A002324(A380122(n))`
-/

namespace A295889.P11977138173427899332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002324 (A380122 n).toNat

end

end A295889.P11977138173427899332

namespace A295889

/-- `A002324(A380122(n))` -/
def P11977138173427899332.Spec : Prop :=
  ∀ n, P11977138173427899332.a n = A295889 n

end A295889

/-! ## A295889.P9993462941301254527

`A059841(A324466(n))`
-/

namespace A295889.P9993462941301254527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A324466 n).toNat

end

end A295889.P9993462941301254527

namespace A295889

/-- `A059841(A324466(n))` -/
def P9993462941301254527.Spec : Prop :=
  ∀ n, P9993462941301254527.a n = A295889 n

end A295889

/-! ## A295889.P13747268632502237522

`A000035(A240388(n)+1)`
-/

namespace A295889.P13747268632502237522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A240388 n + 1).toNat

end

end A295889.P13747268632502237522

namespace A295889

/-- `A000035(A240388(n)+1)` -/
def P13747268632502237522.Spec : Prop :=
  ∀ n, P13747268632502237522.a n = A295889 n

end A295889

/-! ## A295889.P16375055341231513865

`1-A010060(A184617(n))`
-/

namespace A295889.P16375055341231513865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010060 (A184617 n).toNat

end

end A295889.P16375055341231513865

namespace A295889

/-- `1-A010060(A184617(n))` -/
def P16375055341231513865.Spec : Prop :=
  ∀ n, P16375055341231513865.a n = A295889 n

end A295889

/-! ## A295889.P8574445266548728382

`A010059(xor(n, A293162(n)))`
-/

namespace A295889.P8574445266548728382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (Int.xor (n : ℤ) (A293162 n)).toNat

end

end A295889.P8574445266548728382

namespace A295889

/-- `A010059(xor(n, A293162(n)))` -/
def P8574445266548728382.Spec : Prop :=
  ∀ n, P8574445266548728382.a n = A295889 n

end A295889

/-! ## A295889.P14893643576960528119

`and(1, A007302(n)+A001535(n))`
-/

namespace A295889.P14893643576960528119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A007302 n + A001535 n)

end

end A295889.P14893643576960528119

namespace A295889

/-- `and(1, A007302(n)+A001535(n))` -/
def P14893643576960528119.Spec : Prop :=
  ∀ n, P14893643576960528119.a n = A295889 n

end A295889

/-! ## A295889.P13911518851924337530

`and(1, A016760(n)+A007302(n))`
-/

namespace A295889.P13911518851924337530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A016760 n + A007302 n)

end

end A295889.P13911518851924337530

namespace A295889

/-- `and(1, A016760(n)+A007302(n))` -/
def P13911518851924337530.Spec : Prop :=
  ∀ n, P13911518851924337530.a n = A295889 n

end A295889

/-! ## A295889.P13302877528241816683

`and(1, A017286(n)+A007302(n))`
-/

namespace A295889.P13302877528241816683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A017286 n + A007302 n)

end

end A295889.P13302877528241816683

namespace A295889

/-- `and(1, A017286(n)+A007302(n))` -/
def P13302877528241816683.Spec : Prop :=
  ∀ n, P13302877528241816683.a n = A295889 n

end A295889

/-! ## A295889.P11991957351557803061

`A010059(A178729(n))`
-/

namespace A295889.P11991957351557803061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (A178729 n).toNat

end

end A295889.P11991957351557803061

namespace A295889

/-- `A010059(A178729(n))` -/
def P11991957351557803061.Spec : Prop :=
  ∀ n, P11991957351557803061.a n = A295889 n

end A295889

/-! ## A295889.P17539051669560297354

`A269027(A268273(n+1)+2*n)`
-/

namespace A295889.P17539051669560297354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269027 (A268273 (n + 1) + (2 * n : ℤ)).toNat

end

end A295889.P17539051669560297354

namespace A295889

/-- `A269027(A268273(n+1)+2*n)` -/
def P17539051669560297354.Spec : Prop :=
  ∀ n, P17539051669560297354.a n = A295889 n

end A295889

/-!
# A295890: a(n) = 1 if binary weights of n and 3n have different parity, 0 otherwise; a(n) = A010060(n) XOR A010060(3n).

The programs for A295890, the canonical program `A295890.P8084053589707736800` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295890 has offset 0).

The definition of A295890 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295890.P8084053589707736800

`1-A295889(n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A295890

/-- `1-A295889(n)` -/
def P8084053589707736800.Spec : Prop :=
  ∀ n, P8084053589707736800.a n = A295890 n

theorem P8084053589707736800.correct : P8084053589707736800.Spec := by
  intro n
  simp only [A295890]

end A295890

/-! ## A295890.P592936429696705519

`(A000120(n)+A000120(3*n))%2`
-/

namespace A295890.P592936429696705519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 n + A000120 (3 * n)) 2

end

end A295890.P592936429696705519

namespace A295890

/-- `(A000120(n)+A000120(3*n))%2` -/
def P592936429696705519.Spec : Prop :=
  ∀ n, P592936429696705519.a n = A295890 n

end A295890

/-! ## A295890.P8216124843201452264

`(n+a(∑[char[or(2, n)]]))%2` with `a(0)=0`
-/

namespace A295890.P8216124843201452264
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (n + a (∑ j ∈ Finset.range (n + 1), f1 j)) % 2

end

end A295890.P8216124843201452264

namespace A295890

/-- `(n+a(∑[char[or(2, n)]]))%2` -/
def P8216124843201452264.Spec : Prop :=
  ∀ n, (P8216124843201452264.a n : ℤ) = A295890 n

end A295890

/-! ## A295890.P15865839820538689650

`A007302(n)%2`
-/

namespace A295890.P15865839820538689650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007302 n) 2

end

end A295890.P15865839820538689650

namespace A295890

/-- `A007302(n)%2` -/
def P15865839820538689650.Spec : Prop :=
  ∀ n, P15865839820538689650.a n = A295890 n

end A295890

/-! ## A295890.P9708695700478694305

`A240388(n)%2`
-/

namespace A295890.P9708695700478694305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A240388 n) 2

end

end A295890.P9708695700478694305

namespace A295890

/-- `A240388(n)%2` -/
def P9708695700478694305.Spec : Prop :=
  ∀ n, P9708695700478694305.a n = A295890 n

end A295890

/-! ## A295890.P562937802720860660

`A324466(n)%2`
-/

namespace A295890.P562937802720860660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324466 n) 2

end

end A295890.P562937802720860660

namespace A295890

/-- `A324466(n)%2` -/
def P562937802720860660.Spec : Prop :=
  ∀ n, P562937802720860660.a n = A295890 n

end A295890

/-! ## A295890.P6605475817856086822

`A379658(n)%2`
-/

namespace A295890.P6605475817856086822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A379658 n) 2

end

end A295890.P6605475817856086822

namespace A295890

/-- `A379658(n)%2` -/
def P6605475817856086822.Spec : Prop :=
  ∀ n, P6605475817856086822.a n = A295890 n

end A295890

/-! ## A295890.P13376384391688972628

`and(1, A334913(n))`
-/

namespace A295890.P13376384391688972628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A334913 n)

end

end A295890.P13376384391688972628

namespace A295890

/-- `and(1, A334913(n))` -/
def P13376384391688972628.Spec : Prop :=
  ∀ n, P13376384391688972628.a n = A295890 n

end A295890

/-! ## A295890.P13322534918225592938

`1-a(A053646(n))` with `a(0)=0`
-/

namespace A295890.P13322534918225592938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  1 - a (A053646 n).toNat

end

end A295890.P13322534918225592938

namespace A295890

/-- `1-a(A053646(n))` -/
def P13322534918225592938.Spec : Prop :=
  ∀ n, P13322534918225592938.a n = A295890 n

end A295890

/-! ## A295890.P10902615442996342236

`A010060(A184617(n))`
-/

namespace A295890.P10902615442996342236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A184617 n).toNat

end

end A295890.P10902615442996342236

namespace A295890

/-- `A010060(A184617(n))` -/
def P10902615442996342236.Spec : Prop :=
  ∀ n, P10902615442996342236.a n = A295890 n

end A295890

/-! ## A295890.P14499127336685158996

`A000035(A240388(n))`
-/

namespace A295890.P14499127336685158996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A240388 n).toNat

end

end A295890.P14499127336685158996

namespace A295890

/-- `A000035(A240388(n))` -/
def P14499127336685158996.Spec : Prop :=
  ∀ n, P14499127336685158996.a n = A295890 n

end A295890

/-! ## A295890.P3366865163969276679

`A059841(A324466(n)+1)`
-/

namespace A295890.P3366865163969276679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A324466 n + 1).toNat

end

end A295890.P3366865163969276679

namespace A295890

/-- `A059841(A324466(n)+1)` -/
def P3366865163969276679.Spec : Prop :=
  ∀ n, P3366865163969276679.a n = A295890 n

end A295890

/-! ## A295890.P13425571814160325403

`and(A001535(n), A007302(n))`
-/

namespace A295890.P13425571814160325403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001535 n) (A007302 n)

end

end A295890.P13425571814160325403

namespace A295890

/-- `and(A001535(n), A007302(n))` -/
def P13425571814160325403.Spec : Prop :=
  ∀ n, P13425571814160325403.a n = A295890 n

end A295890

/-! ## A295890.P11726788590283189603

`and(A001546(n), A007302(n))`
-/

namespace A295890.P11726788590283189603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001546 n) (A007302 n)

end

end A295890.P11726788590283189603

namespace A295890

/-- `and(A001546(n), A007302(n))` -/
def P11726788590283189603.Spec : Prop :=
  ∀ n, P11726788590283189603.a n = A295890 n

end A295890

/-! ## A295890.P5481748257954903995

`and(A001846(n), A007302(n))`
-/

namespace A295890.P5481748257954903995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001846 n) (A007302 n)

end

end A295890.P5481748257954903995

namespace A295890

/-- `and(A001846(n), A007302(n))` -/
def P5481748257954903995.Spec : Prop :=
  ∀ n, P5481748257954903995.a n = A295890 n

end A295890

/-! ## A295890.P11301442887630227196

`and(A004768(n), A007302(n))`
-/

namespace A295890.P11301442887630227196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004768 n) (A007302 n)

end

end A295890.P11301442887630227196

namespace A295890

/-- `and(A004768(n), A007302(n))` -/
def P11301442887630227196.Spec : Prop :=
  ∀ n, P11301442887630227196.a n = A295890 n

end A295890

/-! ## A295890.P14868663019767236330

`and(A007204(n), A007302(n))`
-/

namespace A295890.P14868663019767236330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007204 n) (A007302 n)

end

end A295890.P14868663019767236330

namespace A295890

/-- `and(A007204(n), A007302(n))` -/
def P14868663019767236330.Spec : Prop :=
  ∀ n, P14868663019767236330.a n = A295890 n

end A295890

/-! ## A295890.P15208990006268389196

`and(A007302(n), A007664(n))`
-/

namespace A295890.P15208990006268389196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007302 n) (A007664 n)

end

end A295890.P15208990006268389196

namespace A295890

/-- `and(A007302(n), A007664(n))` -/
def P15208990006268389196.Spec : Prop :=
  ∀ n, P15208990006268389196.a n = A295890 n

end A295890

/-! ## A295890.P14714074967774855814

`and(A007302(n), A008349(n))`
-/

namespace A295890.P14714074967774855814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007302 n) (A008349 n)

end

end A295890.P14714074967774855814

namespace A295890

/-- `and(A007302(n), A008349(n))` -/
def P14714074967774855814.Spec : Prop :=
  ∀ n, P14714074967774855814.a n = A295890 n

end A295890

/-! ## A295890.P3834482232748787558

`and(A007302(n), A008362(n))`
-/

namespace A295890.P3834482232748787558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007302 n) (A008362 n)

end

end A295890.P3834482232748787558

namespace A295890

/-- `and(A007302(n), A008362(n))` -/
def P3834482232748787558.Spec : Prop :=
  ∀ n, P3834482232748787558.a n = A295890 n

end A295890

/-!
# A295891: a(n) = 1 if binary weights of n and A003961(n) are of the different parity, 0 otherwise; a(n) = A010060(n) XOR A010060(A003961(n)).

The programs for A295891, the canonical program `A295891.P5603642694867004673` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295891 has offset 1).

The definition of A295891 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295891.P5603642694867004673

`1-A295892(n+1)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A295891

/-- `1-A295892(n+1)` -/
def P5603642694867004673.Spec : Prop :=
  ∀ n, P5603642694867004673.a n = A295891 (n + 1)

theorem P5603642694867004673.correct : P5603642694867004673.Spec := by
  intro n
  simp only [A295891, Nat.add_sub_cancel]

end A295891

/-! ## A295891.P12981274883608339297

`(A000120(n+1)+A000120(A003961(n+1)))%2`
-/

namespace A295891.P12981274883608339297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 (n + 1) + A000120 (A003961 (n + 1)).toNat) 2

end

end A295891.P12981274883608339297

namespace A295891

/-- `(A000120(n+1)+A000120(A003961(n+1)))%2` -/
def P12981274883608339297.Spec : Prop :=
  ∀ n, P12981274883608339297.a n = A295891 (n + 1)

end A295891

/-! ## A295891.P6300239165752891727

`A293109(ceil(A295892(n+1)/(n+1)))`
-/

namespace A295891.P6300239165752891727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293109 ⌈(A295892 (n + 1) : ℚ) / (n + 1 : ℚ)⌉.toNat

end

end A295891.P6300239165752891727

namespace A295891

/-- `A293109(ceil(A295892(n+1)/(n+1)))` -/
def P6300239165752891727.Spec : Prop :=
  ∀ n, P6300239165752891727.a n = A295891 (n + 1)

end A295891

/-! ## A295891.P6003779781534632367

`and(1, A295892(n+1)+A157661(n+1))`
-/

namespace A295891.P6003779781534632367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A295892 (n + 1) + A157661 (n + 1))

end

end A295891.P6003779781534632367

namespace A295891

/-- `and(1, A295892(n+1)+A157661(n+1))` -/
def P6003779781534632367.Spec : Prop :=
  ∀ n, P6003779781534632367.a n = A295891 (n + 1)

end A295891

/-! ## A295891.P16718136446867499959

`val(A106059(n+1)*A295892(n+1)+2, 2)`
-/

namespace A295891.P16718136446867499959
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A106059 (n + 1) * A295892 (n + 1) + 2).toNat 2

end

end A295891.P16718136446867499959

namespace A295891

/-- `val(A106059(n+1)*A295892(n+1)+2, 2)` -/
def P16718136446867499959.Spec : Prop :=
  ∀ n, (P16718136446867499959.a n : ℤ) = A295891 (n + 1)

end A295891

/-! ## A295891.P16065504315354521545

`val(A106061(n+1)*A295892(n+1)+2, 2)`
-/

namespace A295891.P16065504315354521545
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A106061 (n + 1) * A295892 (n + 1) + 2).toNat 2

end

end A295891.P16065504315354521545

namespace A295891

/-- `val(A106061(n+1)*A295892(n+1)+2, 2)` -/
def P16065504315354521545.Spec : Prop :=
  ∀ n, (P16065504315354521545.a n : ℤ) = A295891 (n + 1)

end A295891

/-! ## A295891.P184928724012972580

`val(A157677(n+1)*A295892(n+1)+2, 2)`
-/

namespace A295891.P184928724012972580
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A157677 (n + 1) * A295892 (n + 1) + 2).toNat 2

end

end A295891.P184928724012972580

namespace A295891

/-- `val(A157677(n+1)*A295892(n+1)+2, 2)` -/
def P184928724012972580.Spec : Prop :=
  ∀ n, (P184928724012972580.a n : ℤ) = A295891 (n + 1)

end A295891

/-! ## A295891.P15444964910695213645

`(A000027(A295892(n+1)+n+1)+n)%2`
-/

namespace A295891.P15444964910695213645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (A295892 (n + 1) + (n + 1 : ℤ)).toNat + (n : ℤ)) 2

end

end A295891.P15444964910695213645

namespace A295891

/-- `(A000027(A295892(n+1)+n+1)+n)%2` -/
def P15444964910695213645.Spec : Prop :=
  ∀ n, P15444964910695213645.a n = A295891 (n + 1)

end A295891

/-! ## A295891.P4489731926280848379

`A182492(A135732(n+1)*A295892(n+1)+3)`
-/

namespace A295891.P4489731926280848379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182492 (A135732 (n + 1) * A295892 (n + 1) + 3).toNat

end

end A295891.P4489731926280848379

namespace A295891

/-- `A182492(A135732(n+1)*A295892(n+1)+3)` -/
def P4489731926280848379.Spec : Prop :=
  ∀ n, P4489731926280848379.a n = A295891 (n + 1)

end A295891

/-! ## A295891.P17673626931738607142

`val(A157666(n+1), A295892(n+1)+A157666(n+1))`
-/

namespace A295891.P17673626931738607142
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A157666 (n + 1)).toNat (A295892 (n + 1) + A157666 (n + 1)).toNat

end

end A295891.P17673626931738607142

namespace A295891

/-- `val(A157666(n+1), A295892(n+1)+A157666(n+1))` -/
def P17673626931738607142.Spec : Prop :=
  ∀ n, (P17673626931738607142.a n : ℤ) = A295891 (n + 1)

end A295891

/-! ## A295891.P15492794896036979217

`A285476((n+2)*A295892(n+1))`
-/

namespace A295891.P15492794896036979217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285476 ((n + 2 : ℤ) * A295892 (n + 1)).toNat

end

end A295891.P15492794896036979217

namespace A295891

/-- `A285476((n+2)*A295892(n+1))` -/
def P15492794896036979217.Spec : Prop :=
  ∀ n, P15492794896036979217.a n = A295891 (n + 1)

end A295891

/-! ## A295891.P7165333530030159420

`A000035(A295892(n+1)+2*n+1)`
-/

namespace A295891.P7165333530030159420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A295892 (n + 1) + (2 * n + 1 : ℤ)).toNat

end

end A295891.P7165333530030159420

namespace A295891

/-- `A000035(A295892(n+1)+2*n+1)` -/
def P7165333530030159420.Spec : Prop :=
  ∀ n, P7165333530030159420.a n = A295891 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7165333530030159420.correct : P7165333530030159420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295891] [A295891.P7165333530030159420.a, A295891.P5603642694867004673.a] [A000035, A000035.P2023072528413494694.a, A295892, A295892.P17225918726782502796.a, A000120, A000120.P2816527436160941581.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A005187, A005187.P3874015513960485494.a]

end A295891

/-! ## A295891.P11303607745574421348

`A295892(A014963(3*(n+1))*A295892(n+1)+1)`
-/

namespace A295891.P11303607745574421348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295892 (A014963 (3 * (n + 1)) * A295892 (n + 1) + 1).toNat

end

end A295891.P11303607745574421348

namespace A295891

/-- `A295892(A014963(3*(n+1))*A295892(n+1)+1)` -/
def P11303607745574421348.Spec : Prop :=
  ∀ n, P11303607745574421348.a n = A295891 (n + 1)

end A295891

/-! ## A295891.P6255798312668058497

`A010060(xor(n+1, A003961(n+1)))`
-/

namespace A295891.P6255798312668058497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Int.xor (n + 1 : ℤ) (A003961 (n + 1))).toNat

end

end A295891.P6255798312668058497

namespace A295891

/-- `A010060(xor(n+1, A003961(n+1)))` -/
def P6255798312668058497.Spec : Prop :=
  ∀ n, P6255798312668058497.a n = A295891 (n + 1)

end A295891

/-! ## A295891.P4823253969053615627

`A010059(A003961(n+1)-A010059(n+1))`
-/

namespace A295891.P4823253969053615627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010059 (A003961 (n + 1) - A010059 (n + 1)).toNat

end

end A295891.P4823253969053615627

namespace A295891

/-- `A010059(A003961(n+1)-A010059(n+1))` -/
def P4823253969053615627.Spec : Prop :=
  ∀ n, P4823253969053615627.a n = A295891 (n + 1)

end A295891

/-!
# A295892: a(n) = 1 if binary weights of n and A003961(n) are of the same parity, 0 otherwise.

The programs for A295892, the canonical program `A295892.P17225918726782502796` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295892 has offset 1).

The definition of A295892 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295892.P2205499078369335971

`1-A295891(n+1)`
-/

namespace A295892.P2205499078369335971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A295891 (n + 1)

end

end A295892.P2205499078369335971

namespace A295892

/-- `1-A295891(n+1)` -/
def P2205499078369335971.Spec : Prop :=
  ∀ n, P2205499078369335971.a n = A295892 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2205499078369335971.correct : P2205499078369335971.Spec := by
  intro n
  simp only [A295892, Nat.add_sub_cancel, A295892.P2205499078369335971.a, A295892.P17225918726782502796.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A295891, A295891.P5603642694867004673.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A295892

/-! ## A295892.P17225918726782502796

`A000035(1+A000120(n+1)+A000120(A003961(n+1)))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A295892

/-- `A000035(1+A000120(n+1)+A000120(A003961(n+1)))` -/
def P17225918726782502796.Spec : Prop :=
  ∀ n, P17225918726782502796.a n = A295892 (n + 1)

theorem P17225918726782502796.correct : P17225918726782502796.Spec := by
  intro n
  simp only [A295892, Nat.add_sub_cancel]

end A295892

/-! ## A295892.P5879151141947209049

`xor(1, A295891(xor(1, xor(1, n+1))))`
-/

namespace A295892.P5879151141947209049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A295891 (Nat.xor 1 (Nat.xor 1 (n + 1))))

end

end A295892.P5879151141947209049

namespace A295892

/-- `xor(1, A295891(xor(1, xor(1, n+1))))` -/
def P5879151141947209049.Spec : Prop :=
  ∀ n, P5879151141947209049.a n = A295892 (n + 1)

end A295892

/-! ## A295892.P7932924104256542383

`(A295891(n+1)+A003215(n))%2`
-/

namespace A295892.P7932924104256542383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A295891 (n + 1) + A003215 n) 2

end

end A295892.P7932924104256542383

namespace A295892

/-- `(A295891(n+1)+A003215(n))%2` -/
def P7932924104256542383.Spec : Prop :=
  ∀ n, P7932924104256542383.a n = A295892 (n + 1)

end A295892

/-! ## A295892.P5998633733611567137

`C(2, A004767(n)*A295891(n+1))`
-/

namespace A295892.P5998633733611567137
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A004767 n * A295891 (n + 1)).toNat

end

end A295892.P5998633733611567137

namespace A295892

/-- `C(2, A004767(n)*A295891(n+1))` -/
def P5998633733611567137.Spec : Prop :=
  ∀ n, (P5998633733611567137.a n : ℤ) = A295892 (n + 1)

end A295892

/-! ## A295892.P11744016478736199357

`A151692(ceil(A295891(n+1)/(n+1)))`
-/

namespace A295892.P11744016478736199357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151692 ⌈(A295891 (n + 1) : ℚ) / (n + 1 : ℚ)⌉.toNat

end

end A295892.P11744016478736199357

namespace A295892

/-- `A151692(ceil(A295891(n+1)/(n+1)))` -/
def P11744016478736199357.Spec : Prop :=
  ∀ n, P11744016478736199357.a n = A295892 (n + 1)

end A295892

/-! ## A295892.P2863768904711554497

`C(A040976(n+1), A295891(n+1)+A040976(n+1))`
-/

namespace A295892.P2863768904711554497
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A040976 (n + 1)).toNat (A295891 (n + 1) + A040976 (n + 1)).toNat

end

end A295892.P2863768904711554497

namespace A295892

/-- `C(A040976(n+1), A295891(n+1)+A040976(n+1))` -/
def P2863768904711554497.Spec : Prop :=
  ∀ n, (P2863768904711554497.a n : ℤ) = A295892 (n + 1)

end A295892

/-! ## A295892.P2266645470659987288

`C(A004767(n), A004767(A295891(n+1)+n))`
-/

namespace A295892.P2266645470659987288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004767 n).toNat (A004767 (A295891 (n + 1) + (n : ℤ)).toNat).toNat

end

end A295892.P2266645470659987288

namespace A295892

/-- `C(A004767(n), A004767(A295891(n+1)+n))` -/
def P2266645470659987288.Spec : Prop :=
  ∀ n, (P2266645470659987288.a n : ℤ) = A295892 (n + 1)

end A295892

/-! ## A295892.P16015769787723819176

`(A295891(n+1)+A000040(n+3))%2`
-/

namespace A295892.P16015769787723819176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A295891 (n + 1) + A000040 (n + 3)) 2

end

end A295892.P16015769787723819176

namespace A295892

/-- `(A295891(n+1)+A000040(n+3))%2` -/
def P16015769787723819176.Spec : Prop :=
  ∀ n, P16015769787723819176.a n = A295892 (n + 1)

end A295892

/-! ## A295892.P16418043523989249591

`A010051(A295891(n+1)+A000040(n+1))`
-/

namespace A295892.P16418043523989249591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A295891 (n + 1) + A000040 (n + 1)).toNat

end

end A295892.P16418043523989249591

namespace A295892

/-- `A010051(A295891(n+1)+A000040(n+1))` -/
def P16418043523989249591.Spec : Prop :=
  ∀ n, P16418043523989249591.a n = A295892 (n + 1)

end A295892

/-! ## A295892.P9838690717279689298

`A000035(A295891(n+1)+2*n+1)`
-/

namespace A295892.P9838690717279689298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A295891 (n + 1) + (2 * n + 1 : ℤ)).toNat

end

end A295892.P9838690717279689298

namespace A295892

/-- `A000035(A295891(n+1)+2*n+1)` -/
def P9838690717279689298.Spec : Prop :=
  ∀ n, P9838690717279689298.a n = A295892 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9838690717279689298.correct : P9838690717279689298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295892] [A295892.P9838690717279689298.a, A295892.P17225918726782502796.a] [A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A295891, A295891.P5603642694867004673.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A005187, A005187.P3874015513960485494.a]

end A295892

/-! ## A295892.P15703282597643107835

`A010060(A295891(n+1)+2*A000069(n+1))`
-/

namespace A295892.P15703282597643107835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A295891 (n + 1) + 2 * A000069 (n + 1)).toNat

end

end A295892.P15703282597643107835

namespace A295892

/-- `A010060(A295891(n+1)+2*A000069(n+1))` -/
def P15703282597643107835.Spec : Prop :=
  ∀ n, P15703282597643107835.a n = A295892 (n + 1)

end A295892

/-! ## A295892.P4686402617524183623

`A014019(A016897(n)*A295891(n+1))`
-/

namespace A295892.P4686402617524183623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014019 (A016897 n * A295891 (n + 1)).toNat

end

end A295892.P4686402617524183623

namespace A295892

/-- `A014019(A016897(n)*A295891(n+1))` -/
def P4686402617524183623.Spec : Prop :=
  ∀ n, P4686402617524183623.a n = A295892 (n + 1)

end A295892

/-! ## A295892.P138193254311745364

`A010060(A253885(n)+A010060(n+1))`
-/

namespace A295892.P138193254311745364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A253885 n + A010060 (n + 1)).toNat

end

end A295892.P138193254311745364

namespace A295892

/-- `A010060(A253885(n)+A010060(n+1))` -/
def P138193254311745364.Spec : Prop :=
  ∀ n, P138193254311745364.a n = A295892 (n + 1)

end A295892

/-! ## A295892.P11482291293087818109

`1-A010060(A003961(n+1)-A010060(n+1))`
-/

namespace A295892.P11482291293087818109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010060 (A003961 (n + 1) - A010060 (n + 1)).toNat

end

end A295892.P11482291293087818109

namespace A295892

/-- `1-A010060(A003961(n+1)-A010060(n+1))` -/
def P11482291293087818109.Spec : Prop :=
  ∀ n, P11482291293087818109.a n = A295892 (n + 1)

end A295892

/-! ## A295892.P7531104506818661520

`(A295891(n+1)+A000244(n))%2`
-/

namespace A295892.P7531104506818661520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A295891 (n + 1) + A000244 n) 2

end

end A295892.P7531104506818661520

namespace A295892

/-- `(A295891(n+1)+A000244(n))%2` -/
def P7531104506818661520.Spec : Prop :=
  ∀ n, P7531104506818661520.a n = A295892 (n + 1)

end A295892

/-!
# A295893: a(n) = 1 if in Doudna-tree (A005940) the contents of the node n and its left-hand child have binary weights with different parity, 0 otherwise.

The programs for A295893, the canonical program `A295893.P2774007442497314762` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295893 has offset 0).

The definition of A295893 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295893.P2774007442497314762

`A000035(A295894(n)+A295894(2*n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A295893

/-- `A000035(A295894(n)+A295894(2*n))` -/
def P2774007442497314762.Spec : Prop :=
  ∀ n, P2774007442497314762.a n = A295893 n

theorem P2774007442497314762.correct : P2774007442497314762.Spec := by
  intro n
  simp only [A295893]

end A295893

/-! ## A295893.P2376300399658441669

`A295891(A005940(1+n))`
-/

namespace A295893.P2376300399658441669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295891 (A005940 (1 + n)).toNat

end

end A295893.P2376300399658441669

namespace A295893

/-- `A295891(A005940(1+n))` -/
def P2376300399658441669.Spec : Prop :=
  ∀ n, P2376300399658441669.a n = A295893 n

end A295893

/-! ## A295893.P9304755594069286819

`xor(A295895(2*n), A295895(n))`
-/

namespace A295893.P9304755594069286819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A295895 (2 * n)) (A295895 n)

end

end A295893.P9304755594069286819

namespace A295893

/-- `xor(A295895(2*n), A295895(n))` -/
def P9304755594069286819.Spec : Prop :=
  ∀ n, P9304755594069286819.a n = A295893 n

end A295893

/-! ## A295893.P14237143996236749633

`(A295895(n+n)-A295895(n))²`
-/

namespace A295893.P14237143996236749633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A295895 (n + n) - A295895 n) ^ 2

end

end A295893.P14237143996236749633

namespace A295893

/-- `(A295895(n+n)-A295895(n))²` -/
def P14237143996236749633.Spec : Prop :=
  ∀ n, P14237143996236749633.a n = A295893 n

end A295893

/-! ## A295893.P9980244600837630910

`(A295894(n)+A295894(2*n)%2)%2`
-/

namespace A295893.P9980244600837630910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A295894 n + Int.tmod (A295894 (2 * n)) 2) 2

end

end A295893.P9980244600837630910

namespace A295893

/-- `(A295894(n)+A295894(2*n)%2)%2` -/
def P9980244600837630910.Spec : Prop :=
  ∀ n, P9980244600837630910.a n = A295893 n

end A295893

/-! ## A295893.P1530138901192288180

`and(1, A295895(2*n+1)+A295895(2*n))`
-/

namespace A295893.P1530138901192288180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A295895 (2 * n + 1) + A295895 (2 * n))

end

end A295893.P1530138901192288180

namespace A295893

/-- `and(1, A295895(2*n+1)+A295895(2*n))` -/
def P1530138901192288180.Spec : Prop :=
  ∀ n, P1530138901192288180.a n = A295893 n

end A295893

/-! ## A295893.P4600956652662906955

`A010060(A295895(2*n)+A005940(2*(n+1)))`
-/

namespace A295893.P4600956652662906955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A295895 (2 * n) + A005940 (2 * (n + 1))).toNat

end

end A295893.P4600956652662906955

namespace A295893

/-- `A010060(A295895(2*n)+A005940(2*(n+1)))` -/
def P4600956652662906955.Spec : Prop :=
  ∀ n, P4600956652662906955.a n = A295893 n

end A295893

/-! ## A295893.P10806755939662840102

`A010060(A005940(2*n+1)-A295895(n))`
-/

namespace A295893.P10806755939662840102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A005940 (2 * n + 1) - A295895 n).toNat

end

end A295893.P10806755939662840102

namespace A295893

/-- `A010060(A005940(2*n+1)-A295895(n))` -/
def P10806755939662840102.Spec : Prop :=
  ∀ n, P10806755939662840102.a n = A295893 n

end A295893

/-!
# A295894: Binary weight of the contents of node n in Doudna-tree (A005940).

The programs for A295894, the canonical program `A295894.P3426569779041832203` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295894 has offset 0).

The definition of A295894 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295894.P3426569779041832203

`A000120(A005940(1+n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A295894

/-- `A000120(A005940(1+n))` -/
def P3426569779041832203.Spec : Prop :=
  ∀ n, P3426569779041832203.a n = A295894 n

theorem P3426569779041832203.correct : P3426569779041832203.Spec := by
  intro n
  simp only [A295894]

end A295894

/-! ## A295894.P8701724104457195476

`A335420(∏[char[2^n]+char[1]+1]-n-1)`
-/

namespace A295894.P8701724104457195476
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + ((if ∃ j, f3 j = n then 1 else 0) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335420 (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ) - 1).toNat

end

end A295894.P8701724104457195476

namespace A295894

/-- `A335420(∏[char[2^n]+char[1]+1]-n-1)` -/
def P8701724104457195476.Spec : Prop :=
  ∀ n, P8701724104457195476.a n = A295894 n

end A295894

/-! ## A295894.P17393731060410358403

`A324055(n)-A324348(n)`
-/

namespace A295894.P17393731060410358403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324055 n - A324348 n

end

end A295894.P17393731060410358403

namespace A295894

/-- `A324055(n)-A324348(n)` -/
def P17393731060410358403.Spec : Prop :=
  ∀ n, P17393731060410358403.a n = A295894 n

end A295894

/-! ## A295894.P13113454703234343792

`∑{e}[A278222(A005940(n+1)), #]`
-/

namespace A295894.P13113454703234343792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278222 (A005940 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A295894.P13113454703234343792

namespace A295894

/-- `∑{e}[A278222(A005940(n+1)), #]` -/
def P13113454703234343792.Spec : Prop :=
  ∀ n, (P13113454703234343792.a n : ℤ) = A295894 n

end A295894

/-! ## A295894.P13261334048303916716

`log2(A001316(A005940(n+1)))`
-/

namespace A295894.P13261334048303916716
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A001316 (A005940 (n + 1)).toNat : ℝ)

end

end A295894.P13261334048303916716

namespace A295894

/-- `log2(A001316(A005940(n+1)))` -/
def P13261334048303916716.Spec : Prop :=
  ∀ n, P13261334048303916716.a n = (A295894 n : ℝ)

end A295894

/-! ## A295894.P17402327831392180773

`∏{e}[A001316(A005940(2*(n+1))), #]`
-/

namespace A295894.P17402327831392180773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A005940 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A295894.P17402327831392180773

namespace A295894

/-- `∏{e}[A001316(A005940(2*(n+1))), #]` -/
def P17402327831392180773.Spec : Prop :=
  ∀ n, (P17402327831392180773.a n : ℤ) = A295894 n

end A295894

/-! ## A295894.P1905607733617118475

`A033879(A005940(n+1))-A324348(n)`
-/

namespace A295894.P1905607733617118475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (A005940 (n + 1)).toNat - A324348 n

end

end A295894.P1905607733617118475

namespace A295894

/-- `A033879(A005940(n+1))-A324348(n)` -/
def P1905607733617118475.Spec : Prop :=
  ∀ n, P1905607733617118475.a n = A295894 n

end A295894

/-! ## A295894.P940042656749718296

`A322867(A253563(n))`
-/

namespace A295894.P940042656749718296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322867 (A253563 n).toNat

end

end A295894.P940042656749718296

namespace A295894

/-- `A322867(A253563(n))` -/
def P940042656749718296.Spec : Prop :=
  ∀ n, P940042656749718296.a n = A295894 n

end A295894

/-! ## A295894.P1241930049466251183

`A001222(A278222(A005940(2*(n+1))))`
-/

namespace A295894.P1241930049466251183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A278222 (A005940 (2 * (n + 1))).toNat).toNat

end

end A295894.P1241930049466251183

namespace A295894

/-- `A001222(A278222(A005940(2*(n+1))))` -/
def P1241930049466251183.Spec : Prop :=
  ∀ n, P1241930049466251183.a n = A295894 n

end A295894

/-! ## A295894.P11925356993516119376

`A324055(n)-A294898(A005940(n+1))`
-/

namespace A295894.P11925356993516119376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324055 n - A294898 (A005940 (n + 1)).toNat

end

end A295894.P11925356993516119376

namespace A295894

/-- `A324055(n)-A294898(A005940(n+1))` -/
def P11925356993516119376.Spec : Prop :=
  ∀ n, P11925356993516119376.a n = A295894 n

end A295894

/-! ## A295894.P635416572012806763

`A234022(A193231(A366263(A193231(n))))`
-/

namespace A295894.P635416572012806763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234022 (A193231 (A366263 (A193231 n).toNat).toNat).toNat

end

end A295894.P635416572012806763

namespace A295894

/-- `A234022(A193231(A366263(A193231(n))))` -/
def P635416572012806763.Spec : Prop :=
  ∀ n, P635416572012806763.a n = A295894 n

end A295894

/-! ## A295894.P17105348661911165165

`A302037(A269387(A302026(A269387(n))))`
-/

namespace A295894.P17105348661911165165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302037 (A269387 (A302026 (A269387 n).toNat).toNat).toNat

end

end A295894.P17105348661911165165

namespace A295894

/-- `A302037(A269387(A302026(A269387(n))))` -/
def P17105348661911165165.Spec : Prop :=
  ∀ n, P17105348661911165165.a n = A295894 n

end A295894

/-! ## A295894.P8338572147444220313

`A254044(A244154(n))`
-/

namespace A295894.P8338572147444220313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254044 (A244154 n).toNat

end

end A295894.P8338572147444220313

namespace A295894

/-- `A254044(A244154(n))` -/
def P8338572147444220313.Spec : Prop :=
  ∀ n, P8338572147444220313.a n = A295894 n

end A295894

/-!
# A295895: Parity of the binary weight of the contents of node n in Doudna-tree (A005940).

The programs for A295895, the canonical program `A295895.P16373896587667801485` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295895 has offset 0).

The definition of A295895 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295895.P16373896587667801485

`A000035(A295894(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A295895

/-- `A000035(A295894(n))` -/
def P16373896587667801485.Spec : Prop :=
  ∀ n, P16373896587667801485.a n = A295895 n

theorem P16373896587667801485.correct : P16373896587667801485.Spec := by
  intro n
  simp only [A295895]

end A295895

/-! ## A295895.P11079963303847887764

`A010060(A005940(1+n))`
-/

namespace A295895.P11079963303847887764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A005940 (1 + n)).toNat

end

end A295895.P11079963303847887764

namespace A295895

/-- `A010060(A005940(1+n))` -/
def P11079963303847887764.Spec : Prop :=
  ∀ n, P11079963303847887764.a n = A295895 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11079963303847887764.correct : P11079963303847887764.Spec := by
  sequence_tactic Tactics.offset_window_closers [A295895] [A295895.P11079963303847887764.a, A295895.P16373896587667801485.a] []

end A295895

/-! ## A295895.P3802924614177698815

`A295894(n)%2`
-/

namespace A295895.P3802924614177698815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A295894 n) 2

end

end A295895.P3802924614177698815

namespace A295895

/-- `A295894(n)%2` -/
def P3802924614177698815.Spec : Prop :=
  ∀ n, P3802924614177698815.a n = A295895 n

end A295895

/-! ## A295895.P16257657604171517631

`and(A016760(n), A295894(n))`
-/

namespace A295895.P16257657604171517631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016760 n) (A295894 n)

end

end A295895.P16257657604171517631

namespace A295895

/-- `and(A016760(n), A295894(n))` -/
def P16257657604171517631.Spec : Prop :=
  ∀ n, P16257657604171517631.a n = A295895 n

end A295895

/-! ## A295895.P17694660327679763767

`and(A016820(n), A295894(n))`
-/

namespace A295895.P17694660327679763767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016820 n) (A295894 n)

end

end A295895.P17694660327679763767

namespace A295895

/-- `and(A016820(n), A295894(n))` -/
def P17694660327679763767.Spec : Prop :=
  ∀ n, P17694660327679763767.a n = A295895 n

end A295895

/-! ## A295895.P8050672943065280250

`(A295875(n)-A295896(n))²`
-/

namespace A295895.P8050672943065280250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A295875 n - A295896 n) ^ 2

end

end A295895.P8050672943065280250

namespace A295895

/-- `(A295875(n)-A295896(n))²` -/
def P8050672943065280250.Spec : Prop :=
  ∀ n, P8050672943065280250.a n = A295895 n

end A295895

/-! ## A295895.P2911963302013479429

`and(A016756(n)², A295894(n))`
-/

namespace A295895.P2911963302013479429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016756 n ^ 2) (A295894 n)

end

end A295895.P2911963302013479429

namespace A295895

/-- `and(A016756(n)², A295894(n))` -/
def P2911963302013479429.Spec : Prop :=
  ∀ n, P2911963302013479429.a n = A295895 n

end A295895

/-! ## A295895.P13030847324381237061

`(A324055(n)-A324348(n))%2`
-/

namespace A295895.P13030847324381237061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324055 n - A324348 n) 2

end

end A295895.P13030847324381237061

namespace A295895

/-- `(A324055(n)-A324348(n))%2` -/
def P13030847324381237061.Spec : Prop :=
  ∀ n, P13030847324381237061.a n = A295895 n

end A295895

/-! ## A295895.P16468104314444963805

`and(A016754(n)²², A295894(n))`
-/

namespace A295895.P16468104314444963805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((A016754 n ^ 2) ^ 2) (A295894 n)

end

end A295895.P16468104314444963805

namespace A295895

/-- `and(A016754(n)²², A295894(n))` -/
def P16468104314444963805.Spec : Prop :=
  ∀ n, P16468104314444963805.a n = A295895 n

end A295895

/-! ## A295895.P15341950861415432285

`and(1, (A007204(n)*A295894(n))²)`
-/

namespace A295895.P15341950861415432285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ((A007204 n * A295894 n) ^ 2)

end

end A295895.P15341950861415432285

namespace A295895

/-- `and(1, (A007204(n)*A295894(n))²)` -/
def P15341950861415432285.Spec : Prop :=
  ∀ n, P15341950861415432285.a n = A295895 n

end A295895

/-! ## A295895.P13959695908547762220

`and(1, (A014736(n)*A295894(n))²)`
-/

namespace A295895.P13959695908547762220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ((A014736 n * A295894 n) ^ 2)

end

end A295895.P13959695908547762220

namespace A295895

/-- `and(1, (A014736(n)*A295894(n))²)` -/
def P13959695908547762220.Spec : Prop :=
  ∀ n, P13959695908547762220.a n = A295895 n

end A295895

/-! ## A295895.P8079863783010062908

`and(1, (A014769(n)*A295894(n))²)`
-/

namespace A295895.P8079863783010062908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ((A014769 n * A295894 n) ^ 2)

end

end A295895.P8079863783010062908

namespace A295895

/-- `and(1, (A014769(n)*A295894(n))²)` -/
def P8079863783010062908.Spec : Prop :=
  ∀ n, P8079863783010062908.a n = A295895 n

end A295895

/-! ## A295895.P8588592103170858572

`and(1, (A014793(n)*A295894(n))²)`
-/

namespace A295895.P8588592103170858572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ((A014793 n * A295894 n) ^ 2)

end

end A295895.P8588592103170858572

namespace A295895

/-- `and(1, (A014793(n)*A295894(n))²)` -/
def P8588592103170858572.Spec : Prop :=
  ∀ n, P8588592103170858572.a n = A295895 n

end A295895

/-! ## A295895.P3123467411069597974

`A292603(A156552(A295894(n)²))`
-/

namespace A295895.P3123467411069597974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292603 (A156552 (A295894 n ^ 2).toNat).toNat

end

end A295895.P3123467411069597974

namespace A295895

/-- `A292603(A156552(A295894(n)²))` -/
def P3123467411069597974.Spec : Prop :=
  ∀ n, P3123467411069597974.a n = A295895 n

end A295895

/-! ## A295895.P5219465723459356140

`A132440(gcd(A295894(n)+2, A295894(n)))`
-/

namespace A295895.P5219465723459356140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132440 (Int.gcd (A295894 n + 2) (A295894 n))

end

end A295895.P5219465723459356140

namespace A295895

/-- `A132440(gcd(A295894(n)+2, A295894(n)))` -/
def P5219465723459356140.Spec : Prop :=
  ∀ n, P5219465723459356140.a n = A295895 n

end A295895

/-! ## A295895.P6143135303617225030

`and(A008417(A295894(n)²)², A295894(n))`
-/

namespace A295895.P6143135303617225030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008417 (A295894 n ^ 2).toNat ^ 2) (A295894 n)

end

end A295895.P6143135303617225030

namespace A295895

/-- `and(A008417(A295894(n)²)², A295894(n))` -/
def P6143135303617225030.Spec : Prop :=
  ∀ n, P6143135303617225030.a n = A295895 n

end A295895

/-! ## A295895.P2703578745474036140

`2-gcd(2, A295894(2*n+1))`
-/

namespace A295895.P2703578745474036140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Int.gcd 2 (A295894 (2 * n + 1)) : ℤ)

end

end A295895.P2703578745474036140

namespace A295895

/-- `2-gcd(2, A295894(2*n+1))` -/
def P2703578745474036140.Spec : Prop :=
  ∀ n, P2703578745474036140.a n = A295895 n

end A295895

/-! ## A295895.P11053443197863985430

`and(A008514(2*n)², A295894(n))`
-/

namespace A295895.P11053443197863985430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008514 (2 * n) ^ 2) (A295894 n)

end

end A295895.P11053443197863985430

namespace A295895

/-- `and(A008514(2*n)², A295894(n))` -/
def P11053443197863985430.Spec : Prop :=
  ∀ n, P11053443197863985430.a n = A295895 n

end A295895

/-! ## A295895.P14834816510997930606

`and(1, A008349(2*n)*A295894(n))`
-/

namespace A295895.P14834816510997930606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A008349 (2 * n) * A295894 n)

end

end A295895.P14834816510997930606

namespace A295895

/-- `and(1, A008349(2*n)*A295894(n))` -/
def P14834816510997930606.Spec : Prop :=
  ∀ n, P14834816510997930606.a n = A295895 n

end A295895

/-! ## A295895.P12956331627841213133

`and(1, A008362(2*n)*A295894(n))`
-/

namespace A295895.P12956331627841213133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A008362 (2 * n) * A295894 n)

end

end A295895.P12956331627841213133

namespace A295895

/-- `and(1, A008362(2*n)*A295894(n))` -/
def P12956331627841213133.Spec : Prop :=
  ∀ n, P12956331627841213133.a n = A295895 n

end A295895

/-!
# A295896: a(n) = 1 if there are no odd runs of 1's in the binary expansion of n followed by a 0 to their right, 0 otherwise.

The programs for A295896, the canonical program `A295896.P11963859378553721760` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295896 has offset 0).

The definition of A295896 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A295896.P11963859378553721760

`A053866(A005940(1+n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A295896

/-- `A053866(A005940(1+n))` -/
def P11963859378553721760.Spec : Prop :=
  ∀ n, P11963859378553721760.a n = A295896 n

theorem P11963859378553721760.correct : P11963859378553721760.Spec := by
  intro n
  simp only [A295896]

end A295896

/-! ## A295896.P17062424961115983845

`A000035(A000203(A005940(1+n)))`
-/

namespace A295896.P17062424961115983845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A000203 (A005940 (1 + n)).toNat).toNat

end

end A295896.P17062424961115983845

namespace A295896

/-- `A000035(A000203(A005940(1+n)))` -/
def P17062424961115983845.Spec : Prop :=
  ∀ n, P17062424961115983845.a n = A295896 n

end A295896

/-! ## A295896.P2531988921113424369

`C(n, or(n, round(n/3)))`
-/

namespace A295896.P2531988921113424369
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Int.lor (n : ℤ) (SequenceMachineLib.roundAway ((n : ℚ) / 3))).toNat

end

end A295896.P2531988921113424369

namespace A295896

/-- `C(n, or(n, round(n/3)))` -/
def P2531988921113424369.Spec : Prop :=
  ∀ n, (P2531988921113424369.a n : ℤ) = A295896 n

end A295896

/-! ## A295896.P2872941474126456113

`char[record[or(floor(n/2), n)]]`
-/

namespace A295896.P2872941474126456113
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌊(n : ℚ) / 2⌋ (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A295896.P2872941474126456113

namespace A295896

/-- `char[record[or(floor(n/2), n)]]` -/
def P2872941474126456113.Spec : Prop :=
  ∀ n, (P2872941474126456113.a n : ℤ) = A295896 n

end A295896

/-! ## A295896.P7583841918365378721

`char[record[xor(floor(n/2), n)]]`
-/

namespace A295896.P7583841918365378721
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ⌊(n : ℚ) / 2⌋ (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A295896.P7583841918365378721

namespace A295896

/-- `char[record[xor(floor(n/2), n)]]` -/
def P7583841918365378721.Spec : Prop :=
  ∀ n, (P7583841918365378721.a n : ℤ) = A295896 n

end A295896

/-! ## A295896.P1977913598819546199

`C(a(floor(n/2)), gcd(3, n+1))` with `a(0)=1`
-/

namespace A295896.P1977913598819546199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (a ⌊(n : ℚ) / 2⌋.toNat) (Nat.gcd 3 (n + 1))

end

end A295896.P1977913598819546199

namespace A295896

/-- `C(a(floor(n/2)), gcd(3, n+1))` -/
def P1977913598819546199.Spec : Prop :=
  ∀ n, (P1977913598819546199.a n : ℤ) = A295896 n

end A295896

/-! ## A295896.P329358962176453834

`((n+1)*a(floor(n/2)))²%3` with `a(0)=1`
-/

namespace A295896.P329358962176453834
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 1) * a ⌊(n : ℚ) / 2⌋.toNat) ^ 2 % 3

end

end A295896.P329358962176453834

namespace A295896

/-- `((n+1)*a(floor(n/2)))²%3` -/
def P329358962176453834.Spec : Prop :=
  ∀ n, (P329358962176453834.a n : ℤ) = A295896 n

end A295896

/-! ## A295896.P16553865502616775381

`char[or(n, floor(n/2))-and(n, 2*n)]`
-/

namespace A295896.P16553865502616775381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) ⌊(n : ℚ) / 2⌋ - (Nat.land n (2 * n) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A295896.P16553865502616775381

namespace A295896

/-- `char[or(n, floor(n/2))-and(n, 2*n)]` -/
def P16553865502616775381.Spec : Prop :=
  ∀ n, (P16553865502616775381.a n : ℤ) = A295896 n

end A295896

/-! ## A295896.P12301244985049024803

`A324054(n)%2`
-/

namespace A295896.P12301244985049024803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324054 n) 2

end

end A295896.P12301244985049024803

namespace A295896

/-- `A324054(n)%2` -/
def P12301244985049024803.Spec : Prop :=
  ∀ n, P12301244985049024803.a n = A295896 n

end A295896

/-! ## A295896.P8175058268195299410

`A324056(n)%2`
-/

namespace A295896.P8175058268195299410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324056 n) 2

end

end A295896.P8175058268195299410

namespace A295896

/-- `A324056(n)%2` -/
def P8175058268195299410.Spec : Prop :=
  ∀ n, P8175058268195299410.a n = A295896 n

end A295896

/-! ## A295896.P16693685641896855532

`A324058(n)%2`
-/

namespace A295896.P16693685641896855532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A324058 n) 2

end

end A295896.P16693685641896855532

namespace A295896

/-- `A324058(n)%2` -/
def P16693685641896855532.Spec : Prop :=
  ∀ n, P16693685641896855532.a n = A295896 n

end A295896

/-! ## A295896.P13924129035452523678

`A341392(n)%2`
-/

namespace A295896.P13924129035452523678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A341392 n) 2

end

end A295896.P13924129035452523678

namespace A295896

/-- `A341392(n)%2` -/
def P13924129035452523678.Spec : Prop :=
  ∀ n, P13924129035452523678.a n = A295896 n

end A295896

/-! ## A295896.P3108415956357918811

`A366795(n)%2`
-/

namespace A295896.P3108415956357918811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A366795 n) 2

end

end A295896.P3108415956357918811

namespace A295896

/-- `A366795(n)%2` -/
def P3108415956357918811.Spec : Prop :=
  ∀ n, P3108415956357918811.a n = A295896 n

end A295896

/-! ## A295896.P4338438856787183005

`and(1, A324055(n))`
-/

namespace A295896.P4338438856787183005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A324055 n)

end

end A295896.P4338438856787183005

namespace A295896

/-- `and(1, A324055(n))` -/
def P4338438856787183005.Spec : Prop :=
  ∀ n, P4338438856787183005.a n = A295896 n

end A295896

/-! ## A295896.P16093086577644471253

`char[record[A003188(n)]]`
-/

namespace A295896.P16093086577644471253
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A295896.P16093086577644471253

namespace A295896

/-- `char[record[A003188(n)]]` -/
def P16093086577644471253.Spec : Prop :=
  ∀ n, (P16093086577644471253.a n : ℤ) = A295896 n

end A295896

/-! ## A295896.P8336990535231277164

`char[record[A269170(n)]]`
-/

namespace A295896.P8336990535231277164
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269170 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A295896.P8336990535231277164

namespace A295896

/-- `char[record[A269170(n)]]` -/
def P8336990535231277164.Spec : Prop :=
  ∀ n, (P8336990535231277164.a n : ℤ) = A295896 n

end A295896

/-! ## A295896.P12931586625527408873

`char[A295897(n+1)]`
-/

namespace A295896.P12931586625527408873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295897 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A295896.P12931586625527408873

namespace A295896

/-- `char[A295897(n+1)]` -/
def P12931586625527408873.Spec : Prop :=
  ∀ n, (P12931586625527408873.a n : ℤ) = A295896 n

end A295896

/-! ## A295896.P17318240217345491587

`C(n, ∑[A268726(n)])`
-/

namespace A295896.P17318240217345491587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268726 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A295896.P17318240217345491587

namespace A295896

/-- `C(n, ∑[A268726(n)])` -/
def P17318240217345491587.Spec : Prop :=
  ∀ n, (P17318240217345491587.a n : ℤ) = A295896 n

end A295896

/-! ## A295896.P6724705335508017297

`A085405(A009947(n))`
-/

namespace A295896.P6724705335508017297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085405 (A009947 n).toNat

end

end A295896.P6724705335508017297

namespace A295896

/-- `A085405(A009947(n))` -/
def P6724705335508017297.Spec : Prop :=
  ∀ n, P6724705335508017297.a n = A295896 n

end A295896

/-!
# A295897: Numbers in whose binary expansion there are no 1-runs of odd length followed by a 0 to their right.

The programs for A295897, the canonical program `A295897.P10527860566330288964` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295897 has offset 1).

The definition of A295897 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295897.P10527860566330288964

`floor(A277335(n)/2)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A295897

/-- `floor(A277335(n)/2)` -/
def P10527860566330288964.Spec : Prop :=
  ∀ n, P10527860566330288964.a n = A295897 (n + 1)

theorem P10527860566330288964.correct : P10527860566330288964.Spec := by
  intro n
  simp only [A295897, Nat.add_sub_cancel]

end A295897

/-! ## A295897.P1318826717038762762

`floor((A048297(n)-1)/2)`
-/

namespace A295897.P1318826717038762762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A048297 n - 1 : ℚ) / 2⌋

end

end A295897.P1318826717038762762

namespace A295897

/-- `floor((A048297(n)-1)/2)` -/
def P1318826717038762762.Spec : Prop :=
  ∀ n, P1318826717038762762.a n = A295897 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1318826717038762762.correct : P1318826717038762762.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295897] [A295897.P1318826717038762762.a, A295897.P10527860566330288964.a] [A048297, A048297.P13500270705688942977.a, A277335, A277335.P13601565206693033398.a, A003714, A003714.P565032106299634425.a, A003849, A003849.P15070805603138295355.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a]

end A295897

/-! ## A295897.P7660746606377912118

`floor(3*A003714(n)/2)`
-/

namespace A295897.P7660746606377912118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * A003714 n : ℚ) / 2⌋

end

end A295897.P7660746606377912118

namespace A295897

/-- `floor(3*A003714(n)/2)` -/
def P7660746606377912118.Spec : Prop :=
  ∀ n, P7660746606377912118.a n = A295897 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7660746606377912118.correct : P7660746606377912118.Spec := by
  intro n
  simp only [A295897, Nat.add_sub_cancel, A295897.P7660746606377912118.a, A295897.P10527860566330288964.a, A003714, A003714.P565032106299634425.a, A277335, A277335.P13601565206693033398.a, A003849, A003849.P15070805603138295355.a, A193564, A193564.P7428461359431683456.f1, A193564.P7428461359431683456.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A295897

/-! ## A295897.P2878165928434631665

`(A277335(n)-A003849(n))/2`
-/

namespace A295897.P2878165928434631665
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277335 n - A003849 n : ℚ) / 2

end

end A295897.P2878165928434631665

namespace A295897

/-- `(A277335(n)-A003849(n))/2` -/
def P2878165928434631665.Spec : Prop :=
  ∀ n, P2878165928434631665.a n = (A295897 (n + 1) : ℚ)

end A295897

/-! ## A295897.P10956546376777776363

`A003714(n)+A003714(A319433(n))`
-/

namespace A295897.P10956546376777776363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003714 n + A003714 (A319433 n).toNat

end

end A295897.P10956546376777776363

namespace A295897

/-- `A003714(n)+A003714(A319433(n))` -/
def P10956546376777776363.Spec : Prop :=
  ∀ n, P10956546376777776363.a n = A295897 (n + 1)

end A295897

/-! ## A295897.P2689196525766495360

`record[or(floor(n/2), n)]`
-/

namespace A295897.P2689196525766495360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌊(n : ℚ) / 2⌋ (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P2689196525766495360

namespace A295897

/-- `record[or(floor(n/2), n)]` -/
def P2689196525766495360.Spec : Prop :=
  ∀ n, P2689196525766495360.a n = A295897 (n + 1)

end A295897

/-! ## A295897.P2138669077398039869

`record[xor(floor(n/2), n)]`
-/

namespace A295897.P2138669077398039869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ⌊(n : ℚ) / 2⌋ (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P2138669077398039869

namespace A295897

/-- `record[xor(floor(n/2), n)]` -/
def P2138669077398039869.Spec : Prop :=
  ∀ n, P2138669077398039869.a n = A295897 (n + 1)

end A295897

/-! ## A295897.P10238832407789370906

`record[ceil(xor(2*n-1, n)/2)]`
-/

namespace A295897.P10238832407789370906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.xor ((2 * n : ℤ) - 1) (n : ℤ) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P10238832407789370906

namespace A295897

/-- `record[ceil(xor(2*n-1, n)/2)]` -/
def P10238832407789370906.Spec : Prop :=
  ∀ n, P10238832407789370906.a n = A295897 (n + 1)

end A295897

/-! ## A295897.P2951584842032263660

`record[xor(2*n, and(n, -2))/2]`
-/

namespace A295897.P2951584842032263660
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor (2 * n : ℤ) (Int.land (n : ℤ) (-2)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P2951584842032263660

namespace A295897

/-- `record[xor(2*n, and(n, -2))/2]` -/
def P2951584842032263660.Spec : Prop :=
  ∀ n, P2951584842032263660.a n = (A295897 (n + 1) : ℚ)

end A295897

/-! ## A295897.P15764300462139243788

`record[-ceil(xor(2*n, -n)/2)]`
-/

namespace A295897.P15764300462139243788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -⌈(Int.xor (2 * n : ℤ) (-(n : ℤ)) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P15764300462139243788

namespace A295897

/-- `record[-ceil(xor(2*n, -n)/2)]` -/
def P15764300462139243788.Spec : Prop :=
  ∀ n, P15764300462139243788.a n = A295897 (n + 1)

end A295897

/-! ## A295897.P12520168604817289887

`record[(or(2*n+1, n)-1)/2]`
-/

namespace A295897.P12520168604817289887
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lor (2 * n + 1) n : ℤ) - 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P12520168604817289887

namespace A295897

/-- `record[(or(2*n+1, n)-1)/2]` -/
def P12520168604817289887.Spec : Prop :=
  ∀ n, P12520168604817289887.a n = (A295897 (n + 1) : ℚ)

end A295897

/-! ## A295897.P4183667209629750925

`record[round(xor(2*n+1, n+1)/2)]`
-/

namespace A295897.P4183667209629750925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor (2 * n + 1) (n + 1) : ℚ) / 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P4183667209629750925

namespace A295897

/-- `record[round(xor(2*n+1, n+1)/2)]` -/
def P4183667209629750925.Spec : Prop :=
  ∀ n, P4183667209629750925.a n = A295897 (n + 1)

end A295897

/-! ## A295897.P442385444384004293

`record[(or(or(1, n)+n, n)+1)/2]-1`
-/

namespace A295897.P442385444384004293
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor (Nat.lor 1 n + n) n + 1 : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 1

end

end A295897.P442385444384004293

namespace A295897

/-- `record[(or(or(1, n)+n, n)+1)/2]-1` -/
def P442385444384004293.Spec : Prop :=
  ∀ n, P442385444384004293.a n = (A295897 (n + 1) : ℚ)

end A295897

/-! ## A295897.P7928898269907487166

`record[floor(3*n/2)-and(n, floor(n/2))]`
-/

namespace A295897.P7928898269907487166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n : ℚ) / 2⌋ - Int.land (n : ℤ) ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P7928898269907487166

namespace A295897

/-- `record[floor(3*n/2)-and(n, floor(n/2))]` -/
def P7928898269907487166.Spec : Prop :=
  ∀ n, P7928898269907487166.a n = A295897 (n + 1)

end A295897

/-! ## A295897.P18418437891851646370

`record[ceil(1/2*xor(2*n+1, n+1))]`
-/

namespace A295897.P18418437891851646370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 : ℚ) / 2 * (Nat.xor (2 * n + 1) (n + 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P18418437891851646370

namespace A295897

/-- `record[ceil(1/2*xor(2*n+1, n+1))]` -/
def P18418437891851646370.Spec : Prop :=
  ∀ n, P18418437891851646370.a n = A295897 (n + 1)

end A295897

/-! ## A295897.P2458149630750627249

`ceil((1+record[xor(n+n+1, n)])/2)-1`
-/

namespace A295897.P2458149630750627249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + (n + 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 2⌉ - 1

end

end A295897.P2458149630750627249

namespace A295897

/-- `ceil((1+record[xor(n+n+1, n)])/2)-1` -/
def P2458149630750627249.Spec : Prop :=
  ∀ n, P2458149630750627249.a n = A295897 (n + 1)

end A295897

/-! ## A295897.P13097405834045110528

`record[2*a(floor(n/2))+floor((n+1)/2)%2]` with `a(0)=0`
-/

namespace A295897.P13097405834045110528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  2 * f1 ⌊(n : ℚ) / 2⌋.toNat + Int.tmod ⌊(n + 1 : ℚ) / 2⌋ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P13097405834045110528

namespace A295897

/-- `record[2*a(floor(n/2))+floor((n+1)/2)%2]` -/
def P13097405834045110528.Spec : Prop :=
  ∀ n, P13097405834045110528.a n = A295897 (n + 1)

end A295897

/-! ## A295897.P17233428959371764908

`lt[0, A295896(n)]`
-/

namespace A295897.P17233428959371764908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295896 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A295897.P17233428959371764908

namespace A295897

/-- `lt[0, A295896(n)]` -/
def P17233428959371764908.Spec : Prop :=
  ∀ n, (P17233428959371764908.a n : ℤ) = A295897 (n + 1)

end A295897

/-! ## A295897.P15676415023641064830

`eq[A107751(n), A295896(n)]`
-/

namespace A295897.P15676415023641064830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107751 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295896 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A295897.P15676415023641064830

namespace A295897

/-- `eq[A107751(n), A295896(n)]` -/
def P15676415023641064830.Spec : Prop :=
  ∀ n, (P15676415023641064830.a n : ℤ) = A295897 (n + 1)

end A295897

/-! ## A295897.P3624792361039819468

`record[A003188(n)]`
-/

namespace A295897.P3624792361039819468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295897.P3624792361039819468

namespace A295897

/-- `record[A003188(n)]` -/
def P3624792361039819468.Spec : Prop :=
  ∀ n, P3624792361039819468.a n = A295897 (n + 1)

end A295897

/-!
# A295899: Number of minimal dominating sets in the n X n bishop graph.

The programs for A295899, there is no canonical definition to state claims against.
-/

/-! ## A295899.P9806640456426843768

`A291060(n+1)-A008585(A187239(n+1))`
-/

namespace A295899.P9806640456426843768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291060 (n + 1) - A008585 (A187239 (n + 1)).toNat

end

end A295899.P9806640456426843768

