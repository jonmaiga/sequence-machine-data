import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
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
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A203900: a(n)=f(a(n-1)+1,a(n-2),a(n-3)+1), where f(x,y,z)=yz+zx+xy and (a(1),a(2),a(3))=(0,0,1).

The programs for A203900, there is no canonical definition to state claims against.
-/

/-! ## A203900.P1781006834616283880

`A045917(∏[Δ[A273905(n+2)]])`
-/

namespace A203900.P1781006834616283880
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273905 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045917 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A203900.P1781006834616283880

/-! ## A203900.P9806733825126594344

`∑[A233764(A000045(floor((n/2)²)))]`
-/

namespace A203900.P9806733825126594344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233764 (A000045 ⌊((n : ℚ) / 2) ^ 2⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203900.P9806733825126594344

/-! ## A203900.P9872858403316951707

`(A393722(3*(n+1))-A242681(n+5))%A333249(n)`
-/

namespace A203900.P9872858403316951707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A393722 (3 * (n + 1)) - A242681 (n + 5)) (A333249 n)

end

end A203900.P9872858403316951707

/-!
# A203901: a(n)=f(a(n-1)+1,a(n-2)+1,a(n-3)), where f(x,y,z)=yz+zx+xy and (a(1),a(2),a(3))=(0,0,1).

The programs for A203901, there is no canonical definition to state claims against.
-/

/-! ## A203901.P2045242093832792868

`A008624(∑[A023360(∑[n])])`
-/

namespace A203901.P2045242093832792868
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023360 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A203901.P2045242093832792868

/-! ## A203901.P3746203548192026669

`A072931(∑[A012840(n+1)]+n)`
-/

namespace A203901.P3746203548192026669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012840 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072931 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A203901.P3746203548192026669

/-!
# A203902: a(n)=f(a(n-1)+1,a(n-2)+1,a(n-3)+1), where f(x,y,z)=yz+zx+xy and (a(1),a(2),a(3))=(0,0,1).

The programs for A203902, there is no canonical definition to state claims against.
-/

/-! ## A203902.P14766466588417693701

`A162690(a(n-2)+1)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A203902.P14766466588417693701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  A162690 (a (n - 2) + 1).toNat

end

end A203902.P14766466588417693701

/-! ## A203902.P2787346129256112896

`floor(A095617(n+3)^(atan(n)-1))`
-/

namespace A203902.P2787346129256112896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A095617 (n + 3) : ℝ) ^ (Real.arctan (n : ℝ) - 1)⌋

end

end A203902.P2787346129256112896

/-!
# A203903: a(n)=f(a(1),a(2),...,a(n-1)), where f=(n-2)-nd elementary symmetric function and a(1)=1, a(2)=1, a(3)=1.

The programs for A203903, there is no canonical definition to state claims against.
-/

/-! ## A203903.P12659876243794964094

`floor(sqrt(∑{d}[A264610(n), #]))`
-/

namespace A203903.P12659876243794964094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264610 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A203903.P12659876243794964094

/-! ## A203903.P2931651048914655533

`A237980(2^n+2-n)`
-/

namespace A203903.P2931651048914655533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237980 ((2 ^ n : ℤ) + (2 - (n : ℤ))).toNat

end

end A203903.P2931651048914655533

/-!
# A203904: Triangular array T; for n>0, row n shows the coefficients of a reduced polynomial having zeros -k/(n+1) for k=1,2,...,n.

The programs for A203904, there is no canonical definition to state claims against.
-/

/-! ## A203904.P2034449542809546991

`A056856(n+1)/A051190(A002024(n+1))`
-/

namespace A203904.P2034449542809546991
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056856 (n + 1) : ℚ) / (A051190 (A002024 (n + 1)).toNat : ℚ)

end

end A203904.P2034449542809546991

/-! ## A203904.P2294578514131097242

`A076112(n+1)/A051190(A002024(n+1))*A130534(n)`
-/

namespace A203904.P2294578514131097242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A076112 (n + 1) : ℚ) / (A051190 (A002024 (n + 1)).toNat : ℚ) * (A130534 n : ℚ)

end

end A203904.P2294578514131097242

/-! ## A203904.P10406150087908555253

`A056856(n+1)/A293810(A049614(n))`
-/

namespace A203904.P10406150087908555253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056856 (n + 1) : ℚ) / (A293810 (A049614 n).toNat : ℚ)

end

end A203904.P10406150087908555253

/-! ## A203904.P991528611170733166

`A056856(n+1)/A038548(A083313(n))`
-/

namespace A203904.P991528611170733166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056856 (n + 1) : ℚ) / (A038548 (A083313 n).toNat : ℚ)

end

end A203904.P991528611170733166

/-! ## A203904.P1950840053919030798

`A056856(n+1)/A000120(A076359(2*(n+1)))`
-/

namespace A203904.P1950840053919030798
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056856 (n + 1) : ℚ) / (A000120 (A076359 (2 * (n + 1))).toNat : ℚ)

end

end A203904.P1950840053919030798

/-!
# A203905: Symmetric matrix based on (1,0,1,0,1,0,1,0,...), by antidiagonals.

The programs for A203905, the canonical program `A203905.P7367023948062970657` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203905 has offset 1).

The definition of A203905 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A203905.P7367023948062970657

`∑[A197870(n)]*A008619(A004197(n))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A203905

/-- `∑[A197870(n)]*A008619(A004197(n))` -/
def P7367023948062970657.Spec : Prop :=
  ∀ n, P7367023948062970657.a n = A203905 (n + 1)

theorem P7367023948062970657.correct : P7367023948062970657.Spec := by
  intro n
  simp only [A203905, Nat.add_sub_cancel]

end A203905

/-! ## A203905.P6136098903483980644

`A008619(A004197(n))*A057211(n+1)`
-/

namespace A203905.P6136098903483980644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A004197 n).toNat * A057211 (n + 1)

end

end A203905.P6136098903483980644

namespace A203905

/-- `A008619(A004197(n))*A057211(n+1)` -/
def P6136098903483980644.Spec : Prop :=
  ∀ n, P6136098903483980644.a n = A203905 (n + 1)

end A203905

/-! ## A203905.P14160724502412851800

`A057211(n+1)*A065033(A003983(n+1))`
-/

namespace A203905.P14160724502412851800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057211 (n + 1) * A065033 (A003983 (n + 1)).toNat

end

end A203905.P14160724502412851800

namespace A203905

/-- `A057211(n+1)*A065033(A003983(n+1))` -/
def P14160724502412851800.Spec : Prop :=
  ∀ n, P14160724502412851800.a n = A203905 (n + 1)

end A203905

/-! ## A203905.P374499912822658922

`A008619(A004197(n))*A059841(A049581(n))`
-/

namespace A203905.P374499912822658922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A004197 n).toNat * A059841 (A049581 n).toNat

end

end A203905.P374499912822658922

namespace A203905

/-- `A008619(A004197(n))*A059841(A049581(n))` -/
def P374499912822658922.Spec : Prop :=
  ∀ n, P374499912822658922.a n = A203905 (n + 1)

end A203905

/-! ## A203905.P10269584711713261494

`A203951(A185868(n+1))`
-/

namespace A203905.P10269584711713261494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203951 (A185868 (n + 1)).toNat

end

end A203905.P10269584711713261494

namespace A203905

/-- `A203951(A185868(n+1))` -/
def P10269584711713261494.Spec : Prop :=
  ∀ n, P10269584711713261494.a n = A203905 (n + 1)

end A203905

/-! ## A203905.P13154374463798593570

`A008619(A001222(A152714(n)))*A057211(n+1)`
-/

namespace A203905.P13154374463798593570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A001222 (A152714 n).toNat).toNat * A057211 (n + 1)

end

end A203905.P13154374463798593570

namespace A203905

/-- `A008619(A001222(A152714(n)))*A057211(n+1)` -/
def P13154374463798593570.Spec : Prop :=
  ∀ n, P13154374463798593570.a n = A203905 (n + 1)

end A203905

/-! ## A203905.P14500015124022495966

`A332998(2*A131816(n)+1)`
-/

namespace A203905.P14500015124022495966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332998 (2 * A131816 n + 1).toNat

end

end A203905.P14500015124022495966

namespace A203905

/-- `A332998(2*A131816(n)+1)` -/
def P14500015124022495966.Spec : Prop :=
  ∀ n, P14500015124022495966.a n = A203905 (n + 1)

end A203905

/-! ## A203905.P231860704254571366

`A008619(A004197(n))*A059841(A330240(n))`
-/

namespace A203905.P231860704254571366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A004197 n).toNat * A059841 (A330240 n).toNat

end

end A203905.P231860704254571366

namespace A203905

/-- `A008619(A004197(n))*A059841(A330240(n))` -/
def P231860704254571366.Spec : Prop :=
  ∀ n, P231860704254571366.a n = A203905 (n + 1)

end A203905

/-! ## A203905.P9666262026286504418

`A332998(A250742(n+1))`
-/

namespace A203905.P9666262026286504418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332998 (A250742 (n + 1)).toNat

end

end A203905.P9666262026286504418

namespace A203905

/-- `A332998(A250742(n+1))` -/
def P9666262026286504418.Spec : Prop :=
  ∀ n, P9666262026286504418.a n = A203905 (n + 1)

end A203905

/-! ## A203905.P14706195234182673419

`A320655(A036561(n))`
-/

namespace A203905.P14706195234182673419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320655 (A036561 n).toNat

end

end A203905.P14706195234182673419

namespace A203905

/-- `A320655(A036561(n))` -/
def P14706195234182673419.Spec : Prop :=
  ∀ n, P14706195234182673419.a n = A203905 (n + 1)

end A203905

/-!
# A203906: Array: row n shows the coefficients of the characteristic polynomial of the n-th principal submatrix of A203905.

The programs for A203906, there is no canonical definition to state claims against.
-/

/-! ## A203906.P13318314613106055766

`A202671(A187829(n+1))%16`
-/

namespace A203906.P13318314613106055766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A202671 (A187829 (n + 1)).toNat) 16

end

end A203906.P13318314613106055766

/-!
# A203908: Multiplicative with a(p^e) = abs(p-e).

The programs for A203908, the canonical program `A203908.P3226581722548573154` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203908 has offset 1).

The definition of A203908 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A203908.P3226581722548573154

`∏{p}[n+1, abs(val(n+1, #)-#)]`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A203908

/-- `∏{p}[n+1, abs(val(n+1, #)-#)]` -/
def P3226581722548573154.Spec : Prop :=
  ∀ n, P3226581722548573154.a n = A203908 (n + 1)

theorem P3226581722548573154.correct : P3226581722548573154.Spec := by
  intro n
  simp only [A203908, Nat.add_sub_cancel]

end A203908

/-! ## A203908.P5580463675073716002

`sqrt(∏{p}[n+1, (val(n+1, #)-#)²])`
-/

namespace A203908.P5580463675073716002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((∏ p ∈ Nat.primeFactors (f1 n), ((SequenceMachineLib.valuation (n + 1) p : ℤ) - (p : ℤ)) ^ 2 : ℤ) : ℝ)

end

end A203908.P5580463675073716002

namespace A203908

/-- `sqrt(∏{p}[n+1, (val(n+1, #)-#)²])` -/
def P5580463675073716002.Spec : Prop :=
  ∀ n, P5580463675073716002.a n = (A203908 (n + 1) : ℝ)

end A203908

/-! ## A203908.P15843147436260115787

`A023416(A243305(n+1)-A000190(n+1))`
-/

namespace A203908.P15843147436260115787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A243305 (n + 1) - A000190 (n + 1)).toNat

end

end A203908.P15843147436260115787

namespace A203908

/-- `A023416(A243305(n+1)-A000190(n+1))` -/
def P15843147436260115787.Spec : Prop :=
  ∀ n, P15843147436260115787.a n = A203908 (n + 1)

end A203908

/-! ## A203908.P12191532239563293338

`A346485(∑{d}[n+1, lcm(#, n+1)]*A183037(n+1))`
-/

namespace A203908.P12191532239563293338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346485 (((∑ d ∈ Nat.divisors (f1 n), Nat.lcm d (n + 1) : ℕ) : ℤ) * A183037 (n + 1)).toNat

end

end A203908.P12191532239563293338

namespace A203908

/-- `A346485(∑{d}[n+1, lcm(#, n+1)]*A183037(n+1))` -/
def P12191532239563293338.Spec : Prop :=
  ∀ n, P12191532239563293338.a n = A203908 (n + 1)

end A203908

/-!
# A203909: Number of (n+1)X2 0..6 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203909, there is no canonical definition to state claims against.
-/

/-! ## A203909.P16882374316876214905

`A203913(∑[n]+1)`
-/

namespace A203909.P16882374316876214905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203913 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A203909.P16882374316876214905

/-! ## A203909.P6243032828538418061

`record[root(A203913(n+1), A007318(n))]`
-/

namespace A203909.P6243032828538418061
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A203913 (n + 1) : ℝ) ^ (1 / (A007318 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203909.P6243032828538418061

/-! ## A203909.P17690532677544931692

`record[root(A203913(n+1), A085478(n))]`
-/

namespace A203909.P17690532677544931692
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A203913 (n + 1) : ℝ) ^ (1 / (A085478 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203909.P17690532677544931692

/-! ## A203909.P4662388540152201885

`record[gcd(A004197(n), A203913(n+1))]`
-/

namespace A203909.P4662388540152201885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004197 n) (A203913 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203909.P4662388540152201885

/-! ## A203909.P9996341077661877790

`record[root(A203913(n+1), A089072(n+1))]`
-/

namespace A203909.P9996341077661877790
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A203913 (n + 1) : ℝ) ^ (1 / (A089072 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203909.P9996341077661877790

/-!
# A203910: Number of (n+1)X3 0..6 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203910, there is no canonical definition to state claims against.
-/

/-! ## A203910.P12449325723239135497

`A203913(∑[n+1]+2)`
-/

namespace A203910.P12449325723239135497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203913 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A203910.P12449325723239135497

/-! ## A203910.P3018528036772130945

`record[A203913(A008795(n)+2)]`
-/

namespace A203910.P3018528036772130945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203913 (A008795 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203910.P3018528036772130945

/-! ## A203910.P4577629431195796359

`record[root(A203913(n+2), A330896(n+1))]`
-/

namespace A203910.P4577629431195796359
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A203913 (n + 2) : ℝ) ^ (1 / (A330896 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203910.P4577629431195796359

/-!
# A203911: Number of (n+1) X 4 0..6 arrays with column and row pair sums b(i,j) = a(i,j)+a(i,j-1) and c(i,j) = a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203911, there is no canonical definition to state claims against.
-/

/-! ## A203911.P5392783524566748351

`A203913(A055999(n)+4)`
-/

namespace A203911.P5392783524566748351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203913 (A055999 n + 4).toNat

end

end A203911.P5392783524566748351

/-!
# A203912: Number of (n+1)X5 0..6 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203912, there is no canonical definition to state claims against.
-/

/-! ## A203912.P2580310968312732001

`A203913(A000217(n+4)-n)`
-/

namespace A203912.P2580310968312732001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203913 (A000217 (n + 4) - (n : ℤ)).toNat

end

end A203912.P2580310968312732001

/-!
# A203915: Number of (n+2)X(n+2) 0..1 arrays with every 3X3 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..1 introduced in row major order.

The programs for A203915, there is no canonical definition to state claims against.
-/

/-! ## A203915.P16917426630399796420

`A203923((n+1)²+n²)`
-/

namespace A203915.P16917426630399796420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 ((n + 1) ^ 2 + n ^ 2)

end

end A203915.P16917426630399796420

/-! ## A203915.P18378406848120975550

`record[gcd(A003987(n), A203923(n+1))]`
-/

namespace A203915.P18378406848120975550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A203923 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203915.P18378406848120975550

/-!
# A203916: Number of (n+2) X 3 0..1 arrays with every 3 X 3 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..1 introduced in row major order.

The programs for A203916, the canonical program `A203916.P2501060195601350991` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203916 has offset 1).

The definition of A203916 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 178 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A203916.P3609677406028424069

`ogf((112+56x+224x^2+128x^3)/(1-3x-6x^3-4x^4))`
-/

namespace A203916.P3609677406028424069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [112, 56, 224, 128] [1, -3, 0, -6, -4] n

end

end A203916.P3609677406028424069

namespace A203916

/-- `ogf((112+56x+224x^2+128x^3)/(1-3x-6x^3-4x^4))` -/
def P3609677406028424069.Spec : Prop :=
  ∀ n, P3609677406028424069.a n = A203916 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3609677406028424069.correct : P3609677406028424069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203916] [A203916.P3609677406028424069.a, A203916.P2501060195601350991.a] [A184606, A184606.P11209596230476488374.a]

end A203916

/-! ## A203916.P2501060195601350991

`4*A184606(n+2)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A203916

/-- `4*A184606(n+2)` -/
def P2501060195601350991.Spec : Prop :=
  ∀ n, P2501060195601350991.a n = A203916 (n + 1)

theorem P2501060195601350991.correct : P2501060195601350991.Spec := by
  intro n
  simp only [A203916, Nat.add_sub_cancel]

end A203916

/-! ## A203916.P4298917079964058741

`A203923(∑[n]+1)`
-/

namespace A203916.P4298917079964058741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A203916.P4298917079964058741

namespace A203916

/-- `A203923(∑[n]+1)` -/
def P4298917079964058741.Spec : Prop :=
  ∀ n, P4298917079964058741.a n = A203916 (n + 1)

end A203916

/-! ## A203916.P10866991862344657002

`record[A010054(n)*A203923(n+1)]`
-/

namespace A203916.P10866991862344657002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A203923 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203916.P10866991862344657002

namespace A203916

/-- `record[A010054(n)*A203923(n+1)]` -/
def P10866991862344657002.Spec : Prop :=
  ∀ n, P10866991862344657002.a n = A203916 (n + 1)

end A203916

/-!
# A203917: Number of (n+2)X4 0..1 arrays with every 3X3 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..1 introduced in row major order.

The programs for A203917, there is no canonical definition to state claims against.
-/

/-! ## A203917.P14661166360457593485

`A203923(∑[n+1]+2)`
-/

namespace A203917.P14661166360457593485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A203917.P14661166360457593485

/-! ## A203917.P12752377156982070577

`record[A203923(A007401(n+1)+2)]`
-/

namespace A203917.P12752377156982070577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (A007401 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203917.P12752377156982070577

/-! ## A203917.P9063726744207351506

`record[A203923(A000037(n+1)+n+1)]`
-/

namespace A203917.P9063726744207351506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (A000037 (n + 1) + (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203917.P9063726744207351506

/-! ## A203917.P7868337497409517082

`record[A203923(A002024(n+1)+n+2)]`
-/

namespace A203917.P7868337497409517082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (A002024 (n + 1) + (n + 2 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203917.P7868337497409517082

/-! ## A203917.P2607033969170788867

`record[A203923(A061579(n+1))]`
-/

namespace A203917.P2607033969170788867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (A061579 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203917.P2607033969170788867

/-!
# A203918: Number of (n+2)X5 0..1 arrays with every 3X3 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..1 introduced in row major order.

The programs for A203918, there is no canonical definition to state claims against.
-/

/-! ## A203918.P8873610459543749672

`A203923(A167614(n+1))`
-/

namespace A203918.P8873610459543749672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (A167614 (n + 1)).toNat

end

end A203918.P8873610459543749672

/-!
# A203919: Number of (n+2)X6 0..1 arrays with every 3X3 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..1 introduced in row major order.

The programs for A203919, there is no canonical definition to state claims against.
-/

/-! ## A203919.P9710262067523848271

`A203923(A374004(n+1))`
-/

namespace A203919.P9710262067523848271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (A374004 (n + 1)).toNat

end

end A203919.P9710262067523848271

/-! ## A203919.P8825305117665090357

`A203923(A141214(n+1))`
-/

namespace A203919.P8825305117665090357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (A141214 (n + 1)).toNat

end

end A203919.P8825305117665090357

/-!
# A203920: Number of (n+2)X7 0..1 arrays with every 3X3 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..1 introduced in row major order.

The programs for A203920, there is no canonical definition to state claims against.
-/

/-! ## A203920.P4177521011492499088

`A203923(A374005(n+1))`
-/

namespace A203920.P4177521011492499088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (A374005 (n + 1)).toNat

end

end A203920.P4177521011492499088

/-!
# A203921: Number of (n+2)X8 0..1 arrays with every 3X3 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..1 introduced in row major order.

The programs for A203921, there is no canonical definition to state claims against.
-/

/-! ## A203921.P12138845194114700877

`A203923(A374007(n+1))`
-/

namespace A203921.P12138845194114700877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (A374007 (n + 1)).toNat

end

end A203921.P12138845194114700877

/-!
# A203922: Number of (n+2)X9 0..1 arrays with every 3X3 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..1 introduced in row major order.

The programs for A203922, there is no canonical definition to state claims against.
-/

/-! ## A203922.P9920137763009483279

`A203923(A374008(n+1))`
-/

namespace A203922.P9920137763009483279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203923 (A374008 (n + 1)).toNat

end

end A203922.P9920137763009483279

/-!
# A203925: 3^n! - 2^n!.

The programs for A203925, the canonical program `A203925.P9887932654073069139` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203925 has offset 0).

The definition of A203925 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n!-2^n!` (program `A203925.P9887932654073069139`, by `A203925.P9887932654073069139.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A203925.P9887932654073069139

`3^n!-2^n!`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A203925

/-- `3^n!-2^n!` -/
def P9887932654073069139.Spec : Prop :=
  ∀ n, P9887932654073069139.a n = A203925 n

theorem P9887932654073069139.correct : P9887932654073069139.Spec := by
  intro n
  simp only [A203925]

end A203925

/-!
# A203926: Number of (n+1)X(n+1) 0..5 arrays with every 2X2 subblock having equal diagonal elements or equal antidiagonal elements.

The programs for A203926, there is no canonical definition to state claims against.
-/

/-! ## A203926.P17022278499125237066

`A203934((n+1)²+n²)`
-/

namespace A203926.P17022278499125237066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203934 ((n + 1) ^ 2 + n ^ 2)

end

end A203926.P17022278499125237066

/-!
# A203927: Number of (n+1)X2 0..5 arrays with every 2X2 subblock having equal diagonal elements or equal antidiagonal elements.

The programs for A203927, there is no canonical definition to state claims against.
-/

/-! ## A203927.P17934671536946983628

`36*11^(n+1)`
-/

namespace A203927.P17934671536946983628
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  36 * 11 ^ (n + 1)

end

end A203927.P17934671536946983628

/-! ## A203927.P6364740412512153110

`lcm(36, 11^(n+1))`
-/

namespace A203927.P6364740412512153110
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 36 (11 ^ (n + 1))

end

end A203927.P6364740412512153110

/-! ## A203927.P16151588961071465595

`11*a(n-1)` with `a(0)=396`
-/

namespace A203927.P16151588961071465595
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [396] fun n a =>
  11 * a (n - 1)

end

end A203927.P16151588961071465595

/-! ## A203927.P17064886707824526518

`Δ[2*A199761(1+n)]`
-/

namespace A203927.P17064886707824526518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A199761 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A203927.P17064886707824526518

/-! ## A203927.P9742403626337997498

`Δ[3*A199023(n+1)]`
-/

namespace A203927.P9742403626337997498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A199023 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A203927.P9742403626337997498

/-! ## A203927.P8368526536292864440

`Δ[4*A199760(n+1)]`
-/

namespace A203927.P8368526536292864440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A199760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A203927.P8368526536292864440

/-! ## A203927.P2799342223511592934

`Δ[4*A268839(n+1)]`
-/

namespace A203927.P2799342223511592934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A268839 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A203927.P2799342223511592934

/-!
# A203928: Number of (n+1) X 3 0..5 arrays with every 2 X 2 subblock having equal diagonal elements or equal antidiagonal elements.

The programs for A203928, there is no canonical definition to state claims against.
-/

/-! ## A203928.P11952271047414147210

`A203934(∑[n+1]+2)`
-/

namespace A203928.P11952271047414147210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203934 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A203928.P11952271047414147210

/-! ## A203928.P12917571800962506316

`record[A203934(abs(A201163(n)))]`
-/

namespace A203928.P12917571800962506316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203934 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203928.P12917571800962506316

/-!
# A203929: Number of (n+1) X 4 0..5 arrays with every 2 X 2 subblock having equal diagonal elements or equal antidiagonal elements.

The programs for A203929, there is no canonical definition to state claims against.
-/

/-! ## A203929.P3179454257106544541

`A203934(∑[n+2]+4)`
-/

namespace A203929.P3179454257106544541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203934 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A203929.P3179454257106544541

/-!
# A203930: Number of (n+1)X5 0..5 arrays with every 2X2 subblock having equal diagonal elements or equal antidiagonal elements.

The programs for A203930, there is no canonical definition to state claims against.
-/

/-! ## A203930.P16752392863521957870

`A203934(A141214(n)+7)`
-/

namespace A203930.P16752392863521957870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203934 (A141214 n + 7).toNat

end

end A203930.P16752392863521957870

/-! ## A203930.P244172343932210913

`A203934(A141214(n+1))`
-/

namespace A203930.P244172343932210913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203934 (A141214 (n + 1)).toNat

end

end A203930.P244172343932210913

/-!
# A203931: Number of (n+1)X6 0..5 arrays with every 2X2 subblock having equal diagonal elements or equal antidiagonal elements.

The programs for A203931, there is no canonical definition to state claims against.
-/

/-! ## A203931.P3701969669929562469

`A203934(eq[7, A066657(n)])`
-/

namespace A203931.P3701969669929562469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203934 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A203931.P3701969669929562469

/-!
# A203933: Number of (n+1)X8 0..5 arrays with every 2X2 subblock having equal diagonal elements or equal antidiagonal elements.

The programs for A203933, there is no canonical definition to state claims against.
-/

/-! ## A203933.P10376041322555948250

`A203934(eq[11, A066657(n)])`
-/

namespace A203933.P10376041322555948250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203934 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A203933.P10376041322555948250

/-!
# A203935: Number of lattice 2n-gons with edges on distinct lines.

The programs for A203935, there is no canonical definition to state claims against.
-/

/-! ## A203935.P9709562915087804593

`∑[A329303(∑[A378690(n)])]`
-/

namespace A203935.P9709562915087804593
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378690 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329303 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203935.P9709562915087804593

/-!
# A203936: Number of (n+1)X(n+1) 0..5 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) nondecreasing in column and row directions, respectively.

The programs for A203936, there is no canonical definition to state claims against.
-/

/-! ## A203936.P10026794560801258760

`A203944((n+1)²+n²)`
-/

namespace A203936.P10026794560801258760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 ((n + 1) ^ 2 + n ^ 2)

end

end A203936.P10026794560801258760

/-!
# A203937: Number of (n+1) X 2 0..5 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) nondecreasing in column and row directions, respectively.

The programs for A203937, there is no canonical definition to state claims against.
-/

/-! ## A203937.P18078910910339256511

`A203944(∑[n]+1)`
-/

namespace A203937.P18078910910339256511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A203937.P18078910910339256511

/-! ## A203937.P10106011569123771984

`record[A203944(n+1)/A022168(n)]`
-/

namespace A203937.P10106011569123771984
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A203944 (n + 1) : ℚ) / (A022168 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203937.P10106011569123771984

/-! ## A203937.P18151330534583316460

`record[A203944(n+1)/A178301(n)]`
-/

namespace A203937.P18151330534583316460
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A203944 (n + 1) : ℚ) / (A178301 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203937.P18151330534583316460

/-! ## A203937.P16067334383205011260

`record[gcd(A002262(n), A203944(n+1))]`
-/

namespace A203937.P16067334383205011260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A203944 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203937.P16067334383205011260

/-! ## A203937.P7746633011879933419

`record[A203944(n+1)/A211836(n+1)]`
-/

namespace A203937.P7746633011879933419
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A203944 (n + 1) : ℚ) / (A211836 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203937.P7746633011879933419

/-!
# A203938: Number of (n+1)X3 0..5 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) nondecreasing in column and row directions, respectively.

The programs for A203938, there is no canonical definition to state claims against.
-/

/-! ## A203938.P7063059570514723295

`A203944(∑[n+1]+2)`
-/

namespace A203938.P7063059570514723295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A203938.P7063059570514723295

/-! ## A203938.P8211290314680931412

`record[gcd(A002262(n), A203944(n+2))]`
-/

namespace A203938.P8211290314680931412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A203944 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203938.P8211290314680931412

/-! ## A203938.P14557163990302634977

`record[A203944(abs(A201163(n)))]`
-/

namespace A203938.P14557163990302634977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203938.P14557163990302634977

/-! ## A203938.P564900327728980160

`record[A203944(Δ[A003453(n+5)])]`
-/

namespace A203938.P564900327728980160
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203938.P564900327728980160

/-!
# A203939: Number of (n+1)X4 0..5 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) nondecreasing in column and row directions, respectively.

The programs for A203939, there is no canonical definition to state claims against.
-/

/-! ## A203939.P1051729856563868698

`A203944(∑[n+2]+4)`
-/

namespace A203939.P1051729856563868698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A203939.P1051729856563868698

/-!
# A203940: Number of (n+1)X5 0..5 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) nondecreasing in column and row directions, respectively.

The programs for A203940, there is no canonical definition to state claims against.
-/

/-! ## A203940.P5406389346343641343

`A203944(A374004(n+1))`
-/

namespace A203940.P5406389346343641343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 (A374004 (n + 1)).toNat

end

end A203940.P5406389346343641343

/-! ## A203940.P6490921996468556319

`A203944(A141214(n+1))`
-/

namespace A203940.P6490921996468556319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 (A141214 (n + 1)).toNat

end

end A203940.P6490921996468556319

/-!
# A203941: Number of (n+1)X6 0..5 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) nondecreasing in column and row directions, respectively.

The programs for A203941, there is no canonical definition to state claims against.
-/

/-! ## A203941.P15742899538478638061

`A203944(A374005(n+1))`
-/

namespace A203941.P15742899538478638061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 (A374005 (n + 1)).toNat

end

end A203941.P15742899538478638061

/-! ## A203941.P15960414242364993594

`A203944(Δ[A264443(n)])`
-/

namespace A203941.P15960414242364993594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 (f1 (n + 1) - f1 n).toNat

end

end A203941.P15960414242364993594

/-!
# A203942: Number of (n+1)X7 0..5 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) nondecreasing in column and row directions, respectively.

The programs for A203942, there is no canonical definition to state claims against.
-/

/-! ## A203942.P13468307117443249461

`A203944(A374007(n+1))`
-/

namespace A203942.P13468307117443249461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 (A374007 (n + 1)).toNat

end

end A203942.P13468307117443249461

/-!
# A203943: Number of (n+1)X8 0..5 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) nondecreasing in column and row directions, respectively.

The programs for A203943, there is no canonical definition to state claims against.
-/

/-! ## A203943.P17946891619744366767

`A203944(A374008(n+1))`
-/

namespace A203943.P17946891619744366767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203944 (A374008 (n + 1)).toNat

end

end A203943.P17946891619744366767

/-!
# A203945: Symmetric matrix based on (1,0,0,1,0,0,1,0,0,...), by antidiagonals.

The programs for A203945, there is no canonical definition to state claims against.
-/

/-! ## A203945.P11642530485171077107

`A321101(A185957(n+1))`
-/

namespace A203945.P11642530485171077107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321101 (A185957 (n + 1)).toNat

end

end A203945.P11642530485171077107

/-! ## A203945.P12405571660267248246

`A133872(A275951(n+1))`
-/

namespace A203945.P12405571660267248246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 (A275951 (n + 1)).toNat

end

end A203945.P12405571660267248246

/-! ## A203945.P2104828385950069164

`A353269(A077011(n+1))`
-/

namespace A203945.P2104828385950069164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353269 (A077011 (n + 1)).toNat

end

end A203945.P2104828385950069164

/-!
# A203946: Array: row n shows the coefficients of the characteristic polynomial of the n-th principal submatrix of A203945.

The programs for A203946, there is no canonical definition to state claims against.
-/

/-! ## A203946.P9082074789249738150

`A202678(n+1)%A094327(A202647(n+1))`
-/

namespace A203946.P9082074789249738150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A202678 (n + 1)) (A094327 (A202647 (n + 1)).toNat)

end

end A203946.P9082074789249738150

/-! ## A203946.P11683306847411348902

`A202678(A187829(n+1))%9`
-/

namespace A203946.P11683306847411348902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A202678 (A187829 (n + 1)).toNat) 9

end

end A203946.P11683306847411348902

/-! ## A203946.P549707924286521683

`A202678(A077168(n))%9`
-/

namespace A203946.P549707924286521683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A202678 (A077168 n).toNat) 9

end

end A203946.P549707924286521683

/-! ## A203946.P14499527264047693071

`A202678(n+1)%A094327(A007283(n))`
-/

namespace A203946.P14499527264047693071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A202678 (n + 1)) (A094327 (A007283 n).toNat)

end

end A203946.P14499527264047693071

/-!
# A203947: Symmetric matrix based on (1,0,1,1,0,1,1,0,1,...), by antidiagonals.

The programs for A203947, there is no canonical definition to state claims against.
-/

/-! ## A203947.P12870640981520381729

`A321854(A196456(n+1))`
-/

namespace A203947.P12870640981520381729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321854 (A196456 (n + 1)).toNat

end

end A203947.P12870640981520381729

/-! ## A203947.P11595791074969738870

`A065360(A204685(n+1))`
-/

namespace A203947.P11595791074969738870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065360 (A204685 (n + 1)).toNat

end

end A203947.P11595791074969738870

/-! ## A203947.P17739951747335830960

`A131963(A221824(n+1))`
-/

namespace A203947.P17739951747335830960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131963 (A221824 (n + 1)).toNat

end

end A203947.P17739951747335830960

/-!
# A203949: Symmetric matrix based on (1,1,0,1,1,0,1,1,0,...), by antidiagonals.

The programs for A203949, there is no canonical definition to state claims against.
-/

/-! ## A203949.P7680000010561214710

`A203001(n+1)%A091844(A086645(n))`
-/

namespace A203949.P7680000010561214710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A203001 (n + 1)) (A091844 (A086645 n).toNat)

end

end A203949.P7680000010561214710

/-! ## A203949.P17518801295269059760

`and(A006530(A166643(2*(n+1))), A203001(n+1))`
-/

namespace A203949.P17518801295269059760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006530 (A166643 (2 * (n + 1))).toNat) (A203001 (n + 1))

end

end A203949.P17518801295269059760

/-! ## A203949.P15580822162550139529

`(A203001(n+1)+A002978(n+1))%4`
-/

namespace A203949.P15580822162550139529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A203001 (n + 1) + A002978 (n + 1)) 4

end

end A203949.P15580822162550139529

/-! ## A203949.P12269788146511979969

`A125916(A181206(n+1))`
-/

namespace A203949.P12269788146511979969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125916 (A181206 (n + 1)).toNat

end

end A203949.P12269788146511979969

/-!
# A203951: Symmetric matrix based on (1,0,0,0,1,0,0,0,...), by antidiagonals.

The programs for A203951, the canonical program `A203951.P17010749481064235207` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203951 has offset 1).

The definition of A203951 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A203951.P17010749481064235207

`round(A203905(n+1)/A133265(n))`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A203951

/-- `round(A203905(n+1)/A133265(n))` -/
def P17010749481064235207.Spec : Prop :=
  ∀ n, P17010749481064235207.a n = A203951 (n + 1)

theorem P17010749481064235207.correct : P17010749481064235207.Spec := by
  intro n
  simp only [A203951, Nat.add_sub_cancel]

end A203951

/-! ## A203951.P10762925925326054728

`round(A203905(n+1)/A266722(n))`
-/

namespace A203951.P10762925925326054728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A203905 (n + 1) : ℚ) / (A266722 n : ℚ))

end

end A203951.P10762925925326054728

namespace A203951

/-- `round(A203905(n+1)/A266722(n))` -/
def P10762925925326054728.Spec : Prop :=
  ∀ n, P10762925925326054728.a n = A203951 (n + 1)

end A203951

/-! ## A203951.P2544208274590788223

`A110654((1+n)%2*A203905(n+1))`
-/

namespace A203951.P2544208274590788223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 ((((1 + n) % 2 : ℕ) : ℤ) * A203905 (n + 1)).toNat

end

end A203951.P2544208274590788223

namespace A203951

/-- `A110654((1+n)%2*A203905(n+1))` -/
def P2544208274590788223.Spec : Prop :=
  ∀ n, P2544208274590788223.a n = A203951 (n + 1)

end A203951

/-! ## A203951.P18070356831284543532

`ceil(A203905(n+1)/(A033999(n)*A133265(n)))`
-/

namespace A203951.P18070356831284543532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A203905 (n + 1) : ℚ) / (A033999 n * A133265 n : ℚ)⌉

end

end A203951.P18070356831284543532

namespace A203951

/-- `ceil(A203905(n+1)/(A033999(n)*A133265(n)))` -/
def P18070356831284543532.Spec : Prop :=
  ∀ n, P18070356831284543532.a n = A203951 (n + 1)

end A203951

/-! ## A203951.P11941705430954436073

`and(A000045(A203905(n+1)), A133555(n+2))`
-/

namespace A203951.P11941705430954436073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000045 (A203905 (n + 1)).toNat) (A133555 (n + 2))

end

end A203951.P11941705430954436073

namespace A203951

/-- `and(A000045(A203905(n+1)), A133555(n+2))` -/
def P11941705430954436073.Spec : Prop :=
  ∀ n, P11941705430954436073.a n = A203951 (n + 1)

end A203951

/-! ## A203951.P1815254162087249851

`A001221(gcd(1-A133196(n+1), A129603(n)))`
-/

namespace A203951.P1815254162087249851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.gcd (1 - A133196 (n + 1)) (A129603 n))

end

end A203951.P1815254162087249851

namespace A203951

/-- `A001221(gcd(1-A133196(n+1), A129603(n)))` -/
def P1815254162087249851.Spec : Prop :=
  ∀ n, P1815254162087249851.a n = A203951 (n + 1)

end A203951

/-! ## A203951.P1868782886169616869

`A230632(gcd(A049581(n), A335048(n+1)))`
-/

namespace A203951.P1868782886169616869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230632 (Int.gcd (A049581 n) (A335048 (n + 1)))

end

end A203951.P1868782886169616869

namespace A203951

/-- `A230632(gcd(A049581(n), A335048(n+1)))` -/
def P1868782886169616869.Spec : Prop :=
  ∀ n, P1868782886169616869.a n = A203951 (n + 1)

end A203951

/-!
# A203952: Array: row n shows the coefficients of the characteristic polynomial of the n-th principal submatrix of A203949.

The programs for A203952, there is no canonical definition to state claims against.
-/

/-! ## A203952.P16531099370925231859

`A082858(A161680(n))-A230860(n+2)`
-/

namespace A203952.P16531099370925231859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082858 (A161680 n).toNat - A230860 (n + 2)

end

end A203952.P16531099370925231859

/-! ## A203952.P6966383971220101998

`A153881(A154694(n))*A230860(n+2)`
-/

namespace A203952.P6966383971220101998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (A154694 n).toNat * A230860 (n + 2)

end

end A203952.P6966383971220101998

/-! ## A203952.P14041947832545076336

`A119724(n+1)-A055641(A060637(n)²)`
-/

namespace A203952.P14041947832545076336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119724 (n + 1) - A055641 (A060637 n ^ 2).toNat

end

end A203952.P14041947832545076336

/-! ## A203952.P7418615209191913450

`A008683(A165078(n+1))-A230860(n+2)`
-/

namespace A203952.P7418615209191913450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A165078 (n + 1)).toNat - A230860 (n + 2)

end

end A203952.P7418615209191913450

/-! ## A203952.P17569053025822706031

`A119724(A055645(n+1))`
-/

namespace A203952.P17569053025822706031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119724 (A055645 (n + 1)).toNat

end

end A203952.P17569053025822706031

/-!
# A203953: Symmetric matrix based on (1,2,1,2,1,2,...), by antidiagonals.

The programs for A203953, there is no canonical definition to state claims against.
-/

/-! ## A203953.P11889573241496730560

`A080791(A060854(n+1)*A207682(n+1))`
-/

namespace A203953.P11889573241496730560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080791 (A060854 (n + 1) * A207682 (n + 1)).toNat

end

end A203953.P11889573241496730560

/-! ## A203953.P13947556174489608804

`A328855(A207514(n+1))`
-/

namespace A203953.P13947556174489608804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328855 (A207514 (n + 1)).toNat

end

end A203953.P13947556174489608804

/-! ## A203953.P14269255215466374397

`A000688(lcm(70, A207514(n+1)))`
-/

namespace A203953.P14269255215466374397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (Int.lcm 70 (A207514 (n + 1)))

end

end A203953.P14269255215466374397

/-! ## A203953.P2239692687878387689

`A335690(A257625(n))`
-/

namespace A203953.P2239692687878387689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335690 (A257625 n).toNat

end

end A203953.P2239692687878387689

/-! ## A203953.P9637219646157720159

`A321271(A207123(n+1))`
-/

namespace A203953.P9637219646157720159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321271 (A207123 (n + 1)).toNat

end

end A203953.P9637219646157720159

/-!
# A203955: Symmetric matrix based on (1,2,3,1,2,3,1,2,3...), by antidiagonals.

The programs for A203955, there is no canonical definition to state claims against.
-/

/-! ## A203955.P16442358068794134773

`A194066(∑[a(n-2)+3])` with `a(0)=4, a(1)=25, a(2)=0, a(3)=1, a(4)=2`
-/

namespace A203955.P16442358068794134773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 25, 0, 1, 2] fun n f1 =>
  f1 (n - 2) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194066 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A203955.P16442358068794134773

/-! ## A203955.P1580574051712413015

`A082647(A014430(n)*A232860(n+1))`
-/

namespace A203955.P1580574051712413015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082647 (A014430 n * A232860 (n + 1)).toNat

end

end A203955.P1580574051712413015

/-!
# A203957: Number of (n+1)X(n+1) 0..2 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203957, there is no canonical definition to state claims against.
-/

/-! ## A203957.P13370471927470255498

`A203965((n+1)²+n²)`
-/

namespace A203957.P13370471927470255498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 ((n + 1) ^ 2 + n ^ 2)

end

end A203957.P13370471927470255498

/-!
# A203958: Number of (n+1) X 2 0..2 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203958, the canonical program `A203958.P5346494199370557667` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203958 has offset 1).

The definition of A203958 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 204 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A203958.P5346494199370557667

`ogf((32-199x+517x^2-675x^3+432x^4-108x^5)/(1-10x+40x^2-82x^3+91x^4-52x^5+12x^6))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A203958

/-- `ogf((32-199x+517x^2-675x^3+432x^4-108x^5)/(1-10x+40x^2-82x^3+91x^4-52x^5+12x^6))` -/
def P5346494199370557667.Spec : Prop :=
  ∀ n, P5346494199370557667.a n = A203958 (n + 1)

theorem P5346494199370557667.correct : P5346494199370557667.Spec := by
  intro n
  simp only [A203958, Nat.add_sub_cancel]

end A203958

/-! ## A203958.P6414659203941222144

`A203965(∑[n]+1)`
-/

namespace A203958.P6414659203941222144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A203958.P6414659203941222144

namespace A203958

/-- `A203965(∑[n]+1)` -/
def P6414659203941222144.Spec : Prop :=
  ∀ n, P6414659203941222144.a n = A203958 (n + 1)

end A203958

/-! ## A203958.P6525531539584474180

`record[A010054(n)*A203965(n+1)]`
-/

namespace A203958.P6525531539584474180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A203965 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203958.P6525531539584474180

namespace A203958

/-- `record[A010054(n)*A203965(n+1)]` -/
def P6525531539584474180.Spec : Prop :=
  ∀ n, P6525531539584474180.a n = A203958 (n + 1)

end A203958

/-! ## A203958.P2955683139565345489

`record[A203965(n+1)/A118190(n)]`
-/

namespace A203958.P2955683139565345489
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A203965 (n + 1) : ℚ) / (A118190 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203958.P2955683139565345489

namespace A203958

/-- `record[A203965(n+1)/A118190(n)]` -/
def P2955683139565345489.Spec : Prop :=
  ∀ n, P2955683139565345489.a n = (A203958 (n + 1) : ℚ)

end A203958

/-! ## A203958.P14326273753846688493

`record[root(A203965(n+1), A007318(n))]`
-/

namespace A203958.P14326273753846688493
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A203965 (n + 1) : ℝ) ^ (1 / (A007318 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203958.P14326273753846688493

namespace A203958

/-- `record[root(A203965(n+1), A007318(n))]` -/
def P14326273753846688493.Spec : Prop :=
  ∀ n, P14326273753846688493.a n = (A203958 (n + 1) : ℝ)

end A203958

/-!
# A203959: Number of (n+1)X3 0..2 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203959, there is no canonical definition to state claims against.
-/

/-! ## A203959.P12836998558652997567

`A203965(∑[n+1]+2)`
-/

namespace A203959.P12836998558652997567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A203959.P12836998558652997567

/-! ## A203959.P5296780988868395569

`record[A010054(n)*A203965(n+2)]`
-/

namespace A203959.P5296780988868395569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A203965 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203959.P5296780988868395569

/-! ## A203959.P16782847530483158920

`record[gcd(A002262(n), A203965(n+2))]`
-/

namespace A203959.P16782847530483158920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A203965 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203959.P16782847530483158920

/-! ## A203959.P9782069588203652836

`record[A203965(A133263(val(n+1, 2)+1))]`
-/

namespace A203959.P9782069588203652836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 (A133263 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203959.P9782069588203652836

/-! ## A203959.P9545982816385092445

`record[A203965(abs(A201163(n)))]`
-/

namespace A203959.P9545982816385092445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203959.P9545982816385092445

/-!
# A203960: Number of (n+1)X4 0..2 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203960, there is no canonical definition to state claims against.
-/

/-! ## A203960.P15974384572009922668

`A203965(∑[n+2]+4)`
-/

namespace A203960.P15974384572009922668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A203960.P15974384572009922668

/-!
# A203961: Number of (n+1)X5 0..2 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203961, there is no canonical definition to state claims against.
-/

/-! ## A203961.P5632734724936216333

`A203965(A374004(n+1))`
-/

namespace A203961.P5632734724936216333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 (A374004 (n + 1)).toNat

end

end A203961.P5632734724936216333

/-! ## A203961.P1411021129219504023

`A203965(A141214(n+1))`
-/

namespace A203961.P1411021129219504023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 (A141214 (n + 1)).toNat

end

end A203961.P1411021129219504023

/-!
# A203962: Number of (n+1)X6 0..2 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203962, there is no canonical definition to state claims against.
-/

/-! ## A203962.P13549184374322393252

`A203965(A374005(n+1))`
-/

namespace A203962.P13549184374322393252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 (A374005 (n + 1)).toNat

end

end A203962.P13549184374322393252

/-!
# A203963: Number of (n+1)X7 0..2 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203963, there is no canonical definition to state claims against.
-/

/-! ## A203963.P13260977248192572607

`A203965(A374007(n+1))`
-/

namespace A203963.P13260977248192572607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 (A374007 (n + 1)).toNat

end

end A203963.P13260977248192572607

/-!
# A203964: Number of (n+1)X8 0..2 arrays with column and row pair sums b(i,j)=a(i,j)+a(i,j-1) and c(i,j)=a(i,j)+a(i-1,j) such that rows of b(i,j) and columns of c(i,j) are lexicographically nondecreasing.

The programs for A203964, there is no canonical definition to state claims against.
-/

/-! ## A203964.P8562824940396364701

`A203965(eq[6, A193592(n)])`
-/

namespace A203964.P8562824940396364701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203965 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A203964.P8562824940396364701

/-!
# A203966: Numbers k such that phi(k) divides k+1, where phi is Euler's totient function (A000010).

The programs for A203966, there is no canonical definition to state claims against.
-/

/-! ## A203966.P9042760433996852729

`A249541(n+1)-2`
-/

namespace A203966.P9042760433996852729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249541 (n + 1) - 2

end

end A203966.P9042760433996852729

/-! ## A203966.P7185636036927707879

`A050474(n*a(comp[2*(n+5)]-n))` with `a(0)=1, a(1)=2`
-/

namespace A203966.P7185636036927707879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 5)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A050474 ((n : ℤ) * a (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n - n)).toNat

end

end A203966.P7185636036927707879

/-! ## A203966.P3182571484372662362

`A050474(A028310(n))+char[1]`
-/

namespace A203966.P3182571484372662362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050474 (A028310 n).toNat + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A203966.P3182571484372662362

/-! ## A203966.P504787531280450056

`∩[A097029(n+1), A217741(n+1)]`
-/

namespace A203966.P504787531280450056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097029 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217741 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A203966.P504787531280450056

/-!
# A203967: The number of positive integers <= n that have a prime number of divisors.

The programs for A203967, the canonical program `A203967.P2609417184401849939` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203967 has offset 1).

The definition of A203967 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A010055, A100995, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A203967.P2609417184401849939

`a(n-1)+A010055(n+1)*A010051(A100995(n+1)+1)` with `a(0)=0`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A203967

/-- `a(n-1)+A010055(n+1)*A010051(A100995(n+1)+1)` -/
def P2609417184401849939.Spec : Prop :=
  ∀ n, P2609417184401849939.a n = A203967 (n + 1)

theorem P2609417184401849939.correct : P2609417184401849939.Spec := by
  intro n
  simp only [A203967, Nat.add_sub_cancel]

end A203967

/-! ## A203967.P2095860903184441225

`∑[∑{e}[∏{e}[n+1, #+1], #]!%2]-1`
-/

namespace A203967.P2095860903184441225
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p) % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A203967.P2095860903184441225

namespace A203967

/-- `∑[∑{e}[∏{e}[n+1, #+1], #]!%2]-1` -/
def P2095860903184441225.Spec : Prop :=
  ∀ n, P2095860903184441225.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P4126795644482363554

`∑[A355937(1+n)]-1`
-/

namespace A203967.P4126795644482363554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355937 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A203967.P4126795644482363554

namespace A203967

/-- `∑[A355937(1+n)]-1` -/
def P4126795644482363554.Spec : Prop :=
  ∀ n, P4126795644482363554.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P16287228731904640637

`fp[A009087(n+1)-1]`
-/

namespace A203967.P16287228731904640637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A203967.P16287228731904640637

namespace A203967

/-- `fp[A009087(n+1)-1]` -/
def P16287228731904640637.Spec : Prop :=
  ∀ n, (P16287228731904640637.a n : ℤ) = A203967 (n + 1)

end A203967

/-! ## A203967.P11421744118902124482

`∑[C(2, A010553(1+n))%2]`
-/

namespace A203967.P11421744118902124482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A010553 (1 + n)).toNat % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P11421744118902124482

namespace A203967

/-- `∑[C(2, A010553(1+n))%2]` -/
def P11421744118902124482.Spec : Prop :=
  ∀ n, (P11421744118902124482.a n : ℤ) = A203967 (n + 1)

end A203967

/-! ## A203967.P13297720135375292805

`∑[A010051(∏{e}[n+1, #+1])]`
-/

namespace A203967.P13297720135375292805
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P13297720135375292805

namespace A203967

/-- `∑[A010051(∏{e}[n+1, #+1])]` -/
def P13297720135375292805.Spec : Prop :=
  ∀ n, P13297720135375292805.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P6822228443489886992

`∑[A010051(∑{d}[n+1, gcd(n, #)])]`
-/

namespace A203967.P6822228443489886992
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (∑ d ∈ Nat.divisors (f2 n), Nat.gcd n d)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P6822228443489886992

namespace A203967

/-- `∑[A010051(∑{d}[n+1, gcd(n, #)])]` -/
def P6822228443489886992.Spec : Prop :=
  ∀ n, P6822228443489886992.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P8123947025134923711

`∑[A064911(∏{e}[n+1, #+1]²)]`
-/

namespace A203967.P8123947025134923711
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064911 ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P8123947025134923711

namespace A203967

/-- `∑[A064911(∏{e}[n+1, #+1]²)]` -/
def P8123947025134923711.Spec : Prop :=
  ∀ n, P8123947025134923711.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P7195324105123257907

`∑[A010051(Δ[A006218(n)])]`
-/

namespace A203967.P7195324105123257907
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P7195324105123257907

namespace A203967

/-- `∑[A010051(Δ[A006218(n)])]` -/
def P7195324105123257907.Spec : Prop :=
  ∀ n, P7195324105123257907.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P15566364263559212163

`∑[A010051(Δ[A054519(n)])]`
-/

namespace A203967.P15566364263559212163
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P15566364263559212163

namespace A203967

/-- `∑[A010051(Δ[A054519(n)])]` -/
def P15566364263559212163.Spec : Prop :=
  ∀ n, P15566364263559212163.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P4978439507516355020

`∑[A010051(A000005(n+1))]`
-/

namespace A203967.P4978439507516355020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A000005 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P4978439507516355020

namespace A203967

/-- `∑[A010051(A000005(n+1))]` -/
def P4978439507516355020.Spec : Prop :=
  ∀ n, P4978439507516355020.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P2206691577646807508

`∑[A303337(A000005(n+1)²)]`
-/

namespace A203967.P2206691577646807508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303337 (A000005 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P2206691577646807508

namespace A203967

/-- `∑[A303337(A000005(n+1)²)]` -/
def P2206691577646807508.Spec : Prop :=
  ∀ n, P2206691577646807508.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P5216521186551171321

`∑[A010051(A032741(n+1)+1)]`
-/

namespace A203967.P5216521186551171321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A032741 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P5216521186551171321

namespace A203967

/-- `∑[A010051(A032741(n+1)+1)]` -/
def P5216521186551171321.Spec : Prop :=
  ∀ n, P5216521186551171321.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P10992635780962081142

`∑[A014963(A140635(n+1))-1]`
-/

namespace A203967.P10992635780962081142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A140635 (n + 1)).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P10992635780962081142

namespace A203967

/-- `∑[A014963(A140635(n+1))-1]` -/
def P10992635780962081142.Spec : Prop :=
  ∀ n, P10992635780962081142.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P9830087539070786658

`∑[A303337(2*A000005(n+1))]`
-/

namespace A203967.P9830087539070786658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303337 (2 * A000005 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P9830087539070786658

namespace A203967

/-- `∑[A303337(2*A000005(n+1))]` -/
def P9830087539070786658.Spec : Prop :=
  ∀ n, P9830087539070786658.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P1580743962903078497

`∑[A143519(A000005(n+1)²)²]`
-/

namespace A203967.P1580743962903078497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143519 (A000005 (n + 1) ^ 2).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P1580743962903078497

namespace A203967

/-- `∑[A143519(A000005(n+1)²)²]` -/
def P1580743962903078497.Spec : Prop :=
  ∀ n, P1580743962903078497.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P11657122569683122238

`∑[A101605(2*A000005(n+1)²)]`
-/

namespace A203967.P11657122569683122238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101605 (2 * A000005 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P11657122569683122238

namespace A203967

/-- `∑[A101605(2*A000005(n+1)²)]` -/
def P11657122569683122238.Spec : Prop :=
  ∀ n, P11657122569683122238.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P6822837123392652827

`∑[A216284(∏{e}[A000005(n+1)², #])]`
-/

namespace A203967.P6822837123392652827
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216284 (∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P6822837123392652827

namespace A203967

/-- `∑[A216284(∏{e}[A000005(n+1)², #])]` -/
def P6822837123392652827.Spec : Prop :=
  ∀ n, P6822837123392652827.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P15034183230887643972

`∑[A010051(A070824(n+1)+2)]-1`
-/

namespace A203967.P15034183230887643972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A070824 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A203967.P15034183230887643972

namespace A203967

/-- `∑[A010051(A070824(n+1)+2)]-1` -/
def P15034183230887643972.Spec : Prop :=
  ∀ n, P15034183230887643972.a n = A203967 (n + 1)

end A203967

/-! ## A203967.P13074659633577405609

`∑[A063524(A001222(∏{e}[n+1, #+1]))]`
-/

namespace A203967.P13074659633577405609
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A001222 (∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203967.P13074659633577405609

namespace A203967

/-- `∑[A063524(A001222(∏{e}[n+1, #+1]))]` -/
def P13074659633577405609.Spec : Prop :=
  ∀ n, P13074659633577405609.a n = A203967 (n + 1)

end A203967

/-!
# A203968: Number of n X n 0..2 arrays with every 1 immediately preceded by 0 to the left or above, and every 2 immediately preceded by 0 1 to the left or above.

The programs for A203968, there is no canonical definition to state claims against.
-/

/-! ## A203968.P6076241034674074489

`A203975(∑[4*n]+1)`
-/

namespace A203968.P6076241034674074489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A203968.P6076241034674074489

/-! ## A203968.P4324970709218251183

`record[A003982(n)*A203975(n+1)]`
-/

namespace A203968.P4324970709218251183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A203975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203968.P4324970709218251183

/-!
# A203969: Number of n X 2 0..2 arrays with every 1 immediately preceded by 0 to the left or above, and every 2 immediately preceded by 0 1 to the left or above.

The programs for A203969, the canonical program `A203969.P13979419350249028377` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203969 has offset 1).

The definition of A203969 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 174 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A203969.P13979419350249028377

`ogf((2+3x+9x^2+3x^3+5x^4-8x^5-x^7+x^8)/(1-2x-3x^2-12x^3-4x^4-5x^5+9x^6+x^8-x^9))`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A203969

/-- `ogf((2+3x+9x^2+3x^3+5x^4-8x^5-x^7+x^8)/(1-2x-3x^2-12x^3-4x^4-5x^5+9x^6+x^8-x^9))` -/
def P13979419350249028377.Spec : Prop :=
  ∀ n, P13979419350249028377.a n = A203969 (n + 1)

theorem P13979419350249028377.correct : P13979419350249028377.Spec := by
  intro n
  simp only [A203969, Nat.add_sub_cancel]

end A203969

/-! ## A203969.P18069013878441489132

`A203975(∑[n+1]+2)`
-/

namespace A203969.P18069013878441489132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A203969.P18069013878441489132

namespace A203969

/-- `A203975(∑[n+1]+2)` -/
def P18069013878441489132.Spec : Prop :=
  ∀ n, P18069013878441489132.a n = A203969 (n + 1)

end A203969

/-! ## A203969.P13113357784768673420

`record[A203975(abs(A201163(n)))]`
-/

namespace A203969.P13113357784768673420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203969.P13113357784768673420

namespace A203969

/-- `record[A203975(abs(A201163(n)))]` -/
def P13113357784768673420.Spec : Prop :=
  ∀ n, P13113357784768673420.a n = A203969 (n + 1)

end A203969

/-! ## A203969.P5977560709577274382

`record[A203975(Δ[A003453(n+5)])]`
-/

namespace A203969.P5977560709577274382
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203969.P5977560709577274382

namespace A203969

/-- `record[A203975(Δ[A003453(n+5)])]` -/
def P5977560709577274382.Spec : Prop :=
  ∀ n, P5977560709577274382.a n = A203969 (n + 1)

end A203969

/-! ## A203969.P425870093705053278

`record[A203975(record[A185180(n+2)])]`
-/

namespace A203969.P425870093705053278
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185180 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203969.P425870093705053278

namespace A203969

/-- `record[A203975(record[A185180(n+2)])]` -/
def P425870093705053278.Spec : Prop :=
  ∀ n, P425870093705053278.a n = A203969 (n + 1)

end A203969

/-!
# A203970: Number of nX3 0..2 arrays with every 1 immediately preceded by 0 to the left or above, and every 2 immediately preceded by 0 1 to the left or above.

The programs for A203970, there is no canonical definition to state claims against.
-/

/-! ## A203970.P12956021285287990884

`A203975(∑[n+2]+4)`
-/

namespace A203970.P12956021285287990884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A203970.P12956021285287990884

/-!
# A203971: Number of nX4 0..2 arrays with every 1 immediately preceded by 0 to the left or above, and every 2 immediately preceded by 0 1 to the left or above.

The programs for A203971, there is no canonical definition to state claims against.
-/

/-! ## A203971.P11647192048951467491

`A203975(A374004(n+1))`
-/

namespace A203971.P11647192048951467491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 (A374004 (n + 1)).toNat

end

end A203971.P11647192048951467491

/-! ## A203971.P11401477960125886071

`A203975(A141214(n+1))`
-/

namespace A203971.P11401477960125886071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 (A141214 (n + 1)).toNat

end

end A203971.P11401477960125886071

/-!
# A203972: Number of nX5 0..2 arrays with every 1 immediately preceded by 0 to the left or above, and every 2 immediately preceded by 0 1 to the left or above.

The programs for A203972, there is no canonical definition to state claims against.
-/

/-! ## A203972.P11673364691725245148

`A203975(A374005(n+1))`
-/

namespace A203972.P11673364691725245148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 (A374005 (n + 1)).toNat

end

end A203972.P11673364691725245148

/-!
# A203973: Number of n X 6 0..2 arrays with every 1 immediately preceded by 0 to the left or above, and every 2 immediately preceded by 0 1 to the left or above.

The programs for A203973, there is no canonical definition to state claims against.
-/

/-! ## A203973.P9088481636003935272

`A203975(∑[n+5]+16)`
-/

namespace A203973.P9088481636003935272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 (∑ j ∈ Finset.range (n + 1), f1 j + 16)

end

end A203973.P9088481636003935272

/-!
# A203974: Number of nX7 0..2 arrays with every 1 immediately preceded by 0 to the left or above, and every 2 immediately preceded by 0 1 to the left or above.

The programs for A203974, there is no canonical definition to state claims against.
-/

/-! ## A203974.P7235507932918259571

`A203975(A374008(n+1))`
-/

namespace A203974.P7235507932918259571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203975 (A374008 (n + 1)).toNat

end

end A203974.P7235507932918259571

/-!
# A203976: a(n) = 3*a(n-2) - a(n-4), a(0)=0, a(1)=1, a(2)=5, a(3)=4.

The programs for A203976, the canonical program `A203976.P1281983472835691840` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203976 has offset 0).

The definition of A203976 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-2)-a(n-4)` (program `A203976.P1281983472835691840`, by `A203976.P1281983472835691840.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A203976.P11744226780446631963

`ogf((x+5x^2+x^3)/(1-3x^2+x^4))`
-/

namespace A203976.P11744226780446631963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5, 1] [1, 0, -3, 0, 1] n

end

end A203976.P11744226780446631963

namespace A203976

/-- `ogf((x+5x^2+x^3)/(1-3x^2+x^4))` -/
def P11744226780446631963.Spec : Prop :=
  ∀ n, P11744226780446631963.a n = A203976 n

/-- Found by the tactic `generating_function`. -/
theorem P11744226780446631963.correct : P11744226780446631963.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A203976, Nat.add_sub_cancel, A203976.P11744226780446631963.a, A203976.P1281983472835691840.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A203976

/-! ## A203976.P1281983472835691840

`3*a(n-2)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=4`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A203976

/-- `3*a(n-2)-a(n-4)` -/
def P1281983472835691840.Spec : Prop :=
  ∀ n, P1281983472835691840.a n = A203976 n

theorem P1281983472835691840.correct : P1281983472835691840.Spec := by
  intro n
  simp only [A203976]

end A203976

/-! ## A203976.P5049290444554087260

`A000032(n+1)-A061084(n)`
-/

namespace A203976.P5049290444554087260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) - A061084 n

end

end A203976.P5049290444554087260

namespace A203976

/-- `A000032(n+1)-A061084(n)` -/
def P5049290444554087260.Spec : Prop :=
  ∀ n, P5049290444554087260.a n = A203976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5049290444554087260.correct : P5049290444554087260.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203976] [A203976.P5049290444554087260.a, A203976.P1281983472835691840.a] [A000032, A000032.P8352177345629330861.a, A061084, A061084.P3983370791363787033.a]

end A203976

/-! ## A203976.P8740118348216250984

`lcm(5, a(n-1))-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A203976.P8740118348216250984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (Int.lcm 5 (a (n - 1)) : ℤ) - a (n - 2)

end

end A203976.P8740118348216250984

namespace A203976

/-- `lcm(5, a(n-1))-a(n-2)` -/
def P8740118348216250984.Spec : Prop :=
  ∀ n, P8740118348216250984.a n = A203976 n

end A203976

/-! ## A203976.P13981669373615290616

`A005013(n)*A176260(n)`
-/

namespace A203976.P13981669373615290616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005013 n * A176260 n

end

end A203976.P13981669373615290616

namespace A203976

/-- `A005013(n)*A176260(n)` -/
def P13981669373615290616.Spec : Prop :=
  ∀ n, P13981669373615290616.a n = A203976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13981669373615290616.correct : P13981669373615290616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203976] [A203976.P13981669373615290616.a, A203976.P1281983472835691840.a] [A005013, A005013.P6578864195411083068.a, A176260, A176260.P750230549755017519.a]

end A203976

/-! ## A203976.P13138121395669307807

`A000204(n+1)-A061084(n)`
-/

namespace A203976.P13138121395669307807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) - A061084 n

end

end A203976.P13138121395669307807

namespace A203976

/-- `A000204(n+1)-A061084(n)` -/
def P13138121395669307807.Spec : Prop :=
  ∀ n, P13138121395669307807.a n = A203976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13138121395669307807.correct : P13138121395669307807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203976] [A203976.P13138121395669307807.a, A203976.P1281983472835691840.a] [A000204, A000204.P16665566879852712575.a, A061084, A061084.P3983370791363787033.a]

end A203976

/-! ## A203976.P10242082655395025137

`A001610(n)+1-A061084(n)`
-/

namespace A203976.P10242082655395025137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n + (1 - A061084 n)

end

end A203976.P10242082655395025137

namespace A203976

/-- `A001610(n)+1-A061084(n)` -/
def P10242082655395025137.Spec : Prop :=
  ∀ n, P10242082655395025137.a n = A203976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10242082655395025137.correct : P10242082655395025137.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203976] [A203976.P10242082655395025137.a, A203976.P1281983472835691840.a] [A001610, A001610.P768124038299274592.a, A061084, A061084.P3983370791363787033.a]

end A203976

/-! ## A203976.P13516510272532463249

`A090244(2*n)-A061084(n)`
-/

namespace A203976.P13516510272532463249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090244 (2 * n) - A061084 n

end

end A203976.P13516510272532463249

namespace A203976

/-- `A090244(2*n)-A061084(n)` -/
def P13516510272532463249.Spec : Prop :=
  ∀ n, P13516510272532463249.a n = A203976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13516510272532463249.correct : P13516510272532463249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203976] [A203976.P13516510272532463249.a, A203976.P1281983472835691840.a] [A061084, A061084.P3983370791363787033.a, A090244, A090244.P2139374117242828698.a]

end A203976

/-! ## A203976.P5285452406236466582

`abs(A075193(n)+Δ[A000032(n)])`
-/

namespace A203976.P5285452406236466582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A075193 n + (f1 (n + 1) - f1 n)|

end

end A203976.P5285452406236466582

namespace A203976

/-- `abs(A075193(n)+Δ[A000032(n)])` -/
def P5285452406236466582.Spec : Prop :=
  ∀ n, P5285452406236466582.a n = A203976 n

end A203976

/-! ## A203976.P14891638133002651564

`record[A302126(n+2)]-A061084(n)`
-/

namespace A203976.P14891638133002651564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302126 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A061084 n

end

end A203976.P14891638133002651564

namespace A203976

/-- `record[A302126(n+2)]-A061084(n)` -/
def P14891638133002651564.Spec : Prop :=
  ∀ n, P14891638133002651564.a n = A203976 n

end A203976

/-! ## A203976.P8213739651109965620

`2*A000032(A109613(n))-A000032(n)`
-/

namespace A203976.P8213739651109965620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 (A109613 n).toNat - A000032 n

end

end A203976.P8213739651109965620

namespace A203976

/-- `2*A000032(A109613(n))-A000032(n)` -/
def P8213739651109965620.Spec : Prop :=
  ∀ n, P8213739651109965620.a n = A203976 n

end A203976

/-! ## A203976.P7328876409255258533

`A005013(n+1)+A005013(n+1)-A005247(n)`
-/

namespace A203976.P7328876409255258533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005013 (n + 1) + (A005013 (n + 1) - A005247 n)

end

end A203976.P7328876409255258533

namespace A203976

/-- `A005013(n+1)+A005013(n+1)-A005247(n)` -/
def P7328876409255258533.Spec : Prop :=
  ∀ n, P7328876409255258533.a n = A203976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7328876409255258533.correct : P7328876409255258533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203976] [A203976.P7328876409255258533.a, A203976.P1281983472835691840.a] [A005013, A005013.P6578864195411083068.a, A005247, A005247.P3125104772990869429.a]

end A203976

/-! ## A203976.P109638822398118253

`A108362(n+1)+A135992(n+1)-A061084(n)`
-/

namespace A203976.P109638822398118253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108362 (n + 1) + (A135992 (n + 1) - A061084 n)

end

end A203976.P109638822398118253

namespace A203976

/-- `A108362(n+1)+A135992(n+1)-A061084(n)` -/
def P109638822398118253.Spec : Prop :=
  ∀ n, P109638822398118253.a n = A203976 n

end A203976

/-! ## A203976.P9267474428426379125

`A000032(n+1)-(A244213(n+1)+A244213(n))`
-/

namespace A203976.P9267474428426379125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) - (A244213 (n + 1) + A244213 n)

end

end A203976.P9267474428426379125

namespace A203976

/-- `A000032(n+1)-(A244213(n+1)+A244213(n))` -/
def P9267474428426379125.Spec : Prop :=
  ∀ n, P9267474428426379125.a n = A203976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9267474428426379125.correct : P9267474428426379125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203976] [A203976.P9267474428426379125.a, A203976.P1281983472835691840.a] [A000032, A000032.P8352177345629330861.a, A244213, A244213.P17304327699620158115.a]

end A203976

/-! ## A203976.P9465680995294317447

`A000204(n+1)-(A244213(n+1)+A244213(n))`
-/

namespace A203976.P9465680995294317447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) - (A244213 (n + 1) + A244213 n)

end

end A203976.P9465680995294317447

namespace A203976

/-- `A000204(n+1)-(A244213(n+1)+A244213(n))` -/
def P9465680995294317447.Spec : Prop :=
  ∀ n, P9465680995294317447.a n = A203976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9465680995294317447.correct : P9465680995294317447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203976] [A203976.P9465680995294317447.a, A203976.P1281983472835691840.a] [A000204, A000204.P16665566879852712575.a, A244213, A244213.P17304327699620158115.a, A000032, A000032.P8352177345629330861.a]

end A203976

/-! ## A203976.P6109697524167216110

`A082587(2*n+1)-A061084(n)`
-/

namespace A203976.P6109697524167216110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082587 (2 * n + 1) - A061084 n

end

end A203976.P6109697524167216110

namespace A203976

/-- `A082587(2*n+1)-A061084(n)` -/
def P6109697524167216110.Spec : Prop :=
  ∀ n, P6109697524167216110.a n = A203976 n

end A203976

/-!
# A203978: Number of (n+1)X(n+1) 0..2 arrays with no 2X2 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..2 introduced in row major order.

The programs for A203978, there is no canonical definition to state claims against.
-/

/-! ## A203978.P2068448940904975364

`A204101(n+1)/6`
-/

namespace A203978.P2068448940904975364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204101 (n + 1) : ℚ) / 6

end

end A203978.P2068448940904975364

/-! ## A203978.P15600257452945760126

`A203984(∑[4*n]+1)`
-/

namespace A203978.P15600257452945760126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203984 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A203978.P15600257452945760126

/-! ## A203978.P1218282320494906270

`A204106(∑[4*n]+1)/6`
-/

namespace A203978.P1218282320494906270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204106 (∑ j ∈ Finset.range (n + 1), f1 j + 1) : ℚ) / 6

end

end A203978.P1218282320494906270

/-! ## A203978.P3935984657265866031

`record[gcd(A003987(n), A203984(n+1))]`
-/

namespace A203978.P3935984657265866031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A203984 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A203978.P3935984657265866031

/-!
# A203979: Number of (n+1)X4 0..2 arrays with no 2X2 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..2 introduced in row major order.

The programs for A203979, the canonical program `A203979.P14100281769445868681` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203979 has offset 1).

The definition of A203979 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 103 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A203979.P14100281769445868681

`96*9^n`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A203979

/-- `96*9^n` -/
def P14100281769445868681.Spec : Prop :=
  ∀ n, (P14100281769445868681.a n : ℤ) = A203979 (n + 1)

theorem P14100281769445868681.correct : P14100281769445868681.Spec := by
  intro n
  simp only [A203979, Nat.add_sub_cancel]

end A203979

/-!
# A203980: Number of (n+1) X 5 0..2 arrays with no 2 X 2 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..2 introduced in row major order.

The programs for A203980, there is no canonical definition to state claims against.
-/

/-! ## A203980.P691710725477448380

`A204102(n+1)/6`
-/

namespace A203980.P691710725477448380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204102 (n + 1) : ℚ) / 6

end

end A203980.P691710725477448380

/-! ## A203980.P3018824408597394276

`A203984(A374004(n+1))`
-/

namespace A203980.P3018824408597394276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203984 (A374004 (n + 1)).toNat

end

end A203980.P3018824408597394276

/-! ## A203980.P15480377051230218331

`A203984(A141214(n+1))`
-/

namespace A203980.P15480377051230218331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203984 (A141214 (n + 1)).toNat

end

end A203980.P15480377051230218331

/-!
# A203981: Number of (n+1) X 6 0..2 arrays with no 2 X 2 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..2 introduced in row major order.

The programs for A203981, there is no canonical definition to state claims against.
-/

/-! ## A203981.P12117834649671586729

`A204103(1+n)/6`
-/

namespace A203981.P12117834649671586729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204103 (1 + n) : ℚ) / 6

end

end A203981.P12117834649671586729

/-! ## A203981.P4752406517483172435

`A203984(A374005(n+1))`
-/

namespace A203981.P4752406517483172435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203984 (A374005 (n + 1)).toNat

end

end A203981.P4752406517483172435

/-! ## A203981.P4426984144581253007

`A203984(Δ[A264443(n)])`
-/

namespace A203981.P4426984144581253007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203984 (f1 (n + 1) - f1 n).toNat

end

end A203981.P4426984144581253007

/-!
# A203982: Number of (n+1)X7 0..2 arrays with no 2X2 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..2 introduced in row major order.

The programs for A203982, there is no canonical definition to state claims against.
-/

/-! ## A203982.P7948518959829479299

`A204104(n+1)/6`
-/

namespace A203982.P7948518959829479299
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204104 (n + 1) : ℚ) / 6

end

end A203982.P7948518959829479299

/-! ## A203982.P12781450401263256351

`A203984(A374007(n+1))`
-/

namespace A203982.P12781450401263256351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203984 (A374007 (n + 1)).toNat

end

end A203982.P12781450401263256351

/-!
# A203983: Number of (n+1)X8 0..2 arrays with no 2X2 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..2 introduced in row major order.

The programs for A203983, there is no canonical definition to state claims against.
-/

/-! ## A203983.P6170119413938157551

`A204105(1+n)/6`
-/

namespace A203983.P6170119413938157551
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204105 (1 + n) : ℚ) / 6

end

end A203983.P6170119413938157551

/-! ## A203983.P6284753616913820125

`A203984(A374008(n+1))`
-/

namespace A203983.P6284753616913820125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203984 (A374008 (n + 1)).toNat

end

end A203983.P6284753616913820125

/-!
# A203984: T(n,k)=Number of (n+1)X(k+1) 0..2 arrays with no 2X2 subblock having equal diagonal elements or equal antidiagonal elements, and new values 0..2 introduced in row major order.

The programs for A203984, there is no canonical definition to state claims against.
-/

/-! ## A203984.P1999555965613303470

`A204106(n+1)/6`
-/

namespace A203984.P1999555965613303470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204106 (n + 1) : ℚ) / 6

end

end A203984.P1999555965613303470

/-! ## A203984.P2750276279952053916

`A255591(A204106(n+1))`
-/

namespace A203984.P2750276279952053916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255591 (A204106 (n + 1)).toNat

end

end A203984.P2750276279952053916

/-! ## A203984.P11678820026275391475

`A300236(lcm(2, A204106(n+1)))`
-/

namespace A203984.P11678820026275391475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300236 (Int.lcm 2 (A204106 (n + 1)))

end

end A203984.P11678820026275391475

/-! ## A203984.P10867127322942207591

`A002016(A204106(n+1))`
-/

namespace A203984.P10867127322942207591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002016 (A204106 (n + 1)).toNat

end

end A203984.P10867127322942207591

/-!
# A203985: Lexicographically earliest permutation of the primes such that successive absolute differences yield a permutation of all nonprime numbers.

The programs for A203985, there is no canonical definition to state claims against.
-/

/-! ## A203985.P16615744282182892593

`A204137(∑[n]+1)`
-/

namespace A203985.P16615744282182892593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204137 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A203985.P16615744282182892593

/-! ## A203985.P11887851790979934406

`p?[A204137(n+1)]`
-/

namespace A203985.P11887851790979934406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204137 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A203985.P11887851790979934406

/-! ## A203985.P4126355157043590407

`filter[A204137(n+1), A010051(#)]`
-/

namespace A203985.P4126355157043590407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204137 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A203985.P4126355157043590407

/-!
# A203986: Square array A(n,k), n>=0, k>=0, read by antidiagonals: A(n,k) is the number of partitions of {1,2,...,k*n} into n k-element subsets having the same sum.

The programs for A203986, there is no canonical definition to state claims against.
-/

/-! ## A203986.P17383087617413387158

`A366767(A209349(n)+11)`
-/

namespace A203986.P17383087617413387158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366767 (A209349 n + 11).toNat

end

end A203986.P17383087617413387158

/-! ## A203986.P10082284479785728396

`A359902(A331562(n))`
-/

namespace A203986.P10082284479785728396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359902 (A331562 n).toNat

end

end A203986.P10082284479785728396

/-! ## A203986.P14212039066510486486

`A365746(A098825(n+1))`
-/

namespace A203986.P14212039066510486486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365746 (A098825 (n + 1)).toNat

end

end A203986.P14212039066510486486

/-! ## A203986.P5298671720458421209

`A353846(A355614(n)+1)`
-/

namespace A203986.P5298671720458421209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353846 (A355614 n + 1).toNat

end

end A203986.P5298671720458421209

/-! ## A203986.P4505971173189986922

`A143841(A266854(n+2))`
-/

namespace A203986.P4505971173189986922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143841 (A266854 (n + 2)).toNat

end

end A203986.P4505971173189986922

/-!
# A203990: Symmetric matrix based on f(i,j) = (i+j)*min(i,j), by antidiagonals.

The programs for A203990, the canonical program `A203990.P15041988446575218055` is in `Seq.B000.C034`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203990 has offset 1).

The definition of A203990 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(col(n)+1+row(n)-col(n)+1)*min(col(n)+1, row(n)-col(n)+1)` (program `A203990.P15041988446575218055`, by `A203990.P15041988446575218055.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A203990.P15041988446575218055

`(col(n)+1+row(n)-col(n)+1)*min(col(n)+1, row(n)-col(n)+1)`

The canonical program, it is in `Seq.B000.C034`.
-/

namespace A203990

/-- `(col(n)+1+row(n)-col(n)+1)*min(col(n)+1, row(n)-col(n)+1)` -/
def P15041988446575218055.Spec : Prop :=
  ∀ n, P15041988446575218055.a n = A203990 (n + 1)

theorem P15041988446575218055.correct : P15041988446575218055.Spec := by
  intro n
  simp only [A203990, Nat.add_sub_cancel]

end A203990

/-! ## A203990.P5707440353571189368

`(row(n)-col(n)+1+col(n)+1)*min(row(n)-col(n)+1, col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A203990.P5707440353571189368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 + (SequenceMachineLib.triCol n + 1 : ℤ)) * min ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A203990.P5707440353571189368

namespace A203990

/-- `(row(n)-col(n)+1+col(n)+1)*min(row(n)-col(n)+1, col(n)+1)` -/
def P5707440353571189368.Spec : Prop :=
  ∀ n, P5707440353571189368.a n = A203990 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5707440353571189368.correct : P5707440353571189368.Spec := by
  sequence_tactic Tactics.offset_window_closers [A203990] [A203990.P5707440353571189368.a, A203990.P15041988446575218055.a] []

end A203990

/-! ## A203990.P3515647514362925896

`A003983(n+1)*(row(n)+2)`
-/

namespace A203990.P3515647514362925896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003983 (n + 1) * (SequenceMachineLib.triRow n + 2 : ℤ)

end

end A203990.P3515647514362925896

namespace A203990

/-- `A003983(n+1)*(row(n)+2)` -/
def P3515647514362925896.Spec : Prop :=
  ∀ n, P3515647514362925896.a n = A203990 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3515647514362925896.correct : P3515647514362925896.Spec := by
  intro n
  simp only [A203990, Nat.add_sub_cancel, A203990.P3515647514362925896.a, A203990.P15041988446575218055.a, A003983, A003983.P7727487912887196060.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A203990

/-! ## A203990.P780429837008935556

`A106314(1+n)+A003991(n+1)`
-/

namespace A203990.P780429837008935556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106314 (1 + n) + A003991 (n + 1)

end

end A203990.P780429837008935556

namespace A203990

/-- `A106314(1+n)+A003991(n+1)` -/
def P780429837008935556.Spec : Prop :=
  ∀ n, P780429837008935556.a n = A203990 (n + 1)

end A203990

/-! ## A203990.P11084973769802117933

`A003057(n+2)*A003983(n+1)`
-/

namespace A203990.P11084973769802117933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003057 (n + 2) * A003983 (n + 1)

end

end A203990.P11084973769802117933

namespace A203990

/-- `A003057(n+2)*A003983(n+1)` -/
def P11084973769802117933.Spec : Prop :=
  ∀ n, P11084973769802117933.a n = A203990 (n + 1)

end A203990

/-! ## A203990.P1248232401890822656

`A003991(n+1)+A003983(n+1)²`
-/

namespace A203990.P1248232401890822656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) + A003983 (n + 1) ^ 2

end

end A203990.P1248232401890822656

namespace A203990

/-- `A003991(n+1)+A003983(n+1)²` -/
def P1248232401890822656.Spec : Prop :=
  ∀ n, P1248232401890822656.a n = A203990 (n + 1)

end A203990

/-! ## A203990.P5954819254209218034

`A003991(n+1)+(A004197(n)+1)²`
-/

namespace A203990.P5954819254209218034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) + (A004197 n + 1) ^ 2

end

end A203990.P5954819254209218034

namespace A203990

/-- `A003991(n+1)+(A004197(n)+1)²` -/
def P5954819254209218034.Spec : Prop :=
  ∀ n, P5954819254209218034.a n = A203990 (n + 1)

end A203990

/-! ## A203990.P345629305307001912

`A003983(n+1)²+A059036(n)+1`
-/

namespace A203990.P345629305307001912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003983 (n + 1) ^ 2 + (A059036 n + 1)

end

end A203990.P345629305307001912

namespace A203990

/-- `A003983(n+1)²+A059036(n)+1` -/
def P345629305307001912.Spec : Prop :=
  ∀ n, P345629305307001912.a n = A203990 (n + 1)

end A203990

/-! ## A203990.P10856072708879619291

`A003991(n+1)+A168281(n+1)/2`
-/

namespace A203990.P10856072708879619291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (n + 1) : ℚ) + (A168281 (n + 1) : ℚ) / 2

end

end A203990.P10856072708879619291

namespace A203990

/-- `A003991(n+1)+A168281(n+1)/2` -/
def P10856072708879619291.Spec : Prop :=
  ∀ n, P10856072708879619291.a n = (A203990 (n + 1) : ℚ)

end A203990

/-! ## A203990.P13477495431303687022

`(A003056(n)+2)*A008619(A157458(n))`
-/

namespace A203990.P13477495431303687022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003056 n + 2) * A008619 (A157458 n).toNat

end

end A203990.P13477495431303687022

namespace A203990

/-- `(A003056(n)+2)*A008619(A157458(n))` -/
def P13477495431303687022.Spec : Prop :=
  ∀ n, P13477495431303687022.a n = A203990 (n + 1)

end A203990

/-! ## A203990.P12625851840132675024

`(A002024(n+1)+1)*A002024(A106255(n+1))`
-/

namespace A203990.P12625851840132675024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002024 (n + 1) + 1) * A002024 (A106255 (n + 1)).toNat

end

end A203990.P12625851840132675024

namespace A203990

/-- `(A002024(n+1)+1)*A002024(A106255(n+1))` -/
def P12625851840132675024.Spec : Prop :=
  ∀ n, P12625851840132675024.a n = A203990 (n + 1)

end A203990

/-! ## A203990.P9537835871436299945

`(A051125(n+1)+A003983(n+1))*A003983(n+1)`
-/

namespace A203990.P9537835871436299945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A051125 (n + 1) + A003983 (n + 1)) * A003983 (n + 1)

end

end A203990.P9537835871436299945

namespace A203990

/-- `(A051125(n+1)+A003983(n+1))*A003983(n+1)` -/
def P9537835871436299945.Spec : Prop :=
  ∀ n, P9537835871436299945.a n = A203990 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9537835871436299945.correct : P9537835871436299945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203990] [A203990.P9537835871436299945.a, A203990.P15041988446575218055.a] [A003983, A003983.P7727487912887196060.a, A051125, A051125.P8878317143976606174.a]

end A203990

/-! ## A203990.P5735147455741644452

`(A003057(n+2)-A051125(n+1))*A003057(n+2)`
-/

namespace A203990.P5735147455741644452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003057 (n + 2) - A051125 (n + 1)) * A003057 (n + 2)

end

end A203990.P5735147455741644452

namespace A203990

/-- `(A003057(n+2)-A051125(n+1))*A003057(n+2)` -/
def P5735147455741644452.Spec : Prop :=
  ∀ n, P5735147455741644452.a n = A203990 (n + 1)

end A203990

/-! ## A203990.P10208556908318169665

`A003983(n+1)²+A203996(n+1)-A003983(n+1)`
-/

namespace A203990.P10208556908318169665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003983 (n + 1) ^ 2 + (A203996 (n + 1) - A003983 (n + 1))

end

end A203990.P10208556908318169665

namespace A203990

/-- `A003983(n+1)²+A203996(n+1)-A003983(n+1)` -/
def P10208556908318169665.Spec : Prop :=
  ∀ n, P10208556908318169665.a n = A203990 (n + 1)

end A203990

/-! ## A203990.P14854920794634414031

`A003991(n+1)+(A003991(n+1)/A051125(n+1))²`
-/

namespace A203990.P14854920794634414031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (n + 1) : ℚ) + ((A003991 (n + 1) : ℚ) / (A051125 (n + 1) : ℚ)) ^ 2

end

end A203990.P14854920794634414031

namespace A203990

/-- `A003991(n+1)+(A003991(n+1)/A051125(n+1))²` -/
def P14854920794634414031.Spec : Prop :=
  ∀ n, P14854920794634414031.a n = (A203990 (n + 1) : ℚ)

end A203990

/-! ## A203990.P14731375341131871340

`A003057(n+2)*A240236(A168281(n+1)+2)`
-/

namespace A203990.P14731375341131871340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003057 (n + 2) * A240236 (A168281 (n + 1) + 2).toNat

end

end A203990.P14731375341131871340

namespace A203990

/-- `A003057(n+2)*A240236(A168281(n+1)+2)` -/
def P14731375341131871340.Spec : Prop :=
  ∀ n, P14731375341131871340.a n = A203990 (n + 1)

end A203990

/-!
# A203994: Symmetric matrix based on f(i,j) = (i+j)*min{i,j}, by antidiagonals.

The programs for A203994, the canonical program `A203994.P3590551673523168265` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203994 has offset 1).

The definition of A203994 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A203994.P2275766259620843355

`1-abs(2*col(n)-row(n))`
-/

namespace A203994.P2275766259620843355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - |(2 * SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)|

end

end A203994.P2275766259620843355

namespace A203994

/-- `1-abs(2*col(n)-row(n))` -/
def P2275766259620843355.Spec : Prop :=
  ∀ n, P2275766259620843355.a n = A203994 (n + 1)

end A203994

/-! ## A203994.P4142618319406298037

`1-abs(col(n)-(row(n)-col(n)))`
-/

namespace A203994.P4142618319406298037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - |(SequenceMachineLib.triCol n : ℤ) - ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))|

end

end A203994.P4142618319406298037

namespace A203994

/-- `1-abs(col(n)-(row(n)-col(n)))` -/
def P4142618319406298037.Spec : Prop :=
  ∀ n, P4142618319406298037.a n = A203994 (n + 1)

end A203994

/-! ## A203994.P9828595510609224319

`1-abs((row(n)+1)²-Δ[n²])`
-/

namespace A203994.P9828595510609224319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - |((SequenceMachineLib.triRow n + 1) ^ 2 : ℤ) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))|

end

end A203994.P9828595510609224319

namespace A203994

/-- `1-abs((row(n)+1)²-Δ[n²])` -/
def P9828595510609224319.Spec : Prop :=
  ∀ n, P9828595510609224319.a n = A203994 (n + 1)

end A203994

/-! ## A203994.P17992762326468241942

`1-root((row(n)-2*col(n))², 2)`
-/

namespace A203994.P17992762326468241942
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  1 - (((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ)) ^ 2 : ℝ) ^ (1 / (2 : ℝ))

end

end A203994.P17992762326468241942

namespace A203994

/-- `1-root((row(n)-2*col(n))², 2)` -/
def P17992762326468241942.Spec : Prop :=
  ∀ n, P17992762326468241942.a n = (A203994 (n + 1) : ℝ)

end A203994

/-! ## A203994.P582786767737759135

`1-abs(∑[2*n]%comp[∑[n]]-n)`
-/

namespace A203994.P582786767737759135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - |(((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℕ) : ℤ) - (n : ℤ)|

end

end A203994.P582786767737759135

namespace A203994

/-- `1-abs(∑[2*n]%comp[∑[n]]-n)` -/
def P582786767737759135.Spec : Prop :=
  ∀ n, P582786767737759135.a n = A203994 (n + 1)

end A203994

/-! ## A203994.P17658770536229423780

`1-abs(2*n+1-∑[char[∑[n]]]²)`
-/

namespace A203994.P17658770536229423780
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - |(2 * n + 1 : ℤ) - (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ)|

end

end A203994.P17658770536229423780

namespace A203994

/-- `1-abs(2*n+1-∑[char[∑[n]]]²)` -/
def P17658770536229423780.Spec : Prop :=
  ∀ n, P17658770536229423780.a n = A203994 (n + 1)

end A203994

/-! ## A203994.P4019320593544226312

`-(A049581(n)+1-4/2)`
-/

namespace A203994.P4019320593544226312
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A049581 n : ℚ) + (1 - (4 : ℚ) / 2))

end

end A203994.P4019320593544226312

namespace A203994

/-- `-(A049581(n)+1-4/2)` -/
def P4019320593544226312.Spec : Prop :=
  ∀ n, P4019320593544226312.a n = (A203994 (n + 1) : ℚ)

end A203994

/-! ## A203994.P3590551673523168265

`A024000(A049581(n))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A203994

/-- `A024000(A049581(n))` -/
def P3590551673523168265.Spec : Prop :=
  ∀ n, P3590551673523168265.a n = A203994 (n + 1)

theorem P3590551673523168265.correct : P3590551673523168265.Spec := by
  intro n
  simp only [A203994, Nat.add_sub_cancel]

end A203994

/-! ## A203994.P3981816206873175194

`A022958(A143182(n))`
-/

namespace A203994.P3981816206873175194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022958 (A143182 n).toNat

end

end A203994.P3981816206873175194

namespace A203994

/-- `A022958(A143182(n))` -/
def P3981816206873175194.Spec : Prop :=
  ∀ n, P3981816206873175194.a n = A203994 (n + 1)

end A203994

/-! ## A203994.P16723720961309745069

`-A023443(abs(A114327(n)))`
-/

namespace A203994.P16723720961309745069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A023443 |A114327 n|.toNat

end

end A203994.P16723720961309745069

namespace A203994

/-- `-A023443(abs(A114327(n)))` -/
def P16723720961309745069.Spec : Prop :=
  ∀ n, P16723720961309745069.a n = A203994 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16723720961309745069.correct : P16723720961309745069.Spec := by
  intro n
  simp only [A203994, Nat.add_sub_cancel, A203994.P16723720961309745069.a, A203994.P3590551673523168265.a, A023443, A023443.P2966051066474347068.a, A024000, A024000.P8748414335487061084.a, A049581, A049581.P10108526043471454015.a, A114327, A114327.P12930942860764139837.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A203994

/-! ## A203994.P12132305522006716710

`-A023443(abs(n-A061579(n)))`
-/

namespace A203994.P12132305522006716710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A023443 |(n : ℤ) - A061579 n|.toNat

end

end A203994.P12132305522006716710

namespace A203994

/-- `-A023443(abs(n-A061579(n)))` -/
def P12132305522006716710.Spec : Prop :=
  ∀ n, P12132305522006716710.a n = A203994 (n + 1)

end A203994

/-! ## A203994.P15557899475342007489

`ceil(A040001(n)/2-A049581(n))`
-/

namespace A203994.P15557899475342007489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A040001 n : ℚ) / 2 - (A049581 n : ℚ)⌉

end

end A203994.P15557899475342007489

namespace A203994

/-- `ceil(A040001(n)/2-A049581(n))` -/
def P15557899475342007489.Spec : Prop :=
  ∀ n, P15557899475342007489.a n = A203994 (n + 1)

end A203994

/-! ## A203994.P7646243373612129165

`A048272(A116588(n))`
-/

namespace A203994.P7646243373612129165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048272 (A116588 n).toNat

end

end A203994.P7646243373612129165

namespace A203994

/-- `A048272(A116588(n))` -/
def P7646243373612129165.Spec : Prop :=
  ∀ n, P7646243373612129165.a n = A203994 (n + 1)

end A203994

/-!
# A203996: Symmetric matrix based on f(i,j)=min{i(j+1),j(i+1)}, by antidiagonals.

The programs for A203996, the canonical program `A203996.P4927933465799713350` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203996 has offset 1).

The definition of A203996 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A203996.P11872613449448233363

`2+row(n)+T(n-2,k-1)` with `a(0)=2`
-/

namespace A203996.P11872613449448233363
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  2 + SequenceMachineLib.triRow n + SequenceMachineLib.triUp2Left a n

end

end A203996.P11872613449448233363

namespace A203996

/-- `2+row(n)+T(n-2,k-1)` -/
def P11872613449448233363.Spec : Prop :=
  ∀ n, (P11872613449448233363.a n : ℤ) = A203996 (n + 1)

end A203996

/-! ## A203996.P8988961156422469544

`T(n-2,k-1)+∑[round(sqrt(T(n-1,k)))]` with `a(0)=2`
-/

namespace A203996.P8988961156422469544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.roundAway (Real.sqrt ((SequenceMachineLib.triUp f1 n : ℤ) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triUp2Left a n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A203996.P8988961156422469544

namespace A203996

/-- `T(n-2,k-1)+∑[round(sqrt(T(n-1,k)))]` -/
def P8988961156422469544.Spec : Prop :=
  ∀ n, P8988961156422469544.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P11151463182519869661

`comp[∑[n]]-n+T(n-2,k-1)` with `a(0)=2`
-/

namespace A203996.P11151463182519869661
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) + SequenceMachineLib.triUp2Left a n

end

end A203996.P11151463182519869661

namespace A203996

/-- `comp[∑[n]]-n+T(n-2,k-1)` -/
def P11151463182519869661.Spec : Prop :=
  ∀ n, P11151463182519869661.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P9489289453682906636

`comp[∑[n]]-(n-T(n-2,k-1))` with `a(0)=2`
-/

namespace A203996.P9489289453682906636
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - ((n : ℤ) - SequenceMachineLib.triUp2Left a n)

end

end A203996.P9489289453682906636

namespace A203996

/-- `comp[∑[n]]-(n-T(n-2,k-1))` -/
def P9489289453682906636.Spec : Prop :=
  ∀ n, P9489289453682906636.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P8900462769976439488

`T(n-2,k-1)+round(sqrt(2*(n+1)))+1` with `a(0)=2`
-/

namespace A203996.P8900462769976439488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triUp2Left a n + (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) + 1)

end

end A203996.P8900462769976439488

namespace A203996

/-- `T(n-2,k-1)+round(sqrt(2*(n+1)))+1` -/
def P8900462769976439488.Spec : Prop :=
  ∀ n, P8900462769976439488.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P10022287953669417442

`floor((row(n)+T(n-1,k-1)+T(n-1,k))/2)+2` with `a(0)=2`
-/

namespace A203996.P10022287953669417442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ⌊((SequenceMachineLib.triRow n : ℤ) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n : ℚ) / 2⌋ + 2

end

end A203996.P10022287953669417442

namespace A203996

/-- `floor((row(n)+T(n-1,k-1)+T(n-1,k))/2)+2` -/
def P10022287953669417442.Spec : Prop :=
  ∀ n, P10022287953669417442.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P11604472174762749370

`T(row(n)-2, col(n)-1)+row(n)+2` with `a(0)=2`
-/

namespace A203996.P11604472174762749370
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 1) + SequenceMachineLib.triRow n + 2

end

end A203996.P11604472174762749370

namespace A203996

/-- `T(row(n)-2, col(n)-1)+row(n)+2` -/
def P11604472174762749370.Spec : Prop :=
  ∀ n, (P11604472174762749370.a n : ℤ) = A203996 (n + 1)

end A203996

/-! ## A203996.P11408847414566927828

`A204000(n+1)+1`
-/

namespace A203996.P11408847414566927828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204000 (n + 1) + 1

end

end A203996.P11408847414566927828

namespace A203996

/-- `A204000(n+1)+1` -/
def P11408847414566927828.Spec : Prop :=
  ∀ n, P11408847414566927828.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P11144331175888621593

`A020725(A204000(n+1))`
-/

namespace A203996.P11144331175888621593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A204000 (n + 1)).toNat

end

end A203996.P11144331175888621593

namespace A203996

/-- `A020725(A204000(n+1))` -/
def P11144331175888621593.Spec : Prop :=
  ∀ n, P11144331175888621593.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P16860622933858947605

`A204006(n+1)+A077028(n)`
-/

namespace A203996.P16860622933858947605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204006 (n + 1) + A077028 n

end

end A203996.P16860622933858947605

namespace A203996

/-- `A204006(n+1)+A077028(n)` -/
def P16860622933858947605.Spec : Prop :=
  ∀ n, P16860622933858947605.a n = A203996 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16860622933858947605.correct : P16860622933858947605.Spec := by
  intro n
  simp only [A203996, Nat.add_sub_cancel, A203996.P16860622933858947605.a, A203996.P4927933465799713350.a, A077028, A077028.P18404356772921913843.a, A094053, A094053.P7632435431613033853.a, A185908, A185908.P15290961818141262910.a, A204006, A204006.P4882152759025976317.a, A002260, A002260.P9170571874073898642.a, A036561, A036561.P15934191307956815672.a, A204002, A204002.P9170286212412624765.a, A176270, A176270.P15264438552937889960.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A203996

/-! ## A203996.P12851713778151741267

`A204002(n+1)-A176270(n)`
-/

namespace A203996.P12851713778151741267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204002 (n + 1) - A176270 n

end

end A203996.P12851713778151741267

namespace A203996

/-- `A204002(n+1)-A176270(n)` -/
def P12851713778151741267.Spec : Prop :=
  ∀ n, P12851713778151741267.a n = A203996 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12851713778151741267.correct : P12851713778151741267.Spec := by
  intro n
  simp only [A203996, Nat.add_sub_cancel, A203996.P12851713778151741267.a, A203996.P4927933465799713350.a, A094053, A094053.P7632435431613033853.a, A176270, A176270.P15264438552937889960.a, A185908, A185908.P15290961818141262910.a, A204002, A204002.P9170286212412624765.a, A002260, A002260.P9170571874073898642.a, A036561, A036561.P15934191307956815672.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A203996

/-! ## A203996.P13263649284262638657

`A003991(n+1)+A003983(n+1)`
-/

namespace A203996.P13263649284262638657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) + A003983 (n + 1)

end

end A203996.P13263649284262638657

namespace A203996

/-- `A003991(n+1)+A003983(n+1)` -/
def P13263649284262638657.Spec : Prop :=
  ∀ n, P13263649284262638657.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P15823172675172780061

`A003991(n+1)+A004197(n)+1`
-/

namespace A203996.P15823172675172780061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) + (A004197 n + 1)

end

end A203996.P15823172675172780061

namespace A203996

/-- `A003991(n+1)+A004197(n)+1` -/
def P15823172675172780061.Spec : Prop :=
  ∀ n, P15823172675172780061.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P5127274674577846441

`A003983(n+1)+A059036(n)+1`
-/

namespace A203996.P5127274674577846441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003983 (n + 1) + (A059036 n + 1)

end

end A203996.P5127274674577846441

namespace A203996

/-- `A003983(n+1)+A059036(n)+1` -/
def P5127274674577846441.Spec : Prop :=
  ∀ n, P5127274674577846441.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P3941464629946719017

`A204006(n+1)+A004247(n)+1`
-/

namespace A203996.P3941464629946719017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204006 (n + 1) + (A004247 n + 1)

end

end A203996.P3941464629946719017

namespace A203996

/-- `A204006(n+1)+A004247(n)+1` -/
def P3941464629946719017.Spec : Prop :=
  ∀ n, P3941464629946719017.a n = A203996 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3941464629946719017.correct : P3941464629946719017.Spec := by
  intro n
  simp only [A203996, Nat.add_sub_cancel, A203996.P3941464629946719017.a, A203996.P4927933465799713350.a, A004247, A004247.P2751605162508615148.a, A094053, A094053.P7632435431613033853.a, A185908, A185908.P15290961818141262910.a, A204006, A204006.P4882152759025976317.a, A002260, A002260.P9170571874073898642.a, A036561, A036561.P15934191307956815672.a, A204002, A204002.P9170286212412624765.a, A176270, A176270.P15264438552937889960.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A203996

/-! ## A203996.P14016359907809610056

`A203998(n+1)+A203994(n+1)`
-/

namespace A203996.P14016359907809610056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203998 (n + 1) + A203994 (n + 1)

end

end A203996.P14016359907809610056

namespace A203996

/-- `A203998(n+1)+A203994(n+1)` -/
def P14016359907809610056.Spec : Prop :=
  ∀ n, P14016359907809610056.a n = A203996 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14016359907809610056.correct : P14016359907809610056.Spec := by
  intro n
  simp only [A203996, Nat.add_sub_cancel, A203996.P14016359907809610056.a, A203996.P4927933465799713350.a, A094053, A094053.P7632435431613033853.a, A185908, A185908.P15290961818141262910.a, A203994, A203994.P3590551673523168265.a, A203998, A203998.P4307443962499752240.a, A002260, A002260.P9170571874073898642.a, A024000, A024000.P8748414335487061084.a, A036561, A036561.P15934191307956815672.a, A049581, A049581.P10108526043471454015.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A203996

/-! ## A203996.P13711768936067070809

`A204250(n+1)+1-A003984(n)`
-/

namespace A203996.P13711768936067070809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204250 (n + 1) + (1 - A003984 n)

end

end A203996.P13711768936067070809

namespace A203996

/-- `A204250(n+1)+1-A003984(n)` -/
def P13711768936067070809.Spec : Prop :=
  ∀ n, P13711768936067070809.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P16670034851064548085

`A203998(n+1)+1-A049581(n)`
-/

namespace A203996.P16670034851064548085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203998 (n + 1) + (1 - A049581 n)

end

end A203996.P16670034851064548085

namespace A203996

/-- `A203998(n+1)+1-A049581(n)` -/
def P16670034851064548085.Spec : Prop :=
  ∀ n, P16670034851064548085.a n = A203996 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16670034851064548085.correct : P16670034851064548085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203996] [A203996.P16670034851064548085.a, A203996.P4927933465799713350.a] [A049581, A049581.P10108526043471454015.a, A094053, A094053.P7632435431613033853.a, A185908, A185908.P15290961818141262910.a, A203998, A203998.P4307443962499752240.a, A002260, A002260.P9170571874073898642.a, A036561, A036561.P15934191307956815672.a, A203994, A203994.P3590551673523168265.a, A024000, A024000.P8748414335487061084.a]

end A203996

/-! ## A203996.P13892905153151758986

`(A003984(n)+2)*A003983(n+1)`
-/

namespace A203996.P13892905153151758986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003984 n + 2) * A003983 (n + 1)

end

end A203996.P13892905153151758986

namespace A203996

/-- `(A003984(n)+2)*A003983(n+1)` -/
def P13892905153151758986.Spec : Prop :=
  ∀ n, P13892905153151758986.a n = A203996 (n + 1)

end A203996

/-! ## A203996.P4927933465799713350

`A094053(n+1)+A185908(n+1)+1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A203996

/-- `A094053(n+1)+A185908(n+1)+1` -/
def P4927933465799713350.Spec : Prop :=
  ∀ n, P4927933465799713350.a n = A203996 (n + 1)

theorem P4927933465799713350.correct : P4927933465799713350.Spec := by
  intro n
  simp only [A203996, Nat.add_sub_cancel]

end A203996

/-!
# A203998: Symmetric matrix based on f(i,j)=max{i(j+1)-1,j(i+1)-1}, by antidiagonals.

The programs for A203998, the canonical program `A203998.P4307443962499752240` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A203998 has offset 1).

The definition of A203998 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A203998.P6126375428887519945

`A003984(n)+(col(n)+1)*(row(n)-col(n)+1)`
-/

namespace A203998.P6126375428887519945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003984 n + (SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)

end

end A203998.P6126375428887519945

namespace A203998

/-- `A003984(n)+(col(n)+1)*(row(n)-col(n)+1)` -/
def P6126375428887519945.Spec : Prop :=
  ∀ n, P6126375428887519945.a n = A203998 (n + 1)

end A203998

/-! ## A203998.P8023611626660872847

`A003991(1+n)+A003984(n)`
-/

namespace A203998.P8023611626660872847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (1 + n) + A003984 n

end

end A203998.P8023611626660872847

namespace A203998

/-- `A003991(1+n)+A003984(n)` -/
def P8023611626660872847.Spec : Prop :=
  ∀ n, P8023611626660872847.a n = A203998 (n + 1)

end A203998

/-! ## A203998.P5522153523759916425

`A003984(n)+A059036(n)+1`
-/

namespace A203998.P5522153523759916425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003984 n + (A059036 n + 1)

end

end A203998.P5522153523759916425

namespace A203998

/-- `A003984(n)+A059036(n)+1` -/
def P5522153523759916425.Spec : Prop :=
  ∀ n, P5522153523759916425.a n = A203998 (n + 1)

end A203998

/-! ## A203998.P15549901817387191383

`A059036(n)+A051125(n+1)`
-/

namespace A203998.P15549901817387191383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059036 n + A051125 (n + 1)

end

end A203998.P15549901817387191383

namespace A203998

/-- `A059036(n)+A051125(n+1)` -/
def P15549901817387191383.Spec : Prop :=
  ∀ n, P15549901817387191383.a n = A203998 (n + 1)

end A203998

/-! ## A203998.P9355693000003339593

`A204004(1+n)+A004247(n)`
-/

namespace A203998.P9355693000003339593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204004 (1 + n) + A004247 n

end

end A203998.P9355693000003339593

namespace A203998

/-- `A204004(1+n)+A004247(n)` -/
def P9355693000003339593.Spec : Prop :=
  ∀ n, P9355693000003339593.a n = A203998 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9355693000003339593.correct : P9355693000003339593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A203998] [A203998.P9355693000003339593.a, A203998.P4307443962499752240.a] [A004247, A004247.P2751605162508615148.a, A203994, A203994.P3590551673523168265.a, A203996, A203996.P4927933465799713350.a, A204004, A204004.P16766842814256869288.a, A024000, A024000.P8748414335487061084.a, A049581, A049581.P10108526043471454015.a, A094053, A094053.P7632435431613033853.a, A185908, A185908.P15290961818141262910.a, A002260, A002260.P9170571874073898642.a, A036561, A036561.P15934191307956815672.a]

end A203998

/-! ## A203998.P6670093983770305959

`A204000(n+1)+A049581(n)`
-/

namespace A203998.P6670093983770305959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204000 (n + 1) + A049581 n

end

end A203998.P6670093983770305959

namespace A203998

/-- `A204000(n+1)+A049581(n)` -/
def P6670093983770305959.Spec : Prop :=
  ∀ n, P6670093983770305959.a n = A203998 (n + 1)

end A203998

/-! ## A203998.P1391095448834793734

`A204250(n+1)-A004197(n)`
-/

namespace A203998.P1391095448834793734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204250 (n + 1) - A004197 n

end

end A203998.P1391095448834793734

namespace A203998

/-- `A204250(n+1)-A004197(n)` -/
def P1391095448834793734.Spec : Prop :=
  ∀ n, P1391095448834793734.a n = A203998 (n + 1)

end A203998

/-! ## A203998.P4307443962499752240

`A203996(n+1)-A203994(n+1)`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A203998

/-- `A203996(n+1)-A203994(n+1)` -/
def P4307443962499752240.Spec : Prop :=
  ∀ n, P4307443962499752240.a n = A203998 (n + 1)

theorem P4307443962499752240.correct : P4307443962499752240.Spec := by
  intro n
  simp only [A203998, Nat.add_sub_cancel]

end A203998

/-! ## A203998.P4543674789055551105

`A003991(n+1)+A051125(n+1)-1`
-/

namespace A203998.P4543674789055551105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) + (A051125 (n + 1) - 1)

end

end A203998.P4543674789055551105

namespace A203998

/-- `A003991(n+1)+A051125(n+1)-1` -/
def P4543674789055551105.Spec : Prop :=
  ∀ n, P4543674789055551105.a n = A203998 (n + 1)

end A203998

/-! ## A203998.P974347824407163471

`A051125(n+1)+A004247(n)+A003056(n)`
-/

namespace A203998.P974347824407163471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051125 (n + 1) + (A004247 n + A003056 n)

end

end A203998.P974347824407163471

namespace A203998

/-- `A051125(n+1)+A004247(n)+A003056(n)` -/
def P974347824407163471.Spec : Prop :=
  ∀ n, P974347824407163471.a n = A203998 (n + 1)

end A203998

/-! ## A203998.P979327811750518724

`A003991(n+1)+A003056(n)-A004197(n)`
-/

namespace A203998.P979327811750518724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) + (A003056 n - A004197 n)

end

end A203998.P979327811750518724

namespace A203998

/-- `A003991(n+1)+A003056(n)-A004197(n)` -/
def P979327811750518724.Spec : Prop :=
  ∀ n, P979327811750518724.a n = A203998 (n + 1)

end A203998

/-! ## A203998.P14018209053218220589

`A003984(n)+A003983(n+1)*A051125(n+1)`
-/

namespace A203998.P14018209053218220589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003984 n + A003983 (n + 1) * A051125 (n + 1)

end

end A203998.P14018209053218220589

namespace A203998

/-- `A003984(n)+A003983(n+1)*A051125(n+1)` -/
def P14018209053218220589.Spec : Prop :=
  ∀ n, P14018209053218220589.a n = A203998 (n + 1)

end A203998

/-! ## A203998.P7344610588021611693

`A002024(n+1)+A003991(n+1)-A003983(n+1)`
-/

namespace A203998.P7344610588021611693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) + (A003991 (n + 1) - A003983 (n + 1))

end

end A203998.P7344610588021611693

namespace A203998

/-- `A002024(n+1)+A003991(n+1)-A003983(n+1)` -/
def P7344610588021611693.Spec : Prop :=
  ∀ n, P7344610588021611693.a n = A203998 (n + 1)

end A203998

