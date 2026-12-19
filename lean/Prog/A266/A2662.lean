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
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A266200: Herbert-Ackermann numbers: a(n) = Hack(n,n,n) = H_{n+1}(n,n), where Hack is the Herbert-Ackermann function.

The programs for A266200, there is no canonical definition to state claims against.
-/

/-! ## A266200.P17871442742610717928

`(n-1)^round(cosh(a(n-1)))` with `a(0)=0`
-/

namespace A266200.P17871442742610717928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  ((n : ℤ) - 1 : ℚ) ^ (SequenceMachineLib.roundAway (Real.cosh (a (n - 1) : ℝ)) : ℤ)

end

end A266200.P17871442742610717928

/-!
# A266201: Goodstein numbers: a(n) = G_n(n), where G is the Goodstein function.

The programs for A266201, there is no canonical definition to state claims against.
-/

/-! ## A266201.P12623388698587264460

`A296441(∑[4*n])`
-/

namespace A266201.P12623388698587264460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296441 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A266201.P12623388698587264460

/-!
# A266203: Number of steps k to make g_k(n) converge to zero.

The programs for A266203, there is no canonical definition to state claims against.
-/

/-! ## A266203.P2967068482364484906

`A056041(n)-2`
-/

namespace A266203.P2967068482364484906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056041 n - 2

end

end A266203.P2967068482364484906

/-! ## A266203.P12513448668867069061

`A052955(∑[abs(or(1, n-2))])-2`
-/

namespace A266203.P12513448668867069061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 ((n : ℤ) - 2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - 2

end

end A266203.P12513448668867069061

/-! ## A266203.P8446855954365775944

`A023444(A056041(n))`
-/

namespace A266203.P8446855954365775944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A056041 n).toNat

end

end A266203.P8446855954365775944

/-! ## A266203.P10586068558450843239

`A004273(A268687(n))`
-/

namespace A266203.P10586068558450843239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A268687 n).toNat

end

end A266203.P10586068558450843239

/-!
# A266204: a(n) = G_n(5), where G_n(k) is the Goodstein function defined in A266201.

The programs for A266204, there is no canonical definition to state claims against.
-/

/-! ## A266204.P4551468238956778857

`A056193(n)+A271560(n)-A271559(n)`
-/

namespace A266204.P4551468238956778857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056193 n + (A271560 n - A271559 n)

end

end A266204.P4551468238956778857

/-! ## A266204.P17453845103180332879

`A271554(n)+A271560(n)-A222117(n)`
-/

namespace A266204.P17453845103180332879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271554 n + (A271560 n - A222117 n)

end

end A266204.P17453845103180332879

/-! ## A266204.P9132441184541586245

`A266205(n)+A271560(n)-A271561(n)`
-/

namespace A266204.P9132441184541586245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266205 n + (A271560 n - A271561 n)

end

end A266204.P9132441184541586245

/-! ## A266204.P7200486861639726339

`A296441(A167499(n+4))`
-/

namespace A266204.P7200486861639726339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296441 (A167499 (n + 4)).toNat

end

end A266204.P7200486861639726339

/-!
# A266205: a(n) = G_n(6), where G is the Goodstein function defined in A266201.

The programs for A266205, there is no canonical definition to state claims against.
-/

/-! ## A266205.P5862845149032639509

`A056193(n)+A271561(n)-A271559(n)`
-/

namespace A266205.P5862845149032639509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056193 n + (A271561 n - A271559 n)

end

end A266205.P5862845149032639509

/-! ## A266205.P5761696677278090673

`A271554(n)+A271561(n)-A222117(n)`
-/

namespace A266205.P5761696677278090673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271554 n + (A271561 n - A222117 n)

end

end A266205.P5761696677278090673

/-! ## A266205.P15240429542982708482

`A266204(n)+A271561(n)-A271560(n)`
-/

namespace A266205.P15240429542982708482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266204 n + (A271561 n - A271560 n)

end

end A266205.P15240429542982708482

/-! ## A266205.P8236583026173762944

`A296441(eq[6, A002262(n)])`
-/

namespace A266205.P8236583026173762944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296441 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A266205.P8236583026173762944

/-!
# A266206: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by "Rule 315", based on the 5-celled von Neumann neighborhood.

The programs for A266206, there is no canonical definition to state claims against.
-/

/-! ## A266206.P7620438356894844390

`A271249(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A266206.P7620438356894844390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A271249 (n - 1) + a (n - 1)

end

end A266206.P7620438356894844390

/-! ## A266206.P18015536542783544819

`A271249(n-1)-(A000038(n)-a(n-1))` with `a(0)=1`
-/

namespace A266206.P18015536542783544819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A271249 (n - 1) - (A000038 n - a (n - 1))

end

end A266206.P18015536542783544819

/-! ## A266206.P3163460623710273984

`Δ[A271248(n)]-A271249(n)`
-/

namespace A266206.P3163460623710273984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271248 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A271249 n

end

end A266206.P3163460623710273984

/-! ## A266206.P14818160663593858752

`A271248(n+1)-(A271249(n)+A271248(n))`
-/

namespace A266206.P14818160663593858752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271248 (n + 1) - (A271249 n + A271248 n)

end

end A266206.P14818160663593858752

/-!
# A266207: Number of nX2 arrays containing 2 copies of 0..n-1 with no element plus any horizontal, vertical, diagonal or antidiagonal neighbor equal to n-1.

The programs for A266207, there is no canonical definition to state claims against.
-/

/-! ## A266207.P209737038331377772

`A266208(∑[2+n])`
-/

namespace A266207.P209737038331377772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266208 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A266207.P209737038331377772

/-!
# A266208: T(n,k)=Number of nXk arrays containing k copies of 0..n-1 with no element plus any horizontal, vertical, diagonal or antidiagonal neighbor equal to n-1.

The programs for A266208, there is no canonical definition to state claims against.
-/

/-! ## A266208.P277947149439960631

`gcd(A266156(A113143(n)), A266158(n+1))`
-/

namespace A266208.P277947149439960631
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A266156 (A113143 n).toNat) (A266158 (n + 1))

end

end A266208.P277947149439960631

/-! ## A266208.P5475899049620915108

`A266158(n+1)/A020639(A027467(n))`
-/

namespace A266208.P5475899049620915108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266158 (n + 1) : ℚ) / (A020639 (A027467 n).toNat : ℚ)

end

end A266208.P5475899049620915108

/-! ## A266208.P16466494067678475788

`A266158(n+1)/A001227(A089463(n))`
-/

namespace A266208.P16466494067678475788
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266158 (n + 1) : ℚ) / (A001227 (A089463 n).toNat : ℚ)

end

end A266208.P16466494067678475788

/-! ## A266208.P9153579868648933062

`A266158(n+1)/A020639(A155810(n))`
-/

namespace A266208.P9153579868648933062
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266158 (n + 1) : ℚ) / (A020639 (A155810 n).toNat : ℚ)

end

end A266208.P9153579868648933062

/-! ## A266208.P6189437212335494564

`A266158(n+1)/A141021(A115991(n))`
-/

namespace A266208.P6189437212335494564
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266158 (n + 1) : ℚ) / (A141021 (A115991 n).toNat : ℚ)

end

end A266208.P6189437212335494564

/-!
# A266209: Number of 4Xn arrays containing n copies of 0..4-1 with no element plus any horizontal, vertical, diagonal or antidiagonal neighbor equal to 4-1.

The programs for A266209, there is no canonical definition to state claims against.
-/

/-! ## A266209.P15324473291293253935

`A266208(A141214(n)+7)`
-/

namespace A266209.P15324473291293253935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266208 (A141214 n + 7).toNat

end

end A266209.P15324473291293253935

/-!
# A266210: Number of 5Xn arrays containing n copies of 0..5-1 with no element plus any horizontal, vertical, diagonal or antidiagonal neighbor equal to 5-1.

The programs for A266210, there is no canonical definition to state claims against.
-/

/-! ## A266210.P2321036282460376431

`A266208(A155212(n)+13)`
-/

namespace A266210.P2321036282460376431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266208 (A155212 n + 13).toNat

end

end A266210.P2321036282460376431

/-!
# A266211: E.g.f.: Sum_{n>=1} x^(n^2) * exp(n*x^n) / n!.

The programs for A266211, there is no canonical definition to state claims against.
-/

/-! ## A266211.P8495166402379629664

`(n+1)*A262144(a(n-1))²` with `a(0)=1`
-/

namespace A266211.P8495166402379629664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) * A262144 (a (n - 1)).toNat ^ 2

end

end A266211.P8495166402379629664

/-! ## A266211.P8729627761198941479

`A284254(A047863(n))+n`
-/

namespace A266211.P8729627761198941479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284254 (A047863 n).toNat + (n : ℤ)

end

end A266211.P8729627761198941479

/-!
# A266212: Positive integers x such that x^3 = y^4 + z^2 for some positive integers y and z.

The programs for A266212, there is no canonical definition to state claims against.
-/

/-! ## A266212.P874344742209337531

`record[A078898(A274012(n+3))]`
-/

namespace A266212.P874344742209337531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A274012 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266212.P874344742209337531

/-! ## A266212.P6522586186995689180

`∩[A277851(n+1), A358610(n+1)]`
-/

namespace A266212.P6522586186995689180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277851 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358610 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266212.P6522586186995689180

/-!
# A266213: Square array A(n,r), the number of neighbors at a sharp Manhattan distance r in a finite n-hypercube lattice, read by upwards antidiagonals; A(n,r) = Sum_{k=0..min(n,r)} binomial(r-1,k-1)*binomial(n,k)* 2^k.

The programs for A266213, the canonical program `A266213.P8559899343392982132` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266213 has offset 0).

The definition of A266213 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266213.P8559899343392982132

`T(n-1,k)+T(n-2,k-1)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=0`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266213

/-- `T(n-1,k)+T(n-2,k-1)+T(n-1,k-1)` -/
def P8559899343392982132.Spec : Prop :=
  ∀ n, (P8559899343392982132.a n : ℤ) = A266213 n

theorem P8559899343392982132.correct : P8559899343392982132.Spec := by
  intro n
  simp only [A266213]

end A266213

/-! ## A266213.P12877832038019993935

`T(n-1,k)+T(n-1,k-1)+T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A266213.P12877832038019993935
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2Left a n

end

end A266213.P12877832038019993935

namespace A266213

/-- `T(n-1,k)+T(n-1,k-1)+T(n-2,k-1)` -/
def P12877832038019993935.Spec : Prop :=
  ∀ n, (P12877832038019993935.a n : ℤ) = A266213 n

end A266213

/-! ## A266213.P14397859936411449053

`T(row(n)-2, col(n)-1)+T(n-1,k-1)+T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A266213.P14397859936411449053
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 1) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A266213.P14397859936411449053

namespace A266213

/-- `T(row(n)-2, col(n)-1)+T(n-1,k-1)+T(n-1,k)` -/
def P14397859936411449053.Spec : Prop :=
  ∀ n, (P14397859936411449053.a n : ℤ) = A266213 n

end A266213

/-! ## A266213.P1218533921589707741

`2*A008288(n)-A035607(n)`
-/

namespace A266213.P1218533921589707741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008288 n - A035607 n

end

end A266213.P1218533921589707741

namespace A266213

/-- `2*A008288(n)-A035607(n)` -/
def P1218533921589707741.Spec : Prop :=
  ∀ n, P1218533921589707741.a n = A266213 n

end A266213

/-! ## A266213.P15290982804684262382

`A113413(n)+A122542(n)-A035607(n)`
-/

namespace A266213.P15290982804684262382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113413 n + (A122542 n - A035607 n)

end

end A266213.P15290982804684262382

namespace A266213

/-- `A113413(n)+A122542(n)-A035607(n)` -/
def P15290982804684262382.Spec : Prop :=
  ∀ n, P15290982804684262382.a n = A266213 n

end A266213

/-! ## A266213.P1891862084440419049

`A122542(row(n)-2*col(n)+n)`
-/

namespace A266213.P1891862084440419049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122542 ((SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ) + (n : ℤ)).toNat

end

end A266213.P1891862084440419049

namespace A266213

/-- `A122542(row(n)-2*col(n)+n)` -/
def P1891862084440419049.Spec : Prop :=
  ∀ n, P1891862084440419049.a n = A266213 n

end A266213

/-! ## A266213.P768290080443940211

`A113413(n)-A128966(n)`
-/

namespace A266213.P768290080443940211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113413 n - A128966 n

end

end A266213.P768290080443940211

namespace A266213

/-- `A113413(n)-A128966(n)` -/
def P768290080443940211.Spec : Prop :=
  ∀ n, P768290080443940211.a n = A266213 n

end A266213

/-! ## A266213.P12204855984346907048

`A008288(n)-A093411(A035607(n)-A008288(n))`
-/

namespace A266213.P12204855984346907048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008288 n - A093411 (A035607 n - A008288 n).toNat

end

end A266213.P12204855984346907048

namespace A266213

/-- `A008288(n)-A093411(A035607(n)-A008288(n))` -/
def P12204855984346907048.Spec : Prop :=
  ∀ n, P12204855984346907048.a n = A266213 n

end A266213

/-! ## A266213.P6226010375583087672

`A035607(n)-A005843(A035607(n)-A008288(n))`
-/

namespace A266213.P6226010375583087672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035607 n - A005843 (A035607 n - A008288 n).toNat

end

end A266213.P6226010375583087672

namespace A266213

/-- `A035607(n)-A005843(A035607(n)-A008288(n))` -/
def P6226010375583087672.Spec : Prop :=
  ∀ n, P6226010375583087672.a n = A266213 n

end A266213

/-!
# A266214: Numbers n that are not coprime to the numerator of zeta(2*n)/(Pi^(2*n)).

The programs for A266214, the canonical program `A266214.P17513946000815325827` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266214 has offset 1).

The definition of A266214 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266214.P17331314368308437494

`lt[4, 2*a(and(n, n-2))]` with `a(0)=1, a(1)=0`
-/

namespace A266214.P17331314368308437494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  2 * f2 (Int.land (n : ℤ) ((n : ℤ) - 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A266214.P17331314368308437494

namespace A266214

/-- `lt[4, 2*a(and(n, n-2))]` -/
def P17331314368308437494.Spec : Prop :=
  ∀ n, (P17331314368308437494.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P14606434134066339186

`eq[3, row(2*a(and(n, n-2)))]` with `a(0)=15, a(1)=1`
-/

namespace A266214.P14606434134066339186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.rec [15, 1] fun n f2 =>
  SequenceMachineLib.triRow (2 * f2 (Int.land (n : ℤ) ((n : ℤ) - 2)).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A266214.P14606434134066339186

namespace A266214

/-- `eq[3, row(2*a(and(n, n-2)))]` -/
def P14606434134066339186.Spec : Prop :=
  ∀ n, (P14606434134066339186.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P17513946000815325827

`lt[a(floor(n/2))+n, n*gcd(2, n)]` with `a(0)=2`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266214

/-- `lt[a(floor(n/2))+n, n*gcd(2, n)]` -/
def P17513946000815325827.Spec : Prop :=
  ∀ n, (P17513946000815325827.a n : ℤ) = A266214 (n + 1)

theorem P17513946000815325827.correct : P17513946000815325827.Spec := by
  intro n
  simp only [A266214, Nat.add_sub_cancel]

end A266214

/-! ## A266214.P14117613902088859850

`lt[n^(n%2), a(and(n, n-1))+1]` with `a(0)=-1`
-/

namespace A266214.P14117613902088859850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (n % 2)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f2 =>
  f2 (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P14117613902088859850

namespace A266214

/-- `lt[n^(n%2), a(and(n, n-1))+1]` -/
def P14117613902088859850.Spec : Prop :=
  ∀ n, (P14117613902088859850.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P3324192110968259563

`lt[floor(n/2)+a(floor(n/2)), (n+1)*(n+1)%2]` with `a(0)=3`
-/

namespace A266214.P3324192110968259563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  ⌊(n : ℚ) / 2⌋ + f1 ⌊(n : ℚ) / 2⌋.toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * ((n + 1) % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A266214.P3324192110968259563

namespace A266214

/-- `lt[floor(n/2)+a(floor(n/2)), (n+1)*(n+1)%2]` -/
def P3324192110968259563.Spec : Prop :=
  ∀ n, (P3324192110968259563.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P16599105958510836718

`2*lt[2, A050315(n)]`
-/

namespace A266214.P16599105958510836718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050315 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P16599105958510836718

namespace A266214

/-- `2*lt[2, A050315(n)]` -/
def P16599105958510836718.Spec : Prop :=
  ∀ n, (P16599105958510836718.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P1745584705325731941

`2*lt[4, A001316(n)]`
-/

namespace A266214.P1745584705325731941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P1745584705325731941

namespace A266214

/-- `2*lt[4, A001316(n)]` -/
def P1745584705325731941.Spec : Prop :=
  ∀ n, (P1745584705325731941.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P17385316085763122290

`2*lt[4, A286622(n)]`
-/

namespace A266214.P17385316085763122290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286622 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P17385316085763122290

namespace A266214

/-- `2*lt[4, A286622(n)]` -/
def P17385316085763122290.Spec : Prop :=
  ∀ n, (P17385316085763122290.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P3864160659227143414

`2*lt[6, A278222(n)]`
-/

namespace A266214.P3864160659227143414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278222 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P3864160659227143414

namespace A266214

/-- `2*lt[6, A278222(n)]` -/
def P3864160659227143414.Spec : Prop :=
  ∀ n, (P3864160659227143414.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P2162500483475721661

`2*lt[6, A286588(n)]`
-/

namespace A266214.P2162500483475721661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286588 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P2162500483475721661

namespace A266214

/-- `2*lt[6, A286588(n)]` -/
def P2162500483475721661.Spec : Prop :=
  ∀ n, (P2162500483475721661.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P2684577690155644889

`lt[1, A128975(n+1)]+1`
-/

namespace A266214.P2684577690155644889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128975 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A266214.P2684577690155644889

namespace A266214

/-- `lt[1, A128975(n+1)]+1` -/
def P2684577690155644889.Spec : Prop :=
  ∀ n, (P2684577690155644889.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P7446025290797949521

`2*lt[1, A292601(A292601(n))]`
-/

namespace A266214.P7446025290797949521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292601 (A292601 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P7446025290797949521

namespace A266214

/-- `2*lt[1, A292601(A292601(n))]` -/
def P7446025290797949521.Spec : Prop :=
  ∀ n, (P7446025290797949521.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P2364525875400698854

`2*A072823(n+2)`
-/

namespace A266214.P2364525875400698854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072823 (n + 2)

end

end A266214.P2364525875400698854

namespace A266214

/-- `2*A072823(n+2)` -/
def P2364525875400698854.Spec : Prop :=
  ∀ n, P2364525875400698854.a n = A266214 (n + 1)

end A266214

/-! ## A266214.P10058561388401322947

`2*lt[2, A000120(n)]`
-/

namespace A266214.P10058561388401322947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P10058561388401322947

namespace A266214

/-- `2*lt[2, A000120(n)]` -/
def P10058561388401322947.Spec : Prop :=
  ∀ n, (P10058561388401322947.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P5776685150734047552

`2*lt[2, A079318(n)]`
-/

namespace A266214.P5776685150734047552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079318 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P5776685150734047552

namespace A266214

/-- `2*lt[2, A079318(n)]` -/
def P5776685150734047552.Spec : Prop :=
  ∀ n, (P5776685150734047552.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P7298370381174264651

`A004277(A072823(n+2))`
-/

namespace A266214.P7298370381174264651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A072823 (n + 2)).toNat

end

end A266214.P7298370381174264651

namespace A266214

/-- `A004277(A072823(n+2))` -/
def P7298370381174264651.Spec : Prop :=
  ∀ n, P7298370381174264651.a n = A266214 (n + 1)

end A266214

/-! ## A266214.P9142842965173563863

`2*lt[1, A088512(n)]`
-/

namespace A266214.P9142842965173563863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088512 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P9142842965173563863

namespace A266214

/-- `2*lt[1, A088512(n)]` -/
def P9142842965173563863.Spec : Prop :=
  ∀ n, (P9142842965173563863.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P17602844905839590943

`2*lt[2, A093659(n)]`
-/

namespace A266214.P17602844905839590943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093659 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P17602844905839590943

namespace A266214

/-- `2*lt[2, A093659(n)]` -/
def P17602844905839590943.Spec : Prop :=
  ∀ n, (P17602844905839590943.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P6259143609788389939

`2*lt[3, A038573(n)]`
-/

namespace A266214.P6259143609788389939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038573 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A266214.P6259143609788389939

namespace A266214

/-- `2*lt[3, A038573(n)]` -/
def P6259143609788389939.Spec : Prop :=
  ∀ n, (P6259143609788389939.a n : ℤ) = A266214 (n + 1)

end A266214

/-! ## A266214.P4847083340334571287

`∩[A005843(n), A072823(n+1)]`
-/

namespace A266214.P4847083340334571287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072823 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266214.P4847083340334571287

namespace A266214

/-- `∩[A005843(n), A072823(n+1)]` -/
def P4847083340334571287.Spec : Prop :=
  ∀ n, (P4847083340334571287.a n : ℤ) = A266214 (n + 1)

end A266214

/-!
# A266215: Positive integers x such that x^3 - 1 = y^4 + z^2 for some positive integers y and z.

The programs for A266215, there is no canonical definition to state claims against.
-/

/-! ## A266215.P2855983708365620396

`A179791(A287445(n+1)*A326057(n+1))`
-/

namespace A266215.P2855983708365620396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179791 (A287445 (n + 1) * A326057 (n + 1)).toNat

end

end A266215.P2855983708365620396

/-!
# A266216: Triangle read by rows giving successive states of cellular automaton generated by "Rule 7" initiated with a single ON (black) cell.

The programs for A266216, the canonical program `A266216.P13454128615488846391` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266216 has offset 0).

The definition of A266216 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266216.P11831059120418241934

`(floor(sqrt(n))%2)^n-char[3]`
-/

namespace A266216.P11831059120418241934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((Nat.sqrt n % 2) ^ n : ℕ) : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A266216.P11831059120418241934

namespace A266216

/-- `(floor(sqrt(n))%2)^n-char[3]` -/
def P11831059120418241934.Spec : Prop :=
  ∀ n, P11831059120418241934.a n = A266216 n

end A266216

/-! ## A266216.P3498127366630502169

`floor(sqrt(char[a(n-2)-1]+n))%2` with `a(0)=6, a(1)=1`
-/

namespace A266216.P3498127366630502169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6, 1] fun n f1 =>
  f1 (n - 2) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt ((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + n) % 2

end

end A266216.P3498127366630502169

namespace A266216

/-- `floor(sqrt(char[a(n-2)-1]+n))%2` -/
def P3498127366630502169.Spec : Prop :=
  ∀ n, (P3498127366630502169.a n : ℤ) = A266216 n

end A266216

/-! ## A266216.P1340179157744968866

`A266434(char[3]+n)`
-/

namespace A266216.P1340179157744968866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266434 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A266216.P1340179157744968866

namespace A266216

/-- `A266434(char[3]+n)` -/
def P1340179157744968866.Spec : Prop :=
  ∀ n, P1340179157744968866.a n = A266216 n

end A266216

/-! ## A266216.P11674140240037993786

`A266434(n)-char[3]`
-/

namespace A266216.P11674140240037993786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266434 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A266216.P11674140240037993786

namespace A266216

/-- `A266434(n)-char[3]` -/
def P11674140240037993786.Spec : Prop :=
  ∀ n, P11674140240037993786.a n = A266216 n

end A266216

/-! ## A266216.P12306078050776598672

`∑[A010052(C(7, n)%2+n)]%2`
-/

namespace A266216.P12306078050776598672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (Nat.choose 7 n % 2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A266216.P12306078050776598672

namespace A266216

/-- `∑[A010052(C(7, n)%2+n)]%2` -/
def P12306078050776598672.Spec : Prop :=
  ∀ n, P12306078050776598672.a n = A266216 n

end A266216

/-! ## A266216.P6097226392993812297

`and(char[n²]+a(n-1), A267587(n))` with `a(0)=1, a(1)=1`
-/

namespace A266216.P6097226392993812297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.land (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + a (n - 1)) (A267587 n)

end

end A266216.P6097226392993812297

namespace A266216

/-- `and(char[n²]+a(n-1), A267587(n))` -/
def P6097226392993812297.Spec : Prop :=
  ∀ n, P6097226392993812297.a n = A266216 n

end A266216

/-! ## A266216.P13454128615488846391

`A266155(A113638(n))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A266216

/-- `A266155(A113638(n))` -/
def P13454128615488846391.Spec : Prop :=
  ∀ n, P13454128615488846391.a n = A266216 n

theorem P13454128615488846391.correct : P13454128615488846391.Spec := by
  intro n
  simp only [A266216]

end A266216

/-! ## A266216.P2961010282287068463

`A266377(A159966(n))`
-/

namespace A266216.P2961010282287068463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266377 (A159966 n).toNat

end

end A266216.P2961010282287068463

namespace A266216

/-- `A266377(A159966(n))` -/
def P2961010282287068463.Spec : Prop :=
  ∀ n, P2961010282287068463.a n = A266216 n

end A266216

/-! ## A266216.P10904005592342261633

`A267034(A178915(n+1))`
-/

namespace A266216.P10904005592342261633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267034 (A178915 (n + 1)).toNat

end

end A266216.P10904005592342261633

namespace A266216

/-- `A267034(A178915(n+1))` -/
def P10904005592342261633.Spec : Prop :=
  ∀ n, P10904005592342261633.a n = A266216 n

end A266216

/-! ## A266216.P3302471521805564918

`A266434(n)*A267871(n)`
-/

namespace A266216.P3302471521805564918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266434 n * A267871 n

end

end A266216.P3302471521805564918

namespace A266216

/-- `A266434(n)*A267871(n)` -/
def P3302471521805564918.Spec : Prop :=
  ∀ n, P3302471521805564918.a n = A266216 n

end A266216

/-! ## A266216.P3148838548143770418

`and(A042955(n), A266434(n))`
-/

namespace A266216.P3148838548143770418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A042955 n) (A266434 n)

end

end A266216.P3148838548143770418

namespace A266216

/-- `and(A042955(n), A266434(n))` -/
def P3148838548143770418.Spec : Prop :=
  ∀ n, P3148838548143770418.a n = A266216 n

end A266216

/-! ## A266216.P14759027105578106689

`and(A130008(n), A266434(n))`
-/

namespace A266216.P14759027105578106689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A130008 n) (A266434 n)

end

end A266216.P14759027105578106689

namespace A266216

/-- `and(A130008(n), A266434(n))` -/
def P14759027105578106689.Spec : Prop :=
  ∀ n, P14759027105578106689.a n = A266216 n

end A266216

/-! ## A266216.P4508011900073556726

`and(A266434(n), A271491(n))`
-/

namespace A266216.P4508011900073556726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266434 n) (A271491 n)

end

end A266216.P4508011900073556726

namespace A266216

/-- `and(A266434(n), A271491(n))` -/
def P4508011900073556726.Spec : Prop :=
  ∀ n, P4508011900073556726.a n = A266216 n

end A266216

/-! ## A266216.P9621824393181028913

`and(A266434(n), A316319(n))`
-/

namespace A266216.P9621824393181028913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266434 n) (A316319 n)

end

end A266216.P9621824393181028913

namespace A266216

/-- `and(A266434(n), A316319(n))` -/
def P9621824393181028913.Spec : Prop :=
  ∀ n, P9621824393181028913.a n = A266216 n

end A266216

/-! ## A266216.P4367014996254662608

`xor(A185013(n), A266434(n))`
-/

namespace A266216.P4367014996254662608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A185013 n) (A266434 n)

end

end A266216.P4367014996254662608

namespace A266216

/-- `xor(A185013(n), A266434(n))` -/
def P4367014996254662608.Spec : Prop :=
  ∀ n, P4367014996254662608.a n = A266216 n

end A266216

/-! ## A266216.P17193462769910375164

`and(A008461(n+1), A266434(n))`
-/

namespace A266216.P17193462769910375164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008461 (n + 1)) (A266434 n)

end

end A266216.P17193462769910375164

namespace A266216

/-- `and(A008461(n+1), A266434(n))` -/
def P17193462769910375164.Spec : Prop :=
  ∀ n, P17193462769910375164.a n = A266216 n

end A266216

/-! ## A266216.P14555650519952190880

`and(A056813(n+1), A266434(n))`
-/

namespace A266216.P14555650519952190880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A056813 (n + 1)) (A266434 n)

end

end A266216.P14555650519952190880

namespace A266216

/-- `and(A056813(n+1), A266434(n))` -/
def P14555650519952190880.Spec : Prop :=
  ∀ n, P14555650519952190880.a n = A266216 n

end A266216

/-! ## A266216.P16107418149836916796

`and(A109986(n+1), A266434(n))`
-/

namespace A266216.P16107418149836916796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A109986 (n + 1)) (A266434 n)

end

end A266216.P16107418149836916796

namespace A266216

/-- `and(A109986(n+1), A266434(n))` -/
def P16107418149836916796.Spec : Prop :=
  ∀ n, P16107418149836916796.a n = A266216 n

end A266216

/-! ## A266216.P13029742532717470058

`A266434(A056813(n+1)²)*A266434(n)`
-/

namespace A266216.P13029742532717470058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266434 (A056813 (n + 1) ^ 2).toNat * A266434 n

end

end A266216.P13029742532717470058

namespace A266216

/-- `A266434(A056813(n+1)²)*A266434(n)` -/
def P13029742532717470058.Spec : Prop :=
  ∀ n, P13029742532717470058.a n = A266216 n

end A266216

/-! ## A266216.P15426662790041667801

`A266982(A193768(n+2))`
-/

namespace A266216.P15426662790041667801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266982 (A193768 (n + 2)).toNat

end

end A266216.P15426662790041667801

namespace A266216

/-- `A266982(A193768(n+2))` -/
def P15426662790041667801.Spec : Prop :=
  ∀ n, P15426662790041667801.a n = A266216 n

end A266216

/-!
# A266217: Binary representation of the n-th iteration of the "Rule 7" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266217, there is no canonical definition to state claims against.
-/

/-! ## A266217.P2150201249323834037

`A266435(n)-char[1]`
-/

namespace A266217.P2150201249323834037
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266435 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A266217.P2150201249323834037

/-! ## A266217.P3428806738889919004

`A266324(n)+A266435(n)-A266218(n)`
-/

namespace A266217.P3428806738889919004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266324 n + (A266435 n - A266218 n)

end

end A266217.P3428806738889919004

/-! ## A266217.P10639318204607059125

`A266218(n)+A266435(n)-A266436(n)`
-/

namespace A266217.P10639318204607059125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266218 n + (A266435 n - A266436 n)

end

end A266217.P10639318204607059125

/-! ## A266217.P10180420300551004412

`A266220(n)+A266435(n)-A266437(n)`
-/

namespace A266217.P10180420300551004412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266220 n + (A266435 n - A266437 n)

end

end A266217.P10180420300551004412

/-!
# A266218: Decimal representation of the n-th iteration of the "Rule 7" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266218, the canonical program `A266218.P845513333633693891` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266218 has offset 0).

The definition of A266218 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266218.P845513333633693891

`ogf((1+6x-17x^2+25x^3+16x^4-16x^5)/(1-17x^2+16x^4))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266218

/-- `ogf((1+6x-17x^2+25x^3+16x^4-16x^5)/(1-17x^2+16x^4))` -/
def P845513333633693891.Spec : Prop :=
  ∀ n, P845513333633693891.a n = A266218 n

theorem P845513333633693891.correct : P845513333633693891.Spec := by
  intro n
  simp only [A266218]

end A266218

/-! ## A266218.P6115065084842157430

`A266324(n)+char[1]`
-/

namespace A266218.P6115065084842157430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266324 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A266218.P6115065084842157430

namespace A266218

/-- `A266324(n)+char[1]` -/
def P6115065084842157430.Spec : Prop :=
  ∀ n, P6115065084842157430.a n = A266218 n

end A266218

/-! ## A266218.P10185122117659335193

`A266436(n)-char[1]`
-/

namespace A266218.P10185122117659335193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266436 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A266218.P10185122117659335193

namespace A266218

/-- `A266436(n)-char[1]` -/
def P10185122117659335193.Spec : Prop :=
  ∀ n, P10185122117659335193.a n = A266218 n

end A266218

/-! ## A266218.P17422657199789448795

`(char[1]+1)*A266380(n)`
-/

namespace A266218.P17422657199789448795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = n then 1 else 0) + 1 : ℕ) : ℤ) * A266380 n

end

end A266218.P17422657199789448795

namespace A266218

/-- `(char[1]+1)*A266380(n)` -/
def P17422657199789448795.Spec : Prop :=
  ∀ n, P17422657199789448795.a n = A266218 n

end A266218

/-! ## A266218.P17406309839480624952

`A335956(A266220(n))`
-/

namespace A266218.P17406309839480624952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335956 (A266220 n).toNat

end

end A266218.P17406309839480624952

namespace A266218

/-- `A335956(A266220(n))` -/
def P17406309839480624952.Spec : Prop :=
  ∀ n, P17406309839480624952.a n = A266218 n

end A266218

/-! ## A266218.P6804677330265603021

`A266380(n)*A285068(n)`
-/

namespace A266218.P6804677330265603021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266380 n * A285068 n

end

end A266218.P6804677330265603021

namespace A266218

/-- `A266380(n)*A285068(n)` -/
def P6804677330265603021.Spec : Prop :=
  ∀ n, P6804677330265603021.a n = A266218 n

end A266218

/-! ## A266218.P3488739355105860873

`A266380(n)*A288872(n)`
-/

namespace A266218.P3488739355105860873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266380 n * A288872 n

end

end A266218.P3488739355105860873

namespace A266218

/-- `A266380(n)*A288872(n)` -/
def P3488739355105860873.Spec : Prop :=
  ∀ n, P3488739355105860873.a n = A266218 n

end A266218

/-! ## A266218.P2271786188027534661

`A266380(n)*A293668(n)`
-/

namespace A266218.P2271786188027534661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266380 n * A293668 n

end

end A266218.P2271786188027534661

namespace A266218

/-- `A266380(n)*A293668(n)` -/
def P2271786188027534661.Spec : Prop :=
  ∀ n, P2271786188027534661.a n = A266218 n

end A266218

/-! ## A266218.P5405541240295141503

`A266380(n)*A369010(n)`
-/

namespace A266218.P5405541240295141503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266380 n * A369010 n

end

end A266218.P5405541240295141503

namespace A266218

/-- `A266380(n)*A369010(n)` -/
def P5405541240295141503.Spec : Prop :=
  ∀ n, P5405541240295141503.a n = A266218 n

end A266218

/-! ## A266218.P9069772741979807454

`lcm(A020513(n), A266380(n))`
-/

namespace A266218.P9069772741979807454
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020513 n) (A266380 n)

end

end A266218.P9069772741979807454

namespace A266218

/-- `lcm(A020513(n), A266380(n))` -/
def P9069772741979807454.Spec : Prop :=
  ∀ n, (P9069772741979807454.a n : ℤ) = A266218 n

end A266218

/-! ## A266218.P16124281478245643888

`xor(A063524(n), A266436(n))`
-/

namespace A266218.P16124281478245643888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A063524 n) (A266436 n)

end

end A266218.P16124281478245643888

namespace A266218

/-- `xor(A063524(n), A266436(n))` -/
def P16124281478245643888.Spec : Prop :=
  ∀ n, P16124281478245643888.a n = A266218 n

end A266218

/-! ## A266218.P10712894259988889451

`xor(A157928(n), A266302(n))`
-/

namespace A266218.P10712894259988889451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A157928 n) (A266302 n)

end

end A266218.P10712894259988889451

namespace A266218

/-- `xor(A157928(n), A266302(n))` -/
def P10712894259988889451.Spec : Prop :=
  ∀ n, P10712894259988889451.a n = A266218 n

end A266218

/-! ## A266218.P2564626196031477379

`(A266436(n)+A266324(n))/2`
-/

namespace A266218.P2564626196031477379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266436 n + A266324 n : ℚ) / 2

end

end A266218.P2564626196031477379

namespace A266218

/-- `(A266436(n)+A266324(n))/2` -/
def P2564626196031477379.Spec : Prop :=
  ∀ n, P2564626196031477379.a n = (A266218 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2564626196031477379.correct : P2564626196031477379.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266218, Nat.add_sub_cancel, A266218.P2564626196031477379.a, A266218.P845513333633693891.a, A266324, A266324.P10316000255163124901.a, A266436, A266436.P15470136924961579453.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 6, -17, 25, 16, -16] [1, 0, -17, 0, 16] [1] [1, 0, -17, 0, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 5, -17, 42, 16, -32] [1, 0, -17, 0, 16] [1] [1, 0, -17, 0, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266218

/-! ## A266218.P1400707614465226778

`A266380(n)+3*A266222(A266222(n))`
-/

namespace A266218.P1400707614465226778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266380 n + 3 * A266222 (A266222 n).toNat

end

end A266218.P1400707614465226778

namespace A266218

/-- `A266380(n)+3*A266222(A266222(n))` -/
def P1400707614465226778.Spec : Prop :=
  ∀ n, P1400707614465226778.a n = A266218 n

end A266218

/-! ## A266218.P14427144445678680392

`A266220(n)+A266436(n)-A266437(n)`
-/

namespace A266218.P14427144445678680392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266220 n + (A266436 n - A266437 n)

end

end A266218.P14427144445678680392

namespace A266218

/-- `A266220(n)+A266436(n)-A266437(n)` -/
def P14427144445678680392.Spec : Prop :=
  ∀ n, P14427144445678680392.a n = A266218 n

end A266218

/-! ## A266218.P30931693039439321

`A266377(n)+A266436(n)-A266434(n)`
-/

namespace A266218.P30931693039439321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266377 n + (A266436 n - A266434 n)

end

end A266218.P30931693039439321

namespace A266218

/-- `A266377(n)+A266436(n)-A266434(n)` -/
def P30931693039439321.Spec : Prop :=
  ∀ n, P30931693039439321.a n = A266218 n

end A266218

/-! ## A266218.P6620075307971973751

`A266302(n)-A062157(n-A062157(n))`
-/

namespace A266218.P6620075307971973751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266302 n - A062157 ((n : ℤ) - A062157 n).toNat

end

end A266218.P6620075307971973751

namespace A266218

/-- `A266302(n)-A062157(n-A062157(n))` -/
def P6620075307971973751.Spec : Prop :=
  ∀ n, P6620075307971973751.a n = A266218 n

end A266218

/-! ## A266218.P16568262801002897068

`xor(A057427(n-A057427(n)), A266302(n))`
-/

namespace A266218.P16568262801002897068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A057427 ((n : ℤ) - A057427 n).toNat) (A266302 n)

end

end A266218.P16568262801002897068

namespace A266218

/-- `xor(A057427(n-A057427(n)), A266302(n))` -/
def P16568262801002897068.Spec : Prop :=
  ∀ n, P16568262801002897068.a n = A266218 n

end A266218

/-! ## A266218.P10807542054326512775

`A266434(n+1)+A266324(n)-A266155(n+1)`
-/

namespace A266218.P10807542054326512775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266434 (n + 1) + (A266324 n - A266155 (n + 1))

end

end A266218.P10807542054326512775

namespace A266218

/-- `A266434(n+1)+A266324(n)-A266155(n+1)` -/
def P10807542054326512775.Spec : Prop :=
  ∀ n, P10807542054326512775.a n = A266218 n

end A266218

/-! ## A266218.P8971385983080190197

`A266155(n+1)+A266436(n)-A266434(n+1)`
-/

namespace A266218.P8971385983080190197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266155 (n + 1) + (A266436 n - A266434 (n + 1))

end

end A266218.P8971385983080190197

namespace A266218

/-- `A266155(n+1)+A266436(n)-A266434(n+1)` -/
def P8971385983080190197.Spec : Prop :=
  ∀ n, P8971385983080190197.a n = A266218 n

end A266218

/-!
# A266219: Binary representation of the middle column of the "Rule 7" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266219, the canonical program `A266219.P11688854752725379845` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266219 has offset 0).

The definition of A266219 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266219.P11688854752725379845

`ogf((1+x-x^2)/(1-10x-x^2+10x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266219

/-- `ogf((1+x-x^2)/(1-10x-x^2+10x^3))` -/
def P11688854752725379845.Spec : Prop :=
  ∀ n, P11688854752725379845.a n = A266219 n

theorem P11688854752725379845.correct : P11688854752725379845.Spec := by
  intro n
  simp only [A266219]

end A266219

/-! ## A266219.P6025929776367165605

`10*a(n-1)+a(n-2)-10*a(n-3)` with `a(0)=1, a(1)=11, a(2)=110`
-/

namespace A266219.P6025929776367165605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11, 110] fun n a =>
  10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)

end

end A266219.P6025929776367165605

namespace A266219

/-- `10*a(n-1)+a(n-2)-10*a(n-3)` -/
def P6025929776367165605.Spec : Prop :=
  ∀ n, P6025929776367165605.a n = A266219 n

/-- Found by the tactic `generating_function`. -/
theorem P6025929776367165605.correct : P6025929776367165605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266219, Nat.add_sub_cancel, A266219.P6025929776367165605.a, A266219.P11688854752725379845.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266219

/-! ## A266219.P1336630698733344430

`floor(109*10^n/99)`
-/

namespace A266219.P1336630698733344430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(109 * 10 ^ n : ℚ) / 99⌋

end

end A266219.P1336630698733344430

namespace A266219

/-- `floor(109*10^n/99)` -/
def P1336630698733344430.Spec : Prop :=
  ∀ n, P1336630698733344430.a n = A266219 n

end A266219

/-! ## A266219.P6021103738832299637

`10*a(n-1)+n%2` with `a(0)=1`
-/

namespace A266219.P6021103738832299637
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + n % 2

end

end A266219.P6021103738832299637

namespace A266219

/-- `10*a(n-1)+n%2` -/
def P6021103738832299637.Spec : Prop :=
  ∀ n, (P6021103738832299637.a n : ℤ) = A266219 n

/-- Found by the tactic `generating_function`. -/
theorem P6021103738832299637.correct : P6021103738832299637.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266219, Nat.add_sub_cancel, A266219.P6021103738832299637.a, A266219.P11688854752725379845.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266219

/-! ## A266219.P7482110232235521297

`and(1, n)+10*a(n-1)` with `a(0)=1`
-/

namespace A266219.P7482110232235521297
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land 1 n + 10 * a (n - 1)

end

end A266219.P7482110232235521297

namespace A266219

/-- `and(1, n)+10*a(n-1)` -/
def P7482110232235521297.Spec : Prop :=
  ∀ n, (P7482110232235521297.a n : ℤ) = A266219 n

end A266219

/-! ## A266219.P6255208296061297245

`or(10*a(n-1), gcd(2, n))` with `a(0)=1`
-/

namespace A266219.P6255208296061297245
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (10 * a (n - 1)) (Nat.gcd 2 n)

end

end A266219.P6255208296061297245

namespace A266219

/-- `or(10*a(n-1), gcd(2, n))` -/
def P6255208296061297245.Spec : Prop :=
  ∀ n, (P6255208296061297245.a n : ℤ) = A266219 n

end A266219

/-! ## A266219.P6186631690849904931

`or(10*a(n-1), and(1, n))` with `a(0)=1`
-/

namespace A266219.P6186631690849904931
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (10 * a (n - 1)) (Nat.land 1 n)

end

end A266219.P6186631690849904931

namespace A266219

/-- `or(10*a(n-1), and(1, n))` -/
def P6186631690849904931.Spec : Prop :=
  ∀ n, (P6186631690849904931.a n : ℤ) = A266219 n

end A266219

/-! ## A266219.P2782132380301625954

`or(10*a(n-1), char[2*n+1])` with `a(0)=1`
-/

namespace A266219.P2782132380301625954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (10 * a (n - 1)) (if ∃ j, f1 j = n then 1 else 0)

end

end A266219.P2782132380301625954

namespace A266219

/-- `or(10*a(n-1), char[2*n+1])` -/
def P2782132380301625954.Spec : Prop :=
  ∀ n, (P2782132380301625954.a n : ℤ) = A266219 n

end A266219

/-! ## A266219.P16264604993738706781

`abs(A002275(n)-A037487(n))`
-/

namespace A266219.P16264604993738706781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A002275 n - A037487 (n + 1)|

end

end A266219.P16264604993738706781

namespace A266219

/-- `abs(A002275(n)-A037487(n))` -/
def P16264604993738706781.Spec : Prop :=
  ∀ n, P16264604993738706781.a n = A266219 n

end A266219

/-! ## A266219.P2199105553457938797

`∑[A015585(n)+∑[A055996(n)]]`
-/

namespace A266219.P2199105553457938797
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055996 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015585 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266219.P2199105553457938797

namespace A266219

/-- `∑[A015585(n)+∑[A055996(n)]]` -/
def P2199105553457938797.Spec : Prop :=
  ∀ n, P2199105553457938797.a n = A266219 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2199105553457938797.correct : P2199105553457938797.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266219] [A266219.P2199105553457938797.f2, A266219.P2199105553457938797.f1, A266219.P2199105553457938797.a, A266219.P11688854752725379845.a] [A015585, A015585.P5435486550445830437.a, A055996, A055996.P12898325942353887035.a]

end A266219

/-!
# A266220: Number of ON (black) cells in the n-th iteration of the "Rule 7" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266220, the canonical program `A266220.P2783654296459175394` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266220 has offset 0).

The definition of A266220 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266220.P2967018838820408755

`ogf((1+2x-2x^2+3x^3+x^4-x^5)/(1-2x^2+x^4))`
-/

namespace A266220.P2967018838820408755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2, 3, 1, -1] [1, 0, -2, 0, 1] n

end

end A266220.P2967018838820408755

namespace A266220

/-- `ogf((1+2x-2x^2+3x^3+x^4-x^5)/(1-2x^2+x^4))` -/
def P2967018838820408755.Spec : Prop :=
  ∀ n, P2967018838820408755.a n = A266220 n

end A266220

/-! ## A266220.P9191670553585347128

`2*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=0, a(3)=7, a(4)=0, a(5)=11`
-/

namespace A266220.P9191670553585347128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0, 7, 0, 11] fun n a =>
  2 * a (n - 2) - a (n - 4)

end

end A266220.P9191670553585347128

namespace A266220

/-- `2*a(n-2)-a(n-4)` -/
def P9191670553585347128.Spec : Prop :=
  ∀ n, P9191670553585347128.a n = A266220 n

end A266220

/-! ## A266220.P14829875090699095353

`Δ[floor(n^(-1)^n)]+n`
-/

namespace A266220.P14829875090699095353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) ^ ((-1) ^ n : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A266220.P14829875090699095353

namespace A266220

/-- `Δ[floor(n^(-1)^n)]+n` -/
def P14829875090699095353.Spec : Prop :=
  ∀ n, P14829875090699095353.a n = A266220 n

end A266220

/-! ## A266220.P16625675272179266315

`xor(C(lcm(2, n)+1, 2*n), char[1])`
-/

namespace A266220.P16625675272179266315
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (Nat.choose (Nat.lcm 2 n + 1) (2 * n)) (if ∃ j, f1 j = n then 1 else 0)

end

end A266220.P16625675272179266315

namespace A266220

/-- `xor(C(lcm(2, n)+1, 2*n), char[1])` -/
def P16625675272179266315.Spec : Prop :=
  ∀ n, (P16625675272179266315.a n : ℤ) = A266220 n

end A266220

/-! ## A266220.P2783654296459175394

`xor(a(n-1)+1, 2*n)` with `a(0)=1, a(1)=2, a(2)=0`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266220

/-- `xor(a(n-1)+1, 2*n)` -/
def P2783654296459175394.Spec : Prop :=
  ∀ n, (P2783654296459175394.a n : ℤ) = A266220 n

theorem P2783654296459175394.correct : P2783654296459175394.Spec := by
  intro n
  simp only [A266220]

end A266220

/-! ## A266220.P7690605701538778203

`xor(1, 2*n-a(n-1))` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A266220.P7690605701538778203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0] fun n a =>
  Int.xor 1 ((2 * n : ℤ) - a (n - 1))

end

end A266220.P7690605701538778203

namespace A266220

/-- `xor(1, 2*n-a(n-1))` -/
def P7690605701538778203.Spec : Prop :=
  ∀ n, P7690605701538778203.a n = A266220 n

end A266220

/-! ## A266220.P14744890324298650300

`(Δ[n²]-a(n-1))*n%2` with `a(0)=1`
-/

namespace A266220.P14744890324298650300
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - a (n - 1)) * ((n % 2 : ℕ) : ℤ)

end

end A266220.P14744890324298650300

namespace A266220

/-- `(Δ[n²]-a(n-1))*n%2` -/
def P14744890324298650300.Spec : Prop :=
  ∀ n, P14744890324298650300.a n = A266220 n

end A266220

/-! ## A266220.P11691455307791908543

`and(2, a(n-2))/2*Δ[n²]` with `a(0)=1, a(1)=2`
-/

namespace A266220.P11691455307791908543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (Int.land 2 (SequenceMachineLib.roundAway (a (n - 2))) : ℚ) / 2 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A266220.P11691455307791908543

namespace A266220

/-- `and(2, a(n-2))/2*Δ[n²]` -/
def P11691455307791908543.Spec : Prop :=
  ∀ n, P11691455307791908543.a n = (A266220 n : ℚ)

end A266220

/-! ## A266220.P11808324231506727726

`C(n-1, a(n-1))*Δ[n²]` with `a(0)=1, a(1)=2`
-/

namespace A266220.P11808324231506727726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  (Nat.choose ((n : ℤ) - 1).toNat (a (n - 1)).toNat : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A266220.P11808324231506727726

namespace A266220

/-- `C(n-1, a(n-1))*Δ[n²]` -/
def P11808324231506727726.Spec : Prop :=
  ∀ n, P11808324231506727726.a n = A266220 n

end A266220

/-! ## A266220.P6757365782815942538

`(2*n+1)*C(2, a(n-1))` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A266220.P6757365782815942538
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 0] fun n a =>
  (2 * n + 1) * Nat.choose 2 (a (n - 1))

end

end A266220.P6757365782815942538

namespace A266220

/-- `(2*n+1)*C(2, a(n-1))` -/
def P6757365782815942538.Spec : Prop :=
  ∀ n, (P6757365782815942538.a n : ℤ) = A266220 n

end A266220

/-! ## A266220.P10793927216899802063

`floor((2*n+1)^(1-a(n-1)))` with `a(0)=1, a(1)=2`
-/

namespace A266220.P10793927216899802063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊(2 * n + 1 : ℚ) ^ (1 - a (n - 1) : ℤ)⌋

end

end A266220.P10793927216899802063

namespace A266220

/-- `floor((2*n+1)^(1-a(n-1)))` -/
def P10793927216899802063.Spec : Prop :=
  ∀ n, P10793927216899802063.a n = A266220 n

end A266220

/-! ## A266220.P2442334563190729795

`round((2*n+1)^(1-a(n-1)))` with `a(0)=1, a(1)=2`
-/

namespace A266220.P2442334563190729795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.roundAway ((2 * n + 1 : ℚ) ^ (1 - a (n - 1) : ℤ))

end

end A266220.P2442334563190729795

namespace A266220

/-- `round((2*n+1)^(1-a(n-1)))` -/
def P2442334563190729795.Spec : Prop :=
  ∀ n, P2442334563190729795.a n = A266220 n

end A266220

/-! ## A266220.P11332215494816118779

`∑[4-a(n-1)]-a(n-1)` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A266220.P11332215494816118779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A266220.P11332215494816118779

namespace A266220

/-- `∑[4-a(n-1)]-a(n-1)` -/
def P11332215494816118779.Spec : Prop :=
  ∀ n, P11332215494816118779.a n = A266220 n

end A266220

/-! ## A266220.P17917289833516082340

`(a(n-1)+n+1)²%n²` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A266220.P17917289833516082340
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 0] fun n a =>
  (a (n - 1) + (n + 1)) ^ 2 % n ^ 2

end

end A266220.P17917289833516082340

namespace A266220

/-- `(a(n-1)+n+1)²%n²` -/
def P17917289833516082340.Spec : Prop :=
  ∀ n, (P17917289833516082340.a n : ℤ) = A266220 n

end A266220

/-! ## A266220.P6724553539338486935

`(2*n+1-a(n-1))*and(1, n)` with `a(0)=1`
-/

namespace A266220.P6724553539338486935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((2 * n + 1 : ℤ) - a (n - 1)) * (Nat.land 1 n : ℤ)

end

end A266220.P6724553539338486935

namespace A266220

/-- `(2*n+1-a(n-1))*and(1, n)` -/
def P6724553539338486935.Spec : Prop :=
  ∀ n, P6724553539338486935.a n = A266220 n

end A266220

/-! ## A266220.P13094294774769991430

`C(1-(a(n-1)-2*n), 2*n)` with `a(0)=1, a(1)=2`
-/

namespace A266220.P13094294774769991430
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.choose (1 - ((a (n - 1) : ℤ) - (2 * n : ℤ))).toNat (2 * n)

end

end A266220.P13094294774769991430

namespace A266220

/-- `C(1-(a(n-1)-2*n), 2*n)` -/
def P13094294774769991430.Spec : Prop :=
  ∀ n, (P13094294774769991430.a n : ℤ) = A266220 n

end A266220

/-! ## A266220.P5865509583859189620

`floor((2*n+1)/(a(n-1)+1)²)` with `a(0)=1, a(1)=2`
-/

namespace A266220.P5865509583859189620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊(2 * n + 1 : ℚ) / ((a (n - 1) + 1) ^ 2 : ℚ)⌋

end

end A266220.P5865509583859189620

namespace A266220

/-- `floor((2*n+1)/(a(n-1)+1)²)` -/
def P5865509583859189620.Spec : Prop :=
  ∀ n, P5865509583859189620.a n = A266220 n

end A266220

/-! ## A266220.P17132050741873861222

`lcm(n+1+n, C(n-1, a(n-1)))` with `a(0)=1, a(1)=2`
-/

namespace A266220.P17132050741873861222
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lcm (n + 1 + n) (Nat.choose ((n : ℤ) - 1).toNat (a (n - 1)))

end

end A266220.P17132050741873861222

namespace A266220

/-- `lcm(n+1+n, C(n-1, a(n-1)))` -/
def P17132050741873861222.Spec : Prop :=
  ∀ n, (P17132050741873861222.a n : ℤ) = A266220 n

end A266220

/-! ## A266220.P12454791413646669408

`xor(A010684(n), A019425(n))`
-/

namespace A266220.P12454791413646669408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010684 n) (A019425 n)

end

end A266220.P12454791413646669408

namespace A266220

/-- `xor(A010684(n), A019425(n))` -/
def P12454791413646669408.Spec : Prop :=
  ∀ n, P12454791413646669408.a n = A266220 n

end A266220

/-! ## A266220.P16255827214015835123

`xor(A063524(n), A266437(n))`
-/

namespace A266220.P16255827214015835123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A063524 n) (A266437 n)

end

end A266220.P16255827214015835123

namespace A266220

/-- `xor(A063524(n), A266437(n))` -/
def P16255827214015835123.Spec : Prop :=
  ∀ n, P16255827214015835123.a n = A266220 n

end A266220

/-!
# A266221: Total number of ON (black) cells after n iterations of the "Rule 7" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266221, the canonical program `A266221.P12464840087749271452` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266221 has offset 0).

The definition of A266221 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266221.P5929336195849790581

`ogf((1+2x-2x^2+3x^3+x^4-x^5)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266221.P5929336195849790581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2, 3, 1, -1] [1, -1, -2, 2, 1, -1] n

end

end A266221.P5929336195849790581

namespace A266221

/-- `ogf((1+2x-2x^2+3x^3+x^4-x^5)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P5929336195849790581.Spec : Prop :=
  ∀ n, P5929336195849790581.a n = A266221 n

/-- Found by the tactic `generating_function`. -/
theorem P5929336195849790581.correct : P5929336195849790581.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266221, Nat.add_sub_cancel, A266221.P5929336195849790581.a, A266221.P12464840087749271452.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266221

/-! ## A266221.P12464840087749271452

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=3, a(2)=3, a(3)=10, a(4)=10, a(5)=21`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266221

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P12464840087749271452.Spec : Prop :=
  ∀ n, P12464840087749271452.a n = A266221 n

theorem P12464840087749271452.correct : P12464840087749271452.Spec := by
  intro n
  simp only [A266221]

end A266221

/-! ## A266221.P4058518763328101686

`C(or(1, n+1), 2%(n+2))`
-/

namespace A266221.P4058518763328101686
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 1 (n + 1)) (2 % (n + 2))

end

end A266221.P4058518763328101686

namespace A266221

/-- `C(or(1, n+1), 2%(n+2))` -/
def P4058518763328101686.Spec : Prop :=
  ∀ n, (P4058518763328101686.a n : ℤ) = A266221 n

end A266221

/-! ## A266221.P12409574511615916985

`C(1+(n%2)^n+n, 2)`
-/

namespace A266221.P12409574511615916985
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + ((n % 2) ^ n + n)) 2

end

end A266221.P12409574511615916985

namespace A266221

/-- `C(1+(n%2)^n+n, 2)` -/
def P12409574511615916985.Spec : Prop :=
  ∀ n, (P12409574511615916985.a n : ℤ) = A266221 n

end A266221

/-! ## A266221.P1102700590398930855

`C(1+and(1, n)^n+n, 2)`
-/

namespace A266221.P1102700590398930855
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + (Nat.land 1 n ^ n + n)) 2

end

end A266221.P1102700590398930855

namespace A266221

/-- `C(1+and(1, n)^n+n, 2)` -/
def P1102700590398930855.Spec : Prop :=
  ∀ n, (P1102700590398930855.a n : ℤ) = A266221 n

end A266221

/-! ## A266221.P3561085860949335426

`C(n+1+∏{p}[n, #%2], 2)`
-/

namespace A266221.P3561085860949335426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1 + ∏ p ∈ Nat.primeFactors (f1 n), p % 2) 2

end

end A266221.P3561085860949335426

namespace A266221

/-- `C(n+1+∏{p}[n, #%2], 2)` -/
def P3561085860949335426.Spec : Prop :=
  ∀ n, (P3561085860949335426.a n : ℤ) = A266221 n

end A266221

/-! ## A266221.P3428286963263120705

`C(row(ceil(n/2)*n)+2, 2)`
-/

namespace A266221.P3428286963263120705
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow (⌈(n : ℚ) / 2⌉ * (n : ℤ)).toNat + 2) 2

end

end A266221.P3428286963263120705

namespace A266221

/-- `C(row(ceil(n/2)*n)+2, 2)` -/
def P3428286963263120705.Spec : Prop :=
  ∀ n, (P3428286963263120705.a n : ℤ) = A266221 n

end A266221

/-! ## A266221.P1640661444665767019

`C(∑[2-a(n-1)], 2)` with `a(0)=2, a(1)=1, a(2)=0`
-/

namespace A266221.P1640661444665767019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 0] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j).toNat 2

end

end A266221.P1640661444665767019

namespace A266221

/-- `C(∑[2-a(n-1)], 2)` -/
def P1640661444665767019.Spec : Prop :=
  ∀ n, (P1640661444665767019.a n : ℤ) = A266221 n

end A266221

/-! ## A266221.P10411313432784481843

`C(n+2-char[2*(n+1)], 2)`
-/

namespace A266221.P10411313432784481843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 2 : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat 2

end

end A266221.P10411313432784481843

namespace A266221

/-- `C(n+2-char[2*(n+1)], 2)` -/
def P10411313432784481843.Spec : Prop :=
  ∀ n, (P10411313432784481843.a n : ℤ) = A266221 n

end A266221

/-! ## A266221.P3798361358612645295

`∑[n]+C(n+1, n*gcd(2, n))`
-/

namespace A266221.P3798361358612645295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (n + 1) (n * Nat.gcd 2 n)

end

end A266221.P3798361358612645295

namespace A266221

/-- `∑[n]+C(n+1, n*gcd(2, n))` -/
def P3798361358612645295.Spec : Prop :=
  ∀ n, (P3798361358612645295.a n : ℤ) = A266221 n

end A266221

/-! ## A266221.P238457632040566489

`floor(∑[n]+(n+1)^(-1)^(n+1))`
-/

namespace A266221.P238457632040566489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (n + 1 : ℚ) ^ ((-1) ^ (n + 1) : ℤ)⌋

end

end A266221.P238457632040566489

namespace A266221

/-- `floor(∑[n]+(n+1)^(-1)^(n+1))` -/
def P238457632040566489.Spec : Prop :=
  ∀ n, P238457632040566489.a n = A266221 n

end A266221

/-! ## A266221.P15679564780515154326

`∑[xor(a(n-1)+1, 2*n)]` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A266221.P15679564780515154326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 0] fun n f1 =>
  Nat.xor (f1 (n - 1) + 1) (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266221.P15679564780515154326

namespace A266221

/-- `∑[xor(a(n-1)+1, 2*n)]` -/
def P15679564780515154326.Spec : Prop :=
  ∀ n, (P15679564780515154326.a n : ℤ) = A266221 n

end A266221

/-! ## A266221.P14028117510362207943

`∑[∑[4-a(n-1)]-a(n-1)]` with `a(0)=1, a(1)=2, a(2)=0`
-/

namespace A266221.P14028117510362207943
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0] fun n f2 =>
  4 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 0] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266221.P14028117510362207943

namespace A266221

/-- `∑[∑[4-a(n-1)]-a(n-1)]` -/
def P14028117510362207943.Spec : Prop :=
  ∀ n, P14028117510362207943.a n = A266221 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14028117510362207943.correct : P14028117510362207943.Spec := by
  sequence_tactic Tactics.keepers_merged [A266221] [A266221.P14028117510362207943.f2, A266221.P14028117510362207943.f1, A266221.P14028117510362207943.a, A266221.P12464840087749271452.a] []

end A266221

/-! ## A266221.P8721879048009391604

`∑[A266220(n)]`
-/

namespace A266221.P8721879048009391604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266220 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266221.P8721879048009391604

namespace A266221

/-- `∑[A266220(n)]` -/
def P8721879048009391604.Spec : Prop :=
  ∀ n, P8721879048009391604.a n = A266221 n

end A266221

/-! ## A266221.P15792395222789210574

`(n+1)²-A266223(n)`
-/

namespace A266221.P15792395222789210574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A266223 n

end

end A266221.P15792395222789210574

namespace A266221

/-- `(n+1)²-A266223(n)` -/
def P15792395222789210574.Spec : Prop :=
  ∀ n, P15792395222789210574.a n = A266221 n

end A266221

/-! ## A266221.P10026852698684599638

`∑[n]+C(A014681(n), n)`
-/

namespace A266221.P10026852698684599638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (A014681 n).toNat n

end

end A266221.P10026852698684599638

namespace A266221

/-- `∑[n]+C(A014681(n), n)` -/
def P10026852698684599638.Spec : Prop :=
  ∀ n, (P10026852698684599638.a n : ℤ) = A266221 n

end A266221

/-! ## A266221.P18312784112211227106

`(n+1)²-∑[A266222(n)]`
-/

namespace A266221.P18312784112211227106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266221.P18312784112211227106

namespace A266221

/-- `(n+1)²-∑[A266222(n)]` -/
def P18312784112211227106.Spec : Prop :=
  ∀ n, P18312784112211227106.a n = A266221 n

end A266221

/-! ## A266221.P16570009494563491695

`A266437(n)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A266221.P16570009494563491695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A266437 n + a (n - 1)

end

end A266221.P16570009494563491695

namespace A266221

/-- `A266437(n)+a(n-1)` -/
def P16570009494563491695.Spec : Prop :=
  ∀ n, P16570009494563491695.a n = A266221 n

end A266221

/-! ## A266221.P14849948063343523864

`A000217(A131055(n+1))`
-/

namespace A266221.P14849948063343523864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A131055 (n + 1)).toNat

end

end A266221.P14849948063343523864

namespace A266221

/-- `A000217(A131055(n+1))` -/
def P14849948063343523864.Spec : Prop :=
  ∀ n, P14849948063343523864.a n = A266221 n

end A266221

/-! ## A266221.P17640385577598013752

`A128918(A014681(n))+n`
-/

namespace A266221.P17640385577598013752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128918 (A014681 n).toNat + (n : ℤ)

end

end A266221.P17640385577598013752

namespace A266221

/-- `A128918(A014681(n))+n` -/
def P17640385577598013752.Spec : Prop :=
  ∀ n, P17640385577598013752.a n = A266221 n

end A266221

/-!
# A266222: Number of OFF (white) cells in the n-th iteration of the "Rule 7" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266222, the canonical program `A266222.P2338999857903625610` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266222 has offset 0).

The definition of A266222 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266222.P14665531895587849552

`ogf((x+5x^2-2x^3-x^4+x^5)/(1-2x^2+x^4))`
-/

namespace A266222.P14665531895587849552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5, -2, -1, 1] [1, 0, -2, 0, 1] n

end

end A266222.P14665531895587849552

namespace A266222

/-- `ogf((x+5x^2-2x^3-x^4+x^5)/(1-2x^2+x^4))` -/
def P14665531895587849552.Spec : Prop :=
  ∀ n, P14665531895587849552.a n = A266222 n

end A266222

/-! ## A266222.P9733147390263852748

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=0, a(4)=9, a(5)=0`
-/

namespace A266222.P9733147390263852748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5, 0, 9, 0] fun n a =>
  2 * a (n - 2) - a (n - 4)

end

end A266222.P9733147390263852748

namespace A266222

/-- `2*a(n-2)-a(n-4)` -/
def P9733147390263852748.Spec : Prop :=
  ∀ n, P9733147390263852748.a n = A266222 n

end A266222

/-! ## A266222.P978592644691548173

`Δ[C((n-2)%2+n, 2)]`
-/

namespace A266222.P978592644691548173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.tmod ((n : ℤ) - 2) 2 + (n : ℤ)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A266222.P978592644691548173

namespace A266222

/-- `Δ[C((n-2)%2+n, 2)]` -/
def P978592644691548173.Spec : Prop :=
  ∀ n, P978592644691548173.a n = A266222 n

end A266222

/-! ## A266222.P882250538390117670

`Δ[char[2*n+3]*n]+n`
-/

namespace A266222.P882250538390117670
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n : ℤ)

end

end A266222.P882250538390117670

namespace A266222

/-- `Δ[char[2*n+3]*n]+n` -/
def P882250538390117670.Spec : Prop :=
  ∀ n, P882250538390117670.a n = A266222 n

end A266222

/-! ## A266222.P196792951546152596

`Δ[n²]*a(gcd(2, n)-1)` with `a(0)=0, a(1)=1`
-/

namespace A266222.P196792951546152596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * a (Nat.gcd 2 n - 1)

end

end A266222.P196792951546152596

namespace A266222

/-- `Δ[n²]*a(gcd(2, n)-1)` -/
def P196792951546152596.Spec : Prop :=
  ∀ n, P196792951546152596.a n = A266222 n

end A266222

/-! ## A266222.P2304084683267168956

`a(and(1, n+1))*Δ[n²]` with `a(0)=0, a(1)=1`
-/

namespace A266222.P2304084683267168956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (Nat.land 1 (n + 1)) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A266222.P2304084683267168956

namespace A266222

/-- `a(and(1, n+1))*Δ[n²]` -/
def P2304084683267168956.Spec : Prop :=
  ∀ n, P2304084683267168956.a n = A266222 n

end A266222

/-! ## A266222.P2338999857903625610

`xor(a(n-1)+1, 2*n)` with `a(0)=0, a(1)=1, a(2)=5`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266222

/-- `xor(a(n-1)+1, 2*n)` -/
def P2338999857903625610.Spec : Prop :=
  ∀ n, (P2338999857903625610.a n : ℤ) = A266222 n

theorem P2338999857903625610.correct : P2338999857903625610.Spec := by
  intro n
  simp only [A266222]

end A266222

/-! ## A266222.P17546798163830069027

`xor(1, 2*n-a(n-1))` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A266222.P17546798163830069027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5] fun n a =>
  Int.xor 1 ((2 * n : ℤ) - a (n - 1))

end

end A266222.P17546798163830069027

namespace A266222

/-- `xor(1, 2*n-a(n-1))` -/
def P17546798163830069027.Spec : Prop :=
  ∀ n, P17546798163830069027.a n = A266222 n

end A266222

/-! ## A266222.P12715747445600148614

`C(a(n-2)+4, 2*n)` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A266222.P12715747445600148614
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 5] fun n a =>
  Nat.choose (a (n - 2) + 4) (2 * n)

end

end A266222.P12715747445600148614

namespace A266222

/-- `C(a(n-2)+4, 2*n)` -/
def P12715747445600148614.Spec : Prop :=
  ∀ n, (P12715747445600148614.a n : ℤ) = A266222 n

end A266222

/-! ## A266222.P6519456028627792869

`(2*n+1)*a((n+1)%2)` with `a(0)=0, a(1)=1`
-/

namespace A266222.P6519456028627792869
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  (2 * n + 1) * a ((n + 1) % 2)

end

end A266222.P6519456028627792869

namespace A266222

/-- `(2*n+1)*a((n+1)%2)` -/
def P6519456028627792869.Spec : Prop :=
  ∀ n, (P6519456028627792869.a n : ℤ) = A266222 n

end A266222

/-! ## A266222.P5770632004699773978

`(2*n+1)*a(and(1, n+1))` with `a(0)=0, a(1)=1`
-/

namespace A266222.P5770632004699773978
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  (2 * n + 1) * a (Nat.land 1 (n + 1))

end

end A266222.P5770632004699773978

namespace A266222

/-- `(2*n+1)*a(and(1, n+1))` -/
def P5770632004699773978.Spec : Prop :=
  ∀ n, (P5770632004699773978.a n : ℤ) = A266222 n

end A266222

/-! ## A266222.P1914589264406285881

`and(2*n+1, floor((1-ϕ)^(n-1)))`
-/

namespace A266222.P1914589264406285881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * n + 1 : ℤ) ⌊(1 - Real.goldenRatio) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A266222.P1914589264406285881

namespace A266222

/-- `and(2*n+1, floor((1-ϕ)^(n-1)))` -/
def P1914589264406285881.Spec : Prop :=
  ∀ n, P1914589264406285881.a n = A266222 n

end A266222

/-! ## A266222.P16586808713177045170

`C(n-1, a(n-1))*Δ[n²]` with `a(0)=0, a(1)=1`
-/

namespace A266222.P16586808713177045170
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (Nat.choose ((n : ℤ) - 1).toNat (a (n - 1)).toNat : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A266222.P16586808713177045170

namespace A266222

/-- `C(n-1, a(n-1))*Δ[n²]` -/
def P16586808713177045170.Spec : Prop :=
  ∀ n, P16586808713177045170.a n = A266222 n

end A266222

/-! ## A266222.P10604850152281151236

`(a(n-1)+n+1)²%n²` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A266222.P10604850152281151236
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 5] fun n a =>
  (a (n - 1) + (n + 1)) ^ 2 % n ^ 2

end

end A266222.P10604850152281151236

namespace A266222

/-- `(a(n-1)+n+1)²%n²` -/
def P10604850152281151236.Spec : Prop :=
  ∀ n, (P10604850152281151236.a n : ℤ) = A266222 n

end A266222

/-! ## A266222.P18381351817904119447

`(2*n+1)%or(2*n, 3%(n+2))`
-/

namespace A266222.P18381351817904119447
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) % Nat.lor (2 * n) (3 % (n + 2))

end

end A266222.P18381351817904119447

namespace A266222

/-- `(2*n+1)%or(2*n, 3%(n+2))` -/
def P18381351817904119447.Spec : Prop :=
  ∀ n, (P18381351817904119447.a n : ℤ) = A266222 n

end A266222

/-! ## A266222.P5850361171751858362

`(2*n+1)*a(Δ[a(n-2)+1])` with `a(0)=0, a(1)=1`
-/

namespace A266222.P5850361171751858362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  (2 * n + 1) * a ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A266222.P5850361171751858362

namespace A266222

/-- `(2*n+1)*a(Δ[a(n-2)+1])` -/
def P5850361171751858362.Spec : Prop :=
  ∀ n, (P5850361171751858362.a n : ℤ) = A266222 n

end A266222

/-! ## A266222.P13492693513714538809

`lcm(n+1+n, C(n-1, a(n-1)))` with `a(0)=0, a(1)=1`
-/

namespace A266222.P13492693513714538809
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  Nat.lcm (n + 1 + n) (Nat.choose ((n : ℤ) - 1).toNat (a (n - 1)))

end

end A266222.P13492693513714538809

namespace A266222

/-- `lcm(n+1+n, C(n-1, a(n-1)))` -/
def P13492693513714538809.Spec : Prop :=
  ∀ n, (P13492693513714538809.a n : ℤ) = A266222 n

end A266222

/-! ## A266222.P664916030575602560

`C(2*n+1, (Δ[lcm(2, 1-n)]+n-3)²)`
-/

namespace A266222.P664916030575602560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (1 - (n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 1) (((f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n : ℤ) - 3)) ^ 2).toNat

end

end A266222.P664916030575602560

namespace A266222

/-- `C(2*n+1, (Δ[lcm(2, 1-n)]+n-3)²)` -/
def P664916030575602560.Spec : Prop :=
  ∀ n, (P664916030575602560.a n : ℤ) = A266222 n

end A266222

/-! ## A266222.P6684282316685872816

`xor(1, A019425(xor(1, n)))`
-/

namespace A266222.P6684282316685872816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A019425 (Nat.xor 1 n))

end

end A266222.P6684282316685872816

namespace A266222

/-- `xor(1, A019425(xor(1, n)))` -/
def P6684282316685872816.Spec : Prop :=
  ∀ n, P6684282316685872816.a n = A266222 n

end A266222

/-! ## A266222.P10031002043116247342

`A129343(A296065(n+1))`
-/

namespace A266222.P10031002043116247342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129343 (A296065 (n + 1)).toNat

end

end A266222.P10031002043116247342

namespace A266222

/-- `A129343(A296065(n+1))` -/
def P10031002043116247342.Spec : Prop :=
  ∀ n, P10031002043116247342.a n = A266222 n

end A266222

/-!
# A266223: Total number of OFF (white) cells after n iterations of the "Rule 7" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266223, the canonical program `A266223.P671181787613506803` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266223 has offset 0).

The definition of A266223 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266223.P17606572171558044467

`ogf((x+5x^2-2x^3-x^4+x^5)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266223.P17606572171558044467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5, -2, -1, 1] [1, -1, -2, 2, 1, -1] n

end

end A266223.P17606572171558044467

namespace A266223

/-- `ogf((x+5x^2-2x^3-x^4+x^5)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P17606572171558044467.Spec : Prop :=
  ∀ n, P17606572171558044467.a n = A266223 n

end A266223

/-! ## A266223.P2825094066803040105

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=6, a(4)=15, a(5)=15`
-/

namespace A266223.P2825094066803040105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 6, 6, 15, 15] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A266223.P2825094066803040105

namespace A266223

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P2825094066803040105.Spec : Prop :=
  ∀ n, P2825094066803040105.a n = A266223 n

end A266223

/-! ## A266223.P671181787613506803

`C(n+gcd(2, ∏{p}[n, #]), 2)`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266223

/-- `C(n+gcd(2, ∏{p}[n, #]), 2)` -/
def P671181787613506803.Spec : Prop :=
  ∀ n, (P671181787613506803.a n : ℤ) = A266223 n

theorem P671181787613506803.correct : P671181787613506803.Spec := by
  intro n
  simp only [A266223]

end A266223

/-! ## A266223.P3404616898243018248

`C(∑{d}[n, round(1/#)]+n, 2)`
-/

namespace A266223.P3404616898243018248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.roundAway (1 / (d : ℚ)) + (n : ℤ)).toNat 2

end

end A266223.P3404616898243018248

namespace A266223

/-- `C(∑{d}[n, round(1/#)]+n, 2)` -/
def P3404616898243018248.Spec : Prop :=
  ∀ n, (P3404616898243018248.a n : ℤ) = A266223 n

end A266223

/-! ## A266223.P9705939773624770481

`C(1+(n-1)%2+n, 2)`
-/

namespace A266223.P9705939773624770481
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (1 + (Int.tmod ((n : ℤ) - 1) 2 + (n : ℤ))).toNat 2

end

end A266223.P9705939773624770481

namespace A266223

/-- `C(1+(n-1)%2+n, 2)` -/
def P9705939773624770481.Spec : Prop :=
  ∀ n, (P9705939773624770481.a n : ℤ) = A266223 n

end A266223

/-! ## A266223.P8486691487606398667

`C(∑{p}[n, C(2, #)]+n+1, 2)`
-/

namespace A266223.P8486691487606398667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f1 n), Nat.choose 2 p + n + 1) 2

end

end A266223.P8486691487606398667

namespace A266223

/-- `C(∑{p}[n, C(2, #)]+n+1, 2)` -/
def P8486691487606398667.Spec : Prop :=
  ∀ n, (P8486691487606398667.a n : ℤ) = A266223 n

end A266223

/-! ## A266223.P17712076861020533139

`C(∑[2-a(n-1)], 2)` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A266223.P17712076861020533139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j).toNat 2

end

end A266223.P17712076861020533139

namespace A266223

/-- `C(∑[2-a(n-1)], 2)` -/
def P17712076861020533139.Spec : Prop :=
  ∀ n, (P17712076861020533139.a n : ℤ) = A266223 n

end A266223

/-! ## A266223.P2123990905548900758

`(round((n-1)/2)+1)*or(1, n)`
-/

namespace A266223.P2123990905548900758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) / 2) + 1) * (Nat.lor 1 n : ℤ)

end

end A266223.P2123990905548900758

namespace A266223

/-- `(round((n-1)/2)+1)*or(1, n)` -/
def P2123990905548900758.Spec : Prop :=
  ∀ n, P2123990905548900758.a n = A266223 n

end A266223

/-! ## A266223.P10738086952869176176

`C(char[2*(n+1)]+1+n, 2)`
-/

namespace A266223.P10738086952869176176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((if ∃ j, f1 j = n then 1 else 0) + 1 + n) 2

end

end A266223.P10738086952869176176

namespace A266223

/-- `C(char[2*(n+1)]+1+n, 2)` -/
def P10738086952869176176.Spec : Prop :=
  ∀ n, (P10738086952869176176.a n : ℤ) = A266223 n

end A266223

/-! ## A266223.P9347534847174104839

`or(1, n²)-a(n-1)+n` with `a(0)=0, a(1)=1`
-/

namespace A266223.P9347534847174104839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (Nat.lor 1 (n ^ 2) : ℤ) - a (n - 1) + (n : ℤ)

end

end A266223.P9347534847174104839

namespace A266223

/-- `or(1, n²)-a(n-1)+n` -/
def P9347534847174104839.Spec : Prop :=
  ∀ n, P9347534847174104839.a n = A266223 n

end A266223

/-! ## A266223.P11033042485603123112

`∑[xor(a(n-1)+1, 2*n)]` with `a(0)=0, a(1)=1, a(2)=5`
-/

namespace A266223.P11033042485603123112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 5] fun n f1 =>
  Nat.xor (f1 (n - 1) + 1) (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266223.P11033042485603123112

namespace A266223

/-- `∑[xor(a(n-1)+1, 2*n)]` -/
def P11033042485603123112.Spec : Prop :=
  ∀ n, (P11033042485603123112.a n : ℤ) = A266223 n

end A266223

/-! ## A266223.P1096208220162895797

`∑[n+1]-(n+1)*(n%2)^n`
-/

namespace A266223.P1096208220162895797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (((n + 1) * (n % 2) ^ n : ℕ) : ℤ)

end

end A266223.P1096208220162895797

namespace A266223

/-- `∑[n+1]-(n+1)*(n%2)^n` -/
def P1096208220162895797.Spec : Prop :=
  ∀ n, P1096208220162895797.a n = A266223 n

end A266223

/-! ## A266223.P7667817079820747599

`∑[(2*n+1)*a(and(1, n+1))]` with `a(0)=0, a(1)=1`
-/

namespace A266223.P7667817079820747599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  (2 * n + 1) * f1 (Nat.land 1 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266223.P7667817079820747599

namespace A266223

/-- `∑[(2*n+1)*a(and(1, n+1))]` -/
def P7667817079820747599.Spec : Prop :=
  ∀ n, (P7667817079820747599.a n : ℤ) = A266223 n

end A266223

/-! ## A266223.P3783054827192571003

`∑[n+1]-C(n+1, gcd(2*n, n²))`
-/

namespace A266223.P3783054827192571003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.choose (n + 1) (Nat.gcd (2 * n) (n ^ 2)) : ℤ)

end

end A266223.P3783054827192571003

namespace A266223

/-- `∑[n+1]-C(n+1, gcd(2*n, n²))` -/
def P3783054827192571003.Spec : Prop :=
  ∀ n, P3783054827192571003.a n = A266223 n

end A266223

/-! ## A266223.P6053262698547377547

`∑[n+1]-floor((n+1)^(-1)^(n+1))`
-/

namespace A266223.P6053262698547377547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ⌊(n + 1 : ℚ) ^ ((-1) ^ (n + 1) : ℤ)⌋

end

end A266223.P6053262698547377547

namespace A266223

/-- `∑[n+1]-floor((n+1)^(-1)^(n+1))` -/
def P6053262698547377547.Spec : Prop :=
  ∀ n, P6053262698547377547.a n = A266223 n

end A266223

/-! ## A266223.P3889829110412095615

`a(n-1)+(2*n+1)*and(1, n+1)` with `a(0)=0, a(1)=1`
-/

namespace A266223.P3889829110412095615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (2 * n + 1) * Nat.land 1 (n + 1)

end

end A266223.P3889829110412095615

namespace A266223

/-- `a(n-1)+(2*n+1)*and(1, n+1)` -/
def P3889829110412095615.Spec : Prop :=
  ∀ n, (P3889829110412095615.a n : ℤ) = A266223 n

end A266223

/-! ## A266223.P16269973721586743452

`∑[A266222(n)]`
-/

namespace A266223.P16269973721586743452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266223.P16269973721586743452

namespace A266223

/-- `∑[A266222(n)]` -/
def P16269973721586743452.Spec : Prop :=
  ∀ n, P16269973721586743452.a n = A266223 n

end A266223

/-! ## A266223.P15613488868822137408

`A000217(char[2*(n+1)]+n)`
-/

namespace A266223.P15613488868822137408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A266223.P15613488868822137408

namespace A266223

/-- `A000217(char[2*(n+1)]+n)` -/
def P15613488868822137408.Spec : Prop :=
  ∀ n, P15613488868822137408.a n = A266223 n

end A266223

/-! ## A266223.P1552714995526398692

`A002593(n)%A317298(n)`
-/

namespace A266223.P1552714995526398692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002593 n) (A317298 n)

end

end A266223.P1552714995526398692

namespace A266223

/-- `A002593(n)%A317298(n)` -/
def P1552714995526398692.Spec : Prop :=
  ∀ n, P1552714995526398692.a n = A266223 n

end A266223

/-! ## A266223.P3065758315615306349

`A282614(n)%A081346(n)`
-/

namespace A266223.P3065758315615306349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A282614 n) (A081346 n)

end

end A266223.P3065758315615306349

namespace A266223

/-- `A282614(n)%A081346(n)` -/
def P3065758315615306349.Spec : Prop :=
  ∀ n, P3065758315615306349.a n = A266223 n

end A266223

/-!
# A266224: Least x such that prime(n)*x+x+1 is a prime, or -1 if no such x exists.

The programs for A266224, there is no canonical definition to state claims against.
-/

/-! ## A266224.P10065863883275328351

`A034693(p?[abs(xor(n, -2))]+1)`
-/

namespace A266224.P10065863883275328351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034693 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1).toNat

end

end A266224.P10065863883275328351

/-! ## A266224.P8418495809299640804

`A072341(Δ[A007504(n)])`
-/

namespace A266224.P8418495809299640804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072341 (f1 (n + 1) - f1 n).toNat

end

end A266224.P8418495809299640804

/-! ## A266224.P7157365111886910671

`A072341(p?[comp[n²]])`
-/

namespace A266224.P7157365111886910671
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072341 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A266224.P7157365111886910671

/-! ## A266224.P1303643361265862135

`A200996(A028815(n+1))`
-/

namespace A266224.P1303643361265862135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200996 (A028815 (n + 1)).toNat

end

end A266224.P1303643361265862135

/-! ## A266224.P17503332303248491637

`A112229(A072055(n+1))`
-/

namespace A266224.P17503332303248491637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112229 (A072055 (n + 1)).toNat

end

end A266224.P17503332303248491637

/-!
# A266225: Least x>1 such that prime(n)*x+x-1 is a prime, or -1 if no such x exists.

The programs for A266225, there is no canonical definition to state claims against.
-/

/-! ## A266225.P6609471227733922998

`ceil(A088732(A000040(n+1))/A000040(n+2))`
-/

namespace A266225.P6609471227733922998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A088732 (A000040 (n + 1)).toNat : ℚ) / (A000040 (n + 2) : ℚ)⌉

end

end A266225.P6609471227733922998

/-! ## A266225.P14810764625520477575

`round(A088732(A000040(n+1))/A008864(n+1))`
-/

namespace A266225.P14810764625520477575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A088732 (A000040 (n + 1)).toNat : ℚ) / (A008864 (n + 1) : ℚ))

end

end A266225.P14810764625520477575

/-! ## A266225.P12463511022963739867

`A008864(A069807(n+1))/A008864(n+1)`
-/

namespace A266225.P12463511022963739867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008864 (A069807 (n + 1)).toNat : ℚ) / (A008864 (n + 1) : ℚ)

end

end A266225.P12463511022963739867

/-! ## A266225.P13783445599106658073

`floor(A000040(A069807(n+1))/A000040(n+1))`
-/

namespace A266225.P13783445599106658073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000040 (A069807 (n + 1)).toNat : ℚ) / (A000040 (n + 1) : ℚ)⌋

end

end A266225.P13783445599106658073

/-! ## A266225.P10143376295711807501

`A088732(p?[A142150(n)])%A000040(n+1)+1`
-/

namespace A266225.P10143376295711807501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088732 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat) (A000040 (n + 1)) + 1

end

end A266225.P10143376295711807501

/-! ## A266225.P12687104882589930151

`A088732(A000040(n+1))%A027748(A308495(n+1))+1`
-/

namespace A266225.P12687104882589930151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A088732 (A000040 (n + 1)).toNat) (A027748 (A308495 (n + 1)).toNat) + 1

end

end A266225.P12687104882589930151

/-!
# A266226: a(n) = floor(Sum_{d|n} 1 / tau(d)).

The programs for A266226, the canonical program `A266226.P14811578665792542531` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266226 has offset 1).

The definition of A266226 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(∑{d}[n+1, 1/A000005(#)])` (program `A266226.P14811578665792542531`, by `A266226.P14811578665792542531.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A266226.P14811578665792542531

`floor(∑{d}[n+1, 1/A000005(#)])`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A266226

/-- `floor(∑{d}[n+1, 1/A000005(#)])` -/
def P14811578665792542531.Spec : Prop :=
  ∀ n, P14811578665792542531.a n = A266226 (n + 1)

theorem P14811578665792542531.correct : P14811578665792542531.Spec := by
  intro n
  simp only [A266226, Nat.add_sub_cancel]

end A266226

/-! ## A266226.P13876817309741798291

`floor(A265390(n+1)/A253139(n+1))`
-/

namespace A266226.P13876817309741798291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A265390 (n + 1) : ℚ) / (A253139 (n + 1) : ℚ)⌋

end

end A266226.P13876817309741798291

namespace A266226

/-- `floor(A265390(n+1)/A253139(n+1))` -/
def P13876817309741798291.Spec : Prop :=
  ∀ n, P13876817309741798291.a n = A266226 (n + 1)

end A266226

/-! ## A266226.P17284706112459573669

`floor(A265391(n+1)/A265392(n+1))`
-/

namespace A266226.P17284706112459573669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A265391 (n + 1) : ℚ) / (A265392 (n + 1) : ℚ)⌋

end

end A266226.P17284706112459573669

namespace A266226

/-- `floor(A265391(n+1)/A265392(n+1))` -/
def P17284706112459573669.Spec : Prop :=
  ∀ n, P17284706112459573669.a n = A266226 (n + 1)

end A266226

/-! ## A266226.P15188754172933342807

`A088461(round(sqrt(A000005((n+1)²)))+1)`
-/

namespace A266226.P15188754172933342807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088461 (SequenceMachineLib.roundAway (Real.sqrt (A000005 ((n + 1) ^ 2) : ℝ)) + 1).toNat

end

end A266226.P15188754172933342807

namespace A266226

/-- `A088461(round(sqrt(A000005((n+1)²)))+1)` -/
def P15188754172933342807.Spec : Prop :=
  ∀ n, P15188754172933342807.a n = A266226 (n + 1)

end A266226

/-! ## A266226.P6860409202119072036

`A048766(A006218(A038548((n+1)²)))`
-/

namespace A266226.P6860409202119072036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A006218 (A038548 ((n + 1) ^ 2)).toNat).toNat

end

end A266226.P6860409202119072036

namespace A266226

/-- `A048766(A006218(A038548((n+1)²)))` -/
def P6860409202119072036.Spec : Prop :=
  ∀ n, P6860409202119072036.a n = A266226 (n + 1)

end A266226

/-! ## A266226.P17478986898476285659

`A122651(A122651(A032741((n+1)²)))`
-/

namespace A266226.P17478986898476285659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122651 (A122651 (A032741 ((n + 1) ^ 2)).toNat).toNat

end

end A266226.P17478986898476285659

namespace A266226

/-- `A122651(A122651(A032741((n+1)²)))` -/
def P17478986898476285659.Spec : Prop :=
  ∀ n, P17478986898476285659.a n = A266226 (n + 1)

end A266226

/-! ## A266226.P5285703154672789289

`A002265(∏{e}[n+1, #+1]%A267983(n+1))+1`
-/

namespace A266226.P5285703154672789289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (Int.tmod ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ) (A267983 (n + 1))).toNat + 1

end

end A266226.P5285703154672789289

namespace A266226

/-- `A002265(∏{e}[n+1, #+1]%A267983(n+1))+1` -/
def P5285703154672789289.Spec : Prop :=
  ∀ n, P5285703154672789289.a n = A266226 (n + 1)

end A266226

/-!
# A266227: a(n) = floor(Sum_{d|n} 1/sigma(d)).

The programs for A266227, the canonical program `A266227.P13814129457012190154` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266227 has offset 1).

The definition of A266227 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(∑{d}[n+1, 1/A000203(#)])` (program `A266227.P13814129457012190154`, by `A266227.P13814129457012190154.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A266227.P13814129457012190154

`floor(∑{d}[n+1, 1/A000203(#)])`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A266227

/-- `floor(∑{d}[n+1, 1/A000203(#)])` -/
def P13814129457012190154.Spec : Prop :=
  ∀ n, P13814129457012190154.a n = A266227 (n + 1)

theorem P13814129457012190154.correct : P13814129457012190154.Spec := by
  intro n
  simp only [A266227, Nat.add_sub_cancel]

end A266227

/-! ## A266227.P15526746454573809013

`floor(A265708(n+1)/A069934(n+1))`
-/

namespace A266227.P15526746454573809013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A265708 (n + 1) : ℚ) / (A069934 (n + 1) : ℚ)⌋

end

end A266227.P15526746454573809013

namespace A266227

/-- `floor(A265708(n+1)/A069934(n+1))` -/
def P15526746454573809013.Spec : Prop :=
  ∀ n, P15526746454573809013.a n = A266227 (n + 1)

end A266227

/-! ## A266227.P829473344799179676

`floor(A265709(n+1)/A265710(n+1))`
-/

namespace A266227.P829473344799179676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A265709 (n + 1) : ℚ) / (A265710 (n + 1) : ℚ)⌋

end

end A266227.P829473344799179676

namespace A266227

/-- `floor(A265709(n+1)/A265710(n+1))` -/
def P829473344799179676.Spec : Prop :=
  ∀ n, P829473344799179676.a n = A266227 (n + 1)

end A266227

/-! ## A266227.P8064928909914991946

`char[A265712(n+1)-1]+1`
-/

namespace A266227.P8064928909914991946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265712 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1

end

end A266227.P8064928909914991946

namespace A266227

/-- `char[A265712(n+1)-1]+1` -/
def P8064928909914991946.Spec : Prop :=
  ∀ n, (P8064928909914991946.a n : ℤ) = A266227 (n + 1)

end A266227

/-! ## A266227.P16761391729498722170

`2-char[A265711(n+1)-1]`
-/

namespace A266227.P16761391729498722170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265711 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A266227.P16761391729498722170

namespace A266227

/-- `2-char[A265711(n+1)-1]` -/
def P16761391729498722170.Spec : Prop :=
  ∀ n, P16761391729498722170.a n = A266227 (n + 1)

end A266227

/-! ## A266227.P7523329144632062663

`A351014((∑{d}[n+1, val(#², n+1+#)]+1)%A136804(n+1))`
-/

namespace A266227.P7523329144632062663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351014 (Int.tmod ((∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.valuation (d ^ 2) (n + 1 + d) + 1 : ℕ) : ℤ) (A136804 (n + 1))).toNat

end

end A266227.P7523329144632062663

namespace A266227

/-- `A351014((∑{d}[n+1, val(#², n+1+#)]+1)%A136804(n+1))` -/
def P7523329144632062663.Spec : Prop :=
  ∀ n, P7523329144632062663.a n = A266227 (n + 1)

end A266227

/-! ## A266227.P18053486986850897453

`round(A226898(A064988(n+1)%A305885(n+1))/ϕ)`
-/

namespace A266227.P18053486986850897453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A226898 (Int.tmod (A064988 (n + 1)) (A305885 (n + 1))).toNat : ℝ) / Real.goldenRatio)

end

end A266227.P18053486986850897453

namespace A266227

/-- `round(A226898(A064988(n+1)%A305885(n+1))/ϕ)` -/
def P18053486986850897453.Spec : Prop :=
  ∀ n, P18053486986850897453.a n = A266227 (n + 1)

end A266227

/-! ## A266227.P13587088528614079004

`A305254(or(1, A074971(n+1)))`
-/

namespace A266227.P13587088528614079004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305254 (Int.lor 1 (A074971 (n + 1))).toNat

end

end A266227.P13587088528614079004

namespace A266227

/-- `A305254(or(1, A074971(n+1)))` -/
def P13587088528614079004.Spec : Prop :=
  ∀ n, P13587088528614079004.a n = A266227 (n + 1)

end A266227

/-! ## A266227.P4579526580768178104

`A334369(C(A334362(n+1), 12))`
-/

namespace A266227.P4579526580768178104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334369 (Nat.choose (A334362 (n + 1)).toNat 12)

end

end A266227.P4579526580768178104

namespace A266227

/-- `A334369(C(A334362(n+1), 12))` -/
def P4579526580768178104.Spec : Prop :=
  ∀ n, P4579526580768178104.a n = A266227 (n + 1)

end A266227

/-! ## A266227.P3508917164151404590

`gcd(A096765(A294786(n+1)), A135513(n+4))`
-/

namespace A266227.P3508917164151404590
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A096765 (A294786 (n + 1)).toNat) (A135513 (n + 4))

end

end A266227.P3508917164151404590

namespace A266227

/-- `gcd(A096765(A294786(n+1)), A135513(n+4))` -/
def P3508917164151404590.Spec : Prop :=
  ∀ n, (P3508917164151404590.a n : ℤ) = A266227 (n + 1)

end A266227

/-!
# A266228: Numbers n such that Sum_{d|n} 1/sigma(d) > Sum_{d|m} 1/sigma(d) for all m < n.

The programs for A266228, there is no canonical definition to state claims against.
-/

/-! ## A266228.P13676943623897169695

`∩[A097212(n+1), A178860(n+1)]`
-/

namespace A266228.P13676943623897169695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178860 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266228.P13676943623897169695

/-! ## A266228.P9393841983663323819

`A097212(lt[A293635(4*n+11), A258774(4*n+2)])`
-/

namespace A266228.P9393841983663323819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293635 (4 * n + 11)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258774 (4 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097212 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A266228.P9393841983663323819

/-! ## A266228.P310824335792327258

`∩[A097212(n+1), A178858(n+1)]`
-/

namespace A266228.P310824335792327258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178858 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266228.P310824335792327258

/-! ## A266228.P2645365627989431271

`∩[A097212(n+1), A245028(n+1)]`
-/

namespace A266228.P2645365627989431271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097212 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245028 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266228.P2645365627989431271

/-! ## A266228.P11094181222701957613

`∪[A002182(n+1), A325238(A001248(n+1))]`
-/

namespace A266228.P11094181222701957613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002182 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325238 (A001248 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A266228.P11094181222701957613

/-!
# A266229: a(n) = Sum_{j=0..12} (-n)^j.

The programs for A266229, the canonical program `A266229.P17164058378278186950` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266229 has offset 0).

The definition of A266229 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[12, (-n)^#]` (program `A266229.P17164058378278186950`, by `A266229.P17164058378278186950.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A266229.P17164058378278186950

`∑{#}[12, (-n)^#]`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266229

/-- `∑{#}[12, (-n)^#]` -/
def P17164058378278186950.Spec : Prop :=
  ∀ n, P17164058378278186950.a n = A266229 n

theorem P17164058378278186950.correct : P17164058378278186950.Spec := by
  intro n
  simp only [A266229]

end A266229

/-! ## A266229.P7022598475181161302

`(n^13+1)/(n+1)`
-/

namespace A266229.P7022598475181161302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 13 + 1 : ℚ) / (n + 1 : ℚ)

end

end A266229.P7022598475181161302

namespace A266229

/-- `(n^13+1)/(n+1)` -/
def P7022598475181161302.Spec : Prop :=
  ∀ n, P7022598475181161302.a n = (A266229 n : ℚ)

end A266229

/-! ## A266229.P8195662709686346590

`1-n*A024010(n)/(n+1)`
-/

namespace A266229.P8195662709686346590
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (n : ℚ) * ((A024010 n : ℚ) / (n + 1 : ℚ))

end

end A266229.P8195662709686346590

namespace A266229

/-- `1-n*A024010(n)/(n+1)` -/
def P8195662709686346590.Spec : Prop :=
  ∀ n, P8195662709686346590.a n = (A266229 n : ℚ)

end A266229

/-! ## A266229.P8260044131044103557

`A008456(n)+A024010(n)/(n+1)`
-/

namespace A266229.P8260044131044103557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008456 n : ℚ) + (A024010 n : ℚ) / (n + 1 : ℚ)

end

end A266229.P8260044131044103557

namespace A266229

/-- `A008456(n)+A024010(n)/(n+1)` -/
def P8260044131044103557.Spec : Prop :=
  ∀ n, P8260044131044103557.a n = (A266229 n : ℚ)

end A266229

/-! ## A266229.P14711780449339868904

`A002061(n)+A059839(n)*A085537(n)`
-/

namespace A266229.P14711780449339868904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 n + A059839 n * A085537 n

end

end A266229.P14711780449339868904

namespace A266229

/-- `A002061(n)+A059839(n)*A085537(n)` -/
def P14711780449339868904.Spec : Prop :=
  ∀ n, P14711780449339868904.a n = A266229 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14711780449339868904.correct : P14711780449339868904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266229] [A266229.P14711780449339868904.a, A266229.P17164058378278186950.f1, A266229.P17164058378278186950.a] [A002061, A002061.P13016590216674735232.a, A059839, A059839.P16029782246819662926.a, A085537, A085537.P16655703013365461026.a]

end A266229

/-! ## A266229.P1879340982941136984

`A062160(eq[14, A004736(n+1)])`
-/

namespace A266229.P1879340982941136984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062160 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A266229.P1879340982941136984

namespace A266229

/-- `A062160(eq[14, A004736(n+1)])` -/
def P1879340982941136984.Spec : Prop :=
  ∀ n, P1879340982941136984.a n = A266229 n

end A266229

/-!
# A266232: Binomial transform of the number of partitions into distinct parts (A000009).

The programs for A266232, there is no canonical definition to state claims against.
-/

/-! ## A266232.P5416592027003270010

`∑[A129519(n)]`
-/

namespace A266232.P5416592027003270010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266232.P5416592027003270010

/-! ## A266232.P2208844471450046283

`A129519(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A266232.P2208844471450046283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A129519 n + a (A023443 n).toNat

end

end A266232.P2208844471450046283

/-! ## A266232.P8700233130443461556

`A129519(n)+a(A028310(n)-1)` with `a(0)=1`
-/

namespace A266232.P8700233130443461556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A129519 n + a (A028310 n - 1).toNat

end

end A266232.P8700233130443461556

/-! ## A266232.P16779790906322200433

`a(n-1)+lcm(A033999(n), A129519(n))` with `a(0)=1`
-/

namespace A266232.P16779790906322200433
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.lcm (A033999 n) (A129519 n)

end

end A266232.P16779790906322200433

/-! ## A266232.P2841878878720532878

`∑{#}[n, C(n, #)*A000009(#)]`
-/

namespace A266232.P2841878878720532878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A000009 k

end

end A266232.P2841878878720532878

/-! ## A266232.P17992771098508117171

`∑{#}[n+1, C(n+1, #)*A096765(#)]`
-/

namespace A266232.P17992771098508117171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A096765 k

end

end A266232.P17992771098508117171

/-!
# A266233: Primes representable as f(f(f(...f(p)...))) where p is a prime and f(x) = x*2 + 1.

The programs for A266233, there is no canonical definition to state claims against.
-/

/-! ## A266233.P6614937122269953896

`p?[Δ[A080036(A335048(n+1))]]`
-/

namespace A266233.P6614937122269953896
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080036 (A335048 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A266233.P6614937122269953896

/-! ## A266233.P9058010345871670159

`p?[lt[A352513(n+1), A352514(n)]]`
-/

namespace A266233.P9058010345871670159
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352513 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352514 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A266233.P9058010345871670159

/-! ## A266233.P12760647113722633179

`∩[A080114(n+1), A309290(n+1)]`
-/

namespace A266233.P12760647113722633179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309290 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266233.P12760647113722633179

/-! ## A266233.P1266475658513764002

`∩[A080114(n+1), A329996(n+1)]`
-/

namespace A266233.P1266475658513764002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329996 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266233.P1266475658513764002

/-! ## A266233.P11593781842013706068

`A006530((n+1)*(10^(n+1))^(2/(n+1))*A095102(n+1))`
-/

namespace A266233.P11593781842013706068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (SequenceMachineLib.roundAway ((n + 1 : ℝ) * (10 ^ (n + 1) : ℝ) ^ (2 / (n + 1 : ℚ) : ℝ) * (A095102 (n + 1) : ℝ))).toNat

end

end A266233.P11593781842013706068

/-!
# A266234: Primes representable as f(f(f(...f(p)...))) where p is a prime and f(x) = x*2 - 1.

The programs for A266234, there is no canonical definition to state claims against.
-/

/-! ## A266234.P12906477913314033727

`record[A076565(A000010(2*(n+1)))]`
-/

namespace A266234.P12906477913314033727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076565 (A000010 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266234.P12906477913314033727

/-! ## A266234.P15432443373502310520

`record[A006530(A039649(4*(n+1)))]`
-/

namespace A266234.P15432443373502310520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A039649 (4 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266234.P15432443373502310520

/-! ## A266234.P5369251445839887850

`record[A006530(A333787(2*(n+1))+1)]`
-/

namespace A266234.P5369251445839887850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A333787 (2 * (n + 1)) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266234.P5369251445839887850

/-! ## A266234.P3088107838924576207

`record[A006530(A000010(4*(n+1))+1)]`
-/

namespace A266234.P3088107838924576207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000010 (4 * (n + 1)) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266234.P3088107838924576207

/-! ## A266234.P6613551501928321969

`record[A014963(A000010(4*(n+1))+1)]`
-/

namespace A266234.P6613551501928321969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A000010 (4 * (n + 1)) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266234.P6613551501928321969

/-! ## A266234.P8130471164281147388

`record[A020639(A000010(4*(n+1))+1)]`
-/

namespace A266234.P8130471164281147388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A000010 (4 * (n + 1)) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266234.P8130471164281147388

/-! ## A266234.P7245582801131446654

`record[A108077(2*A000010(2*(n+1)))]`
-/

namespace A266234.P7245582801131446654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108077 (2 * A000010 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266234.P7245582801131446654

/-! ## A266234.P4325359981430952774

`record[A110560(2*A000010(2*(n+1)))]`
-/

namespace A266234.P4325359981430952774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110560 (2 * A000010 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266234.P4325359981430952774

/-! ## A266234.P4625803583819255181

`record[A166333(2*A000010(2*(n+1)))]`
-/

namespace A266234.P4625803583819255181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166333 (2 * A000010 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266234.P4625803583819255181

/-! ## A266234.P7494933900468844772

`record[A020639(2*(A039649(or(1, n)+1)-2)+3)]`
-/

namespace A266234.P7494933900468844772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (2 * (A039649 (Nat.lor 1 n + 1) - 2) + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266234.P7494933900468844772

/-!
# A266235: Primes representable as f(f(f(...f(p)...))) where p is a prime and f(x) = x^2 + 1.

The programs for A266235, there is no canonical definition to state claims against.
-/

/-! ## A266235.P12879741803924671700

`record[A089120(A323728(n+1))]`
-/

namespace A266235.P12879741803924671700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089120 (A323728 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266235.P12879741803924671700

/-! ## A266235.P14732022417625726632

`record[A089120(A000961(n+1)²+1)]`
-/

namespace A266235.P14732022417625726632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089120 (A000961 (n + 1) ^ 2 + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266235.P14732022417625726632

/-!
# A266237: Number of magic squares of order n composed of the numbers from 1 to n^2, counted up to rotations, reflections, and M-transformations.

The programs for A266237, there is no canonical definition to state claims against.
-/

/-! ## A266237.P4002320726242342645

`A006052(n+1)/A002866(floor((n+1)/2))`
-/

namespace A266237.P4002320726242342645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006052 (n + 1) : ℚ) / (A002866 ⌊(n + 1 : ℚ) / 2⌋.toNat : ℚ)

end

end A266237.P4002320726242342645

/-!
# A266238: a(n+1) = 2^(2*n - 1) + (-1)^n * a(n), a(1) = 1.

The programs for A266238, the canonical program `A266238.P1697907969049915084` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266238 has offset 1).

The definition of A266238 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266238.P7006302496457891040

`ogf((1+x-6x^2+8x^3)/(1-15x^2-16x^4))`
-/

namespace A266238.P7006302496457891040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -6, 8] [1, 0, -15, 0, -16] n

end

end A266238.P7006302496457891040

namespace A266238

/-- `ogf((1+x-6x^2+8x^3)/(1-15x^2-16x^4))` -/
def P7006302496457891040.Spec : Prop :=
  ∀ n, P7006302496457891040.a n = A266238 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7006302496457891040.correct : P7006302496457891040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266238, Nat.add_sub_cancel, A266238.P7006302496457891040.a, A266238.P1697907969049915084.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266238

/-! ## A266238.P1697907969049915084

`15*a(n-2)+16*a(n-4)` with `a(0)=1, a(1)=1, a(2)=9, a(3)=23`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266238

/-- `15*a(n-2)+16*a(n-4)` -/
def P1697907969049915084.Spec : Prop :=
  ∀ n, (P1697907969049915084.a n : ℤ) = A266238 (n + 1)

theorem P1697907969049915084.correct : P1697907969049915084.Spec := by
  intro n
  simp only [A266238, Nat.add_sub_cancel]

end A266238

/-! ## A266238.P8191879550267253583

`abs(a(n-1)+(-4)^n/2)` with `a(0)=1`
-/

namespace A266238.P8191879550267253583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  |a (n - 1) + ((-4) ^ n : ℚ) / 2|

end

end A266238.P8191879550267253583

namespace A266238

/-- `abs(a(n-1)+(-4)^n/2)` -/
def P8191879550267253583.Spec : Prop :=
  ∀ n, P8191879550267253583.a n = (A266238 (n + 1) : ℚ)

end A266238

/-! ## A266238.P7249392895670726332

`abs(or(a(n-1), A009117(n)))` with `a(0)=1`
-/

namespace A266238.P7249392895670726332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |Int.lor (a (n - 1)) (A009117 n)|

end

end A266238.P7249392895670726332

namespace A266238

/-- `abs(or(a(n-1), A009117(n)))` -/
def P7249392895670726332.Spec : Prop :=
  ∀ n, P7249392895670726332.a n = A266238 (n + 1)

end A266238

/-! ## A266238.P13322441209780446402

`abs(∑[A174882(A053438(n))])`
-/

namespace A266238.P13322441209780446402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174882 (A053438 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A266238.P13322441209780446402

namespace A266238

/-- `abs(∑[A174882(A053438(n))])` -/
def P13322441209780446402.Spec : Prop :=
  ∀ n, P13322441209780446402.a n = A266238 (n + 1)

end A266238

/-! ## A266238.P1846825512024071759

`abs(∑[A011782(n)*A120617(n)])`
-/

namespace A266238.P1846825512024071759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A120617 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A266238.P1846825512024071759

namespace A266238

/-- `abs(∑[A011782(n)*A120617(n)])` -/
def P1846825512024071759.Spec : Prop :=
  ∀ n, P1846825512024071759.a n = A266238 (n + 1)

end A266238

/-!
# A266239: a(n) is the smallest k such that the following are four primes: prime(n)*k-1, prime(n)*k+1, prime(n)*k^2-1, prime(n)*k^2+1. Or -1 if no such k exists.

The programs for A266239, there is no canonical definition to state claims against.
-/

/-! ## A266239.P10154172932572543333

`A131005(A106711(∏[∏{e}[n+1, #+1]]))`
-/

namespace A266239.P10154172932572543333
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131005 (A106711 (∏ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A266239.P10154172932572543333

/-!
# A266240: Triangle read by rows: T(n,g) is the number of rooted 2n-face triangulations in an orientable surface of genus g.

The programs for A266240, there is no canonical definition to state claims against.
-/

/-! ## A266240.P17523019179247979367

`A000747(n)-A366039(A366047(n+1))`
-/

namespace A266240.P17523019179247979367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000747 n - A366039 (A366047 (n + 1)).toNat

end

end A266240.P17523019179247979367

/-! ## A266240.P18012930238669656162

`A051801(lcm(A054367(n), A086482(n+1)))`
-/

namespace A266240.P18012930238669656162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051801 (Int.lcm (A054367 n) (A086482 (n + 1)))

end

end A266240.P18012930238669656162

/-!
# A266242: Numbers n such that the initial digit of the fractional part of n*Pi is 0.

The programs for A266242, the canonical program `A266242.P14036727876500094086` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266242 has offset 1).

The definition of A266242 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 972 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266242.P14036727876500094086

`eq[exp(floor(3*π*n)%3), A327298(n+4)]`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A266242

/-- `eq[exp(floor(3*π*n)%3), A327298(n+4)]` -/
def P14036727876500094086.Spec : Prop :=
  ∀ n, (P14036727876500094086.a n : ℤ) = A266242 (n + 1)

theorem P14036727876500094086.correct : P14036727876500094086.Spec := by
  intro n
  simp only [A266242, Nat.add_sub_cancel]

end A266242

/-!
# A266244: Binary representation of the n-th iteration of the "Rule 9" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266244, there is no canonical definition to state claims against.
-/

/-! ## A266244.P16979906836626741370

`A007088(A266245(n))`
-/

namespace A266244.P16979906836626741370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A266245 n).toNat

end

end A266244.P16979906836626741370

/-! ## A266244.P8513310597446549008

`A185544(2*A266245(n))`
-/

namespace A266244.P8513310597446549008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A266245 n).toNat

end

end A266244.P8513310597446549008

/-!
# A266245: Decimal representation of the n-th iteration of the "Rule 9" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266245, there is no canonical definition to state claims against.
-/

/-! ## A266245.P11767981617841202254

`A267255(n)-and(A267255(n+1), A267255(n))`
-/

namespace A266245.P11767981617841202254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267255 n - Int.land (A267255 (n + 1)) (A267255 n)

end

end A266245.P11767981617841202254

/-!
# A266246: Middle column of the "Rule 9" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266246, the canonical program `A266246.P3934076284950012732` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266246 has offset 0).

The definition of A266246 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266246.P3934076284950012732

`Δ[round((n-5)/2)]`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266246

/-- `Δ[round((n-5)/2)]` -/
def P3934076284950012732.Spec : Prop :=
  ∀ n, P3934076284950012732.a n = A266246 n

theorem P3934076284950012732.correct : P3934076284950012732.Spec := by
  intro n
  simp only [A266246]

end A266246

/-!
# A266247: Binary representation of the middle column of the "Rule 9" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266247, the canonical program `A266247.P3491110410640346955` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266247 has offset 0).

The definition of A266247 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266247.P3491110410640346955

`ogf((1+x^5-x^6)/(1-10x-x^2+10x^3))`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266247

/-- `ogf((1+x^5-x^6)/(1-10x-x^2+10x^3))` -/
def P3491110410640346955.Spec : Prop :=
  ∀ n, P3491110410640346955.a n = A266247 n

theorem P3491110410640346955.correct : P3491110410640346955.Spec := by
  intro n
  simp only [A266247]

end A266247

/-! ## A266247.P9589200688830506341

`A266246(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A266247.P9589200688830506341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A266246 n + 10 * a (n - 1)

end

end A266247.P9589200688830506341

namespace A266247

/-- `A266246(n)+10*a(n-1)` -/
def P9589200688830506341.Spec : Prop :=
  ∀ n, P9589200688830506341.a n = A266247 n

end A266247

/-! ## A266247.P9492202836706852780

`A007088(A266248(n))`
-/

namespace A266247.P9492202836706852780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A266248 n).toNat

end

end A266247.P9492202836706852780

namespace A266247

/-- `A007088(A266248(n))` -/
def P9492202836706852780.Spec : Prop :=
  ∀ n, P9492202836706852780.a n = A266247 n

end A266247

/-! ## A266247.P16598086207753157673

`A256078(A267515(n+1))`
-/

namespace A266247.P16598086207753157673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256078 (A267515 (n + 1)).toNat

end

end A266247.P16598086207753157673

namespace A266247

/-- `A256078(A267515(n+1))` -/
def P16598086207753157673.Spec : Prop :=
  ∀ n, P16598086207753157673.a n = A266247 n

end A266247

/-!
# A266248: Decimal representation of the middle column of the "Rule 9" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266248, the canonical program `A266248.P17371326239596623866` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266248 has offset 0).

The definition of A266248 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266248.P785317942805616452

`ogf((1+x^5-x^6)/(1-2x-x^2+2x^3))`
-/

namespace A266248.P785317942805616452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, 0, 1, -1] [1, -2, -1, 2] n

end

end A266248.P785317942805616452

namespace A266248

/-- `ogf((1+x^5-x^6)/(1-2x-x^2+2x^3))` -/
def P785317942805616452.Spec : Prop :=
  ∀ n, P785317942805616452.a n = A266248 n

/-- Found by the tactic `generating_function`. -/
theorem P785317942805616452.correct : P785317942805616452.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266248, Nat.add_sub_cancel, A266248.P785317942805616452.a, A266248.P17371326239596623866.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266248

/-! ## A266248.P17371326239596623866

`2*a(n-1)+a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=10, a(4)=21, a(5)=43, a(6)=86`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266248

/-- `2*a(n-1)+a(n-2)-2*a(n-3)` -/
def P17371326239596623866.Spec : Prop :=
  ∀ n, P17371326239596623866.a n = A266248 n

theorem P17371326239596623866.correct : P17371326239596623866.Spec := by
  intro n
  simp only [A266248]

end A266248

/-! ## A266248.P6319260793851227361

`floor(65*2^n/48)`
-/

namespace A266248.P6319260793851227361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(65 * 2 ^ n : ℚ) / 48⌋

end

end A266248.P6319260793851227361

namespace A266248

/-- `floor(65*2^n/48)` -/
def P6319260793851227361.Spec : Prop :=
  ∀ n, P6319260793851227361.a n = A266248 n

end A266248

/-! ## A266248.P1913815781778265197

`a(n-1)+A266246(n)+a(n-1)` with `a(0)=1`
-/

namespace A266248.P1913815781778265197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A266246 n + a (n - 1))

end

end A266248.P1913815781778265197

namespace A266248

/-- `a(n-1)+A266246(n)+a(n-1)` -/
def P1913815781778265197.Spec : Prop :=
  ∀ n, P1913815781778265197.a n = A266248 n

end A266248

/-! ## A266248.P1472305965824399200

`2*a(n-1)-(A000038(n)-A266246(n))` with `a(0)=1`
-/

namespace A266248.P1472305965824399200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - (A000038 n - A266246 n)

end

end A266248.P1472305965824399200

namespace A266248

/-- `2*a(n-1)-(A000038(n)-A266246(n))` -/
def P1472305965824399200.Spec : Prop :=
  ∀ n, P1472305965824399200.a n = A266248 n

end A266248

/-! ## A266248.P8656367313896082056

`A266721(n)-A166444(A289207(n))`
-/

namespace A266248.P8656367313896082056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266721 n - A166444 (A289207 n).toNat

end

end A266248.P8656367313896082056

namespace A266248

/-- `A266721(n)-A166444(A289207(n))` -/
def P8656367313896082056.Spec : Prop :=
  ∀ n, P8656367313896082056.a n = A266248 n

end A266248

/-! ## A266248.P11393327192372980909

`A267045(n)+Δ[A267045(A289207(n))]`
-/

namespace A266248.P11393327192372980909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267045 (A289207 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267045 n + (f1 (n + 1) - f1 n)

end

end A266248.P11393327192372980909

namespace A266248

/-- `A267045(n)+Δ[A267045(A289207(n))]` -/
def P11393327192372980909.Spec : Prop :=
  ∀ n, P11393327192372980909.a n = A266248 n

end A266248

/-!
# A266249: Number of ON (black) cells in the n-th iteration of the "Rule 9" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266249, the canonical program `A266249.P16903991746729241488` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266249 has offset 0).

The definition of A266249 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266249.P18391141935252210943

`ogf((1+2x^3+x^4+x^5-2x^6+x^7)/(1-2x^2+x^4))`
-/

namespace A266249.P18391141935252210943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 2, 1, 1, -2, 1] [1, 0, -2, 0, 1] n

end

end A266249.P18391141935252210943

namespace A266249

/-- `ogf((1+2x^3+x^4+x^5-2x^6+x^7)/(1-2x^2+x^4))` -/
def P18391141935252210943.Spec : Prop :=
  ∀ n, P18391141935252210943.a n = A266249 n

/-- Found by the tactic `generating_function`. -/
theorem P18391141935252210943.correct : P18391141935252210943.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266249, Nat.add_sub_cancel, A266249.P18391141935252210943.a, A266249.P16903991746729241488.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266249

/-! ## A266249.P16903991746729241488

`2*a(n-2)-a(n-4)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=2, a(4)=4, a(5)=5, a(6)=4, a(7)=9`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266249

/-- `2*a(n-2)-a(n-4)` -/
def P16903991746729241488.Spec : Prop :=
  ∀ n, P16903991746729241488.a n = A266249 n

theorem P16903991746729241488.correct : P16903991746729241488.Spec := by
  intro n
  simp only [A266249]

end A266249

/-! ## A266249.P4209235194547898672

`A266447(n)-n%2`
-/

namespace A266249.P4209235194547898672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266447 n - ((n % 2 : ℕ) : ℤ)

end

end A266249.P4209235194547898672

namespace A266249

/-- `A266447(n)-n%2` -/
def P4209235194547898672.Spec : Prop :=
  ∀ n, P4209235194547898672.a n = A266249 n

end A266249

/-! ## A266249.P9622858856721148186

`Δ[n²]-A266251(n)`
-/

namespace A266249.P9622858856721148186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A266251 n

end

end A266249.P9622858856721148186

namespace A266249

/-- `Δ[n²]-A266251(n)` -/
def P9622858856721148186.Spec : Prop :=
  ∀ n, P9622858856721148186.a n = A266249 n

end A266249

/-! ## A266249.P10273717721702117698

`or(1, n)+n-A266449(n)`
-/

namespace A266249.P10273717721702117698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) + ((n : ℤ) - A266449 n)

end

end A266249.P10273717721702117698

namespace A266249

/-- `or(1, n)+n-A266449(n)` -/
def P10273717721702117698.Spec : Prop :=
  ∀ n, P10273717721702117698.a n = A266249 n

end A266249

/-! ## A266249.P1013733024697627472

`n-Δ[A029578(n-a(n-1))]` with `a(0)=1`
-/

namespace A266249.P1013733024697627472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A029578 ((n : ℤ) - f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (f1 (n + 1) - f1 n)

end

end A266249.P1013733024697627472

namespace A266249

/-- `n-Δ[A029578(n-a(n-1))]` -/
def P1013733024697627472.Spec : Prop :=
  ∀ n, P1013733024697627472.a n = A266249 n

end A266249

/-! ## A266249.P10237536486044937480

`A266447(n)-A000035(n)`
-/

namespace A266249.P10237536486044937480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266447 n - A000035 n

end

end A266249.P10237536486044937480

namespace A266249

/-- `A266447(n)-A000035(n)` -/
def P10237536486044937480.Spec : Prop :=
  ∀ n, P10237536486044937480.a n = A266249 n

end A266249

/-! ## A266249.P18042274118417021811

`A042963(n+1)-A266449(n)`
-/

namespace A266249.P18042274118417021811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042963 (n + 1) - A266449 n

end

end A266249.P18042274118417021811

namespace A266249

/-- `A042963(n+1)-A266449(n)` -/
def P18042274118417021811.Spec : Prop :=
  ∀ n, P18042274118417021811.a n = A266249 n

end A266249

/-! ## A266249.P14579878427250912229

`A266447(n)+2-A010693(n)`
-/

namespace A266249.P14579878427250912229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266447 n + (2 - A010693 n)

end

end A266249.P14579878427250912229

namespace A266249

/-- `A266447(n)+2-A010693(n)` -/
def P14579878427250912229.Spec : Prop :=
  ∀ n, P14579878427250912229.a n = A266249 n

end A266249

/-! ## A266249.P4036589912335330249

`A109613(n)+n-A266449(n)`
-/

namespace A266249.P4036589912335330249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 n + ((n : ℤ) - A266449 n)

end

end A266249.P4036589912335330249

namespace A266249

/-- `A109613(n)+n-A266449(n)` -/
def P4036589912335330249.Spec : Prop :=
  ∀ n, P4036589912335330249.a n = A266249 n

end A266249

/-! ## A266249.P2016807521389625566

`A056594(n)²+A266447(n)-1`
-/

namespace A266249.P2016807521389625566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 n ^ 2 + (A266447 n - 1)

end

end A266249.P2016807521389625566

namespace A266249

/-- `A056594(n)²+A266447(n)-1` -/
def P2016807521389625566.Spec : Prop :=
  ∀ n, P2016807521389625566.a n = A266249 n

end A266249

/-! ## A266249.P7278487735964564222

`Δ[log2(A016116(n+1))]-A266449(n)+n+n`
-/

namespace A266249.P7278487735964564222
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A016116 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A266449 n : ℝ) + (n : ℝ) + (n : ℝ)

end

end A266249.P7278487735964564222

namespace A266249

/-- `Δ[log2(A016116(n+1))]-A266449(n)+n+n` -/
def P7278487735964564222.Spec : Prop :=
  ∀ n, P7278487735964564222.a n = (A266249 n : ℝ)

end A266249

/-! ## A266249.P18206600607799343172

`A056594(n²)+A266447(n)-1`
-/

namespace A266249.P18206600607799343172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (n ^ 2) + (A266447 n - 1)

end

end A266249.P18206600607799343172

namespace A266249

/-- `A056594(n²)+A266447(n)-1` -/
def P18206600607799343172.Spec : Prop :=
  ∀ n, P18206600607799343172.a n = A266249 n

end A266249

/-!
# A266250: Total number of ON (black) cells after n iterations of the "Rule 9" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266250, the canonical program `A266250.P8506846487110552929` is in `Seq.B000.C040`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266250 has offset 0).

The definition of A266250 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266250.P13859378839234031085

`ogf((1+2x^3+x^4+x^5-2x^6+x^7)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266250.P13859378839234031085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 2, 1, 1, -2, 1] [1, -1, -2, 2, 1, -1] n

end

end A266250.P13859378839234031085

namespace A266250

/-- `ogf((1+2x^3+x^4+x^5-2x^6+x^7)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P13859378839234031085.Spec : Prop :=
  ∀ n, P13859378839234031085.a n = A266250 n

/-- Found by the tactic `generating_function`. -/
theorem P13859378839234031085.correct : P13859378839234031085.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266250, Nat.add_sub_cancel, A266250.P13859378839234031085.a, A266250.P8506846487110552929.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266250

/-! ## A266250.P8506846487110552929

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=5, a(4)=9, a(5)=14, a(6)=18, a(7)=27`

The canonical program, it is in `Seq.B000.C040`.
-/

namespace A266250

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P8506846487110552929.Spec : Prop :=
  ∀ n, P8506846487110552929.a n = A266250 n

theorem P8506846487110552929.correct : P8506846487110552929.Spec := by
  intro n
  simp only [A266250]

end A266250

/-! ## A266250.P11657170156631039962

`∑[A266249(n)]`
-/

namespace A266250.P11657170156631039962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266249 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266250.P11657170156631039962

namespace A266250

/-- `∑[A266249(n)]` -/
def P11657170156631039962.Spec : Prop :=
  ∀ n, P11657170156631039962.a n = A266250 n

end A266250

/-! ## A266250.P8691831250338868987

`(n+1)²-A266252(n)`
-/

namespace A266250.P8691831250338868987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A266252 n

end

end A266250.P8691831250338868987

namespace A266250

/-- `(n+1)²-A266252(n)` -/
def P8691831250338868987.Spec : Prop :=
  ∀ n, P8691831250338868987.a n = A266250 n

end A266250

/-! ## A266250.P13302639296935645280

`∑[A266447(n)-and(1, n)]`
-/

namespace A266250.P13302639296935645280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266447 n - (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266250.P13302639296935645280

namespace A266250

/-- `∑[A266447(n)-and(1, n)]` -/
def P13302639296935645280.Spec : Prop :=
  ∀ n, P13302639296935645280.a n = A266250 n

end A266250

/-! ## A266250.P6220871319689962221

`∑[Δ[n²]-A266251(n)]`
-/

namespace A266250.P6220871319689962221
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A266251 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266250.P6220871319689962221

namespace A266250

/-- `∑[Δ[n²]-A266251(n)]` -/
def P6220871319689962221.Spec : Prop :=
  ∀ n, P6220871319689962221.a n = A266250 n

end A266250

/-! ## A266250.P16945408042446701641

`∑[or(1, n)+n-A266449(n)]`
-/

namespace A266250.P16945408042446701641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n + n : ℤ) - A266449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266250.P16945408042446701641

namespace A266250

/-- `∑[or(1, n)+n-A266449(n)]` -/
def P16945408042446701641.Spec : Prop :=
  ∀ n, P16945408042446701641.a n = A266250 n

end A266250

/-! ## A266250.P17141511209562949034

`A266448(n)-A110654(n)`
-/

namespace A266250.P17141511209562949034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266448 n - A110654 n

end

end A266250.P17141511209562949034

namespace A266250

/-- `A266448(n)-A110654(n)` -/
def P17141511209562949034.Spec : Prop :=
  ∀ n, P17141511209562949034.a n = A266250 n

end A266250

/-! ## A266250.P10016489046566316944

`∑[A266447(n)-A000035(n)]`
-/

namespace A266250.P10016489046566316944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266447 n - A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266250.P10016489046566316944

namespace A266250

/-- `∑[A266447(n)-A000035(n)]` -/
def P10016489046566316944.Spec : Prop :=
  ∀ n, P10016489046566316944.a n = A266250 n

end A266250

/-! ## A266250.P5376979112552863803

`A004526(n)-(n-A266448(n))`
-/

namespace A266250.P5376979112552863803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n - ((n : ℤ) - A266448 n)

end

end A266250.P5376979112552863803

namespace A266250

/-- `A004526(n)-(n-A266448(n))` -/
def P5376979112552863803.Spec : Prop :=
  ∀ n, P5376979112552863803.a n = A266250 n

end A266250

/-! ## A266250.P16712556535506423564

`∑[A042963(n+1)-A266449(n)]`
-/

namespace A266250.P16712556535506423564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042963 (n + 1) - A266449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266250.P16712556535506423564

namespace A266250

/-- `∑[A042963(n+1)-A266449(n)]` -/
def P16712556535506423564.Spec : Prop :=
  ∀ n, P16712556535506423564.a n = A266250 n

end A266250

/-! ## A266250.P7994975357244611453

`A266249(n)+a(A004277(n)-(n+1))` with `a(0)=1`
-/

namespace A266250.P7994975357244611453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A266249 n + a (A004277 n - (n + 1 : ℤ)).toNat

end

end A266250.P7994975357244611453

namespace A266250

/-- `A266249(n)+a(A004277(n)-(n+1))` -/
def P7994975357244611453.Spec : Prop :=
  ∀ n, P7994975357244611453.a n = A266250 n

end A266250

/-! ## A266250.P11286997590978873629

`A267262(n+1)-2*A004526(n+1)`
-/

namespace A266250.P11286997590978873629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267262 (n + 1) - 2 * A004526 (n + 1)

end

end A266250.P11286997590978873629

namespace A266250

/-- `A267262(n+1)-2*A004526(n+1)` -/
def P11286997590978873629.Spec : Prop :=
  ∀ n, P11286997590978873629.a n = A266250 n

end A266250

/-! ## A266250.P14445348225227970391

`A266249(n)+a(A074286(A013948(n))-1)` with `a(0)=1`
-/

namespace A266250.P14445348225227970391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A266249 n + a (A074286 (A013948 n).toNat - 1).toNat

end

end A266250.P14445348225227970391

namespace A266250

/-- `A266249(n)+a(A074286(A013948(n))-1)` -/
def P14445348225227970391.Spec : Prop :=
  ∀ n, P14445348225227970391.a n = A266250 n

end A266250

/-!
# A266251: Number of OFF (white) cells in the n-th iteration of the "Rule 9" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266251, the canonical program `A266251.P12546690590261093811` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266251 has offset 0).

The definition of A266251 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266251.P8284658764667742549

`ogf((3x+3x^2-x^3-x^4-x^5+2x^6-x^7)/(1-2x^2+x^4))`
-/

namespace A266251.P8284658764667742549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 3, -1, -1, -1, 2, -1] [1, 0, -2, 0, 1] n

end

end A266251.P8284658764667742549

namespace A266251

/-- `ogf((3x+3x^2-x^3-x^4-x^5+2x^6-x^7)/(1-2x^2+x^4))` -/
def P8284658764667742549.Spec : Prop :=
  ∀ n, P8284658764667742549.a n = A266251 n

/-- Found by the tactic `generating_function`. -/
theorem P8284658764667742549.correct : P8284658764667742549.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266251, Nat.add_sub_cancel, A266251.P8284658764667742549.a, A266251.P12546690590261093811.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266251

/-! ## A266251.P12546690590261093811

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=3, a(3)=5, a(4)=5, a(5)=6, a(6)=9, a(7)=6`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266251

/-- `2*a(n-2)-a(n-4)` -/
def P12546690590261093811.Spec : Prop :=
  ∀ n, P12546690590261093811.a n = A266251 n

theorem P12546690590261093811.correct : P12546690590261093811.Spec := by
  intro n
  simp only [A266251]

end A266251

/-! ## A266251.P15566799033105950195

`A266449(n)+n%2`
-/

namespace A266251.P15566799033105950195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266449 n + ((n % 2 : ℕ) : ℤ)

end

end A266251.P15566799033105950195

namespace A266251

/-- `A266449(n)+n%2` -/
def P15566799033105950195.Spec : Prop :=
  ∀ n, P15566799033105950195.a n = A266251 n

end A266251

/-! ## A266251.P3774864307871999877

`Δ[n²]-A266249(n)`
-/

namespace A266251.P3774864307871999877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A266249 n

end

end A266251.P3774864307871999877

namespace A266251

/-- `Δ[n²]-A266249(n)` -/
def P3774864307871999877.Spec : Prop :=
  ∀ n, P3774864307871999877.a n = A266251 n

end A266251

/-! ## A266251.P16639169992472447439

`Δ[n²]-(A266447(n)-and(1, n))`
-/

namespace A266251.P16639169992472447439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (A266447 n - (Nat.land 1 n : ℤ))

end

end A266251.P16639169992472447439

namespace A266251

/-- `Δ[n²]-(A266447(n)-and(1, n))` -/
def P16639169992472447439.Spec : Prop :=
  ∀ n, P16639169992472447439.a n = A266251 n

end A266251

/-! ## A266251.P5252133234681767745

`A266449(n)+A000035(n)`
-/

namespace A266251.P5252133234681767745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266449 n + A000035 n

end

end A266251.P5252133234681767745

namespace A266251

/-- `A266449(n)+A000035(n)` -/
def P5252133234681767745.Spec : Prop :=
  ∀ n, P5252133234681767745.a n = A266251 n

end A266251

/-! ## A266251.P7551093302419248997

`A005843(n)+1-A266249(n)`
-/

namespace A266251.P7551093302419248997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (1 - A266249 n)

end

end A266251.P7551093302419248997

namespace A266251

/-- `A005843(n)+1-A266249(n)` -/
def P7551093302419248997.Spec : Prop :=
  ∀ n, P7551093302419248997.a n = A266251 n

end A266251

/-! ## A266251.P3504880631258618555

`A266449(n)+1-A059841(n)`
-/

namespace A266251.P3504880631258618555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266449 n + (1 - A059841 n)

end

end A266251.P3504880631258618555

namespace A266251

/-- `A266449(n)+1-A059841(n)` -/
def P3504880631258618555.Spec : Prop :=
  ∀ n, P3504880631258618555.a n = A266251 n

end A266251

/-! ## A266251.P13511196400183801146

`A016777(n)-(A266249(n)+n)`
-/

namespace A266251.P13511196400183801146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n - (A266249 n + (n : ℤ))

end

end A266251.P13511196400183801146

namespace A266251

/-- `A016777(n)-(A266249(n)+n)` -/
def P13511196400183801146.Spec : Prop :=
  ∀ n, P13511196400183801146.a n = A266251 n

end A266251

/-! ## A266251.P8807368675388023

`A266449(n)+1-A109613(n)+n`
-/

namespace A266251.P8807368675388023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266449 n + (1 - A109613 n + (n : ℤ))

end

end A266251.P8807368675388023

namespace A266251

/-- `A266449(n)+1-A109613(n)+n` -/
def P8807368675388023.Spec : Prop :=
  ∀ n, P8807368675388023.a n = A266251 n

end A266251

/-! ## A266251.P2614003268244928729

`xor(1, n+1)+n+1-A267261(n+1)`
-/

namespace A266251.P2614003268244928729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (n + 1) : ℤ) + ((n + 1 : ℤ) - A267261 (n + 1))

end

end A266251.P2614003268244928729

namespace A266251

/-- `xor(1, n+1)+n+1-A267261(n+1)` -/
def P2614003268244928729.Spec : Prop :=
  ∀ n, P2614003268244928729.a n = A266251 n

end A266251

/-! ## A266251.P10623615562243231556

`A266792(n+1)-Δ[n+1-a(n-1)]` with `a(0)=0`
-/

namespace A266251.P10623615562243231556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n + 1 : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266792 (n + 1) - (f1 (n + 1) - f1 n)

end

end A266251.P10623615562243231556

namespace A266251

/-- `A266792(n+1)-Δ[n+1-a(n-1)]` -/
def P10623615562243231556.Spec : Prop :=
  ∀ n, P10623615562243231556.a n = A266251 n

end A266251

/-! ## A266251.P173934012777137373

`A266449(n)+A059841(n+1)`
-/

namespace A266251.P173934012777137373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266449 n + A059841 (n + 1)

end

end A266251.P173934012777137373

namespace A266251

/-- `A266449(n)+A059841(n+1)` -/
def P173934012777137373.Spec : Prop :=
  ∀ n, P173934012777137373.a n = A266251 n

end A266251

/-! ## A266251.P3625818653677145385

`Δ[A267260(n)-Δ[A007590(n)]]`
-/

namespace A266251.P3625818653677145385
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007590 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267260 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A266251.P3625818653677145385

namespace A266251

/-- `Δ[A267260(n)-Δ[A007590(n)]]` -/
def P3625818653677145385.Spec : Prop :=
  ∀ n, P3625818653677145385.a n = A266251 n

end A266251

/-! ## A266251.P8570199718454799116

`A266449(n)+A266444(n+12)`
-/

namespace A266251.P8570199718454799116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266449 n + A266444 (n + 12)

end

end A266251.P8570199718454799116

namespace A266251

/-- `A266449(n)+A266444(n+12)` -/
def P8570199718454799116.Spec : Prop :=
  ∀ n, P8570199718454799116.a n = A266251 n

end A266251

/-! ## A266251.P6015652388100232472

`A074286(A013948(n+1))+n-A266249(n)`
-/

namespace A266251.P6015652388100232472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (A013948 (n + 1)).toNat + ((n : ℤ) - A266249 n)

end

end A266251.P6015652388100232472

namespace A266251

/-- `A074286(A013948(n+1))+n-A266249(n)` -/
def P6015652388100232472.Spec : Prop :=
  ∀ n, P6015652388100232472.a n = A266251 n

end A266251

/-! ## A266251.P13133884823950901794

`A266449(n)+A001221(A318454(n+1))`
-/

namespace A266251.P13133884823950901794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266449 n + A001221 (A318454 (n + 1)).toNat

end

end A266251.P13133884823950901794

namespace A266251

/-- `A266449(n)+A001221(A318454(n+1))` -/
def P13133884823950901794.Spec : Prop :=
  ∀ n, P13133884823950901794.a n = A266251 n

end A266251

/-! ## A266251.P10481282530283416324

`A266449(n)+Δ[log2(A016116(n))]`
-/

namespace A266251.P10481282530283416324
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A016116 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A266449 n : ℝ) + (f1 (n + 1) - f1 n)

end

end A266251.P10481282530283416324

namespace A266251

/-- `A266449(n)+Δ[log2(A016116(n))]` -/
def P10481282530283416324.Spec : Prop :=
  ∀ n, P10481282530283416324.a n = (A266251 n : ℝ)

end A266251

/-!
# A266252: Total number of OFF (white) cells after n iterations of the "Rule 9" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266252, the canonical program `A266252.P12496654512604418616` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266252 has offset 0).

The definition of A266252 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266252.P14441989983791244286

`ogf((3x+3x^2-x^3-x^4-x^5+2x^6-x^7)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266252.P14441989983791244286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 3, -1, -1, -1, 2, -1] [1, -1, -2, 2, 1, -1] n

end

end A266252.P14441989983791244286

namespace A266252

/-- `ogf((3x+3x^2-x^3-x^4-x^5+2x^6-x^7)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P14441989983791244286.Spec : Prop :=
  ∀ n, P14441989983791244286.a n = A266252 n

/-- Found by the tactic `generating_function`. -/
theorem P14441989983791244286.correct : P14441989983791244286.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266252, Nat.add_sub_cancel, A266252.P14441989983791244286.a, A266252.P12496654512604418616.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266252

/-! ## A266252.P12496654512604418616

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=3, a(2)=6, a(3)=11, a(4)=16, a(5)=22, a(6)=31, a(7)=37`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266252

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P12496654512604418616.Spec : Prop :=
  ∀ n, P12496654512604418616.a n = A266252 n

theorem P12496654512604418616.correct : P12496654512604418616.Spec := by
  intro n
  simp only [A266252]

end A266252

/-! ## A266252.P4871266379964663593

`∑[A266251(n)]`
-/

namespace A266252.P4871266379964663593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266251 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266252.P4871266379964663593

namespace A266252

/-- `∑[A266251(n)]` -/
def P4871266379964663593.Spec : Prop :=
  ∀ n, P4871266379964663593.a n = A266252 n

end A266252

/-! ## A266252.P18338254978181446354

`(n+1)²-A266250(n)`
-/

namespace A266252.P18338254978181446354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A266250 n

end

end A266252.P18338254978181446354

namespace A266252

/-- `(n+1)²-A266250(n)` -/
def P18338254978181446354.Spec : Prop :=
  ∀ n, P18338254978181446354.a n = A266252 n

end A266252

/-! ## A266252.P15814936909600796426

`∑[A266449(n)+n%2]`
-/

namespace A266252.P15814936909600796426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266449 n + ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266252.P15814936909600796426

namespace A266252

/-- `∑[A266449(n)+n%2]` -/
def P15814936909600796426.Spec : Prop :=
  ∀ n, P15814936909600796426.a n = A266252 n

end A266252

/-! ## A266252.P7590076204494377925

`∑[Δ[n²]-A266249(n)]`
-/

namespace A266252.P7590076204494377925
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A266249 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266252.P7590076204494377925

namespace A266252

/-- `∑[Δ[n²]-A266249(n)]` -/
def P7590076204494377925.Spec : Prop :=
  ∀ n, P7590076204494377925.a n = A266252 n

end A266252

/-! ## A266252.P13343210680187976061

`A266450(n)+A110654(n)`
-/

namespace A266252.P13343210680187976061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266450 n + A110654 n

end

end A266252.P13343210680187976061

namespace A266252

/-- `A266450(n)+A110654(n)` -/
def P13343210680187976061.Spec : Prop :=
  ∀ n, P13343210680187976061.a n = A266252 n

end A266252

/-! ## A266252.P14979040398731969241

`∑[A266449(n)+A000035(n)]`
-/

namespace A266252.P14979040398731969241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266449 n + A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266252.P14979040398731969241

namespace A266252

/-- `∑[A266449(n)+A000035(n)]` -/
def P14979040398731969241.Spec : Prop :=
  ∀ n, P14979040398731969241.a n = A266252 n

end A266252

/-! ## A266252.P12225307170808247628

`∑[A266449(n)+1]-A008619(n)`
-/

namespace A266252.P12225307170808247628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266449 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A008619 n

end

end A266252.P12225307170808247628

namespace A266252

/-- `∑[A266449(n)+1]-A008619(n)` -/
def P12225307170808247628.Spec : Prop :=
  ∀ n, P12225307170808247628.a n = A266252 n

end A266252

/-! ## A266252.P5255242015592198317

`∑[A004277(n)]+n-A266250(n)`
-/

namespace A266252.P5255242015592198317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n : ℤ) - A266250 n)

end

end A266252.P5255242015592198317

namespace A266252

/-- `∑[A004277(n)]+n-A266250(n)` -/
def P5255242015592198317.Spec : Prop :=
  ∀ n, P5255242015592198317.a n = A266252 n

end A266252

/-! ## A266252.P13320582700692686014

`A267260(n+1)-(Δ[A007590(n+1)]+1)`
-/

namespace A266252.P13320582700692686014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007590 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267260 (n + 1) - (f1 (n + 1) - f1 n + 1)

end

end A266252.P13320582700692686014

namespace A266252

/-- `A267260(n+1)-(Δ[A007590(n+1)]+1)` -/
def P13320582700692686014.Spec : Prop :=
  ∀ n, P13320582700692686014.a n = A266252 n

end A266252

/-! ## A266252.P5236301967725660376

`A266450(n)+A110656(4*n)`
-/

namespace A266252.P5236301967725660376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266450 n + A110656 (4 * n)

end

end A266252.P5236301967725660376

namespace A266252

/-- `A266450(n)+A110656(4*n)` -/
def P5236301967725660376.Spec : Prop :=
  ∀ n, P5236301967725660376.a n = A266252 n

end A266252

/-!
# A266253: Triangle read by rows giving successive states of cellular automaton generated by "Rule 11" initiated with a single ON (black) cell.

The programs for A266253, the canonical program `A266253.P7069913946215848328` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266253 has offset 0).

The definition of A266253 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266253.P7069913946215848328

`floor(sqrt(2+n))%2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266253

/-- `floor(sqrt(2+n))%2` -/
def P7069913946215848328.Spec : Prop :=
  ∀ n, (P7069913946215848328.a n : ℤ) = A266253 n

theorem P7069913946215848328.correct : P7069913946215848328.Spec := by
  intro n
  simp only [A266253]

end A266253

/-! ## A266253.P4159582812087868073

`and(1, floor(sqrt(2+n)))`
-/

namespace A266253.P4159582812087868073
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (Nat.sqrt (2 + n))

end

end A266253.P4159582812087868073

namespace A266253

/-- `and(1, floor(sqrt(2+n)))` -/
def P4159582812087868073.Spec : Prop :=
  ∀ n, (P4159582812087868073.a n : ℤ) = A266253 n

/-- Found by the tactic `unfold_simp`. -/
theorem P4159582812087868073.correct : P4159582812087868073.Spec := by
  intro n
  simp only [A266253, Nat.add_sub_cancel, A266253.P4159582812087868073.a, A266253.P7069913946215848328.a, SequenceMachineLib.memo_apply]
  try simp

end A266253

/-! ## A266253.P9594424994930500646

`log2(gcd(2, ceil(sqrt(3+n))))`
-/

namespace A266253.P9594424994930500646
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 ⌈Real.sqrt (3 + n : ℝ)⌉ : ℝ)

end

end A266253.P9594424994930500646

namespace A266253

/-- `log2(gcd(2, ceil(sqrt(3+n))))` -/
def P9594424994930500646.Spec : Prop :=
  ∀ n, P9594424994930500646.a n = (A266253 n : ℝ)

end A266253

/-! ## A266253.P3691463898045161900

`1-ceil(sqrt(n+3))%2`
-/

namespace A266253.P3691463898045161900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod ⌈Real.sqrt (n + 3 : ℝ)⌉ 2

end

end A266253.P3691463898045161900

namespace A266253

/-- `1-ceil(sqrt(n+3))%2` -/
def P3691463898045161900.Spec : Prop :=
  ∀ n, P3691463898045161900.a n = A266253 n

end A266253

/-! ## A266253.P10308426978133003573

`val(floor(sqrt(n+2))²+1, 2)`
-/

namespace A266253.P10308426978133003573
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.sqrt (n + 2) ^ 2 + 1) 2

end

end A266253.P10308426978133003573

namespace A266253

/-- `val(floor(sqrt(n+2))²+1, 2)` -/
def P10308426978133003573.Spec : Prop :=
  ∀ n, (P10308426978133003573.a n : ℤ) = A266253 n

end A266253

/-! ## A266253.P10000109327081778340

`and(1, fp[(n+1)²-2])²`
-/

namespace A266253.P10000109327081778340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0) ^ 2

end

end A266253.P10000109327081778340

namespace A266253

/-- `and(1, fp[(n+1)²-2])²` -/
def P10000109327081778340.Spec : Prop :=
  ∀ n, (P10000109327081778340.a n : ℤ) = A266253 n

end A266253

/-! ## A266253.P10394743728339077472

`xor(char[(n+2)*n-1], a(n-1))` with `a(0)=1`
-/

namespace A266253.P10394743728339077472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) * n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (if ∃ j, f1 j = (n : ℤ) then 1 else 0) (a (n - 1))

end

end A266253.P10394743728339077472

namespace A266253

/-- `xor(char[(n+2)*n-1], a(n-1))` -/
def P10394743728339077472.Spec : Prop :=
  ∀ n, (P10394743728339077472.a n : ℤ) = A266253 n

end A266253

/-! ## A266253.P12269378646390085236

`A267598(∑[and(2, n)])`
-/

namespace A266253.P12269378646390085236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267598 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A266253.P12269378646390085236

namespace A266253

/-- `A267598(∑[and(2, n)])` -/
def P12269378646390085236.Spec : Prop :=
  ∀ n, P12269378646390085236.a n = A266253 n

end A266253

/-! ## A266253.P15674456933154395577

`A000035(floor(sqrt(n+2)))`
-/

namespace A266253.P15674456933154395577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (Nat.sqrt (n + 2))

end

end A266253.P15674456933154395577

namespace A266253

/-- `A000035(floor(sqrt(n+2)))` -/
def P15674456933154395577.Spec : Prop :=
  ∀ n, P15674456933154395577.a n = A266253 n

/-- Found by the tactic `unfold_references`. -/
theorem P15674456933154395577.correct : P15674456933154395577.Spec := by
  intro n
  simp only [A266253, Nat.add_sub_cancel, A266253.P15674456933154395577.a, A266253.P7069913946215848328.a, A000035, A000035.P2023072528413494694.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A266253

/-! ## A266253.P15464055183607099887

`A266659(A130481(n))`
-/

namespace A266253.P15464055183607099887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266659 (A130481 n).toNat

end

end A266253.P15464055183607099887

namespace A266253

/-- `A266659(A130481(n))` -/
def P15464055183607099887.Spec : Prop :=
  ∀ n, P15464055183607099887.a n = A266253 n

end A266253

/-! ## A266253.P11323298424932229568

`A133872(A316355(n+1))`
-/

namespace A266253.P11323298424932229568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133872 (A316355 (n + 1)).toNat

end

end A266253.P11323298424932229568

namespace A266253

/-- `A133872(A316355(n+1))` -/
def P11323298424932229568.Spec : Prop :=
  ∀ n, P11323298424932229568.a n = A266253 n

end A266253

/-! ## A266253.P3035933573154885889

`A266659(n)-A185012(n)`
-/

namespace A266253.P3035933573154885889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266659 n - A185012 n

end

end A266253.P3035933573154885889

namespace A266253

/-- `A266659(n)-A185012(n)` -/
def P3035933573154885889.Spec : Prop :=
  ∀ n, P3035933573154885889.a n = A266253 n

end A266253

/-! ## A266253.P2517424945085835111

`A266659(n)*A267537(n)`
-/

namespace A266253.P2517424945085835111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266659 n * A267537 n

end

end A266253.P2517424945085835111

namespace A266253

/-- `A266659(n)*A267537(n)` -/
def P2517424945085835111.Spec : Prop :=
  ∀ n, P2517424945085835111.a n = A266253 n

end A266253

/-! ## A266253.P12219614936181362543

`A266659(n)*A267869(n)`
-/

namespace A266253.P12219614936181362543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266659 n * A267869 n

end

end A266253.P12219614936181362543

namespace A266253

/-- `A266659(n)*A267869(n)` -/
def P12219614936181362543.Spec : Prop :=
  ∀ n, P12219614936181362543.a n = A266253 n

end A266253

/-! ## A266253.P15725616213450094521

`A266659(n)*A267936(n)`
-/

namespace A266253.P15725616213450094521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266659 n * A267936 n

end

end A266253.P15725616213450094521

namespace A266253

/-- `A266659(n)*A267936(n)` -/
def P15725616213450094521.Spec : Prop :=
  ∀ n, P15725616213450094521.a n = A266253 n

end A266253

/-! ## A266253.P18062951317368031323

`A266300(A354034(n+2)+n)`
-/

namespace A266253.P18062951317368031323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266300 (A354034 (n + 2) + (n : ℤ)).toNat

end

end A266253.P18062951317368031323

namespace A266253

/-- `A266300(A354034(n+2)+n)` -/
def P18062951317368031323.Spec : Prop :=
  ∀ n, P18062951317368031323.a n = A266253 n

end A266253

/-! ## A266253.P605619395884641648

`A266300(1+n)`
-/

namespace A266253.P605619395884641648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266300 (1 + n)

end

end A266253.P605619395884641648

namespace A266253

/-- `A266300(1+n)` -/
def P605619395884641648.Spec : Prop :=
  ∀ n, P605619395884641648.a n = A266253 n

/-- Found by the tactic `unfold_references`. -/
theorem P605619395884641648.correct : P605619395884641648.Spec := by
  intro n
  simp only [A266253, Nat.add_sub_cancel, A266253.P605619395884641648.a, A266253.P7069913946215848328.a, A266300, A266300.P2086938948144701041.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A266253

/-! ## A266253.P7625194381438160440

`A266377(n+2)`
-/

namespace A266253.P7625194381438160440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266377 (n + 2)

end

end A266253.P7625194381438160440

namespace A266253

/-- `A266377(n+2)` -/
def P7625194381438160440.Spec : Prop :=
  ∀ n, P7625194381438160440.a n = A266253 n

end A266253

/-! ## A266253.P16217834701589419390

`A266434(n+2)`
-/

namespace A266253.P16217834701589419390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266434 (n + 2)

end

end A266253.P16217834701589419390

namespace A266253

/-- `A266434(n+2)` -/
def P16217834701589419390.Spec : Prop :=
  ∀ n, P16217834701589419390.a n = A266253 n

end A266253

/-! ## A266253.P3762372917819352238

`A266155(A057544(n))`
-/

namespace A266253.P3762372917819352238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266155 (A057544 n).toNat

end

end A266253.P3762372917819352238

namespace A266253

/-- `A266155(A057544(n))` -/
def P3762372917819352238.Spec : Prop :=
  ∀ n, P3762372917819352238.a n = A266253 n

end A266253

/-!
# A266255: Decimal representation of the n-th iteration of the "Rule 11" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266255, the canonical program `A266255.P7656117395515775197` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266255 has offset 0).

The definition of A266255 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266255.P13629403394781850739

`ogf((1+4x-14x^2+56x^3-32x^4)/(1-17x^2+16x^4))`
-/

namespace A266255.P13629403394781850739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -14, 56, -32] [1, 0, -17, 0, 16] n

end

end A266255.P13629403394781850739

namespace A266255

/-- `ogf((1+4x-14x^2+56x^3-32x^4)/(1-17x^2+16x^4))` -/
def P13629403394781850739.Spec : Prop :=
  ∀ n, P13629403394781850739.a n = A266255 n

/-- Found by the tactic `generating_function`. -/
theorem P13629403394781850739.correct : P13629403394781850739.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266255, Nat.add_sub_cancel, A266255.P13629403394781850739.a, A266255.P7656117395515775197.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266255

/-! ## A266255.P7656117395515775197

`17*a(n-2)-16*a(n-4)` with `a(0)=1, a(1)=4, a(2)=3, a(3)=124, a(4)=3`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266255

/-- `17*a(n-2)-16*a(n-4)` -/
def P7656117395515775197.Spec : Prop :=
  ∀ n, P7656117395515775197.a n = A266255 n

theorem P7656117395515775197.correct : P7656117395515775197.Spec := by
  intro n
  simp only [A266255]

end A266255

/-! ## A266255.P15923614889531386371

`and(A174971(n), A266661(n))`
-/

namespace A266255.P15923614889531386371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A174971 n) (A266661 n)

end

end A266255.P15923614889531386371

namespace A266255

/-- `and(A174971(n), A266661(n))` -/
def P15923614889531386371.Spec : Prop :=
  ∀ n, P15923614889531386371.a n = A266255 n

end A266255

/-! ## A266255.P7339157746624141543

`and(A260196(n), A266661(n))`
-/

namespace A266255.P7339157746624141543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A260196 n) (A266661 n)

end

end A266255.P7339157746624141543

namespace A266255

/-- `and(A260196(n), A266661(n))` -/
def P7339157746624141543.Spec : Prop :=
  ∀ n, P7339157746624141543.a n = A266255 n

end A266255

/-! ## A266255.P16037973306244273357

`A266302(n)-2*A062157(n)`
-/

namespace A266255.P16037973306244273357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266302 n - 2 * A062157 n

end

end A266255.P16037973306244273357

namespace A266255

/-- `A266302(n)-2*A062157(n)` -/
def P16037973306244273357.Spec : Prop :=
  ∀ n, P16037973306244273357.a n = A266255 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16037973306244273357.correct : P16037973306244273357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266255] [A266255.P16037973306244273357.a, A266255.P7656117395515775197.a] [A062157, A062157.P13834877263571195293.a, A266302, A266302.P16451850026423998787.a]

end A266255

/-! ## A266255.P21867915870431688

`xor(2*A057427(n), A266302(n))`
-/

namespace A266255.P21867915870431688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * A057427 n) (A266302 n)

end

end A266255.P21867915870431688

namespace A266255

/-- `xor(2*A057427(n), A266302(n))` -/
def P21867915870431688.Spec : Prop :=
  ∀ n, P21867915870431688.a n = A266255 n

end A266255

/-! ## A266255.P10059565436328582969

`A266661(n)-A000038(A028242(n))`
-/

namespace A266255.P10059565436328582969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266661 n - A000038 (A028242 n).toNat

end

end A266255.P10059565436328582969

namespace A266255

/-- `A266661(n)-A000038(A028242(n))` -/
def P10059565436328582969.Spec : Prop :=
  ∀ n, P10059565436328582969.a n = A266255 n

end A266255

/-! ## A266255.P9491506088116441811

`xor(A010673(A004273(n)), A266302(n))`
-/

namespace A266255.P9491506088116441811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010673 (A004273 n).toNat) (A266302 n)

end

end A266255.P9491506088116441811

namespace A266255

/-- `xor(A010673(A004273(n)), A266302(n))` -/
def P9491506088116441811.Spec : Prop :=
  ∀ n, P9491506088116441811.a n = A266255 n

end A266255

/-! ## A266255.P15558172294004746852

`A266661(n)-and(A005009(n), A266258(n))`
-/

namespace A266255.P15558172294004746852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266661 n - Int.land (A005009 n) (A266258 n)

end

end A266255.P15558172294004746852

namespace A266255

/-- `A266661(n)-and(A005009(n), A266258(n))` -/
def P15558172294004746852.Spec : Prop :=
  ∀ n, P15558172294004746852.a n = A266255 n

end A266255

/-! ## A266255.P2247286526441579260

`abs(A266218(n)-(A266246(A266256(n))+2))`
-/

namespace A266255.P2247286526441579260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A266218 n - (A266246 (A266256 n).toNat + 2)|

end

end A266255.P2247286526441579260

namespace A266255

/-- `abs(A266218(n)-(A266246(A266256(n))+2))` -/
def P2247286526441579260.Spec : Prop :=
  ∀ n, P2247286526441579260.a n = A266255 n

end A266255

/-! ## A266255.P5544749967302253671

`and(A266661(n), A267886(n))`
-/

namespace A266255.P5544749967302253671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266661 n) (A267886 n)

end

end A266255.P5544749967302253671

namespace A266255

/-- `and(A266661(n), A267886(n))` -/
def P5544749967302253671.Spec : Prop :=
  ∀ n, P5544749967302253671.a n = A266255 n

end A266255

/-! ## A266255.P17421375090027198233

`and(A266661(n), A267938(n))`
-/

namespace A266255.P17421375090027198233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266661 n) (A267938 n)

end

end A266255.P17421375090027198233

namespace A266255

/-- `and(A266661(n), A267938(n))` -/
def P17421375090027198233.Spec : Prop :=
  ∀ n, P17421375090027198233.a n = A266255 n

end A266255

/-! ## A266255.P7473099491093007459

`and(A266661(n+2), A266661(n))`
-/

namespace A266255.P7473099491093007459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266661 (n + 2)) (A266661 n)

end

end A266255.P7473099491093007459

namespace A266255

/-- `and(A266661(n+2), A266661(n))` -/
def P7473099491093007459.Spec : Prop :=
  ∀ n, P7473099491093007459.a n = A266255 n

end A266255

/-! ## A266255.P335239270549184863

`xor(A002262(A167614(n+1)), A266436(n))`
-/

namespace A266255.P335239270549184863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002262 (A167614 (n + 1)).toNat) (A266436 n)

end

end A266255.P335239270549184863

namespace A266255

/-- `xor(A002262(A167614(n+1)), A266436(n))` -/
def P335239270549184863.Spec : Prop :=
  ∀ n, P335239270549184863.a n = A266255 n

end A266255

/-!
# A266256: Number of ON (black) cells in the n-th iteration of the "Rule 11" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266256, the canonical program `A266256.P3529239228989792605` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266256 has offset 0).

The definition of A266256 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266256.P11608555416979368653

`ogf((1+x+3x^3-x^4)/(1-2x^2+x^4))`
-/

namespace A266256.P11608555416979368653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 3, -1] [1, 0, -2, 0, 1] n

end

end A266256.P11608555416979368653

namespace A266256

/-- `ogf((1+x+3x^3-x^4)/(1-2x^2+x^4))` -/
def P11608555416979368653.Spec : Prop :=
  ∀ n, P11608555416979368653.a n = A266256 n

/-- Found by the tactic `generating_function`. -/
theorem P11608555416979368653.correct : P11608555416979368653.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266256, Nat.add_sub_cancel, A266256.P11608555416979368653.a, A266256.P3529239228989792605.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266256

/-! ## A266256.P3529239228989792605

`2*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5, a(4)=2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266256

/-- `2*a(n-2)-a(n-4)` -/
def P3529239228989792605.Spec : Prop :=
  ∀ n, P3529239228989792605.a n = A266256 n

theorem P3529239228989792605.correct : P3529239228989792605.Spec := by
  intro n
  simp only [A266256]

end A266256

/-! ## A266256.P14519893027438719418

`1+col(xor(1, C(2*n, 2)))`
-/

namespace A266256.P14519893027438719418
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.triCol (Nat.xor 1 (Nat.choose (2 * n) 2))

end

end A266256.P14519893027438719418

namespace A266256

/-- `1+col(xor(1, C(2*n, 2)))` -/
def P14519893027438719418.Spec : Prop :=
  ∀ n, (P14519893027438719418.a n : ℤ) = A266256 n

end A266256

/-! ## A266256.P10969432886340375205

`xor(2, a(n-2))+2` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A266256.P10969432886340375205
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  Nat.xor 2 (a (n - 2)) + 2

end

end A266256.P10969432886340375205

namespace A266256

/-- `xor(2, a(n-2))+2` -/
def P10969432886340375205.Spec : Prop :=
  ∀ n, (P10969432886340375205.a n : ℤ) = A266256 n

end A266256

/-! ## A266256.P16708195063111442367

`or(7, 12*n)%Δ[n²]+1`
-/

namespace A266256.P16708195063111442367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.lor 7 (12 * n) : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) + 1

end

end A266256.P16708195063111442367

namespace A266256

/-- `or(7, 12*n)%Δ[n²]+1` -/
def P16708195063111442367.Spec : Prop :=
  ∀ n, P16708195063111442367.a n = A266256 n

end A266256

/-! ## A266256.P13229285193062882439

`xor(1, 2*n-a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A266256.P13229285193062882439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.xor 1 ((2 * n : ℤ) - a (n - 1))

end

end A266256.P13229285193062882439

namespace A266256

/-- `xor(1, 2*n-a(n-1))` -/
def P13229285193062882439.Spec : Prop :=
  ∀ n, P13229285193062882439.a n = A266256 n

end A266256

/-! ## A266256.P14865219161150189270

`4*n%2+a(n-2)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A266256.P14865219161150189270
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  4 * (n % 2) + a (n - 2)

end

end A266256.P14865219161150189270

namespace A266256

/-- `4*n%2+a(n-2)` -/
def P14865219161150189270.Spec : Prop :=
  ∀ n, (P14865219161150189270.a n : ℤ) = A266256 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14865219161150189270.correct : P14865219161150189270.Spec := by
  sequence_tactic Tactics.keepers_merged [A266256] [A266256.P14865219161150189270.a, A266256.P3529239228989792605.a] []

end A266256

/-! ## A266256.P5466937499633160444

`4*and(1, n)+a(n-2)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A266256.P5466937499633160444
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  4 * Nat.land 1 n + a (n - 2)

end

end A266256.P5466937499633160444

namespace A266256

/-- `4*and(1, n)+a(n-2)` -/
def P5466937499633160444.Spec : Prop :=
  ∀ n, (P5466937499633160444.a n : ℤ) = A266256 n

end A266256

/-! ## A266256.P10212252333173672935

`(2*xor(1, n))%(2*n+1)+1`
-/

namespace A266256.P10212252333173672935
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.xor 1 n % (2 * n + 1) + 1

end

end A266256.P10212252333173672935

namespace A266256

/-- `(2*xor(1, n))%(2*n+1)+1` -/
def P10212252333173672935.Spec : Prop :=
  ∀ n, (P10212252333173672935.a n : ℤ) = A266256 n

end A266256

/-! ## A266256.P3544639837818524839

`2*n+1-or(2, a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A266256.P3544639837818524839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (2 * n + 1 : ℤ) - Int.lor 2 (a (n - 1))

end

end A266256.P3544639837818524839

namespace A266256

/-- `2*n+1-or(2, a(n-1))` -/
def P3544639837818524839.Spec : Prop :=
  ∀ n, P3544639837818524839.a n = A266256 n

end A266256

/-! ## A266256.P1895649132466169173

`or(2, 2*n-a(n-1))-1` with `a(0)=1, a(1)=1`
-/

namespace A266256.P1895649132466169173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.lor 2 ((2 * n : ℤ) - a (n - 1)) - 1

end

end A266256.P1895649132466169173

namespace A266256

/-- `or(2, 2*n-a(n-1))-1` -/
def P1895649132466169173.Spec : Prop :=
  ∀ n, P1895649132466169173.a n = A266256 n

end A266256

/-! ## A266256.P12133848455913945660

`floor((4*n-2)/a(n-1))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A266256.P12133848455913945660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  ⌊((4 * n : ℤ) - 2 : ℚ) / (a (n - 1) : ℚ)⌋

end

end A266256.P12133848455913945660

namespace A266256

/-- `floor((4*n-2)/a(n-1))` -/
def P12133848455913945660.Spec : Prop :=
  ∀ n, P12133848455913945660.a n = A266256 n

end A266256

/-! ## A266256.P14607114778230401

`C(2*n, gcd(2, a(n-1)))/n` with `a(0)=1, a(1)=1`
-/

namespace A266256.P14607114778230401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (Nat.choose (2 * n) (Int.gcd 2 (SequenceMachineLib.roundAway (a (n - 1)))) : ℚ) / (n : ℚ)

end

end A266256.P14607114778230401

namespace A266256

/-- `C(2*n, gcd(2, a(n-1)))/n` -/
def P14607114778230401.Spec : Prop :=
  ∀ n, P14607114778230401.a n = (A266256 n : ℚ)

end A266256

/-! ## A266256.P17344463014034708783

`Δ[n²]-∑[8*and(1, n)]%Δ[n²]`
-/

namespace A266256.P17344463014034708783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.land 1 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - Int.tmod ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

end

end A266256.P17344463014034708783

namespace A266256

/-- `Δ[n²]-∑[8*and(1, n)]%Δ[n²]` -/
def P17344463014034708783.Spec : Prop :=
  ∀ n, P17344463014034708783.a n = A266256 n

end A266256

/-! ## A266256.P15653462023959372817

`a(n-2)+4%a(n-2)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5`
-/

namespace A266256.P15653462023959372817
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 5] fun n a =>
  a (n - 2) + 4 % a (n - 2)

end

end A266256.P15653462023959372817

namespace A266256

/-- `a(n-2)+4%a(n-2)` -/
def P15653462023959372817.Spec : Prop :=
  ∀ n, (P15653462023959372817.a n : ℤ) = A266256 n

end A266256

/-! ## A266256.P7591130135856604896

`lcm(2, 2*n+1-a(n-1))/2` with `a(0)=1`
-/

namespace A266256.P7591130135856604896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 2 (SequenceMachineLib.roundAway ((2 * n + 1 : ℚ) - a (n - 1))) : ℚ) / 2

end

end A266256.P7591130135856604896

namespace A266256

/-- `lcm(2, 2*n+1-a(n-1))/2` -/
def P7591130135856604896.Spec : Prop :=
  ∀ n, P7591130135856604896.a n = (A266256 n : ℚ)

end A266256

/-! ## A266256.P15249381175419669433

`a(n-2)+and(2, a(n-1))²` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A266256.P15249381175419669433
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 2) + Nat.land 2 (a (n - 1)) ^ 2

end

end A266256.P15249381175419669433

namespace A266256

/-- `a(n-2)+and(2, a(n-1))²` -/
def P15249381175419669433.Spec : Prop :=
  ∀ n, (P15249381175419669433.a n : ℤ) = A266256 n

end A266256

/-! ## A266256.P11207965818241382540

`floor(a(n-2)+(4/a(n-1))²)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A266256.P11207965818241382540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  ⌊(a (n - 2) : ℚ) + (4 / (a (n - 1) : ℚ)) ^ 2⌋

end

end A266256.P11207965818241382540

namespace A266256

/-- `floor(a(n-2)+(4/a(n-1))²)` -/
def P11207965818241382540.Spec : Prop :=
  ∀ n, P11207965818241382540.a n = A266256 n

end A266256

/-! ## A266256.P4129925928975660513

`n+1-Δ[n-1-and(n-1, a(n-1))]` with `a(0)=0`
-/

namespace A266256.P4129925928975660513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n : ℤ) - 1 - Int.land ((n : ℤ) - 1) (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (f1 (n + 1) - f1 n)

end

end A266256.P4129925928975660513

namespace A266256

/-- `n+1-Δ[n-1-and(n-1, a(n-1))]` -/
def P4129925928975660513.Spec : Prop :=
  ∀ n, P4129925928975660513.a n = A266256 n

end A266256

/-! ## A266256.P3377951124858478259

`floor(a(n-2)+a(n-1)^(4-a(n-1)))` with `a(0)=1, a(1)=1`
-/

namespace A266256.P3377951124858478259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌊(a (n - 2) : ℚ) + (a (n - 1) : ℚ) ^ (4 - a (n - 1) : ℤ)⌋

end

end A266256.P3377951124858478259

namespace A266256

/-- `floor(a(n-2)+a(n-1)^(4-a(n-1)))` -/
def P3377951124858478259.Spec : Prop :=
  ∀ n, P3377951124858478259.a n = A266256 n

end A266256

/-!
# A266257: Total number of ON (black) cells after n iterations of the "Rule 11" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266257, the canonical program `A266257.P8456821887197501288` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266257 has offset 0).

The definition of A266257 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266257.P9827690104086925717

`ogf((1+x+3x^3-x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266257.P9827690104086925717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 3, -1] [1, -1, -2, 2, 1, -1] n

end

end A266257.P9827690104086925717

namespace A266257

/-- `ogf((1+x+3x^3-x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P9827690104086925717.Spec : Prop :=
  ∀ n, P9827690104086925717.a n = A266257 n

/-- Found by the tactic `generating_function`. -/
theorem P9827690104086925717.correct : P9827690104086925717.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266257, Nat.add_sub_cancel, A266257.P9827690104086925717.a, A266257.P8456821887197501288.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A266257

/-! ## A266257.P3799422336073471186

`((n+1)²-(-1)^n*(n-1))/2`
-/

namespace A266257.P3799422336073471186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) - (-1) ^ n * ((n : ℤ) - 1) : ℚ) / 2

end

end A266257.P3799422336073471186

namespace A266257

/-- `((n+1)²-(-1)^n*(n-1))/2` -/
def P3799422336073471186.Spec : Prop :=
  ∀ n, P3799422336073471186.a n = (A266257 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P3799422336073471186.correct : P3799422336073471186.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A266257, Nat.add_sub_cancel, A266257.P3799422336073471186.a, A266257.P8456821887197501288.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A266257, Nat.add_sub_cancel, A266257.P3799422336073471186.a, A266257.P8456821887197501288.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A266257

/-! ## A266257.P8456821887197501288

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=9, a(4)=11`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266257

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P8456821887197501288.Spec : Prop :=
  ∀ n, P8456821887197501288.a n = A266257 n

theorem P8456821887197501288.correct : P8456821887197501288.Spec := by
  intro n
  simp only [A266257]

end A266257

/-! ## A266257.P17666530839371489504

`n^(n%2)+∑[n]`
-/

namespace A266257.P17666530839371489504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ (n % 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266257.P17666530839371489504

namespace A266257

/-- `n^(n%2)+∑[n]` -/
def P17666530839371489504.Spec : Prop :=
  ∀ n, (P17666530839371489504.a n : ℤ) = A266257 n

end A266257

/-! ## A266257.P4326033574035183067

`n^and(1, n)+∑[n]`
-/

namespace A266257.P4326033574035183067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.land 1 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266257.P4326033574035183067

namespace A266257

/-- `n^and(1, n)+∑[n]` -/
def P4326033574035183067.Spec : Prop :=
  ∀ n, (P4326033574035183067.a n : ℤ) = A266257 n

end A266257

/-! ## A266257.P8523663513282817546

`gcd(n, or(1, n))+∑[n]`
-/

namespace A266257.P8523663513282817546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (Nat.lor 1 n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266257.P8523663513282817546

namespace A266257

/-- `gcd(n, or(1, n))+∑[n]` -/
def P8523663513282817546.Spec : Prop :=
  ∀ n, (P8523663513282817546.a n : ℤ) = A266257 n

end A266257

/-! ## A266257.P18174878621540219852

`∑[n]+C(n, and(1, n))`
-/

namespace A266257.P18174878621540219852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose n (Nat.land 1 n)

end

end A266257.P18174878621540219852

namespace A266257

/-- `∑[n]+C(n, and(1, n))` -/
def P18174878621540219852.Spec : Prop :=
  ∀ n, (P18174878621540219852.a n : ℤ) = A266257 n

end A266257

/-! ## A266257.P14655260044474109504

`∑[n]+C(n, n²%2)`
-/

namespace A266257.P14655260044474109504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose n (n ^ 2 % 2)

end

end A266257.P14655260044474109504

namespace A266257

/-- `∑[n]+C(n, n²%2)` -/
def P14655260044474109504.Spec : Prop :=
  ∀ n, (P14655260044474109504.a n : ℤ) = A266257 n

end A266257

/-! ## A266257.P16754809389675946811

`C(n, (n+2)%2)+∑[n]`
-/

namespace A266257.P16754809389675946811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n ((n + 2) % 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266257.P16754809389675946811

namespace A266257

/-- `C(n, (n+2)%2)+∑[n]` -/
def P16754809389675946811.Spec : Prop :=
  ∀ n, (P16754809389675946811.a n : ℤ) = A266257 n

end A266257

/-! ## A266257.P13922610437533542080

`∑[xor(1, n)]+lcm(2, n)-n`
-/

namespace A266257.P13922610437533542080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm 2 n : ℕ) : ℤ) - (n : ℤ)

end

end A266257.P13922610437533542080

namespace A266257

/-- `∑[xor(1, n)]+lcm(2, n)-n` -/
def P13922610437533542080.Spec : Prop :=
  ∀ n, P13922610437533542080.a n = A266257 n

end A266257

/-! ## A266257.P8480695583993234044

`C(n, and(1, n))+C(n+1, 2)`
-/

namespace A266257.P8480695583993234044
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Nat.land 1 n) + Nat.choose (n + 1) 2

end

end A266257.P8480695583993234044

namespace A266257

/-- `C(n, and(1, n))+C(n+1, 2)` -/
def P8480695583993234044.Spec : Prop :=
  ∀ n, (P8480695583993234044.a n : ℤ) = A266257 n

end A266257

/-! ## A266257.P7664931782107442750

`floor(∑[n]²/a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A266257.P7664931782107442750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ) / (a (n - 1) : ℚ)⌋

end

end A266257.P7664931782107442750

namespace A266257

/-- `floor(∑[n]²/a(n-1))` -/
def P7664931782107442750.Spec : Prop :=
  ∀ n, P7664931782107442750.a n = A266257 n

end A266257

/-! ## A266257.P16098574479620738549

`∑[xor(2, a(n-2))+2]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A266257.P16098574479620738549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  Nat.xor 2 (f1 (n - 2)) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266257.P16098574479620738549

namespace A266257

/-- `∑[xor(2, a(n-2))+2]` -/
def P16098574479620738549.Spec : Prop :=
  ∀ n, (P16098574479620738549.a n : ℤ) = A266257 n

end A266257

/-! ## A266257.P6145741842699533871

`floor(∑[n^3]/floor(a(n-1)))` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A266257.P6145741842699533871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (a (n - 1) : ℚ)⌋

end

end A266257.P6145741842699533871

namespace A266257

/-- `floor(∑[n^3]/floor(a(n-1)))` -/
def P6145741842699533871.Spec : Prop :=
  ∀ n, P6145741842699533871.a n = A266257 n

end A266257

/-! ## A266257.P12180177944396735871

`∑[n+1]-xor(1, n+1)%(n+1)`
-/

namespace A266257.P12180177944396735871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((Nat.xor 1 (n + 1) % (n + 1) : ℕ) : ℤ)

end

end A266257.P12180177944396735871

namespace A266257

/-- `∑[n+1]-xor(1, n+1)%(n+1)` -/
def P12180177944396735871.Spec : Prop :=
  ∀ n, P12180177944396735871.a n = A266257 n

end A266257

/-! ## A266257.P16624805728671707388

`and(1, n)+∑[2*n]-a(n-1)` with `a(0)=1`
-/

namespace A266257.P16624805728671707388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.land 1 n : ℤ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1))

end

end A266257.P16624805728671707388

namespace A266257

/-- `and(1, n)+∑[2*n]-a(n-1)` -/
def P16624805728671707388.Spec : Prop :=
  ∀ n, P16624805728671707388.a n = A266257 n

end A266257

/-! ## A266257.P12343445270451316328

`and(1, n)-(a(n-1)-∑[2*n])` with `a(0)=1`
-/

namespace A266257.P12343445270451316328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.land 1 n : ℤ) - (a (n - 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))

end

end A266257.P12343445270451316328

namespace A266257

/-- `and(1, n)-(a(n-1)-∑[2*n])` -/
def P12343445270451316328.Spec : Prop :=
  ∀ n, P12343445270451316328.a n = A266257 n

end A266257

/-! ## A266257.P306657482000496385

`∑[a(n-2)+4%a(n-2)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5`
-/

namespace A266257.P306657482000496385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 5] fun n f1 =>
  f1 (n - 2) + 4 % f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266257.P306657482000496385

namespace A266257

/-- `∑[a(n-2)+4%a(n-2)]` -/
def P306657482000496385.Spec : Prop :=
  ∀ n, (P306657482000496385.a n : ℤ) = A266257 n

end A266257

/-! ## A266257.P16094378104150815077

`∑[A266256(n)]`
-/

namespace A266257.P16094378104150815077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266256 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266257.P16094378104150815077

namespace A266257

/-- `∑[A266256(n)]` -/
def P16094378104150815077.Spec : Prop :=
  ∀ n, P16094378104150815077.a n = A266257 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16094378104150815077.correct : P16094378104150815077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266257] [A266257.P16094378104150815077.f1, A266257.P16094378104150815077.a, A266257.P8456821887197501288.a] [A266256, A266256.P3529239228989792605.a]

end A266257

/-! ## A266257.P10015995786815123694

`A128918(n)+n`
-/

namespace A266257.P10015995786815123694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128918 n + (n : ℤ)

end

end A266257.P10015995786815123694

namespace A266257

/-- `A128918(n)+n` -/
def P10015995786815123694.Spec : Prop :=
  ∀ n, P10015995786815123694.a n = A266257 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10015995786815123694.correct : P10015995786815123694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266257] [A266257.P10015995786815123694.a, A266257.P8456821887197501288.a] [A128918, A128918.P8575397873609176070.a]

end A266257

/-!
# A266258: Number of OFF (white) cells in the n-th iteration of the "Rule 11" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266258, the canonical program `A266258.P877769324909583936` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266258 has offset 0).

The definition of A266258 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266258.P11198017062630344233

`ogf((2x+3x^2-2x^3+x^4)/(1-2x^2+x^4))`
-/

namespace A266258.P11198017062630344233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 3, -2, 1] [1, 0, -2, 0, 1] n

end

end A266258.P11198017062630344233

namespace A266258

/-- `ogf((2x+3x^2-2x^3+x^4)/(1-2x^2+x^4))` -/
def P11198017062630344233.Spec : Prop :=
  ∀ n, P11198017062630344233.a n = A266258 n

/-- Found by the tactic `generating_function`. -/
theorem P11198017062630344233.correct : P11198017062630344233.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266258, Nat.add_sub_cancel, A266258.P11198017062630344233.a, A266258.P877769324909583936.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266258

/-! ## A266258.P877769324909583936

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=2, a(4)=7`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266258

/-- `2*a(n-2)-a(n-4)` -/
def P877769324909583936.Spec : Prop :=
  ∀ n, P877769324909583936.a n = A266258 n

theorem P877769324909583936.correct : P877769324909583936.Spec := by
  intro n
  simp only [A266258]

end A266258

/-! ## A266258.P1141550178641537727

`Δ[xor(1, n²)]%Δ[n²]`
-/

namespace A266258.P1141550178641537727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A266258.P1141550178641537727

namespace A266258

/-- `Δ[xor(1, n²)]%Δ[n²]` -/
def P1141550178641537727.Spec : Prop :=
  ∀ n, P1141550178641537727.a n = A266258 n

end A266258

/-! ## A266258.P4274217233889208914

`∑[8*and(1, n)]%Δ[n²]`
-/

namespace A266258.P4274217233889208914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.land 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A266258.P4274217233889208914

namespace A266258

/-- `∑[8*and(1, n)]%Δ[n²]` -/
def P4274217233889208914.Spec : Prop :=
  ∀ n, P4274217233889208914.a n = A266258 n

end A266258

/-! ## A266258.P12620928451190809604

`∑[1-xor(3, a(n-1))]` with `a(0)=0, a(1)=2, a(2)=1`
-/

namespace A266258.P12620928451190809604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1] fun n f1 =>
  1 - Int.xor 3 (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266258.P12620928451190809604

namespace A266258

/-- `∑[1-xor(3, a(n-1))]` -/
def P12620928451190809604.Spec : Prop :=
  ∀ n, P12620928451190809604.a n = A266258 n

end A266258

/-! ## A266258.P9698634777034399189

`xor(1, 2*n-a(n-1))` with `a(0)=0, a(1)=2`
-/

namespace A266258.P9698634777034399189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  Int.xor 1 ((2 * n : ℤ) - a (n - 1))

end

end A266258.P9698634777034399189

namespace A266258

/-- `xor(1, 2*n-a(n-1))` -/
def P9698634777034399189.Spec : Prop :=
  ∀ n, P9698634777034399189.a n = A266258 n

end A266258

/-! ## A266258.P14670384604171034500

`xor(1, n)-a(n-1)+n` with `a(0)=0, a(1)=2`
-/

namespace A266258.P14670384604171034500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (Nat.xor 1 n : ℤ) - a (n - 1) + (n : ℤ)

end

end A266258.P14670384604171034500

namespace A266258

/-- `xor(1, n)-a(n-1)+n` -/
def P14670384604171034500.Spec : Prop :=
  ∀ n, P14670384604171034500.a n = A266258 n

end A266258

/-! ## A266258.P223820793020866573

`∑[8*n%2]%(2*n+1)`
-/

namespace A266258.P223820793020866573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (2 * n + 1)

end

end A266258.P223820793020866573

namespace A266258

/-- `∑[8*n%2]%(2*n+1)` -/
def P223820793020866573.Spec : Prop :=
  ∀ n, (P223820793020866573.a n : ℤ) = A266258 n

end A266258

/-! ## A266258.P17446063199545342430

`C(2*n, gcd(2, a(n-1)))/n` with `a(0)=0, a(1)=2`
-/

namespace A266258.P17446063199545342430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 2] fun n a =>
  (Nat.choose (2 * n) (Int.gcd 2 (SequenceMachineLib.roundAway (a (n - 1)))) : ℚ) / (n : ℚ)

end

end A266258.P17446063199545342430

namespace A266258

/-- `C(2*n, gcd(2, a(n-1)))/n` -/
def P17446063199545342430.Spec : Prop :=
  ∀ n, P17446063199545342430.a n = (A266258 n : ℚ)

end A266258

/-! ## A266258.P8536006322712984366

`fp[n-a(n-2)]-a(n-1)` with `a(0)=0, a(1)=2`
-/

namespace A266258.P8536006322712984366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  (n : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ) - a (n - 1)

end

end A266258.P8536006322712984366

namespace A266258

/-- `fp[n-a(n-2)]-a(n-1)` -/
def P8536006322712984366.Spec : Prop :=
  ∀ n, P8536006322712984366.a n = A266258 n

end A266258

/-! ## A266258.P2132878689094190284

`a(n-2)+4*(n+1)%2` with `a(0)=0, a(1)=2, a(2)=3`
-/

namespace A266258.P2132878689094190284
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 3] fun n a =>
  a (n - 2) + 4 * ((n + 1) % 2)

end

end A266258.P2132878689094190284

namespace A266258

/-- `a(n-2)+4*(n+1)%2` -/
def P2132878689094190284.Spec : Prop :=
  ∀ n, (P2132878689094190284.a n : ℤ) = A266258 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2132878689094190284.correct : P2132878689094190284.Spec := by
  sequence_tactic Tactics.keepers_merged [A266258] [A266258.P2132878689094190284.a, A266258.P877769324909583936.a] []

end A266258

/-! ## A266258.P10421631046770425533

`xor(2, 3*(2*n+1))%(2*n+1)`
-/

namespace A266258.P10421631046770425533
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (3 * (2 * n + 1)) % (2 * n + 1)

end

end A266258.P10421631046770425533

namespace A266258

/-- `xor(2, 3*(2*n+1))%(2*n+1)` -/
def P10421631046770425533.Spec : Prop :=
  ∀ n, (P10421631046770425533.a n : ℤ) = A266258 n

end A266258

/-! ## A266258.P12867280168362062781

`and(2*n+1, -3)-a(n-1)` with `a(0)=0, a(1)=2`
-/

namespace A266258.P12867280168362062781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  Int.land (2 * n + 1 : ℤ) (-3) - a (n - 1)

end

end A266258.P12867280168362062781

namespace A266258

/-- `and(2*n+1, -3)-a(n-1)` -/
def P12867280168362062781.Spec : Prop :=
  ∀ n, P12867280168362062781.a n = A266258 n

end A266258

/-! ## A266258.P7056414920078225804

`a(n-2)+(2%a(n-2))²` with `a(0)=0, a(1)=2, a(2)=3`
-/

namespace A266258.P7056414920078225804
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 3] fun n a =>
  a (n - 2) + (2 % a (n - 2)) ^ 2

end

end A266258.P7056414920078225804

namespace A266258

/-- `a(n-2)+(2%a(n-2))²` -/
def P7056414920078225804.Spec : Prop :=
  ∀ n, (P7056414920078225804.a n : ℤ) = A266258 n

end A266258

/-! ## A266258.P2376141513470876880

`a(n-2)+4%(a(n-2)+2)` with `a(0)=0, a(1)=2, a(2)=3`
-/

namespace A266258.P2376141513470876880
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 3] fun n a =>
  a (n - 2) + 4 % (a (n - 2) + 2)

end

end A266258.P2376141513470876880

namespace A266258

/-- `a(n-2)+4%(a(n-2)+2)` -/
def P2376141513470876880.Spec : Prop :=
  ∀ n, (P2376141513470876880.a n : ℤ) = A266258 n

end A266258

/-! ## A266258.P5060872877270904017

`∑[gcd(5, a(n-2))]-(a(n-1)+n)` with `a(0)=0, a(1)=2`
-/

namespace A266258.P5060872877270904017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  Nat.gcd 5 (f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (a (n - 1) + (n : ℤ))

end

end A266258.P5060872877270904017

namespace A266258

/-- `∑[gcd(5, a(n-2))]-(a(n-1)+n)` -/
def P5060872877270904017.Spec : Prop :=
  ∀ n, P5060872877270904017.a n = A266258 n

end A266258

/-! ## A266258.P12110546528005907732

`Δ[n-1-and(n-1, a(n-1))]+n` with `a(0)=0`
-/

namespace A266258.P12110546528005907732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n : ℤ) - 1 - Int.land ((n : ℤ) - 1) (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A266258.P12110546528005907732

namespace A266258

/-- `Δ[n-1-and(n-1, a(n-1))]+n` -/
def P12110546528005907732.Spec : Prop :=
  ∀ n, P12110546528005907732.a n = A266258 n

end A266258

/-! ## A266258.P10308553765806585566

`A266724(n)+and(1, n)`
-/

namespace A266258.P10308553765806585566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266724 n + (Nat.land 1 n : ℤ)

end

end A266258.P10308553765806585566

namespace A266258

/-- `A266724(n)+and(1, n)` -/
def P10308553765806585566.Spec : Prop :=
  ∀ n, P10308553765806585566.a n = A266258 n

end A266258

/-! ## A266258.P11374964863024136316

`Δ[n²]-A266256(n)`
-/

namespace A266258.P11374964863024136316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A266256 n

end

end A266258.P11374964863024136316

namespace A266258

/-- `Δ[n²]-A266256(n)` -/
def P11374964863024136316.Spec : Prop :=
  ∀ n, P11374964863024136316.a n = A266258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11374964863024136316.correct : P11374964863024136316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266258] [A266258.P11374964863024136316.f1, A266258.P11374964863024136316.a, A266258.P877769324909583936.a] [A266256, A266256.P3529239228989792605.a]

end A266258

/-! ## A266258.P11408319638073691708

`A086970(n)%(2*n+1)`
-/

namespace A266258.P11408319638073691708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A086970 n) (2 * n + 1 : ℤ)

end

end A266258.P11408319638073691708

namespace A266258

/-- `A086970(n)%(2*n+1)` -/
def P11408319638073691708.Spec : Prop :=
  ∀ n, P11408319638073691708.a n = A266258 n

end A266258

/-!
# A266259: Total number of OFF (white) cells after n iterations of the "Rule 11" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266259, the canonical program `A266259.P2810988500606483871` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266259 has offset 0).

The definition of A266259 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266259.P14574136855589202815

`ogf((2x+3x^2-2x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266259.P14574136855589202815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 3, -2, 1] [1, -1, -2, 2, 1, -1] n

end

end A266259.P14574136855589202815

namespace A266259

/-- `ogf((2x+3x^2-2x^3+x^4)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P14574136855589202815.Spec : Prop :=
  ∀ n, P14574136855589202815.a n = A266259 n

end A266259

/-! ## A266259.P7130213115198461621

`((n+1)²+(-1)^n*(n-1))/2`
-/

namespace A266259.P7130213115198461621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) + (-1) ^ n * ((n : ℤ) - 1) : ℚ) / 2

end

end A266259.P7130213115198461621

namespace A266259

/-- `((n+1)²+(-1)^n*(n-1))/2` -/
def P7130213115198461621.Spec : Prop :=
  ∀ n, P7130213115198461621.a n = (A266259 n : ℚ)

end A266259

/-! ## A266259.P15510353960570176509

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=7, a(4)=14`
-/

namespace A266259.P15510353960570176509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5, 7, 14] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A266259.P15510353960570176509

namespace A266259

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P15510353960570176509.Spec : Prop :=
  ∀ n, P15510353960570176509.a n = A266259 n

end A266259

/-! ## A266259.P2810988500606483871

`gcd(n, n%2)+∑[n]`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266259

/-- `gcd(n, n%2)+∑[n]` -/
def P2810988500606483871.Spec : Prop :=
  ∀ n, (P2810988500606483871.a n : ℤ) = A266259 n

theorem P2810988500606483871.correct : P2810988500606483871.Spec := by
  intro n
  simp only [A266259]

end A266259

/-! ## A266259.P8216226663375667135

`C(and(n, -2), 2)+2*n`
-/

namespace A266259.P8216226663375667135
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.land (n : ℤ) (-2)).toNat 2 + 2 * n

end

end A266259.P8216226663375667135

namespace A266259

/-- `C(and(n, -2), 2)+2*n` -/
def P8216226663375667135.Spec : Prop :=
  ∀ n, (P8216226663375667135.a n : ℤ) = A266259 n

end A266259

/-! ## A266259.P1918712100385656158

`C(and(n, -2), 2)+n+n`
-/

namespace A266259.P1918712100385656158
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.land (n : ℤ) (-2)).toNat 2 + n + n

end

end A266259.P1918712100385656158

namespace A266259

/-- `C(and(n, -2), 2)+n+n` -/
def P1918712100385656158.Spec : Prop :=
  ∀ n, (P1918712100385656158.a n : ℤ) = A266259 n

end A266259

/-! ## A266259.P3016891055393389644

`∑[Δ[xor(1, n²)]%Δ[n²]]`
-/

namespace A266259.P3016891055393389644
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n ^ 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266259.P3016891055393389644

namespace A266259

/-- `∑[Δ[xor(1, n²)]%Δ[n²]]` -/
def P3016891055393389644.Spec : Prop :=
  ∀ n, P3016891055393389644.a n = A266259 n

end A266259

/-! ## A266259.P4876016777644869102

`abs(∑[n+1]-n^and(1, n))`
-/

namespace A266259.P4876016777644869102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n ^ Nat.land 1 n : ℤ)|

end

end A266259.P4876016777644869102

namespace A266259

/-- `abs(∑[n+1]-n^and(1, n))` -/
def P4876016777644869102.Spec : Prop :=
  ∀ n, P4876016777644869102.a n = A266259 n

end A266259

/-! ## A266259.P12905267276157199886

`∑[∑[8*and(1, n)]%Δ[n²]]`
-/

namespace A266259.P12905267276157199886
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.land 1 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266259.P12905267276157199886

namespace A266259

/-- `∑[∑[8*and(1, n)]%Δ[n²]]` -/
def P12905267276157199886.Spec : Prop :=
  ∀ n, P12905267276157199886.a n = A266259 n

end A266259

/-! ## A266259.P12718757376894415058

`floor(∑[n]²/a(n-1))` with `a(0)=0, a(1)=2, a(2)=5`
-/

namespace A266259.P12718757376894415058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5] fun n a =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℚ) / (a (n - 1) : ℚ)⌋

end

end A266259.P12718757376894415058

namespace A266259

/-- `floor(∑[n]²/a(n-1))` -/
def P12718757376894415058.Spec : Prop :=
  ∀ n, P12718757376894415058.a n = A266259 n

end A266259

/-! ## A266259.P4063973968856100839

`∑[xor(1, 2*n-a(n-1))]` with `a(0)=0, a(1)=2`
-/

namespace A266259.P4063973968856100839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  Int.xor 1 ((2 * n : ℤ) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266259.P4063973968856100839

namespace A266259

/-- `∑[xor(1, 2*n-a(n-1))]` -/
def P4063973968856100839.Spec : Prop :=
  ∀ n, P4063973968856100839.a n = A266259 n

end A266259

/-! ## A266259.P1112921458751593424

`∑[xor(1, n)+n-a(n-1)]` with `a(0)=0, a(1)=2`
-/

namespace A266259.P1112921458751593424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  (Nat.xor 1 n + n : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266259.P1112921458751593424

namespace A266259

/-- `∑[xor(1, n)+n-a(n-1)]` -/
def P1112921458751593424.Spec : Prop :=
  ∀ n, P1112921458751593424.a n = A266259 n

end A266259

/-! ## A266259.P2741030084356878361

`fp[n-a(n-2)]+a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A266259.P2741030084356878361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  (n : ℤ) - f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + a (n - 2)

end

end A266259.P2741030084356878361

namespace A266259

/-- `fp[n-a(n-2)]+a(n-2)` -/
def P2741030084356878361.Spec : Prop :=
  ∀ n, (P2741030084356878361.a n : ℤ) = A266259 n

end A266259

/-! ## A266259.P14173642390440390949

`a(n-2)+and(2*n+1, -3)` with `a(0)=0, a(1)=2`
-/

namespace A266259.P14173642390440390949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) + Int.land (2 * n + 1 : ℤ) (-3)

end

end A266259.P14173642390440390949

namespace A266259

/-- `a(n-2)+and(2*n+1, -3)` -/
def P14173642390440390949.Spec : Prop :=
  ∀ n, P14173642390440390949.a n = A266259 n

end A266259

/-! ## A266259.P17560395352570845483

`a(n-2)-or(2, -(2*n+1))` with `a(0)=0, a(1)=2`
-/

namespace A266259.P17560395352570845483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) - Int.lor 2 (-(2 * n + 1 : ℤ))

end

end A266259.P17560395352570845483

namespace A266259

/-- `a(n-2)-or(2, -(2*n+1))` -/
def P17560395352570845483.Spec : Prop :=
  ∀ n, P17560395352570845483.a n = A266259 n

end A266259

/-! ## A266259.P2019029368010699165

`∑[a(n-2)+(2%a(n-2))²]` with `a(0)=0, a(1)=2, a(2)=3`
-/

namespace A266259.P2019029368010699165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 3] fun n f1 =>
  f1 (n - 2) + (2 % f1 (n - 2)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266259.P2019029368010699165

namespace A266259

/-- `∑[a(n-2)+(2%a(n-2))²]` -/
def P2019029368010699165.Spec : Prop :=
  ∀ n, (P2019029368010699165.a n : ℤ) = A266259 n

end A266259

/-! ## A266259.P7061502102629527965

`∑[2*n]+and(1, n+1)-a(n-1)` with `a(0)=0`
-/

namespace A266259.P7061502102629527965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + Nat.land 1 (n + 1) : ℕ) : ℤ) - a (n - 1)

end

end A266259.P7061502102629527965

namespace A266259

/-- `∑[2*n]+and(1, n+1)-a(n-1)` -/
def P7061502102629527965.Spec : Prop :=
  ∀ n, P7061502102629527965.a n = A266259 n

end A266259

/-! ## A266259.P4196974052931306048

`a(n-2)+2*n+1-2*and(1, n)` with `a(0)=0, a(1)=2`
-/

namespace A266259.P4196974052931306048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) + (2 * n + 1 : ℤ) - (2 * Nat.land 1 n : ℤ)

end

end A266259.P4196974052931306048

namespace A266259

/-- `a(n-2)+2*n+1-2*and(1, n)` -/
def P4196974052931306048.Spec : Prop :=
  ∀ n, P4196974052931306048.a n = A266259 n

end A266259

/-! ## A266259.P12009877604671501838

`(n+1)²-(∑[2-a(n-1)]+a(n-1))` with `a(0)=0`
-/

namespace A266259.P12009877604671501838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  2 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((n + 1) ^ 2 : ℤ) - (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A266259.P12009877604671501838

namespace A266259

/-- `(n+1)²-(∑[2-a(n-1)]+a(n-1))` -/
def P12009877604671501838.Spec : Prop :=
  ∀ n, P12009877604671501838.a n = A266259 n

end A266259

/-! ## A266259.P12254859010829218158

`∑[A266258(n)]`
-/

namespace A266259.P12254859010829218158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266258 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266259.P12254859010829218158

namespace A266259

/-- `∑[A266258(n)]` -/
def P12254859010829218158.Spec : Prop :=
  ∀ n, P12254859010829218158.a n = A266259 n

end A266259

/-!
# A266265: Product of products of divisors of divisors of n.

The programs for A266265, the canonical program `A266265.P18011338418643426227` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266265 has offset 1).

The definition of A266265 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 239 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266265.P12786276441264793884

`(n+1)^(∏{e}[n+1, C(#+2, 2)]/3)`
-/

namespace A266265.P12786276441264793884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ (((∏ p ∈ Nat.primeFactors (f1 n), Nat.choose (Nat.factorization (f1 n) p + 2) 2 : ℕ) : ℚ) / 3 : ℝ)

end

end A266265.P12786276441264793884

namespace A266265

/-- `(n+1)^(∏{e}[n+1, C(#+2, 2)]/3)` -/
def P12786276441264793884.Spec : Prop :=
  ∀ n, P12786276441264793884.a n = (A266265 (n + 1) : ℝ)

end A266265

/-! ## A266265.P4589928300885860189

`∏{d}[1+n, A007955(#)]`
-/

namespace A266265.P4589928300885860189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A007955 d

end

end A266265.P4589928300885860189

namespace A266265

/-- `∏{d}[1+n, A007955(#)]` -/
def P4589928300885860189.Spec : Prop :=
  ∀ n, P4589928300885860189.a n = A266265 (n + 1)

end A266265

/-! ## A266265.P10299307412722684667

`∏{d}[1+n, sqrt(A062758(#))]`
-/

namespace A266265.P10299307412722684667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), Real.sqrt (A062758 d : ℝ)

end

end A266265.P10299307412722684667

namespace A266265

/-- `∏{d}[1+n, sqrt(A062758(#))]` -/
def P10299307412722684667.Spec : Prop :=
  ∀ n, P10299307412722684667.a n = (A266265 (n + 1) : ℝ)

end A266265

/-! ## A266265.P18011338418643426227

`(n+1)^(A007425(n+1)/3)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A266265

/-- `(n+1)^(A007425(n+1)/3)` -/
def P18011338418643426227.Spec : Prop :=
  ∀ n, P18011338418643426227.a n = (A266265 (n + 1) : ℝ)

end A266265

/-! ## A266265.P635190715580213771

`∏{d}[n+1, #^(A000005(#)/2)]`
-/

namespace A266265.P635190715580213771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), (d : ℝ) ^ ((A000005 d : ℚ) / 2 : ℝ)

end

end A266265.P635190715580213771

namespace A266265

/-- `∏{d}[n+1, #^(A000005(#)/2)]` -/
def P635190715580213771.Spec : Prop :=
  ∀ n, P635190715580213771.a n = (A266265 (n + 1) : ℝ)

end A266265

/-! ## A266265.P16659481947769142406

`A007955(n+1)*A322672(n+1)`
-/

namespace A266265.P16659481947769142406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007955 (n + 1) * A322672 (n + 1)

end

end A266265.P16659481947769142406

namespace A266265

/-- `A007955(n+1)*A322672(n+1)` -/
def P16659481947769142406.Spec : Prop :=
  ∀ n, P16659481947769142406.a n = A266265 (n + 1)

end A266265

/-! ## A266265.P2488326037259896894

`A307101(n+1)/A211776(n+1)`
-/

namespace A266265.P2488326037259896894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A307101 (n + 1) : ℚ) / (A211776 (n + 1) : ℚ)

end

end A266265.P2488326037259896894

namespace A266265

/-- `A307101(n+1)/A211776(n+1)` -/
def P2488326037259896894.Spec : Prop :=
  ∀ n, P2488326037259896894.a n = (A266265 (n + 1) : ℚ)

end A266265

/-! ## A266265.P12925967538626840946

`A211776(n+1)*A323760(n+1)/A323761(n+1)`
-/

namespace A266265.P12925967538626840946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211776 (n + 1) * A323760 (n + 1) : ℚ) / (A323761 (n + 1) : ℚ)

end

end A266265.P12925967538626840946

namespace A266265

/-- `A211776(n+1)*A323760(n+1)/A323761(n+1)` -/
def P12925967538626840946.Spec : Prop :=
  ∀ n, P12925967538626840946.a n = (A266265 (n + 1) : ℚ)

end A266265

/-! ## A266265.P216104355716121608

`A324981(n+1)/A007955(n+1)`
-/

namespace A266265.P216104355716121608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324981 (n + 1) : ℚ) / (A007955 (n + 1) : ℚ)

end

end A266265.P216104355716121608

namespace A266265

/-- `A324981(n+1)/A007955(n+1)` -/
def P216104355716121608.Spec : Prop :=
  ∀ n, P216104355716121608.a n = (A266265 (n + 1) : ℚ)

end A266265

/-! ## A266265.P16285923392677916161

`A325030(n+1)/A206032(n+1)`
-/

namespace A266265.P16285923392677916161
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A325030 (n + 1) : ℚ) / (A206032 (n + 1) : ℚ)

end

end A266265.P16285923392677916161

namespace A266265

/-- `A325030(n+1)/A206032(n+1)` -/
def P16285923392677916161.Spec : Prop :=
  ∀ n, P16285923392677916161.a n = (A266265 (n + 1) : ℚ)

end A266265

/-!
# A266266: Primes p such that p-1 = phi(p) = k*phi(p-k) for some number 1 <= k < p-1.

The programs for A266266, there is no canonical definition to state claims against.
-/

/-! ## A266266.P6173004885412412918

`p?[A266267(n+1)]`
-/

namespace A266266.P6173004885412412918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266267 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A266266.P6173004885412412918

/-! ## A266266.P10881151984594485595

`record[p?[A266267(A025425(n))]]`
-/

namespace A266266.P10881151984594485595
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266267 (A025425 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266266.P10881151984594485595

/-! ## A266266.P10034761935777546608

`p?[record[A266267(A106466(n))]]`
-/

namespace A266266.P10034761935777546608
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266267 (A106466 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A266266.P10034761935777546608

/-! ## A266266.P17450281985507946276

`p?[record[A266267(A236858(n))]]`
-/

namespace A266266.P17450281985507946276
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266267 (A236858 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A266266.P17450281985507946276

/-! ## A266266.P15391773293973098624

`record[A006530(A266267(n+2))]`
-/

namespace A266266.P15391773293973098624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A266267 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266266.P15391773293973098624

/-!
# A266267: Numbers m such that phi(m) = k*phi(m-k) for some number 1 <= k < m - 2.

The programs for A266267, there is no canonical definition to state claims against.
-/

/-! ## A266267.P13154216420717435992

`A196036(A330927(n+1)+1)`
-/

namespace A266267.P13154216420717435992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196036 (A330927 (n + 1) + 1).toNat

end

end A266267.P13154216420717435992

/-! ## A266267.P4415434897536133404

`eq[A008676(A048680(n)), A327778(n)]`
-/

namespace A266267.P4415434897536133404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (A048680 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327778 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A266267.P4415434897536133404

/-! ## A266267.P10050325892291364870

`A327473(n+3)+A006923(A185136(n))`
-/

namespace A266267.P10050325892291364870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327473 (n + 3) + A006923 (A185136 n).toNat

end

end A266267.P10050325892291364870

/-! ## A266267.P423054429946680093

`A399440(A321730(n))+A000961(n+4)`
-/

namespace A266267.P423054429946680093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399440 (A321730 n).toNat + A000961 (n + 4)

end

end A266267.P423054429946680093

/-! ## A266267.P1246110494904087012

`A014376(A003238(n+1))+A000961(n+4)`
-/

namespace A266267.P1246110494904087012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014376 (A003238 (n + 1)).toNat + A000961 (n + 4)

end

end A266267.P1246110494904087012

/-!
# A266268: Numbers n such that phi(n) = 3*phi(n-1).

The programs for A266268, there is no canonical definition to state claims against.
-/

/-! ## A266268.P16017017406582422119

`A067143(n+1)+1`
-/

namespace A266268.P16017017406582422119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067143 (n + 1) + 1

end

end A266268.P16017017406582422119

/-! ## A266268.P13492894901609728985

`or(1, A067143(n-log2(1/2)))`
-/

namespace A266268.P13492894901609728985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A067143 (SequenceMachineLib.roundAway ((n : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat)

end

end A266268.P13492894901609728985

/-! ## A266268.P13172447841803081769

`xor(1, A067143(A328399(2*n)))`
-/

namespace A266268.P13172447841803081769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A067143 (A328399 (2 * n)).toNat)

end

end A266268.P13172447841803081769

/-! ## A266268.P14458917629171938541

`A141310(A067143(n+1))`
-/

namespace A266268.P14458917629171938541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 (A067143 (n + 1)).toNat

end

end A266268.P14458917629171938541

/-! ## A266268.P1510619486533594962

`A004442(A067143(n+1))`
-/

namespace A266268.P1510619486533594962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A067143 (n + 1)).toNat

end

end A266268.P1510619486533594962

/-!
# A266269: a(n) is the smallest number k such that phi(k) >= n*phi(k-1).

The programs for A266269, there is no canonical definition to state claims against.
-/

/-! ## A266269.P9976296498443112840

`A091439(1+n)+1`
-/

namespace A266269.P9976296498443112840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091439 (1 + n) + 1

end

end A266269.P9976296498443112840

/-! ## A266269.P15092405838332393977

`A034386(A091440(n+1))+1`
-/

namespace A266269.P15092405838332393977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 (A091440 (n + 1)).toNat + 1

end

end A266269.P15092405838332393977

/-!
# A266278: Number of legal Go positions on a 2 X n board.

The programs for A266278, the canonical program `A266278.P9319933850514429551` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266278 has offset 1).

The definition of A266278 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266278.P9319933850514429551

`ogf((5+7x-x^2-8x^3-11x^4-7x^5-x^6)/(1-10x+16x^2-31x^3+13x^4-20x^5-2x^6+x^7))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266278

/-- `ogf((5+7x-x^2-8x^3-11x^4-7x^5-x^6)/(1-10x+16x^2-31x^3+13x^4-20x^5-2x^6+x^7))` -/
def P9319933850514429551.Spec : Prop :=
  ∀ n, P9319933850514429551.a n = A266278 (n + 1)

theorem P9319933850514429551.correct : P9319933850514429551.Spec := by
  intro n
  simp only [A266278, Nat.add_sub_cancel]

end A266278

/-! ## A266278.P14817029901110060900

`A356049(∑[n+1]+2)`
-/

namespace A266278.P14817029901110060900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356049 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A266278.P14817029901110060900

namespace A266278

/-- `A356049(∑[n+1]+2)` -/
def P14817029901110060900.Spec : Prop :=
  ∀ n, P14817029901110060900.a n = A266278 (n + 1)

end A266278

/-! ## A266278.P1678152414727977506

`record[A356049(A286237(n+1)+1)]`
-/

namespace A266278.P1678152414727977506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356049 (A286237 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266278.P1678152414727977506

namespace A266278

/-- `record[A356049(A286237(n+1)+1)]` -/
def P1678152414727977506.Spec : Prop :=
  ∀ n, P1678152414727977506.a n = A266278 (n + 1)

end A266278

/-! ## A266278.P16057516421231320019

`record[root(A356049(n+2), A356045(n+1))]`
-/

namespace A266278.P16057516421231320019
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A356049 (n + 2) : ℝ) ^ (1 / (A356045 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266278.P16057516421231320019

namespace A266278

/-- `record[root(A356049(n+2), A356045(n+1))]` -/
def P16057516421231320019.Spec : Prop :=
  ∀ n, P16057516421231320019.a n = (A266278 (n + 1) : ℝ)

end A266278

/-! ## A266278.P1356734287308891498

`A356134(∑[n]+2)`
-/

namespace A266278.P1356734287308891498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356134 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A266278.P1356734287308891498

namespace A266278

/-- `A356134(∑[n]+2)` -/
def P1356734287308891498.Spec : Prop :=
  ∀ n, P1356734287308891498.a n = A266278 (n + 1)

end A266278

/-!
# A266279: Nonnegative integers where all occurring digits occur with equal frequency.

The programs for A266279, there is no canonical definition to state claims against.
-/

/-! ## A266279.P15239057931638068798

`A128752(ceil(A118760(n)/(n+1)))+n`
-/

namespace A266279.P15239057931638068798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128752 ⌈(A118760 n : ℚ) / (n + 1 : ℚ)⌉.toNat + (n : ℤ)

end

end A266279.P15239057931638068798

/-! ## A266279.P9910507444019262345

`2%∑[char[A297065(A208510(n+1))]]+n`
-/

namespace A266279.P9910507444019262345
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297065 (A208510 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 % (∑ j ∈ Finset.range (n + 1), f1 j) + n

end

end A266279.P9910507444019262345

/-! ## A266279.P14000048869469799308

`A003285(A196222(n))+n`
-/

namespace A266279.P14000048869469799308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003285 (A196222 n).toNat + (n : ℤ)

end

end A266279.P14000048869469799308

/-! ## A266279.P16128123815736572860

`A083896(A196222(n)²)+n`
-/

namespace A266279.P16128123815736572860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083896 (A196222 n ^ 2).toNat + (n : ℤ)

end

end A266279.P16128123815736572860

/-! ## A266279.P14854607929580926894

`A221469(A196222(n)²)+n`
-/

namespace A266279.P14854607929580926894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221469 (A196222 n ^ 2).toNat + (n : ℤ)

end

end A266279.P14854607929580926894

/-! ## A266279.P1535255099661123541

`A333382(A196222(round(sqrt(n²+1))))+n`
-/

namespace A266279.P1535255099661123541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333382 (A196222 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat).toNat + (n : ℤ)

end

end A266279.P1535255099661123541

/-! ## A266279.P11291221664073122636

`lt[A035676(n+1), A214262(n+1)]-n`
-/

namespace A266279.P11291221664073122636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035676 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214262 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - (n : ℤ)

end

end A266279.P11291221664073122636

/-! ## A266279.P2252626892782858952

`A005843(n)+A060277(A196222(n))-n`
-/

namespace A266279.P2252626892782858952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + (A060277 (A196222 n).toNat - (n : ℤ))

end

end A266279.P2252626892782858952

/-! ## A266279.P13294696946374605938

`A060277(A196222(n))+gcd(n, A052787(n))`
-/

namespace A266279.P13294696946374605938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060277 (A196222 n).toNat + (Int.gcd (n : ℤ) (A052787 n) : ℤ)

end

end A266279.P13294696946374605938

/-! ## A266279.P14591379845600974229

`A196279(A196222(n))+A028242(2*(n+1))`
-/

namespace A266279.P14591379845600974229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196279 (A196222 n).toNat + A028242 (2 * (n + 1))

end

end A266279.P14591379845600974229

/-! ## A266279.P6206804202833534583

`A276502(n+1)+A217928(n+1)-∑{digits}[A045918(n+1), #]+n`
-/

namespace A266279.P6206804202833534583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276502 (n + 1) + A217928 (n + 1) - ((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℤ) + (n : ℤ)

end

end A266279.P6206804202833534583

/-!
# A266280: Terms in A083115 that are the smallest members of equivalence classes generated by permutation of digits.

The programs for A266280, there is no canonical definition to state claims against.
-/

/-! ## A266280.P10514565160237383409

`∩[A083115(n+1), A266140(n+1)]`
-/

namespace A266280.P10514565160237383409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266280.P10514565160237383409

/-! ## A266280.P1959776373361725549

`∩[A083114(n+1), A266140(n+1)]`
-/

namespace A266280.P1959776373361725549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083114 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266140 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A266280.P1959776373361725549

/-!
# A266282: Triangle read by rows giving successive states of cellular automaton generated by "Rule 13" initiated with a single ON (black) cell.

The programs for A266282, the canonical program `A266282.P9763437976714295326` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266282 has offset 0).

The definition of A266282 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266282.P9763437976714295326

`A266978(n)*A267704(n)`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A266282

/-- `A266978(n)*A267704(n)` -/
def P9763437976714295326.Spec : Prop :=
  ∀ n, P9763437976714295326.a n = A266282 n

theorem P9763437976714295326.correct : P9763437976714295326.Spec := by
  intro n
  simp only [A266282]

end A266282

/-! ## A266282.P5055770056553818678

`A266978(n)*A267814(n)`
-/

namespace A266282.P5055770056553818678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266978 n * A267814 n

end

end A266282.P5055770056553818678

namespace A266282

/-- `A266978(n)*A267814(n)` -/
def P5055770056553818678.Spec : Prop :=
  ∀ n, P5055770056553818678.a n = A266282 n

end A266282

/-! ## A266282.P7260586818895214488

`and(A062557(n), A266978(n))`
-/

namespace A266282.P7260586818895214488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A062557 n) (A266978 n)

end

end A266282.P7260586818895214488

namespace A266282

/-- `and(A062557(n), A266978(n))` -/
def P7260586818895214488.Spec : Prop :=
  ∀ n, P7260586818895214488.a n = A266282 n

end A266282

/-! ## A266282.P6935290451381807736

`A266840(A020703(n+1)-1)`
-/

namespace A266282.P6935290451381807736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266840 (A020703 (n + 1) - 1).toNat

end

end A266282.P6935290451381807736

namespace A266282

/-- `A266840(A020703(n+1)-1)` -/
def P6935290451381807736.Spec : Prop :=
  ∀ n, P6935290451381807736.a n = A266282 n

end A266282

/-! ## A266282.P3408616175029658977

`and(A207629(n+1), A266978(n))`
-/

namespace A266282.P3408616175029658977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A207629 (n + 1)) (A266978 n)

end

end A266282.P3408616175029658977

namespace A266282

/-- `and(A207629(n+1), A266978(n))` -/
def P3408616175029658977.Spec : Prop :=
  ∀ n, P3408616175029658977.a n = A266282 n

end A266282

/-! ## A266282.P12494620093756750791

`C((n+1)²+A384688(n+1), 2)%2`
-/

namespace A266282.P12494620093756750791
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (((n + 1) ^ 2 : ℤ) + A384688 (n + 1)).toNat 2 % 2

end

end A266282.P12494620093756750791

namespace A266282

/-- `C((n+1)²+A384688(n+1), 2)%2` -/
def P12494620093756750791.Spec : Prop :=
  ∀ n, (P12494620093756750791.a n : ℤ) = A266282 n

end A266282

/-! ## A266282.P15855769972581210853

`A266840(A020703(n+2))`
-/

namespace A266282.P15855769972581210853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266840 (A020703 (n + 2)).toNat

end

end A266282.P15855769972581210853

namespace A266282

/-- `A266840(A020703(n+2))` -/
def P15855769972581210853.Spec : Prop :=
  ∀ n, P15855769972581210853.a n = A266282 n

end A266282

/-! ## A266282.P3483803491398040730

`(A001000(n+3)+n)%2`
-/

namespace A266282.P3483803491398040730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001000 (n + 3) + (n : ℤ)) 2

end

end A266282.P3483803491398040730

namespace A266282

/-- `(A001000(n+3)+n)%2` -/
def P3483803491398040730.Spec : Prop :=
  ∀ n, P3483803491398040730.a n = A266282 n

end A266282

/-! ## A266282.P8304478315648133599

`A274923(A000034(n+1)+Δ[A274923(n+2)]+1)`
-/

namespace A266282.P8304478315648133599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274923 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274923 (A000034 (n + 1) + (f1 (n + 1) - f1 n) + 1).toNat

end

end A266282.P8304478315648133599

namespace A266282

/-- `A274923(A000034(n+1)+Δ[A274923(n+2)]+1)` -/
def P8304478315648133599.Spec : Prop :=
  ∀ n, P8304478315648133599.a n = A266282 n

end A266282

/-! ## A266282.P300772185145372169

`A071415(n+3)%2`
-/

namespace A266282.P300772185145372169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071415 (n + 3)) 2

end

end A266282.P300772185145372169

namespace A266282

/-- `A071415(n+3)%2` -/
def P300772185145372169.Spec : Prop :=
  ∀ n, P300772185145372169.a n = A266282 n

end A266282

/-!
# A266283: Binary representation of the n-th iteration of the "Rule 13" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266283, there is no canonical definition to state claims against.
-/

/-! ## A266283.P15090062529798948880

`A007088(A266284(n))`
-/

namespace A266283.P15090062529798948880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A266284 n).toNat

end

end A266283.P15090062529798948880

/-!
# A266284: Decimal representation of the n-th iteration of the "Rule 13" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266284, the canonical program `A266284.P620852147800282954` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266284 has offset 0).

The definition of A266284 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266284.P620852147800282954

`ogf((1+2x-16x^2+64x^3-96x^5)/(1-21x^2+84x^4-64x^6))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266284

/-- `ogf((1+2x-16x^2+64x^3-96x^5)/(1-21x^2+84x^4-64x^6))` -/
def P620852147800282954.Spec : Prop :=
  ∀ n, P620852147800282954.a n = A266284 n

theorem P620852147800282954.correct : P620852147800282954.Spec := by
  intro n
  simp only [A266284]

end A266284

/-! ## A266284.P9319751785762230729

`xor(A002450(A110654(n)), A266516(n))`
-/

namespace A266284.P9319751785762230729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002450 (A110654 n).toNat) (A266516 n)

end

end A266284.P9319751785762230729

namespace A266284

/-- `xor(A002450(A110654(n)), A266516(n))` -/
def P9319751785762230729.Spec : Prop :=
  ∀ n, P9319751785762230729.a n = A266284 n

end A266284

/-! ## A266284.P1267948026619733313

`A266980(n)-Δ[A266980(A052928(n))]`
-/

namespace A266284.P1267948026619733313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266980 (A052928 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266980 n - (f1 (n + 1) - f1 n)

end

end A266284.P1267948026619733313

namespace A266284

/-- `A266980(n)-Δ[A266980(A052928(n))]` -/
def P1267948026619733313.Spec : Prop :=
  ∀ n, P1267948026619733313.a n = A266284 n

end A266284

/-! ## A266284.P3281982174349295678

`and(A266980(n), A267816(n))`
-/

namespace A266284.P3281982174349295678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266980 n) (A267816 n)

end

end A266284.P3281982174349295678

namespace A266284

/-- `and(A266980(n), A267816(n))` -/
def P3281982174349295678.Spec : Prop :=
  ∀ n, P3281982174349295678.a n = A266284 n

end A266284

/-! ## A266284.P9426871457028211446

`and(A266980(n), A288828(2*n+1))`
-/

namespace A266284.P9426871457028211446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266980 n) (A288828 (2 * n + 1))

end

end A266284.P9426871457028211446

namespace A266284

/-- `and(A266980(n), A288828(2*n+1))` -/
def P9426871457028211446.Spec : Prop :=
  ∀ n, P9426871457028211446.a n = A266284 n

end A266284

/-! ## A266284.P11577836117903772137

`or(A266980(n+1), A266980(n))-A266980(n+1)`
-/

namespace A266284.P11577836117903772137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A266980 (n + 1)) (A266980 n) - A266980 (n + 1)

end

end A266284.P11577836117903772137

namespace A266284

/-- `or(A266980(n+1), A266980(n))-A266980(n+1)` -/
def P11577836117903772137.Spec : Prop :=
  ∀ n, P11577836117903772137.a n = A266284 n

end A266284

/-! ## A266284.P10973047585253512963

`and(A266980(n+2), A266980(n))`
-/

namespace A266284.P10973047585253512963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A266980 (n + 2)) (A266980 n)

end

end A266284.P10973047585253512963

namespace A266284

/-- `and(A266980(n+2), A266980(n))` -/
def P10973047585253512963.Spec : Prop :=
  ∀ n, P10973047585253512963.a n = A266284 n

end A266284

/-!
# A266285: Number of ON (black) cells in the n-th iteration of the "Rule 13" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266285, the canonical program `A266285.P10308779610411991571` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266285 has offset 0).

The definition of A266285 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266285.P10791287890170993423

`ogf((1+x+2x^3)/(1-2x^2+x^4))`
-/

namespace A266285.P10791287890170993423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 2] [1, 0, -2, 0, 1] n

end

end A266285.P10791287890170993423

namespace A266285

/-- `ogf((1+x+2x^3)/(1-2x^2+x^4))` -/
def P10791287890170993423.Spec : Prop :=
  ∀ n, P10791287890170993423.a n = A266285 n

end A266285

/-! ## A266285.P8371290859890690755

`2*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4`
-/

namespace A266285.P8371290859890690755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 4] fun n a =>
  2 * a (n - 2) - a (n - 4)

end

end A266285.P8371290859890690755

namespace A266285

/-- `2*a(n-2)-a(n-4)` -/
def P8371290859890690755.Spec : Prop :=
  ∀ n, P8371290859890690755.a n = A266285 n

end A266285

/-! ## A266285.P1682303630092050068

`((-1)^n*(3-2*n)+4*n+1)/4`
-/

namespace A266285.P1682303630092050068
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n * (3 - (2 * n : ℤ)) + (4 * n : ℤ) + 1 : ℚ) / 4

end

end A266285.P1682303630092050068

namespace A266285

/-- `((-1)^n*(3-2*n)+4*n+1)/4` -/
def P1682303630092050068.Spec : Prop :=
  ∀ n, P1682303630092050068.a n = (A266285 n : ℚ)

end A266285

/-! ## A266285.P10308779610411991571

`Δ[gcd(floor(n/2), n)]+n`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266285

/-- `Δ[gcd(floor(n/2), n)]+n` -/
def P10308779610411991571.Spec : Prop :=
  ∀ n, P10308779610411991571.a n = A266285 n

theorem P10308779610411991571.correct : P10308779610411991571.Spec := by
  intro n
  simp only [A266285]

end A266285

/-! ## A266285.P2365789318696010840

`floor(n/2)+n^(n%2)`
-/

namespace A266285.P2365789318696010840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ + (n ^ (n % 2) : ℤ)

end

end A266285.P2365789318696010840

namespace A266285

/-- `floor(n/2)+n^(n%2)` -/
def P2365789318696010840.Spec : Prop :=
  ∀ n, P2365789318696010840.a n = A266285 n

end A266285

/-! ## A266285.P17272146107007731373

`floor(n^and(1, n)+n/2)`
-/

namespace A266285.P17272146107007731373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ Nat.land 1 n : ℚ) + (n : ℚ) / 2⌋

end

end A266285.P17272146107007731373

namespace A266285

/-- `floor(n^and(1, n)+n/2)` -/
def P17272146107007731373.Spec : Prop :=
  ∀ n, P17272146107007731373.a n = A266285 n

end A266285

/-! ## A266285.P4798977679331635457

`floor(n/2)+C(n, and(1, n))`
-/

namespace A266285.P4798977679331635457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ + (Nat.choose n (Nat.land 1 n) : ℤ)

end

end A266285.P4798977679331635457

namespace A266285

/-- `floor(n/2)+C(n, and(1, n))` -/
def P4798977679331635457.Spec : Prop :=
  ∀ n, P4798977679331635457.a n = A266285 n

end A266285

/-! ## A266285.P14840638643304452916

`∑[2-xor(1, a(n-1))]` with `a(0)=1, a(1)=0`
-/

namespace A266285.P14840638643304452916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  2 - Int.xor 1 (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266285.P14840638643304452916

namespace A266285

/-- `∑[2-xor(1, a(n-1))]` -/
def P14840638643304452916.Spec : Prop :=
  ∀ n, P14840638643304452916.a n = A266285 n

end A266285

/-! ## A266285.P9263167785570957336

`∑[∑[ogf((1+x+2x^3)/(1+2x+x^2))]]`
-/

namespace A266285.P9263167785570957336
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 2] [1, 2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266285.P9263167785570957336

namespace A266285

/-- `∑[∑[ogf((1+x+2x^3)/(1+2x+x^2))]]` -/
def P9263167785570957336.Spec : Prop :=
  ∀ n, P9263167785570957336.a n = A266285 n

end A266285

/-! ## A266285.P3259982420719126888

`∑[-(n*(-1)^n)]+xor(1, n)`
-/

namespace A266285.P3259982420719126888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n : ℤ) * (-1) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (Nat.xor 1 n : ℤ)

end

end A266285.P3259982420719126888

namespace A266285

/-- `∑[-(n*(-1)^n)]+xor(1, n)` -/
def P3259982420719126888.Spec : Prop :=
  ∀ n, P3259982420719126888.a n = A266285 n

end A266285

/-! ## A266285.P5338079527615403948

`a(n-2)+2-(-1)^n` with `a(0)=1, a(1)=1`
-/

namespace A266285.P5338079527615403948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + 2 - (-1) ^ n

end

end A266285.P5338079527615403948

namespace A266285

/-- `a(n-2)+2-(-1)^n` -/
def P5338079527615403948.Spec : Prop :=
  ∀ n, P5338079527615403948.a n = A266285 n

end A266285

/-! ## A266285.P10669433972955901897

`2-((-1)^n-a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A266285.P10669433972955901897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 - ((-1) ^ n - a (n - 2))

end

end A266285.P10669433972955901897

namespace A266285

/-- `2-((-1)^n-a(n-2))` -/
def P10669433972955901897.Spec : Prop :=
  ∀ n, P10669433972955901897.a n = A266285 n

end A266285

/-! ## A266285.P1526540859761995158

`or(1, n-1)-a(n-1)+n` with `a(0)=1`
-/

namespace A266285.P1526540859761995158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 ((n : ℤ) - 1) - a (n - 1) + (n : ℤ)

end

end A266285.P1526540859761995158

namespace A266285

/-- `or(1, n-1)-a(n-1)+n` -/
def P1526540859761995158.Spec : Prop :=
  ∀ n, P1526540859761995158.a n = A266285 n

end A266285

/-! ## A266285.P9911444573090477709

`or(1, n-1)-(a(n-1)-n)` with `a(0)=1`
-/

namespace A266285.P9911444573090477709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 ((n : ℤ) - 1) - (a (n - 1) - (n : ℤ))

end

end A266285.P9911444573090477709

namespace A266285

/-- `or(1, n-1)-(a(n-1)-n)` -/
def P9911444573090477709.Spec : Prop :=
  ∀ n, P9911444573090477709.a n = A266285 n

end A266285

/-! ## A266285.P8608471637779344594

`a(n-2)+(2*n+1)%4` with `a(0)=1, a(1)=1`
-/

namespace A266285.P8608471637779344594
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + (2 * n + 1) % 4

end

end A266285.P8608471637779344594

namespace A266285

/-- `a(n-2)+(2*n+1)%4` -/
def P8608471637779344594.Spec : Prop :=
  ∀ n, (P8608471637779344594.a n : ℤ) = A266285 n

end A266285

/-! ## A266285.P17769009986724242844

`2*and(1, n)+a(n-2)+1` with `a(0)=1, a(1)=1`
-/

namespace A266285.P17769009986724242844
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * Nat.land 1 n + (a (n - 2) + 1)

end

end A266285.P17769009986724242844

namespace A266285

/-- `2*and(1, n)+a(n-2)+1` -/
def P17769009986724242844.Spec : Prop :=
  ∀ n, (P17769009986724242844.a n : ℤ) = A266285 n

end A266285

/-! ## A266285.P6144864464945802660

`a(n-2)+gcd(3, (n+1)%2)` with `a(0)=1, a(1)=1`
-/

namespace A266285.P6144864464945802660
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + Nat.gcd 3 ((n + 1) % 2)

end

end A266285.P6144864464945802660

namespace A266285

/-- `a(n-2)+gcd(3, (n+1)%2)` -/
def P6144864464945802660.Spec : Prop :=
  ∀ n, (P6144864464945802660.a n : ℤ) = A266285 n

end A266285

/-! ## A266285.P13782751007100067512

`2*n-char[2*n]-a(n-1)` with `a(0)=1`
-/

namespace A266285.P13782751007100067512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 * n : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 1)

end

end A266285.P13782751007100067512

namespace A266285

/-- `2*n-char[2*n]-a(n-1)` -/
def P13782751007100067512.Spec : Prop :=
  ∀ n, P13782751007100067512.a n = A266285 n

end A266285

/-! ## A266285.P641713745066393819

`Δ[floor((n+2)/a(n-1))]+n` with `a(0)=1, a(1)=2`
-/

namespace A266285.P641713745066393819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  ⌊(n + 2 : ℚ) / (f1 (n - 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A266285.P641713745066393819

namespace A266285

/-- `Δ[floor((n+2)/a(n-1))]+n` -/
def P641713745066393819.Spec : Prop :=
  ∀ n, P641713745066393819.a n = A266285 n

end A266285

/-! ## A266285.P17934691059412536341

`∑[4-a(n-1)]-(a(n-1)+2)` with `a(0)=1`
-/

namespace A266285.P17934691059412536341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (a (n - 1) + 2)

end

end A266285.P17934691059412536341

namespace A266285

/-- `∑[4-a(n-1)]-(a(n-1)+2)` -/
def P17934691059412536341.Spec : Prop :=
  ∀ n, P17934691059412536341.a n = A266285 n

end A266285

/-!
# A266286: Number of OFF (white) cells in the n-th iteration of the "Rule 13" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266286, the canonical program `A266286.P9283112343880469714` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266286 has offset 0).

The definition of A266286 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266286.P5790411965171619781

`ogf((2x+3x^2-x^3)/(1-2x^2+x^4))`
-/

namespace A266286.P5790411965171619781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 3, -1] [1, 0, -2, 0, 1] n

end

end A266286.P5790411965171619781

namespace A266286

/-- `ogf((2x+3x^2-x^3)/(1-2x^2+x^4))` -/
def P5790411965171619781.Spec : Prop :=
  ∀ n, P5790411965171619781.a n = A266286 n

end A266286

/-! ## A266286.P4125810731653766437

`2*a(n-2)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=3`
-/

namespace A266286.P4125810731653766437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 3] fun n a =>
  2 * a (n - 2) - a (n - 4)

end

end A266286.P4125810731653766437

namespace A266286

/-- `2*a(n-2)-a(n-4)` -/
def P4125810731653766437.Spec : Prop :=
  ∀ n, P4125810731653766437.a n = A266286 n

end A266286

/-! ## A266286.P3699830464172759770

`(2*((-1)^n+2)*n-3*(-1)^n+3)/4`
-/

namespace A266286.P3699830464172759770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * ((-1) ^ n + 2) * (n : ℤ) - 3 * (-1) ^ n + 3 : ℚ) / 4

end

end A266286.P3699830464172759770

namespace A266286

/-- `(2*((-1)^n+2)*n-3*(-1)^n+3)/4` -/
def P3699830464172759770.Spec : Prop :=
  ∀ n, P3699830464172759770.a n = (A266286 n : ℚ)

end A266286

/-! ## A266286.P8630191979493498291

`record[xor(1, n²)]%Δ[n²]`
-/

namespace A266286.P8630191979493498291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n ^ 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A266286.P8630191979493498291

namespace A266286

/-- `record[xor(1, n²)]%Δ[n²]` -/
def P8630191979493498291.Spec : Prop :=
  ∀ n, P8630191979493498291.a n = A266286 n

end A266286

/-! ## A266286.P16044009863828089681

`Δ[(n-2)/gcd(2, n)]+n`
-/

namespace A266286.P16044009863828089681
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) / (Nat.gcd 2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℚ)

end

end A266286.P16044009863828089681

namespace A266286

/-- `Δ[(n-2)/gcd(2, n)]+n` -/
def P16044009863828089681.Spec : Prop :=
  ∀ n, P16044009863828089681.a n = (A266286 n : ℚ)

end A266286

/-! ## A266286.P5083896631166348737

`xor(1, (n+1)²)%Δ[n²]`
-/

namespace A266286.P5083896631166348737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.xor 1 ((n + 1) ^ 2) : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A266286.P5083896631166348737

namespace A266286

/-- `xor(1, (n+1)²)%Δ[n²]` -/
def P5083896631166348737.Spec : Prop :=
  ∀ n, P5083896631166348737.a n = A266286 n

end A266286

/-! ## A266286.P9283112343880469714

`∑[xor(1, 2-a(n-1))]` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266286

/-- `∑[xor(1, 2-a(n-1))]` -/
def P9283112343880469714.Spec : Prop :=
  ∀ n, P9283112343880469714.a n = A266286 n

theorem P9283112343880469714.correct : P9283112343880469714.Spec := by
  intro n
  simp only [A266286]

end A266286

/-! ## A266286.P3851733719877730318

`or(1, n)-a(n-1)+n` with `a(0)=0`
-/

namespace A266286.P3851733719877730318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Nat.lor 1 n : ℤ) - a (n - 1) + (n : ℤ)

end

end A266286.P3851733719877730318

namespace A266286

/-- `or(1, n)-a(n-1)+n` -/
def P3851733719877730318.Spec : Prop :=
  ∀ n, P3851733719877730318.a n = A266286 n

end A266286

/-! ## A266286.P17624081691498553376

`or(1, n)-(a(n-1)-n)` with `a(0)=0`
-/

namespace A266286.P17624081691498553376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Nat.lor 1 n : ℤ) - (a (n - 1) - (n : ℤ))

end

end A266286.P17624081691498553376

namespace A266286

/-- `or(1, n)-(a(n-1)-n)` -/
def P17624081691498553376.Spec : Prop :=
  ∀ n, P17624081691498553376.a n = A266286 n

end A266286

/-! ## A266286.P5695224265457014206

`Δ[lcm(2, xor(n, -2))/2]+n`
-/

namespace A266286.P5695224265457014206
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (Int.xor (n : ℤ) (-2)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℚ)

end

end A266286.P5695224265457014206

namespace A266286

/-- `Δ[lcm(2, xor(n, -2))/2]+n` -/
def P5695224265457014206.Spec : Prop :=
  ∀ n, P5695224265457014206.a n = (A266286 n : ℚ)

end A266286

/-! ## A266286.P6629539945759833520

`∑[ogf((x+2x^2)/(1+2x+x^2))]+n`
-/

namespace A266286.P6629539945759833520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2] [1, 2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A266286.P6629539945759833520

namespace A266286

/-- `∑[ogf((x+2x^2)/(1+2x+x^2))]+n` -/
def P6629539945759833520.Spec : Prop :=
  ∀ n, P6629539945759833520.a n = A266286 n

end A266286

/-! ## A266286.P4362940337506728023

`a(n-2)+gcd(3, n%2)` with `a(0)=0, a(1)=2`
-/

namespace A266286.P4362940337506728023
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) + Nat.gcd 3 (n % 2)

end

end A266286.P4362940337506728023

namespace A266286

/-- `a(n-2)+gcd(3, n%2)` -/
def P4362940337506728023.Spec : Prop :=
  ∀ n, (P4362940337506728023.a n : ℤ) = A266286 n

end A266286

/-! ## A266286.P4649327907940816132

`a(n-2)+(-1)^n+2` with `a(0)=0, a(1)=2`
-/

namespace A266286.P4649327907940816132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) + ((-1) ^ n + 2)

end

end A266286.P4649327907940816132

namespace A266286

/-- `a(n-2)+(-1)^n+2` -/
def P4649327907940816132.Spec : Prop :=
  ∀ n, P4649327907940816132.a n = A266286 n

end A266286

/-! ## A266286.P2071126565743414709

`∑[2-(a(n-1)-(-1)^n)]` with `a(0)=0, a(1)=2`
-/

namespace A266286.P2071126565743414709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  2 - (f1 (n - 1) - (-1) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266286.P2071126565743414709

namespace A266286

/-- `∑[2-(a(n-1)-(-1)^n)]` -/
def P2071126565743414709.Spec : Prop :=
  ∀ n, P2071126565743414709.a n = A266286 n

end A266286

/-! ## A266286.P8319673592139168849

`gcd(4, 2*n)-(1-a(n-2))` with `a(0)=0, a(1)=2`
-/

namespace A266286.P8319673592139168849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (Nat.gcd 4 (2 * n) : ℤ) - (1 - a (n - 2))

end

end A266286.P8319673592139168849

namespace A266286

/-- `gcd(4, 2*n)-(1-a(n-2))` -/
def P8319673592139168849.Spec : Prop :=
  ∀ n, P8319673592139168849.a n = A266286 n

end A266286

/-! ## A266286.P6208944474853340765

`∑[C(3, a(n-1))]-a(n-1)` with `a(0)=0, a(1)=2`
-/

namespace A266286.P6208944474853340765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  Nat.choose 3 (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1)

end

end A266286.P6208944474853340765

namespace A266286

/-- `∑[C(3, a(n-1))]-a(n-1)` -/
def P6208944474853340765.Spec : Prop :=
  ∀ n, P6208944474853340765.a n = A266286 n

end A266286

/-! ## A266286.P12457146939327036653

`∑[4-a(n-1)]-a(n-1)` with `a(0)=0, a(1)=2, a(2)=3`
-/

namespace A266286.P12457146939327036653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3] fun n f1 =>
  4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A266286.P12457146939327036653

namespace A266286

/-- `∑[4-a(n-1)]-a(n-1)` -/
def P12457146939327036653.Spec : Prop :=
  ∀ n, P12457146939327036653.a n = A266286 n

end A266286

/-! ## A266286.P13719665963308398117

`or(2, (n+1)*(n-1))%(2*n+1)`
-/

namespace A266286.P13719665963308398117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.lor 2 ((n + 1 : ℤ) * ((n : ℤ) - 1))) (2 * n + 1 : ℤ)

end

end A266286.P13719665963308398117

namespace A266286

/-- `or(2, (n+1)*(n-1))%(2*n+1)` -/
def P13719665963308398117.Spec : Prop :=
  ∀ n, P13719665963308398117.a n = A266286 n

end A266286

/-! ## A266286.P18040588292552320769

`(n+1)%2-a(n-1)+n+n` with `a(0)=0`
-/

namespace A266286.P18040588292552320769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (((n + 1) % 2 : ℕ) : ℤ) - a (n - 1) + (n : ℤ) + (n : ℤ)

end

end A266286.P18040588292552320769

namespace A266286

/-- `(n+1)%2-a(n-1)+n+n` -/
def P18040588292552320769.Spec : Prop :=
  ∀ n, P18040588292552320769.a n = A266286 n

end A266286

/-! ## A266286.P13561525004838735725

`(n-1)%2-(a(n-1)-n-n)` with `a(0)=0`
-/

namespace A266286.P13561525004838735725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod ((n : ℤ) - 1) 2 - (a (n - 1) - (n : ℤ) - (n : ℤ))

end

end A266286.P13561525004838735725

namespace A266286

/-- `(n-1)%2-(a(n-1)-n-n)` -/
def P13561525004838735725.Spec : Prop :=
  ∀ n, P13561525004838735725.a n = A266286 n

end A266286

/-!
# A266287: Total number of OFF (white) cells after n iterations of the "Rule 13" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266287, the canonical program `A266287.P6044776958151205852` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266287 has offset 0).

The definition of A266287 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266287.P11364565159312142704

`ogf((2x+3x^2-x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A266287.P11364565159312142704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 3, -1] [1, -1, -2, 2, 1, -1] n

end

end A266287.P11364565159312142704

namespace A266287

/-- `ogf((2x+3x^2-x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P11364565159312142704.Spec : Prop :=
  ∀ n, P11364565159312142704.a n = A266287 n

end A266287

/-! ## A266287.P17520186164661710845

`(2*n²+5*n+(-1)^n*(n-1)+1)/4`
-/

namespace A266287.P17520186164661710845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n ^ 2 + 5 * n : ℤ) + (-1) ^ n * ((n : ℤ) - 1) + 1 : ℚ) / 4

end

end A266287.P17520186164661710845

namespace A266287

/-- `(2*n²+5*n+(-1)^n*(n-1)+1)/4` -/
def P17520186164661710845.Spec : Prop :=
  ∀ n, P17520186164661710845.a n = (A266287 n : ℚ)

end A266287

/-! ## A266287.P3726538794263532766

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=8, a(4)=14`
-/

namespace A266287.P3726538794263532766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5, 8, 14] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A266287.P3726538794263532766

namespace A266287

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P3726538794263532766.Spec : Prop :=
  ∀ n, P3726538794263532766.a n = A266287 n

end A266287

/-! ## A266287.P6044776958151205852

`ceil(n*(or(1, n)/2+1))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266287

/-- `ceil(n*(or(1, n)/2+1))` -/
def P6044776958151205852.Spec : Prop :=
  ∀ n, P6044776958151205852.a n = A266287 n

theorem P6044776958151205852.correct : P6044776958151205852.Spec := by
  intro n
  simp only [A266287]

end A266287

/-! ## A266287.P16719421943801859497

`round(n*(or(1, n)/2+1))`
-/

namespace A266287.P16719421943801859497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) * ((Nat.lor 1 n : ℚ) / 2 + 1))

end

end A266287.P16719421943801859497

namespace A266287

/-- `round(n*(or(1, n)/2+1))` -/
def P16719421943801859497.Spec : Prop :=
  ∀ n, P16719421943801859497.a n = A266287 n

end A266287

/-! ## A266287.P9754832029968892338

`xor(1, n+2)*ceil(n/2)`
-/

namespace A266287.P9754832029968892338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (n + 2) : ℤ) * ⌈(n : ℚ) / 2⌉

end

end A266287.P9754832029968892338

namespace A266287

/-- `xor(1, n+2)*ceil(n/2)` -/
def P9754832029968892338.Spec : Prop :=
  ∀ n, P9754832029968892338.a n = A266287 n

end A266287

/-! ## A266287.P12916373398121528149

`(xor(1, n)+2)*∑[n%2]`
-/

namespace A266287.P12916373398121528149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 n + 2) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A266287.P12916373398121528149

namespace A266287

/-- `(xor(1, n)+2)*∑[n%2]` -/
def P12916373398121528149.Spec : Prop :=
  ∀ n, (P12916373398121528149.a n : ℤ) = A266287 n

end A266287

/-! ## A266287.P14962335312249942888

`round(n/(and(1, n)+1))+∑[n]`
-/

namespace A266287.P14962335312249942888
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (Nat.land 1 n + 1 : ℚ)) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A266287.P14962335312249942888

namespace A266287

/-- `round(n/(and(1, n)+1))+∑[n]` -/
def P14962335312249942888.Spec : Prop :=
  ∀ n, P14962335312249942888.a n = A266287 n

end A266287

/-! ## A266287.P2916911885240979456

`∑[Δ[(n-2)/gcd(2, n)]+n]`
-/

namespace A266287.P2916911885240979456
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) / (Nat.gcd 2 n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266287.P2916911885240979456

namespace A266287

/-- `∑[Δ[(n-2)/gcd(2, n)]+n]` -/
def P2916911885240979456.Spec : Prop :=
  ∀ n, P2916911885240979456.a n = (A266287 n : ℚ)

end A266287

/-! ## A266287.P18005351567575610247

`∑[∑[xor(1, 2-a(n-1))]]` with `a(0)=0, a(1)=2`
-/

namespace A266287.P18005351567575610247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f2 =>
  Int.xor 1 (2 - f2 (n - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266287.P18005351567575610247

namespace A266287

/-- `∑[∑[xor(1, 2-a(n-1))]]` -/
def P18005351567575610247.Spec : Prop :=
  ∀ n, P18005351567575610247.a n = A266287 n

end A266287

/-! ## A266287.P12007295435082376424

`∑[or(1, n)-a(n-1)+n]` with `a(0)=0`
-/

namespace A266287.P12007295435082376424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (Nat.lor 1 n : ℤ) - f1 (n - 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266287.P12007295435082376424

namespace A266287

/-- `∑[or(1, n)-a(n-1)+n]` -/
def P12007295435082376424.Spec : Prop :=
  ∀ n, P12007295435082376424.a n = A266287 n

end A266287

/-! ## A266287.P589875370998326848

`∑[ogf((2x+3x^2-x^3)/(1-2x^2+x^4))]`
-/

namespace A266287.P589875370998326848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 3, -1] [1, 0, -2, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266287.P589875370998326848

namespace A266287

/-- `∑[ogf((2x+3x^2-x^3)/(1-2x^2+x^4))]` -/
def P589875370998326848.Spec : Prop :=
  ∀ n, P589875370998326848.a n = A266287 n

end A266287

/-! ## A266287.P17468237368550133967

`∑[a(n-2)+(-1)^n+2]` with `a(0)=0, a(1)=2`
-/

namespace A266287.P17468237368550133967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 2) + ((-1) ^ n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266287.P17468237368550133967

namespace A266287

/-- `∑[a(n-2)+(-1)^n+2]` -/
def P17468237368550133967.Spec : Prop :=
  ∀ n, P17468237368550133967.a n = A266287 n

end A266287

/-! ## A266287.P14377884503494973828

`∑[gcd(3, a(n-2))]+a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A266287.P14377884503494973828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  Nat.gcd 3 (f1 (n - 2))

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A266287.P14377884503494973828

namespace A266287

/-- `∑[gcd(3, a(n-2))]+a(n-2)` -/
def P14377884503494973828.Spec : Prop :=
  ∀ n, (P14377884503494973828.a n : ℤ) = A266287 n

end A266287

/-! ## A266287.P9610457002586116077

`∑[2*a(n-2)-a(n-4)]` with `a(0)=0, a(1)=2, a(2)=3, a(3)=3`
-/

namespace A266287.P9610457002586116077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 3] fun n f1 =>
  2 * f1 (n - 2) - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266287.P9610457002586116077

namespace A266287

/-- `∑[2*a(n-2)-a(n-4)]` -/
def P9610457002586116077.Spec : Prop :=
  ∀ n, P9610457002586116077.a n = A266287 n

end A266287

/-! ## A266287.P12643245981347653603

`a(n-2)+and(1, n+1)+2*n` with `a(0)=0, a(1)=2`
-/

namespace A266287.P12643245981347653603
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) + Nat.land 1 (n + 1) + 2 * n

end

end A266287.P12643245981347653603

namespace A266287

/-- `a(n-2)+and(1, n+1)+2*n` -/
def P12643245981347653603.Spec : Prop :=
  ∀ n, (P12643245981347653603.a n : ℤ) = A266287 n

end A266287

/-! ## A266287.P12204436219929690906

`∑[∑[4-a(n-1)]-a(n-1)]` with `a(0)=0, a(1)=2, a(2)=3`
-/

namespace A266287.P12204436219929690906
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3] fun n f2 =>
  4 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266287.P12204436219929690906

namespace A266287

/-- `∑[∑[4-a(n-1)]-a(n-1)]` -/
def P12204436219929690906.Spec : Prop :=
  ∀ n, P12204436219929690906.a n = A266287 n

end A266287

/-! ## A266287.P16869679438376011739

`∑[Δ[or(1, n²)]-∑[2*n]%(2*n+1)]`
-/

namespace A266287.P16869679438376011739
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n ^ 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - (((∑ j ∈ Finset.range (n + 1), f3 j) % (2 * n + 1) : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266287.P16869679438376011739

namespace A266287

/-- `∑[Δ[or(1, n²)]-∑[2*n]%(2*n+1)]` -/
def P16869679438376011739.Spec : Prop :=
  ∀ n, P16869679438376011739.a n = A266287 n

end A266287

/-! ## A266287.P6765192432052823633

`eq[n-1, and(n+1, n-1)]+a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A266287.P6765192432052823633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n a =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + a (n - 2)

end

end A266287.P6765192432052823633

namespace A266287

/-- `eq[n-1, and(n+1, n-1)]+a(n-2)` -/
def P6765192432052823633.Spec : Prop :=
  ∀ n, (P6765192432052823633.a n : ℤ) = A266287 n

end A266287

/-! ## A266287.P10195084699811593656

`∑[A266286(n)]`
-/

namespace A266287.P10195084699811593656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266286 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266287.P10195084699811593656

namespace A266287

/-- `∑[A266286(n)]` -/
def P10195084699811593656.Spec : Prop :=
  ∀ n, P10195084699811593656.a n = A266287 n

end A266287

/-!
# A266288: Expansion of a(q)^2 * (c(q)/3)^3 in powers of q where a(), c() are cubic AGM theta functions.

The programs for A266288, the canonical program `A266288.P2981641528736582152` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266288 has offset 1).

The definition of A266288 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266288.P2981641528736582152

`∑{d}[n+1, A002324(#)*A059377((n+1)/#)]`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A266288

/-- `∑{d}[n+1, A002324(#)*A059377((n+1)/#)]` -/
def P2981641528736582152.Spec : Prop :=
  ∀ n, P2981641528736582152.a n = A266288 (n + 1)

theorem P2981641528736582152.correct : P2981641528736582152.Spec := by
  intro n
  simp only [A266288, Nat.add_sub_cancel]

end A266288

/-! ## A266288.P13786125889555750456

`∑{d}[n+1, A106402(#)*A379833((n+1)/#)]`
-/

namespace A266288.P13786125889555750456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A106402 d * A379833 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A266288.P13786125889555750456

namespace A266288

/-- `∑{d}[n+1, A106402(#)*A379833((n+1)/#)]` -/
def P13786125889555750456.Spec : Prop :=
  ∀ n, P13786125889555750456.a n = A266288 (n + 1)

end A266288

/-!
# A266289: Number of nX2 arrays containing 2 copies of 0..n-1 with no element 1 greater than its north, west or northeast neighbor modulo n and the upper left element equal to 0.

The programs for A266289, there is no canonical definition to state claims against.
-/

/-! ## A266289.P1260224565215307384

`A266291(∑[2+n])`
-/

namespace A266289.P1260224565215307384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266291 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A266289.P1260224565215307384

/-!
# A266290: Number of nX3 arrays containing 3 copies of 0..n-1 with no element 1 greater than its north, west or northeast neighbor modulo n and the upper left element equal to 0.

The programs for A266290, there is no canonical definition to state claims against.
-/

/-! ## A266290.P874624197146679145

`A266291(∑[n+3]+1)`
-/

namespace A266290.P874624197146679145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266291 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A266290.P874624197146679145

/-!
# A266291: T(n,k)=Number of nXk arrays containing k copies of 0..n-1 with no element 1 greater than its north, west or northeast neighbor modulo n and the upper left element equal to 0.

The programs for A266291, there is no canonical definition to state claims against.
-/

/-! ## A266291.P2166170370384115796

`A118088(A266861(n+1))`
-/

namespace A266291.P2166170370384115796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118088 (A266861 (n + 1)).toNat

end

end A266291.P2166170370384115796

/-! ## A266291.P5976313732364557655

`A266878(A331562(A055645(n))+n)`
-/

namespace A266291.P5976313732364557655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266878 (A331562 (A055645 n).toNat + (n : ℤ)).toNat

end

end A266291.P5976313732364557655

/-! ## A266291.P705680178778781586

`A214776(A114327(n)+A077168(n))`
-/

namespace A266291.P705680178778781586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214776 (A114327 n + A077168 n).toNat

end

end A266291.P705680178778781586

/-! ## A266291.P4468507589914182488

`A024375(A058876(n+1))`
-/

namespace A266291.P4468507589914182488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024375 (A058876 (n + 1)).toNat

end

end A266291.P4468507589914182488

/-! ## A266291.P2978220881257983191

`A097576(A266042(n+1))`
-/

namespace A266291.P2978220881257983191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097576 (A266042 (n + 1)).toNat

end

end A266291.P2978220881257983191

/-!
# A266292: Number of 3Xn arrays containing n copies of 0..3-1 with no element 1 greater than its north, west or northeast neighbor modulo 3 and the upper left element equal to 0.

The programs for A266292, there is no canonical definition to state claims against.
-/

/-! ## A266292.P10311334578860422424

`A267392(∑[n+2]+4)`
-/

namespace A266292.P10311334578860422424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267392 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A266292.P10311334578860422424

/-! ## A266292.P17149276800134729475

`record[A010054(n)*A267392(n+3)]`
-/

namespace A266292.P17149276800134729475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A267392 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266292.P17149276800134729475

/-! ## A266292.P14552535940375344464

`record[A103452(n)*A267392(n+4)]`
-/

namespace A266292.P14552535940375344464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103452 n * A267392 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266292.P14552535940375344464

/-! ## A266292.P8297004765727437722

`record[gcd(A267392(n+1), A293293(n))]`
-/

namespace A266292.P8297004765727437722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A267392 (n + 1)) (A293293 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266292.P8297004765727437722

/-! ## A266292.P6564118110085882264

`A266291(A167614(n+1))`
-/

namespace A266292.P6564118110085882264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266291 (A167614 (n + 1)).toNat

end

end A266292.P6564118110085882264

/-!
# A266293: Number of 4Xn arrays containing n copies of 0..4-1 with no element 1 greater than its north, west or northeast neighbor modulo 4 and the upper left element equal to 0.

The programs for A266293, there is no canonical definition to state claims against.
-/

/-! ## A266293.P17034559370511540102

`A266291(A141214(n)+7)`
-/

namespace A266293.P17034559370511540102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266291 (A141214 n + 7).toNat

end

end A266293.P17034559370511540102

/-!
# A266294: Number of 5Xn arrays containing n copies of 0..5-1 with no element 1 greater than its north, west or northeast neighbor modulo 5 and the upper left element equal to 0.

The programs for A266294, there is no canonical definition to state claims against.
-/

/-! ## A266294.P11076585797321417946

`A266291(A167499(n+3))`
-/

namespace A266294.P11076585797321417946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266291 (A167499 (n + 3)).toNat

end

end A266294.P11076585797321417946

/-!
# A266295: 2-free tetranacci sequence beginning 1,3,5,7.

The programs for A266295, the canonical program `A266295.P15302427151285831677` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266295 has offset 1).

The definition of A266295 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266295.P15302427151285831677

`A000265(a(n-1)+a(n-2)+a(n-3)+a(n-4))` with `a(0)=1, a(1)=3, a(2)=5, a(3)=7`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A266295

/-- `A000265(a(n-1)+a(n-2)+a(n-3)+a(n-4))` -/
def P15302427151285831677.Spec : Prop :=
  ∀ n, P15302427151285831677.a n = A266295 (n + 1)

theorem P15302427151285831677.correct : P15302427151285831677.Spec := by
  intro n
  simp only [A266295, Nat.add_sub_cancel]

end A266295

/-!
# A266297: Numbers whose last digit is a square.

The programs for A266297, the canonical program `A266297.P15127227699961619725` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266297 has offset 1).

The definition of A266297 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266297.P15127227699961619725

`ogf((x+3x^2+5x^3+x^4)/(1-x-x^4+x^5))`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266297

/-- `ogf((x+3x^2+5x^3+x^4)/(1-x-x^4+x^5))` -/
def P15127227699961619725.Spec : Prop :=
  ∀ n, P15127227699961619725.a n = A266297 (n + 1)

theorem P15127227699961619725.correct : P15127227699961619725.Spec := by
  intro n
  simp only [A266297, Nat.add_sub_cancel]

end A266297

/-! ## A266297.P12669668048945000313

`10+a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=9`
-/

namespace A266297.P12669668048945000313
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4, 9] fun n a =>
  10 + a (n - 4)

end

end A266297.P12669668048945000313

namespace A266297

/-- `10+a(n-4)` -/
def P12669668048945000313.Spec : Prop :=
  ∀ n, (P12669668048945000313.a n : ℤ) = A266297 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12669668048945000313.correct : P12669668048945000313.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266297, Nat.add_sub_cancel, A266297.P12669668048945000313.a, A266297.P15127227699961619725.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266297

/-! ## A266297.P4543062474562993793

`∑[or(1, a(n-4))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5`
-/

namespace A266297.P4543062474562993793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 5] fun n f1 =>
  Nat.lor 1 (f1 (n - 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266297.P4543062474562993793

namespace A266297

/-- `∑[or(1, a(n-4))]` -/
def P4543062474562993793.Spec : Prop :=
  ∀ n, (P4543062474562993793.a n : ℤ) = A266297 (n + 1)

end A266297

/-! ## A266297.P7571750456870450095

`∑[floor(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5, a(4)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A266297.P7571750456870450095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 5, 1] fun n f1 =>
  f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266297.P7571750456870450095

namespace A266297

/-- `∑[floor(a(n-4))]` -/
def P7571750456870450095.Spec : Prop :=
  ∀ n, (P7571750456870450095.a n : ℤ) = A266297 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7571750456870450095.correct : P7571750456870450095.Spec := by
  sequence_tactic Tactics.keepers_merged [A266297] [A266297.P7571750456870450095.f1, A266297.P7571750456870450095.a, A266297.P15127227699961619725.a] []

end A266297

/-! ## A266297.P297618231264274873

`∑[a(n-4)%6]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5, a(4)=1`
-/

namespace A266297.P297618231264274873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 5, 1] fun n f1 =>
  f1 (n - 4) % 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266297.P297618231264274873

namespace A266297

/-- `∑[a(n-4)%6]` -/
def P297618231264274873.Spec : Prop :=
  ∀ n, (P297618231264274873.a n : ℤ) = A266297 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P297618231264274873.correct : P297618231264274873.Spec := by
  sequence_tactic Tactics.keepers_merged [A266297] [A266297.P297618231264274873.f1, A266297.P297618231264274873.a, A266297.P15127227699961619725.a] []

end A266297

/-! ## A266297.P10557533108786762615

`and(3*n, -3)-and(n, -4)/2`
-/

namespace A266297.P10557533108786762615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (3 * n : ℤ) (-3) : ℚ) - (Int.land (n : ℤ) (-4) : ℚ) / 2

end

end A266297.P10557533108786762615

namespace A266297

/-- `and(3*n, -3)-and(n, -4)/2` -/
def P10557533108786762615.Spec : Prop :=
  ∀ n, P10557533108786762615.a n = (A266297 (n + 1) : ℚ)

end A266297

/-! ## A266297.P6141145115000091483

`∑[a(n-4)^a(n-2)]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5, a(4)=1`
-/

namespace A266297.P6141145115000091483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 5, 1] fun n f1 =>
  f1 (n - 4) ^ f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266297.P6141145115000091483

namespace A266297

/-- `∑[a(n-4)^a(n-2)]` -/
def P6141145115000091483.Spec : Prop :=
  ∀ n, (P6141145115000091483.a n : ℤ) = A266297 (n + 1)

end A266297

/-! ## A266297.P18383541372723111073

`2*A047283(n+1)-n`
-/

namespace A266297.P18383541372723111073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A047283 (n + 1) - (n : ℤ)

end

end A266297.P18383541372723111073

namespace A266297

/-- `2*A047283(n+1)-n` -/
def P18383541372723111073.Spec : Prop :=
  ∀ n, P18383541372723111073.a n = A266297 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P18383541372723111073.correct : P18383541372723111073.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266297, Nat.add_sub_cancel, A266297.P18383541372723111073.a, A266297.P15127227699961619725.a, A047283, A047283.P17203923763404339811.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 3, 5, 1] [1, -1, 0, 0, -1, 1] [1] [1, -1, 0, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266297

/-! ## A266297.P61737271399632745

`2*comp[A047378(n+1)]-n`
-/

namespace A266297.P61737271399632745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047378 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A266297.P61737271399632745

namespace A266297

/-- `2*comp[A047378(n+1)]-n` -/
def P61737271399632745.Spec : Prop :=
  ∀ n, P61737271399632745.a n = A266297 (n + 1)

end A266297

/-! ## A266297.P17941841893503043638

`∑[A006530(a(n-4)!)]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5`
-/

namespace A266297.P17941841893503043638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 5] fun n f1 =>
  A006530 (Nat.factorial (f1 (n - 4)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A266297.P17941841893503043638

namespace A266297

/-- `∑[A006530(a(n-4)!)]` -/
def P17941841893503043638.Spec : Prop :=
  ∀ n, P17941841893503043638.a n = A266297 (n + 1)

end A266297

/-! ## A266297.P3569980118608777768

`2*∑[A000041(a(n-4))]-n` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3`
-/

namespace A266297.P3569980118608777768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2, 3] fun n f1 =>
  A000041 (f1 (n - 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) - (n : ℤ)

end

end A266297.P3569980118608777768

namespace A266297

/-- `2*∑[A000041(a(n-4))]-n` -/
def P3569980118608777768.Spec : Prop :=
  ∀ n, P3569980118608777768.a n = A266297 (n + 1)

end A266297

/-! ## A266297.P13029173084932678861

`A187326(A140201(n))+n`
-/

namespace A266297.P13029173084932678861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187326 (A140201 n).toNat + (n : ℤ)

end

end A266297.P13029173084932678861

namespace A266297

/-- `A187326(A140201(n))+n` -/
def P13029173084932678861.Spec : Prop :=
  ∀ n, P13029173084932678861.a n = A266297 (n + 1)

end A266297

/-! ## A266297.P9447258714413928706

`A112652(n)-A122461(n)`
-/

namespace A266297.P9447258714413928706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112652 n - A122461 n

end

end A266297.P9447258714413928706

namespace A266297

/-- `A112652(n)-A122461(n)` -/
def P9447258714413928706.Spec : Prop :=
  ∀ n, P9447258714413928706.a n = A266297 (n + 1)

end A266297

/-! ## A266297.P15944814291700663816

`A201629(n)+A047269(n+1)`
-/

namespace A266297.P15944814291700663816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201629 n + A047269 (n + 1)

end

end A266297.P15944814291700663816

namespace A266297

/-- `A201629(n)+A047269(n+1)` -/
def P15944814291700663816.Spec : Prop :=
  ∀ n, P15944814291700663816.a n = A266297 (n + 1)

end A266297

/-! ## A266297.P332423084442900577

`A215415(n)+A047403(n+1)`
-/

namespace A266297.P332423084442900577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215415 n + A047403 (n + 1)

end

end A266297.P332423084442900577

namespace A266297

/-- `A215415(n)+A047403(n+1)` -/
def P332423084442900577.Spec : Prop :=
  ∀ n, P332423084442900577.a n = A266297 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P332423084442900577.correct : P332423084442900577.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266297, Nat.add_sub_cancel, A266297.P332423084442900577.a, A266297.P15127227699961619725.a, A047403, A047403.P7199463197471503526.a, A215415, A215415.P10885264764584390891.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 3, 5, 1] [1, -1, 0, 0, -1, 1] [1] [1, -1, 0, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A266297

/-! ## A266297.P998812414479925562

`A112652(n)-2*A002265(n)`
-/

namespace A266297.P998812414479925562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112652 n - 2 * A002265 n

end

end A266297.P998812414479925562

namespace A266297

/-- `A112652(n)-2*A002265(n)` -/
def P998812414479925562.Spec : Prop :=
  ∀ n, P998812414479925562.a n = A266297 (n + 1)

end A266297

/-! ## A266297.P5100636017458108434

`∪[A054967(n+1), A016897(n)]`
-/

namespace A266297.P5100636017458108434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016897 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A266297.P5100636017458108434

namespace A266297

/-- `∪[A054967(n+1), A016897(n)]` -/
def P5100636017458108434.Spec : Prop :=
  ∀ n, (P5100636017458108434.a n : ℤ) = A266297 (n + 1)

end A266297

/-! ## A266297.P8622401143576210028

`∪[A054967(n+1), A017317(n)]`
-/

namespace A266297.P8622401143576210028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017317 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A266297.P8622401143576210028

namespace A266297

/-- `∪[A054967(n+1), A017317(n)]` -/
def P8622401143576210028.Spec : Prop :=
  ∀ n, (P8622401143576210028.a n : ℤ) = A266297 (n + 1)

end A266297

/-! ## A266297.P13842343855004966044

`∪[A054967(n+1), A146763(n)]`
-/

namespace A266297.P13842343855004966044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146763 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A266297.P13842343855004966044

namespace A266297

/-- `∪[A054967(n+1), A146763(n)]` -/
def P13842343855004966044.Spec : Prop :=
  ∀ n, (P13842343855004966044.a n : ℤ) = A266297 (n + 1)

end A266297

/-! ## A266297.P1611950449822227113

`∪[A197652(n+1), A016897(n)]`
-/

namespace A266297.P1611950449822227113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197652 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016897 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A266297.P1611950449822227113

namespace A266297

/-- `∪[A197652(n+1), A016897(n)]` -/
def P1611950449822227113.Spec : Prop :=
  ∀ n, (P1611950449822227113.a n : ℤ) = A266297 (n + 1)

end A266297

/-!
# A266298: Triangle read by rows giving successive states of cellular automaton generated by "Rule 14" initiated with a single ON (black) cell.

The programs for A266298, the canonical program `A266298.P6696412190322879374` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266298 has offset 0).

The definition of A266298 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A266298.P16452524693437855906

`char[∪[1+n², n²]]`
-/

namespace A266298.P16452524693437855906
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A266298.P16452524693437855906

namespace A266298

/-- `char[∪[1+n², n²]]` -/
def P16452524693437855906.Spec : Prop :=
  ∀ n, (P16452524693437855906.a n : ℤ) = A266298 n

end A266298

/-! ## A266298.P14675725119857867396

`char[n%2+col(n)²]`
-/

namespace A266298.P14675725119857867396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + SequenceMachineLib.triCol n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A266298.P14675725119857867396

namespace A266298

/-- `char[n%2+col(n)²]` -/
def P14675725119857867396.Spec : Prop :=
  ∀ n, (P14675725119857867396.a n : ℤ) = A266298 n

end A266298

/-! ## A266298.P3664774700251543874

`or(char[n²+1], char[n²])`
-/

namespace A266298.P3664774700251543874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (if ∃ j, f1 j = n then 1 else 0) (if ∃ j, f2 j = n then 1 else 0)

end

end A266298.P3664774700251543874

namespace A266298

/-- `or(char[n²+1], char[n²])` -/
def P3664774700251543874.Spec : Prop :=
  ∀ n, (P3664774700251543874.a n : ℤ) = A266298 n

end A266298

/-! ## A266298.P14899925015849847425

`char[lt[n-floor(sqrt(n))², 2]]`
-/

namespace A266298.P14899925015849847425
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.sqrt n ^ 2 : ℤ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A266298.P14899925015849847425

namespace A266298

/-- `char[lt[n-floor(sqrt(n))², 2]]` -/
def P14899925015849847425.Spec : Prop :=
  ∀ n, (P14899925015849847425.a n : ℤ) = A266298 n

end A266298

/-! ## A266298.P15009914951849380644

`char[∑[char[2*n]]²-n]`
-/

namespace A266298.P15009914951849380644
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2 : ℕ) : ℤ) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A266298.P15009914951849380644

namespace A266298

/-- `char[∑[char[2*n]]²-n]` -/
def P15009914951849380644.Spec : Prop :=
  ∀ n, (P15009914951849380644.a n : ℤ) = A266298 n

end A266298

/-! ## A266298.P6696412190322879374

`C(abs((-1)^n), n-floor(sqrt(n))²)`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266298

/-- `C(abs((-1)^n), n-floor(sqrt(n))²)` -/
def P6696412190322879374.Spec : Prop :=
  ∀ n, (P6696412190322879374.a n : ℤ) = A266298 n

theorem P6696412190322879374.correct : P6696412190322879374.Spec := by
  intro n
  simp only [A266298]

end A266298

/-! ## A266298.P6828133580016632093

`and(1, A137307(n))`
-/

namespace A266298.P6828133580016632093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A137307 n)

end

end A266298.P6828133580016632093

namespace A266298

/-- `and(1, A137307(n))` -/
def P6828133580016632093.Spec : Prop :=
  ∀ n, P6828133580016632093.a n = A266298 n

end A266298

/-! ## A266298.P6805823496870022974

`round(1/A249111(n))`
-/

namespace A266298.P6805823496870022974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A249111 n : ℚ))

end

end A266298.P6805823496870022974

namespace A266298

/-- `round(1/A249111(n))` -/
def P6805823496870022974.Spec : Prop :=
  ∀ n, P6805823496870022974.a n = A266298 n

end A266298

/-! ## A266298.P11400376084995341664

`round(1/A249307(n))`
-/

namespace A266298.P11400376084995341664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A249307 n : ℚ))

end

end A266298.P11400376084995341664

namespace A266298

/-- `round(1/A249307(n))` -/
def P11400376084995341664.Spec : Prop :=
  ∀ n, P11400376084995341664.a n = A266298 n

end A266298

/-! ## A266298.P18208625291084949172

`floor(γ^A308778(n))`
-/

namespace A266298.P18208625291084949172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.eulerMascheroniConstant ^ (A308778 n : ℤ)⌋

end

end A266298.P18208625291084949172

namespace A266298

/-- `floor(γ^A308778(n))` -/
def P18208625291084949172.Spec : Prop :=
  ∀ n, P18208625291084949172.a n = A266298 n

end A266298

/-! ## A266298.P549838649790489367

`(Δ[A267621(n)]^n)²`
-/

namespace A266298.P549838649790489367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267621 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) - f1 n) ^ n) ^ 2

end

end A266298.P549838649790489367

namespace A266298

/-- `(Δ[A267621(n)]^n)²` -/
def P549838649790489367.Spec : Prop :=
  ∀ n, P549838649790489367.a n = A266298 n

end A266298

/-! ## A266298.P1601159989437082556

`round(1/A071797(n+1))`
-/

namespace A266298.P1601159989437082556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A071797 (n + 1) : ℚ))

end

end A266298.P1601159989437082556

namespace A266298

/-- `round(1/A071797(n+1))` -/
def P1601159989437082556.Spec : Prop :=
  ∀ n, P1601159989437082556.a n = A266298 n

end A266298

/-! ## A266298.P9284113730214791017

`char[n²]+char[A133128(n)]`
-/

namespace A266298.P9284113730214791017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133128 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + (if ∃ j, f2 j = (n : ℤ) then 1 else 0)

end

end A266298.P9284113730214791017

namespace A266298

/-- `char[n²]+char[A133128(n)]` -/
def P9284113730214791017.Spec : Prop :=
  ∀ n, (P9284113730214791017.a n : ℤ) = A266298 n

end A266298

/-! ## A266298.P8297158278542204534

`(1-A267520(n+1))^n`
-/

namespace A266298.P8297158278542204534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A267520 (n + 1)) ^ n

end

end A266298.P8297158278542204534

namespace A266298

/-- `(1-A267520(n+1))^n` -/
def P8297158278542204534.Spec : Prop :=
  ∀ n, P8297158278542204534.a n = A266298 n

end A266298

/-! ## A266298.P12886803297284067266

`A267006((2*n)%(n+2))`
-/

namespace A266298.P12886803297284067266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267006 (2 * n % (n + 2))

end

end A266298.P12886803297284067266

namespace A266298

/-- `A267006((2*n)%(n+2))` -/
def P12886803297284067266.Spec : Prop :=
  ∀ n, P12886803297284067266.a n = A266298 n

end A266298

/-! ## A266298.P17565146573460090870

`A010052(n-a(n-1))` with `a(0)=1`
-/

namespace A266298.P17565146573460090870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A010052 ((n : ℤ) - a (n - 1)).toNat

end

end A266298.P17565146573460090870

namespace A266298

/-- `A010052(n-a(n-1))` -/
def P17565146573460090870.Spec : Prop :=
  ∀ n, P17565146573460090870.a n = A266298 n

end A266298

/-! ## A266298.P16161220108367090345

`2-A169695(n-a(n-1))` with `a(0)=1`
-/

namespace A266298.P16161220108367090345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 - A169695 ((n : ℤ) - a (n - 1)).toNat

end

end A266298.P16161220108367090345

namespace A266298

/-- `2-A169695(n-a(n-1))` -/
def P16161220108367090345.Spec : Prop :=
  ∀ n, P16161220108367090345.a n = A266298 n

end A266298

/-! ## A266298.P11269068399381112338

`and(1, A000005(n-a(n-1)))` with `a(0)=1, a(1)=1`
-/

namespace A266298.P11269068399381112338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.land 1 (A000005 ((n : ℤ) - a (n - 1)).toNat)

end

end A266298.P11269068399381112338

namespace A266298

/-- `and(1, A000005(n-a(n-1)))` -/
def P11269068399381112338.Spec : Prop :=
  ∀ n, P11269068399381112338.a n = A266298 n

end A266298

/-! ## A266298.P3908806559435503236

`A154272(A169782(n+1))`
-/

namespace A266298.P3908806559435503236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154272 (A169782 (n + 1)).toNat

end

end A266298.P3908806559435503236

namespace A266298

/-- `A154272(A169782(n+1))` -/
def P3908806559435503236.Spec : Prop :=
  ∀ n, P3908806559435503236.a n = A266298 n

end A266298

/-!
# A266299: Binary representation of the n-th iteration of the "Rule 14" elementary cellular automaton starting with a single ON (black) cell.

The programs for A266299, the canonical program `A266299.P15328036410869258359` is in `Seq.B000.C041`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A266299 has offset 0).

The definition of A266299 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A266299.P16460048931248955793

`ogf((1+10x)/(1-100x))`
-/

namespace A266299.P16460048931248955793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10] [1, -100] n

end

end A266299.P16460048931248955793

namespace A266299

/-- `ogf((1+10x)/(1-100x))` -/
def P16460048931248955793.Spec : Prop :=
  ∀ n, P16460048931248955793.a n = A266299 n

/-- Found by the tactic `generating_function`. -/
theorem P16460048931248955793.correct : P16460048931248955793.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A266299, Nat.add_sub_cancel, A266299.P16460048931248955793.a, A266299.P15328036410869258359.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A266299

/-! ## A266299.P15328036410869258359

`100*a(n-1)` with `a(0)=1, a(1)=110`

The canonical program, it is in `Seq.B000.C041`.
-/

namespace A266299

/-- `100*a(n-1)` -/
def P15328036410869258359.Spec : Prop :=
  ∀ n, (P15328036410869258359.a n : ℤ) = A266299 n

theorem P15328036410869258359.correct : P15328036410869258359.Spec := by
  intro n
  simp only [A266299]

end A266299

/-! ## A266299.P17340513827920747429

`floor(110*100^(n-1))`
-/

namespace A266299.P17340513827920747429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊110 * (100 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A266299.P17340513827920747429

namespace A266299

/-- `floor(110*100^(n-1))` -/
def P17340513827920747429.Spec : Prop :=
  ∀ n, P17340513827920747429.a n = A266299 n

end A266299

/-! ## A266299.P14929232457666228619

`A003953(2*n)`
-/

namespace A266299.P14929232457666228619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003953 (2 * n)

end

end A266299.P14929232457666228619

namespace A266299

/-- `A003953(2*n)` -/
def P14929232457666228619.Spec : Prop :=
  ∀ n, P14929232457666228619.a n = A266299 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14929232457666228619.correct : P14929232457666228619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266299] [A266299.P14929232457666228619.a, A266299.P15328036410869258359.a] [A003953, A003953.P11623062930079196260.a]

end A266299

/-! ## A266299.P17136791332066647189

`A280368(2*n)`
-/

namespace A266299.P17136791332066647189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280368 (2 * n)

end

end A266299.P17136791332066647189

namespace A266299

/-- `A280368(2*n)` -/
def P17136791332066647189.Spec : Prop :=
  ∀ n, P17136791332066647189.a n = A266299 n

end A266299

/-! ## A266299.P9559092381290027444

`A282003(2*n)`
-/

namespace A266299.P9559092381290027444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282003 (2 * n)

end

end A266299.P9559092381290027444

namespace A266299

/-- `A282003(2*n)` -/
def P9559092381290027444.Spec : Prop :=
  ∀ n, P9559092381290027444.a n = A266299 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9559092381290027444.correct : P9559092381290027444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266299] [A266299.P9559092381290027444.a, A266299.P15328036410869258359.a] [A282003, A282003.P4951618772127714983.a, A178501, A178501.P17615775985067343271.a, A277798, A277798.P12113487240279420772.a]

end A266299

/-! ## A266299.P8270298641446150998

`round(A133383(n)/10)`
-/

namespace A266299.P8270298641446150998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A133383 n : ℚ) / 10)

end

end A266299.P8270298641446150998

namespace A266299

/-- `round(A133383(n)/10)` -/
def P8270298641446150998.Spec : Prop :=
  ∀ n, P8270298641446150998.a n = A266299 n

end A266299

/-! ## A266299.P8588508721065985946

`A281366(8*n+1)`
-/

namespace A266299.P8588508721065985946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281366 (8 * n + 1)

end

end A266299.P8588508721065985946

namespace A266299

/-- `A281366(8*n+1)` -/
def P8588508721065985946.Spec : Prop :=
  ∀ n, P8588508721065985946.a n = A266299 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8588508721065985946.correct : P8588508721065985946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A266299] [A266299.P8588508721065985946.a, A266299.P15328036410869258359.a] [A281366, A281366.P3598353948109780935.a]

end A266299

/-! ## A266299.P6200935261365582750

`record[A280368(abs(3-n))]`
-/

namespace A266299.P6200935261365582750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280368 |3 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A266299.P6200935261365582750

namespace A266299

/-- `record[A280368(abs(3-n))]` -/
def P6200935261365582750.Spec : Prop :=
  ∀ n, P6200935261365582750.a n = A266299 n

end A266299

/-! ## A266299.P6093366810663839234

`A164851(n*Δ[n²])`
-/

namespace A266299.P6093366810663839234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164851 ((n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A266299.P6093366810663839234

namespace A266299

/-- `A164851(n*Δ[n²])` -/
def P6093366810663839234.Spec : Prop :=
  ∀ n, P6093366810663839234.a n = A266299 n

end A266299

