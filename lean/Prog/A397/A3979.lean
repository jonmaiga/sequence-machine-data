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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B008.C001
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A397906: Row sums of triangle A152795.

The programs for A397906, there is no canonical definition to state claims against.
-/

/-! ## A397906.P10335708037905651053

`∑{#}[n, A152795(C(n+1, 2)+#)]`
-/

namespace A397906.P10335708037905651053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A152795 (Nat.choose (n + 1) 2 + k)

end

end A397906.P10335708037905651053

/-! ## A397906.P18254110376774030086

`A183202(A014447(n))`
-/

namespace A397906.P18254110376774030086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183202 (A014447 n).toNat

end

end A397906.P18254110376774030086

/-!
# A397907: Central terms of triangle A152795.

The programs for A397907, there is no canonical definition to state claims against.
-/

/-! ## A397907.P14629631836674471780

`A152795(C(2*n+1, 2)+n)`
-/

namespace A397907.P14629631836674471780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152795 (Nat.choose (2 * n + 1) 2 + n)

end

end A397907.P14629631836674471780

/-! ## A397907.P10511890410222128981

`A152795(∑[4*n])`
-/

namespace A397907.P10511890410222128981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152795 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A397907.P10511890410222128981

/-!
# A397908: a(1) = 1; a(n) = a(n-d(n)) + n - 1 for n > 1, where d(n) = prime(n) - prime(n-1).

The programs for A397908, the canonical program `A397908.P8810744272400262758` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397908 has offset 1).

The definition of A397908 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397908.P8810744272400262758

`n+a(n-A001223(n))` with `a(0)=1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A397908

/-- `n+a(n-A001223(n))` -/
def P8810744272400262758.Spec : Prop :=
  ∀ n, (P8810744272400262758.a n : ℤ) = A397908 (n + 1)

theorem P8810744272400262758.correct : P8810744272400262758.Spec := by
  intro n
  simp only [A397908, Nat.add_sub_cancel]

end A397908

/-! ## A397908.P10691602724751883787

`n+a(n-A075526(n))` with `a(0)=1`
-/

namespace A397908.P10691602724751883787
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n + a ((n : ℤ) - A075526 n).toNat

end

end A397908.P10691602724751883787

namespace A397908

/-- `n+a(n-A075526(n))` -/
def P10691602724751883787.Spec : Prop :=
  ∀ n, (P10691602724751883787.a n : ℤ) = A397908 (n + 1)

end A397908

/-! ## A397908.P956891793844923901

`a(n-Δ[A028815(n)])+n` with `a(0)=1`
-/

namespace A397908.P956891793844923901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ((n : ℤ) - (f1 (n + 1) - f1 n)).toNat + n

end

end A397908.P956891793844923901

namespace A397908

/-- `a(n-Δ[A028815(n)])+n` -/
def P956891793844923901.Spec : Prop :=
  ∀ n, (P956891793844923901.a n : ℤ) = A397908 (n + 1)

end A397908

/-! ## A397908.P8608093786854464512

`a(n-A054541(n+1))+n` with `a(0)=1`
-/

namespace A397908.P8608093786854464512
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ((n : ℤ) - A054541 (n + 1)).toNat + n

end

end A397908.P8608093786854464512

namespace A397908

/-- `a(n-A054541(n+1))+n` -/
def P8608093786854464512.Spec : Prop :=
  ∀ n, (P8608093786854464512.a n : ℤ) = A397908 (n + 1)

end A397908

/-! ## A397908.P14599173483603228207

`a(n-A230849(Δ[n²]))+n` with `a(0)=1`
-/

namespace A397908.P14599173483603228207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ((n : ℤ) - A230849 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat + n

end

end A397908.P14599173483603228207

namespace A397908

/-- `a(n-A230849(Δ[n²]))+n` -/
def P14599173483603228207.Spec : Prop :=
  ∀ n, (P14599173483603228207.a n : ℤ) = A397908 (n + 1)

end A397908

/-! ## A397908.P432707182738161024

`n+a(1+n-A076368(n+1))` with `a(0)=1, a(1)=2`
-/

namespace A397908.P432707182738161024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  n + a ((1 + n : ℤ) - A076368 (n + 1)).toNat

end

end A397908.P432707182738161024

namespace A397908

/-- `n+a(1+n-A076368(n+1))` -/
def P432707182738161024.Spec : Prop :=
  ∀ n, (P432707182738161024.a n : ℤ) = A397908 (n + 1)

end A397908

/-! ## A397908.P17375338477693157466

`a(A000040(n)-A014689(n+1)-1)+n` with `a(0)=1`
-/

namespace A397908.P17375338477693157466
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (A000040 n - A014689 (n + 1) - 1).toNat + n

end

end A397908.P17375338477693157466

namespace A397908

/-- `a(A000040(n)-A014689(n+1)-1)+n` -/
def P17375338477693157466.Spec : Prop :=
  ∀ n, (P17375338477693157466.a n : ℤ) = A397908 (n + 1)

end A397908

/-!
# A397909: Largest prime factor of 1 + (product of first n semiprimes).

The programs for A397909, there is no canonical definition to state claims against.
-/

/-! ## A397909.P3945817447302709298

`A006530(A112141(n)+1)`
-/

namespace A397909.P3945817447302709298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A112141 n + 1).toNat

end

end A397909.P3945817447302709298

/-!
# A397911: Primes p such that the sum of the primes <= p exceeds li(p^2), where li is the logarithmic integral.

The programs for A397911, there is no canonical definition to state claims against.
-/

/-! ## A397911.P17939555206936078520

`A385503(A335972(n+2))`
-/

namespace A397911.P17939555206936078520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385503 (A335972 (n + 2)).toNat

end

end A397911.P17939555206936078520

/-!
# A397912: Number of toroidal n X n binary arrays with exactly n 1's, allowing rotation and/or reflection of rows and/or columns as well as matrix transposition.

The programs for A397912, there is no canonical definition to state claims against.
-/

/-! ## A397912.P12071150362111498778

`A093466(∑[n²])`
-/

namespace A397912.P12071150362111498778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093466 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A397912.P12071150362111498778

/-!
# A397915: Number of labeled loopless simple regular digraphs on n vertices.

The programs for A397915, there is no canonical definition to state claims against.
-/

/-! ## A397915.P17550428365162321272

`∑{#}[n, A364068(C(n+1, 2)+#)]`
-/

namespace A397915.P17550428365162321272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A364068 (Nat.choose (n + 1) 2 + k)

end

end A397915.P17550428365162321272

/-! ## A397915.P12297601615573718930

`A119604(A005595(n))`
-/

namespace A397915.P12297601615573718930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119604 (A005595 n).toNat

end

end A397915.P12297601615573718930

/-!
# A397917: Number of connected bipartite multigraphs with n vertices of maximum degree 3, where the two parts are distinguished.

The programs for A397917, there is no canonical definition to state claims against.
-/

/-! ## A397917.P10307070530840853668

`A206821(A373353(n))+A100196(n)`
-/

namespace A397917.P10307070530840853668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206821 (A373353 n).toNat + A100196 n

end

end A397917.P10307070530840853668

/-! ## A397917.P5041052991485673566

`A335964(A206777(n))+A068051(n+1)`
-/

namespace A397917.P5041052991485673566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335964 (A206777 n).toNat + A068051 (n + 1)

end

end A397917.P5041052991485673566

/-! ## A397917.P2380134571918263068

`A010873(A283053(n+1))+A000081(n+2)`
-/

namespace A397917.P2380134571918263068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A283053 (n + 1)).toNat + A000081 (n + 2)

end

end A397917.P2380134571918263068

/-!
# A397923: Number of nonnegative integer matrices with a total of n rows and columns with each row sum and column sum nonzero and at most n, up to permutations of rows and columns.

The programs for A397923, there is no canonical definition to state claims against.
-/

/-! ## A397923.P9587434041415861947

`A397922(∑[4*n])`
-/

namespace A397923.P9587434041415861947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397922 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A397923.P9587434041415861947

/-!
# A397924: Number of nonnegative integer matrices with a total of n rows and columns with each row sum and column sum nonzero and at most 3, up to permutations of rows and columns.

The programs for A397924, there is no canonical definition to state claims against.
-/

/-! ## A397924.P7111339500823781396

`A397922(eq[3, row(n)-col(n)])`
-/

namespace A397924.P7111339500823781396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397922 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A397924.P7111339500823781396

/-!
# A397925: Number of bicolored multigraphs on n unlabeled vertices with vertex degrees at most 3.

The programs for A397925, there is no canonical definition to state claims against.
-/

/-! ## A397925.P3220868141138974286

`∑[∑[A397924(n)]]`
-/

namespace A397925.P3220868141138974286
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397924 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397925.P3220868141138974286

/-! ## A397925.P16207700070212229580

`A321155(lt[A300946(n), A386823(n+1)]+1)`
-/

namespace A397925.P16207700070212229580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300946 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386823 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321155 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A397925.P16207700070212229580

/-! ## A397925.P5095781975263224330

`A095773(A003683(n+1))`
-/

namespace A397925.P5095781975263224330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095773 (A003683 (n + 1)).toNat

end

end A397925.P5095781975263224330

/-!
# A397926: Array read by antidiagonals: T(n,k) is the number of nonnegative integer matrices with a total of n rows and columns with each row sum and column sum nonzero and at most k, n >= 0, k >= 0.

The programs for A397926, there is no canonical definition to state claims against.
-/

/-! ## A397926.P12479036394311145910

`A023416(A004248(n)%A131482(n+1))`
-/

namespace A397926.P12479036394311145910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (Int.tmod (A004248 n) (A131482 (n + 1))).toNat

end

end A397926.P12479036394311145910

/-! ## A397926.P17125759727351116330

`A333769(A003961(n+1))*A397922(n)`
-/

namespace A397926.P17125759727351116330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333769 (A003961 (n + 1)).toNat * A397922 n

end

end A397926.P17125759727351116330

/-! ## A397926.P13146015454622155371

`lcm(A099837(A038730(3*n+4)), A397922(n))`
-/

namespace A397926.P13146015454622155371
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A099837 (A038730 (3 * n + 4)).toNat) (A397922 n)

end

end A397926.P13146015454622155371

/-!
# A397927: Number of nonnegative integer matrices with a total of n rows and columns with each row sum and column sum nonzero and at most n.

The programs for A397927, there is no canonical definition to state claims against.
-/

/-! ## A397927.P5055444150472323674

`A397926(∑[4*n])`
-/

namespace A397927.P5055444150472323674
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397926 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A397927.P5055444150472323674

/-!
# A397928: Number of nonnegative integer matrices with a total of n rows and columns with each row sum and column sum nonzero and at most 2.

The programs for A397928, there is no canonical definition to state claims against.
-/

/-! ## A397928.P10986329663294420418

`A397926(∑[n+3])`
-/

namespace A397928.P10986329663294420418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397926 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A397928.P10986329663294420418

/-!
# A397929: Number of nonnegative integer matrices with a total of n rows and columns with each row sum and column sum nonzero and at most 3.

The programs for A397929, there is no canonical definition to state claims against.
-/

/-! ## A397929.P5142675114139455807

`A397926(A141214(n+1)-1)`
-/

namespace A397929.P5142675114139455807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397926 (A141214 (n + 1) - 1).toNat

end

end A397929.P5142675114139455807

/-!
# A397930: Array read by antidiagonals: T(n,k) is the number of n X n symmetric nonnegative integer matrices with each row sum nonzero and at most k, n >= 0, k >= 0.

The programs for A397930, there is no canonical definition to state claims against.
-/

/-! ## A397930.P10939735338937559971

`A261780(n)+A033886(A059922(n))`
-/

namespace A397930.P10939735338937559971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261780 n + A033886 (A059922 n).toNat

end

end A397930.P10939735338937559971

/-! ## A397930.P6837160377297217995

`A398099(n)+A065937(A008277(n+1))`
-/

namespace A397930.P6837160377297217995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398099 n + A065937 (A008277 (n + 1)).toNat

end

end A397930.P6837160377297217995

/-! ## A397930.P6160809646285553586

`A214776(n)-A072401(A214776(3*n))`
-/

namespace A397930.P6160809646285553586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214776 n - A072401 (A214776 (3 * n)).toNat

end

end A397930.P6160809646285553586

/-! ## A397930.P11016557895137314098

`A214776(n)-A156660(A006927(n))`
-/

namespace A397930.P11016557895137314098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214776 n - A156660 (A006927 n).toNat

end

end A397930.P11016557895137314098

/-! ## A397930.P1717332485757766426

`and(A381590(A001405(n)), A381603(n))`
-/

namespace A397930.P1717332485757766426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A381590 (A001405 n).toNat) (A381603 n)

end

end A397930.P1717332485757766426

/-!
# A397931: Number of n X n symmetric nonnegative integer matrices with each row sum nonzero and at most n.

The programs for A397931, there is no canonical definition to state claims against.
-/

/-! ## A397931.P6742583199007714124

`A397930(∑[4*n])`
-/

namespace A397931.P6742583199007714124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397930 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A397931.P6742583199007714124

/-!
# A397932: Numbers k that are neither squarefree nor powerful such that rad(k)*omega(k) = k, where rad = A007947 and omega = A001221.

The programs for A397932, there is no canonical definition to state claims against.
-/

/-! ## A397932.P11340264652413151707

`filter[A397221(1+n), A005171(#)]`
-/

namespace A397932.P11340264652413151707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A397932.P11340264652413151707

/-! ## A397932.P17676149093547554240

`filter[A397221(1+n), A065202(#)]`
-/

namespace A397932.P17676149093547554240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065202 (f1 j).toNat = 1) n)

end

end A397932.P17676149093547554240

/-! ## A397932.P97537082624713828

`filter[A397221(n+1), A066247(#)]`
-/

namespace A397932.P97537082624713828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A397932.P97537082624713828

/-! ## A397932.P15480440187715833609

`filter[A397221(n+1), A087049(#)]`
-/

namespace A397932.P15480440187715833609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A397932.P15480440187715833609

/-! ## A397932.P9102281310234066747

`filter[A397221(n+1), A202238(#)]`
-/

namespace A397932.P9102281310234066747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A397932.P9102281310234066747

/-! ## A397932.P1981022002691972126

`filter[A397221(n+1), A355447(#)]`
-/

namespace A397932.P1981022002691972126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A397932.P1981022002691972126

/-! ## A397932.P4729780836604652897

`filter[A397221(n+1), A359466(#)]`
-/

namespace A397932.P4729780836604652897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359466 (f1 j).toNat = 1) n)

end

end A397932.P4729780836604652897

/-! ## A397932.P134577336850239786

`filter[A397221(n+1), A359467(#)]`
-/

namespace A397932.P134577336850239786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359467 (f1 j).toNat = 1) n)

end

end A397932.P134577336850239786

/-! ## A397932.P13918175033417319075

`filter[A397221(n+1), A359469(#)]`
-/

namespace A397932.P13918175033417319075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359469 (f1 j).toNat = 1) n)

end

end A397932.P13918175033417319075

/-! ## A397932.P14198538998135922973

`∩[A013929(n+1), A397221(n+1)]`
-/

namespace A397932.P14198538998135922973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P14198538998135922973

/-! ## A397932.P16256836476314474563

`∩[A082293(n+1), A397221(n+1)]`
-/

namespace A397932.P16256836476314474563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082293 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P16256836476314474563

/-! ## A397932.P5915977797018926322

`∩[A070011(n+1), A397221(n+1)]`
-/

namespace A397932.P5915977797018926322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P5915977797018926322

/-! ## A397932.P7437620597041159692

`∩[A074661(n+1), A397221(n+1)]`
-/

namespace A397932.P7437620597041159692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074661 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P7437620597041159692

/-! ## A397932.P15740985813970772504

`∩[A112769(n+1), A397221(n+1)]`
-/

namespace A397932.P15740985813970772504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112769 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P15740985813970772504

/-! ## A397932.P2066221424689540849

`∩[A065201(n+1), A397221(n+1)]`
-/

namespace A397932.P2066221424689540849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P2066221424689540849

/-! ## A397932.P14162346364928568261

`∩[A051144(n+1), A397221(n+1)]`
-/

namespace A397932.P14162346364928568261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P14162346364928568261

/-! ## A397932.P10678913204033182250

`∩[A059404(n+1), A397221(n+1)]`
-/

namespace A397932.P10678913204033182250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P10678913204033182250

/-! ## A397932.P2859250423368152479

`∩[A126706(n+1), A397221(n+1)]`
-/

namespace A397932.P2859250423368152479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P2859250423368152479

/-! ## A397932.P10856193517164045746

`∩[A049199(n+1), A397221(n+1)]`
-/

namespace A397932.P10856193517164045746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049199 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P10856193517164045746

/-! ## A397932.P5636667777222313370

`∩[A080756(n+1), A397221(n+1)]`
-/

namespace A397932.P5636667777222313370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080756 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397932.P5636667777222313370

/-!
# A397933: Numbers k that are neither squarefree nor powerful such that rad(k)*bigomega(k) = k, where rad = A007947 and bigomega = A001222.

The programs for A397933, there is no canonical definition to state claims against.
-/

/-! ## A397933.P17014600660180064845

`filter[A396594(1+n), A355447(#)]`
-/

namespace A397933.P17014600660180064845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A397933.P17014600660180064845

/-! ## A397933.P7757993585962345635

`filter[A396594(1+n), A202238(#)]`
-/

namespace A397933.P7757993585962345635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A397933.P7757993585962345635

/-! ## A397933.P15275827706550851151

`filter[A396594(1+n), A337383(#)]`
-/

namespace A397933.P15275827706550851151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A337383 (f1 j).toNat = 1) n)

end

end A397933.P15275827706550851151

/-! ## A397933.P16823580795242386670

`filter[A396594(n+1), A389905(#)]`
-/

namespace A397933.P16823580795242386670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (f1 j).toNat = 1) n)

end

end A397933.P16823580795242386670

/-! ## A397933.P1927133760883709877

`∩[A337381(n+1), A396594(n+1)]`
-/

namespace A397933.P1927133760883709877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337381 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P1927133760883709877

/-! ## A397933.P4562283017870526698

`∩[A392815(n+1), A396594(n+1)]`
-/

namespace A397933.P4562283017870526698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392815 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P4562283017870526698

/-! ## A397933.P4809852274447692196

`∩[A046790(n+1), A396594(n+1)]`
-/

namespace A397933.P4809852274447692196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046790 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P4809852274447692196

/-! ## A397933.P649953984336953352

`∩[A242416(n+1), A396594(n+1)]`
-/

namespace A397933.P649953984336953352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242416 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P649953984336953352

/-! ## A397933.P4432908036454284607

`∩[A375934(n+1), A396594(n+1)]`
-/

namespace A397933.P4432908036454284607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375934 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P4432908036454284607

/-! ## A397933.P3300582970638864504

`∩[A323055(n+1), A396594(n+1)]`
-/

namespace A397933.P3300582970638864504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323055 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P3300582970638864504

/-! ## A397933.P8125424397050101842

`∩[A389227(n+1), A396594(n+1)]`
-/

namespace A397933.P8125424397050101842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389227 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P8125424397050101842

/-! ## A397933.P36122701612393213

`∩[A332785(n+1), A396594(n+1)]`
-/

namespace A397933.P36122701612393213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P36122701612393213

/-! ## A397933.P7316326727436485185

`∩[A317616(n+1), A396594(n+1)]`
-/

namespace A397933.P7316326727436485185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317616 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P7316326727436485185

/-! ## A397933.P13400875257230995774

`∩[A390055(n+1), A396594(n+1)]`
-/

namespace A397933.P13400875257230995774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390055 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P13400875257230995774

/-! ## A397933.P8219614835708380993

`∩[A303946(n+1), A396594(n+1)]`
-/

namespace A397933.P8219614835708380993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P8219614835708380993

/-! ## A397933.P1391894685705514178

`∩[A051144(n+1), A396594(n+1)]`
-/

namespace A397933.P1391894685705514178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P1391894685705514178

/-! ## A397933.P6614014098672523149

`∩[A383080(n+1), A396594(n+1)]`
-/

namespace A397933.P6614014098672523149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383080 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P6614014098672523149

/-! ## A397933.P15810508382228619110

`∩[A059404(n+1), A396594(n+1)]`
-/

namespace A397933.P15810508382228619110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P15810508382228619110

/-! ## A397933.P2273442362299879399

`∩[A192690(n+1), A396594(n+1)]`
-/

namespace A397933.P2273442362299879399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192690 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P2273442362299879399

/-! ## A397933.P15376306194290530590

`∩[A126706(n+1), A396594(n+1)]`
-/

namespace A397933.P15376306194290530590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A397933.P15376306194290530590

/-!
# A397936: a(n) = floor(3*7^n/4).

The programs for A397936, the canonical program `A397936.P6278991263813186484` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397936 has offset 0).

The definition of A397936 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(3*7^n/4)` (program `A397936.P6278991263813186484`, by `A397936.P6278991263813186484.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A397936.P2515360160835739151

`ogf((5x+x^2)/(1-7x-x^2+7x^3))`
-/

namespace A397936.P2515360160835739151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 1] [1, -7, -1, 7] n

end

end A397936.P2515360160835739151

namespace A397936

/-- `ogf((5x+x^2)/(1-7x-x^2+7x^3))` -/
def P2515360160835739151.Spec : Prop :=
  ∀ n, P2515360160835739151.a n = A397936 n

end A397936

/-! ## A397936.P2268136232110504826

`7*a(n-1)+3-2*(-1)^n` with `a(0)=0`
-/

namespace A397936.P2268136232110504826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  7 * a (n - 1) + 3 - 2 * (-1) ^ n

end

end A397936.P2268136232110504826

namespace A397936

/-- `7*a(n-1)+3-2*(-1)^n` -/
def P2268136232110504826.Spec : Prop :=
  ∀ n, P2268136232110504826.a n = A397936 n

end A397936

/-! ## A397936.P10492745366120635262

`A083232(n)-(1+(-1)^n)/2`
-/

namespace A397936.P10492745366120635262
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083232 n : ℚ) - (1 + (-1) ^ n : ℚ) / 2

end

end A397936.P10492745366120635262

namespace A397936

/-- `A083232(n)-(1+(-1)^n)/2` -/
def P10492745366120635262.Spec : Prop :=
  ∀ n, P10492745366120635262.a n = (A397936 n : ℚ)

end A397936

/-! ## A397936.P6278991263813186484

`floor(3*7^n/4)`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397936

/-- `floor(3*7^n/4)` -/
def P6278991263813186484.Spec : Prop :=
  ∀ n, P6278991263813186484.a n = A397936 n

theorem P6278991263813186484.correct : P6278991263813186484.Spec := by
  intro n
  simp only [A397936]

end A397936

/-! ## A397936.P6465764695576679510

`A083232(n)-(n+1)%2`
-/

namespace A397936.P6465764695576679510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083232 n - (((n + 1) % 2 : ℕ) : ℤ)

end

end A397936.P6465764695576679510

namespace A397936

/-- `A083232(n)-(n+1)%2` -/
def P6465764695576679510.Spec : Prop :=
  ∀ n, P6465764695576679510.a n = A397936 n

end A397936

/-! ## A397936.P5012934172736173855

`Δ[A015552(n)]-A059841(n)`
-/

namespace A397936.P5012934172736173855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015552 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A059841 n

end

end A397936.P5012934172736173855

namespace A397936

/-- `Δ[A015552(n)]-A059841(n)` -/
def P5012934172736173855.Spec : Prop :=
  ∀ n, P5012934172736173855.a n = A397936 n

end A397936

/-!
# A397937: a(n) = floor(7^n/4).

The programs for A397937, the canonical program `A397937.P17930148176934407746` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397937 has offset 0).

The definition of A397937 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(7^n/4)` (program `A397937.P17930148176934407746`, by `A397937.P17930148176934407746.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A397937.P1386056279282190697

`ogf((x+5x^2)/(1-7x-x^2+7x^3))`
-/

namespace A397937.P1386056279282190697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5] [1, -7, -1, 7] n

end

end A397937.P1386056279282190697

namespace A397937

/-- `ogf((x+5x^2)/(1-7x-x^2+7x^3))` -/
def P1386056279282190697.Spec : Prop :=
  ∀ n, P1386056279282190697.a n = A397937 n

end A397937

/-! ## A397937.P8096916523557623782

`7*a(n-1)+3+2*(-1)^n` with `a(0)=0`
-/

namespace A397937.P8096916523557623782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  7 * a (n - 1) + 3 + 2 * (-1) ^ n

end

end A397937.P8096916523557623782

namespace A397937

/-- `7*a(n-1)+3+2*(-1)^n` -/
def P8096916523557623782.Spec : Prop :=
  ∀ n, P8096916523557623782.a n = A397937 n

end A397937

/-! ## A397937.P17930148176934407746

`floor(7^n/4)`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397937

/-- `floor(7^n/4)` -/
def P17930148176934407746.Spec : Prop :=
  ∀ n, P17930148176934407746.a n = A397937 n

theorem P17930148176934407746.correct : P17930148176934407746.Spec := by
  intro n
  simp only [A397937]

end A397937

/-! ## A397937.P11486811387933092297

`floor(∑[7*a(n-1)]/2)` with `a(0)=0, a(1)=3`
-/

namespace A397937.P11486811387933092297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  7 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌋

end

end A397937.P11486811387933092297

namespace A397937

/-- `floor(∑[7*a(n-1)]/2)` -/
def P11486811387933092297.Spec : Prop :=
  ∀ n, P11486811387933092297.a n = A397937 n

end A397937

/-! ## A397937.P17625287393113917668

`ceil(A034494(n)/2)-1`
-/

namespace A397937.P17625287393113917668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A034494 n : ℚ) / 2⌉ - 1

end

end A397937.P17625287393113917668

namespace A397937

/-- `ceil(A034494(n)/2)-1` -/
def P17625287393113917668.Spec : Prop :=
  ∀ n, P17625287393113917668.a n = A397937 n

end A397937

/-! ## A397937.P8613838220437067253

`ceil(A000420(n)/4)-1`
-/

namespace A397937.P8613838220437067253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000420 n : ℚ) / 4⌉ - 1

end

end A397937.P8613838220437067253

namespace A397937

/-- `ceil(A000420(n)/4)-1` -/
def P8613838220437067253.Spec : Prop :=
  ∀ n, P8613838220437067253.a n = A397937 n

end A397937

/-! ## A397937.P8601999288460291012

`A024075(n)-A397936(n)`
-/

namespace A397937.P8601999288460291012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024075 n - A397936 n

end

end A397937.P8601999288460291012

namespace A397937

/-- `A024075(n)-A397936(n)` -/
def P8601999288460291012.Spec : Prop :=
  ∀ n, P8601999288460291012.a n = A397937 n

end A397937

/-! ## A397937.P6817559715213510519

`A397936(n+1)%(A024075(n)+1)`
-/

namespace A397937.P6817559715213510519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A397936 (n + 1)) (A024075 n + 1)

end

end A397937.P6817559715213510519

namespace A397937

/-- `A397936(n+1)%(A024075(n)+1)` -/
def P6817559715213510519.Spec : Prop :=
  ∀ n, P6817559715213510519.a n = A397937 n

end A397937

/-!
# A397948: G.f. A(x) satisfies A(x) = 1 + x * A(x^4/(1 - x)^4) / (1 - x)^3.

The programs for A397948, there is no canonical definition to state claims against.
-/

/-! ## A397948.P12698559298156886312

`A002024(A362967(n)+A036487(n))`
-/

namespace A397948.P12698559298156886312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A362967 n + A036487 n).toNat

end

end A397948.P12698559298156886312

/-! ## A397948.P11919266215779843003

`A038505(A032555(n+1)+A000007(n))`
-/

namespace A397948.P11919266215779843003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038505 (A032555 (n + 1) + A000007 n).toNat

end

end A397948.P11919266215779843003

/-! ## A397948.P15703366574457835334

`A160498(A006074(n+1))+A038505(n+1)`
-/

namespace A397948.P15703366574457835334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160498 (A006074 (n + 1)).toNat + A038505 (n + 1)

end

end A397948.P15703366574457835334

/-!
# A397951: Number of tilings of a 4 X n rectangle using L and T tetrominoes that are indecomposable with respect to the second dimension.

The programs for A397951, the canonical program `A397951.P3669488581701964349` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397951 has offset 0).

The definition of A397951 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397951.P3669488581701964349

`ogf((2x^2+4x^3+4x^4-8x^5+2x^6+12x^7-18x^8-8x^9-8x^12)/(1-2x^2-x^4-2x^6))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397951

/-- `ogf((2x^2+4x^3+4x^4-8x^5+2x^6+12x^7-18x^8-8x^9-8x^12)/(1-2x^2-x^4-2x^6))` -/
def P3669488581701964349.Spec : Prop :=
  ∀ n, P3669488581701964349.a n = A397951 n

theorem P3669488581701964349.correct : P3669488581701964349.Spec := by
  intro n
  simp only [A397951]

end A397951

/-!
# A397952: Number of rooted binary unlabeled simplex time-consistent galled trees with n leaves.

The programs for A397952, there is no canonical definition to state claims against.
-/

/-! ## A397952.P521140865272954418

`A080098(∑[A001147(n)]-A001147(n))`
-/

namespace A397952.P521140865272954418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080098 (∑ j ∈ Finset.range (n + 1), f1 j - A001147 n).toNat

end

end A397952.P521140865272954418

/-! ## A397952.P17716548168254401595

`A165190(A291000(n)+A000228(n+1))`
-/

namespace A397952.P17716548168254401595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165190 (A291000 n + A000228 (n + 1)).toNat

end

end A397952.P17716548168254401595

/-! ## A397952.P1312846741333919278

`A054404(A000108(n))-A121373(3*n+4)`
-/

namespace A397952.P1312846741333919278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054404 (A000108 n).toNat - A121373 (3 * n + 4)

end

end A397952.P1312846741333919278

/-!
# A397953: Polydivisible numbers in base 3.

The programs for A397953, there is no canonical definition to state claims against.
-/

/-! ## A397953.P11335776468025042105

`eq[A379679(n+1), A387672(n)]`
-/

namespace A397953.P11335776468025042105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379679 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387672 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A397953.P11335776468025042105

/-! ## A397953.P916230129423969431

`lt[(and(3, n-1)-1)%2-1+n, A226602(n)]`
-/

namespace A397953.P916230129423969431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.land 3 ((n : ℤ) - 1) - 1) 2 - 1 + (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226602 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397953.P916230129423969431

/-! ## A397953.P12107890368918095510

`A355880(A156007(n+1))`
-/

namespace A397953.P12107890368918095510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355880 (A156007 (n + 1)).toNat

end

end A397953.P12107890368918095510

/-! ## A397953.P4189386162316687751

`record[A389946(∑[A088699(n)])]`
-/

namespace A397953.P4189386162316687751
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088699 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389946 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A397953.P4189386162316687751

/-! ## A397953.P15649497700149529842

`eq[A090629(n), A322100(n+1)]`
-/

namespace A397953.P15649497700149529842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090629 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322100 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A397953.P15649497700149529842

/-!
# A397954: Polydivisible numbers in base 4.

The programs for A397954, there is no canonical definition to state claims against.
-/

/-! ## A397954.P13446418466386437416

`eq[A330888(n+1), A359762(A088326(n+1))]`
-/

namespace A397954.P13446418466386437416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330888 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359762 (A088326 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A397954.P13446418466386437416

/-!
# A397956: Polydivisible numbers in base 6.

The programs for A397956, there is no canonical definition to state claims against.
-/

/-! ## A397956.P9250727835860059948

`∑[floor((A345437(n+1)*π/3)^(1/4))]`
-/

namespace A397956.P9250727835860059948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A345437 (n + 1) : ℝ) * Real.pi / 3) ^ ((1 : ℚ) / 4 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397956.P9250727835860059948

/-! ## A397956.P17923914231074452804

`∑[A216672(∑[A157391(3*n+1)])]`
-/

namespace A397956.P17923914231074452804
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157391 (3 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216672 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397956.P17923914231074452804

/-! ## A397956.P15883693575512510718

`∑[A004216(∑[A090109(3*n+5)])]`
-/

namespace A397956.P15883693575512510718
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090109 (3 * n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397956.P15883693575512510718

/-! ## A397956.P7221475229425416076

`lt[A364673(A360501(n)), A278067(n+1)]`
-/

namespace A397956.P7221475229425416076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364673 (A360501 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278067 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397956.P7221475229425416076

/-! ## A397956.P3226593867349688195

`lt[A397958(n+4), A301674(A381965(n+4))]`
-/

namespace A397956.P3226593867349688195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397958 (n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301674 (A381965 (n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397956.P3226593867349688195

/-!
# A397957: Polydivisible numbers in base 7.

The programs for A397957, there is no canonical definition to state claims against.
-/

/-! ## A397957.P16659573082105982818

`lt[A165071(n), A040584(A366688(n+1))]`
-/

namespace A397957.P16659573082105982818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165071 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040584 (A366688 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397957.P16659573082105982818

/-! ## A397957.P4442704162382194613

`lt[n-5, n/a(n-1)]` with `a(0)=5`
-/

namespace A397957.P4442704162382194613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 5

def f2 : ℕ → ℚ := SequenceMachineLib.rec [5] fun n f2 =>
  (n : ℚ) / f2 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A397957.P4442704162382194613

/-! ## A397957.P5014549470897224653

`eq[0, A261044(n+1)]`
-/

namespace A397957.P5014549470897224653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261044 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A397957.P5014549470897224653

/-! ## A397957.P11679720155538595553

`lt[A366845(n^(n%2)), 6]`
-/

namespace A397957.P11679720155538595553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366845 (n ^ (n % 2))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A397957.P11679720155538595553

/-! ## A397957.P14840465000465650623

`∪[2*n, A112402(2*n+1)]`
-/

namespace A397957.P14840465000465650623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112402 (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A397957.P14840465000465650623

/-!
# A397958: Polydivisible numbers in base 8.

The programs for A397958, there is no canonical definition to state claims against.
-/

/-! ## A397958.P14611295765062563785

`lt[A270177(n), 7*A000040(n+3)]`
-/

namespace A397958.P14611295765062563785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270177 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A000040 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397958.P14611295765062563785

/-! ## A397958.P17152679621642973030

`lt[A014682(n), A028310(A027709(n))]`
-/

namespace A397958.P17152679621642973030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A027709 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397958.P17152679621642973030

/-! ## A397958.P3479637513320364940

`lt[A026741(n), A073425(A047419(n+1))]`
-/

namespace A397958.P3479637513320364940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073425 (A047419 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397958.P3479637513320364940

/-! ## A397958.P1955786718503988814

`lt[A026741(n), A073425(A047427(n+1))]`
-/

namespace A397958.P1955786718503988814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073425 (A047427 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397958.P1955786718503988814

/-! ## A397958.P12752734046235306791

`lt[A338206(n), A002024(A242265(n+1))]`
-/

namespace A397958.P12752734046235306791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338206 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A242265 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397958.P12752734046235306791

/-!
# A397959: Polydivisible numbers in base 9.

The programs for A397959, there is no canonical definition to state claims against.
-/

/-! ## A397959.P81838312362595542

`lt[n, 1+a(n-2)]` with `a(0)=41, a(1)=5`
-/

namespace A397959.P81838312362595542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.rec [41, 5] fun n f2 =>
  1 + f2 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A397959.P81838312362595542

/-! ## A397959.P16223546795577276385

`comp[9^gcd(2, n+1)+n]`
-/

namespace A397959.P16223546795577276385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 ^ Nat.gcd 2 (n + 1) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A397959.P16223546795577276385

/-! ## A397959.P17203864142156454266

`comp[3^(1+3^(n%2))+n]`
-/

namespace A397959.P17203864142156454266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (1 + 3 ^ (n % 2)) + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A397959.P17203864142156454266

/-! ## A397959.P14192217401284732199

`comp[A058320(n)+7]`
-/

namespace A397959.P14192217401284732199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058320 n + 7

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A397959.P14192217401284732199

/-! ## A397959.P18189880294698540396

`comp[A357430(n+2)+3]`
-/

namespace A397959.P18189880294698540396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357430 (n + 2) + 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A397959.P18189880294698540396

/-!
# A397962: Complement of A397805: numbers that have fewer than 3 divisors that are smaller than the square of their least prime factor.

The programs for A397962, the canonical program `A397962.P1462171921949038625` is in `Seq.B008.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397962 has offset 1).

The definition of A397962 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397962.P1462171921949038625

`comp[A397805(n+1)-1]+1`

The canonical program, it is in `Seq.B008.C001`.
-/

namespace A397962

/-- `comp[A397805(n+1)-1]+1` -/
def P1462171921949038625.Spec : Prop :=
  ∀ n, (P1462171921949038625.a n : ℤ) = A397962 (n + 1)

theorem P1462171921949038625.correct : P1462171921949038625.Spec := by
  intro n
  simp only [A397962, Nat.add_sub_cancel]

end A397962

/-! ## A397962.P12743373066648240106

`lt[A284259(n+1), 2]+1`
-/

namespace A397962.P12743373066648240106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284259 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A397962.P12743373066648240106

namespace A397962

/-- `lt[A284259(n+1), 2]+1` -/
def P12743373066648240106.Spec : Prop :=
  ∀ n, (P12743373066648240106.a n : ℤ) = A397962 (n + 1)

end A397962

/-! ## A397962.P708388093580183980

`eq[A020639(n+1), A284260(n+1)]+1`
-/

namespace A397962.P708388093580183980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284260 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A397962.P708388093580183980

namespace A397962

/-- `eq[A020639(n+1), A284260(n+1)]+1` -/
def P708388093580183980.Spec : Prop :=
  ∀ n, (P708388093580183980.a n : ℤ) = A397962 (n + 1)

end A397962

/-! ## A397962.P12709671939729268090

`eq[1, A261470((A284259(n+1)-1)*n+1)]+1`
-/

namespace A397962.P12709671939729268090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261470 ((A284259 (n + 1) - 1) * (n : ℤ) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A397962.P12709671939729268090

namespace A397962

/-- `eq[1, A261470((A284259(n+1)-1)*n+1)]+1` -/
def P12709671939729268090.Spec : Prop :=
  ∀ n, (P12709671939729268090.a n : ℤ) = A397962 (n + 1)

end A397962

/-! ## A397962.P8238857366730190808

`eq[A286520(2*n+5), A356173(n+1)]+1`
-/

namespace A397962.P8238857366730190808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286520 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356173 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A397962.P8238857366730190808

namespace A397962

/-- `eq[A286520(2*n+5), A356173(n+1)]+1` -/
def P8238857366730190808.Spec : Prop :=
  ∀ n, (P8238857366730190808.a n : ℤ) = A397962 (n + 1)

end A397962

/-!
# A397963: Value to the left of the rightmost longest series of 0-bits of n in binary.

The programs for A397963, there is no canonical definition to state claims against.
-/

/-! ## A397963.P11811511648907342535

`A030101(n)%A000290(A237984(3*n+4))`
-/

namespace A397963.P11811511648907342535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030101 n) (A000290 (A237984 (3 * n + 4)).toNat)

end

end A397963.P11811511648907342535

/-! ## A397963.P11758040936210887037

`A030101(n)%A000005(A131244(n))`
-/

namespace A397963.P11758040936210887037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030101 n) (A000005 (A131244 n).toNat)

end

end A397963.P11758040936210887037

/-! ## A397963.P2757731259534477927

`and(A005385(A357110(n+1)), A030101(n))`
-/

namespace A397963.P2757731259534477927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005385 (A357110 (n + 1)).toNat) (A030101 n)

end

end A397963.P2757731259534477927

/-! ## A397963.P4350033186197753339

`and(A030101(n), A298302(A034738(n+1)))`
-/

namespace A397963.P4350033186197753339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A030101 n) (A298302 (A034738 (n + 1)).toNat)

end

end A397963.P4350033186197753339

/-! ## A397963.P9919605648496938988

`gcd(n, A139250(A000538(n)))`
-/

namespace A397963.P9919605648496938988
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A139250 (A000538 n).toNat)

end

end A397963.P9919605648496938988

/-!
# A397964: Number of points with even coordinate sum in the 4-dimensional hypercube [-n,n]^4 having an odd number of lattice neighbors inside the hypercube.

The programs for A397964, the canonical program `A397964.P12176005208145015486` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397964 has offset 1).

The definition of A397964 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397964.P12176005208145015486

`ogf((136x+16x^2+40x^3)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397964

/-- `ogf((136x+16x^2+40x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P12176005208145015486.Spec : Prop :=
  ∀ n, P12176005208145015486.a n = A397964 (n + 1)

theorem P12176005208145015486.correct : P12176005208145015486.Spec := by
  intro n
  simp only [A397964, Nat.add_sub_cancel]

end A397964

/-! ## A397964.P8915532433993993513

`8*n*(2*(n+1)*(2*(n+1)-1)+5)`
-/

namespace A397964.P8915532433993993513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n : ℤ) * ((2 * (n + 1) : ℤ) * ((2 * (n + 1) : ℤ) - 1) + 5)

end

end A397964.P8915532433993993513

namespace A397964

/-- `8*n*(2*(n+1)*(2*(n+1)-1)+5)` -/
def P8915532433993993513.Spec : Prop :=
  ∀ n, P8915532433993993513.a n = A397964 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8915532433993993513.correct : P8915532433993993513.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397964, Nat.add_sub_cancel, A397964.P8915532433993993513.a, A397964.P12176005208145015486.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397964

/-!
# A397966: Number of points with even coordinate sum in the 5-dimensional hypercube [-n,n]^5 having an odd number of lattice neighbors inside the hypercube.

The programs for A397966, the canonical program `A397966.P15240515736226113104` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397966 has offset 1).

The definition of A397966 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397966.P15240515736226113104

`61*((-1)^(n+1)+1)+40*n*(n+1)*(2*n*(n+1)+5)`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397966

/-- `61*((-1)^(n+1)+1)+40*n*(n+1)*(2*n*(n+1)+5)` -/
def P15240515736226113104.Spec : Prop :=
  ∀ n, P15240515736226113104.a n = A397966 (n + 1)

theorem P15240515736226113104.correct : P15240515736226113104.Spec := by
  intro n
  simp only [A397966, Nat.add_sub_cancel]

end A397966

/-!
# A397967: Number of reducible flow graphs on n labeled nodes whose entry node 1 is a global source and node n is a global sink (node 1 = node n when n = 1).

The programs for A397967, there is no canonical definition to state claims against.
-/

/-! ## A397967.P12649889424680673091

`A143950(A218009(n))`
-/

namespace A397967.P12649889424680673091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143950 (A218009 n).toNat

end

end A397967.P12649889424680673091

/-!
# A397968: Number of reducible flow graphs on n unlabeled nodes: digraphs with a distinguished entry from which every node is reachable and in which every cycle has a unique entry node, counted up to isomorphism fixing the entry.

The programs for A397968, there is no canonical definition to state claims against.
-/

/-! ## A397968.P11242501532905026058

`A354960(∑[A239766(n)])`
-/

namespace A397968.P11242501532905026058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239766 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354960 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A397968.P11242501532905026058

/-!
# A397969: Number of inequivalent ways to choose 4 squares on an n X n board with no chosen square orthogonally adjacent to another, with equivalence being up to rotations.

The programs for A397969, there is no canonical definition to state claims against.
-/

/-! ## A397969.P2166786984301589225

`A062401(A293266(2*n))-1`
-/

namespace A397969.P2166786984301589225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062401 (A293266 (2 * n)).toNat - 1

end

end A397969.P2166786984301589225

/-!
# A397970: Number of inequivalent ways to place 4 nonattacking kings on an n X n board, with equivalence being up to rotations.

The programs for A397970, there is no canonical definition to state claims against.
-/

/-! ## A397970.P4426037100955550402

`A247336(A112738(n))`
-/

namespace A397970.P4426037100955550402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247336 (A112738 n).toNat

end

end A397970.P4426037100955550402

/-!
# A397972: Lower (1,1/3) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397972, the canonical program `A397972.P716944389194268233` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397972 has offset 0).

The definition of A397972 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397972.P2523319132843389259

`ogf((x+2x^2+2x^3)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A397972.P2523319132843389259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 2] [1, -2, 1, -1, 2, -1] n

end

end A397972.P2523319132843389259

namespace A397972

/-- `ogf((x+2x^2+2x^3)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P2523319132843389259.Spec : Prop :=
  ∀ n, P2523319132843389259.a n = A397972 n

/-- Found by the tactic `generating_function`. -/
theorem P2523319132843389259.correct : P2523319132843389259.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397972, Nat.add_sub_cancel, A397972.P2523319132843389259.a, A397972.P716944389194268233.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397972

/-! ## A397972.P716944389194268233

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=9, a(4)=15`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397972

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P716944389194268233.Spec : Prop :=
  ∀ n, P716944389194268233.a n = A397972 n

theorem P716944389194268233.correct : P716944389194268233.Spec := by
  intro n
  simp only [A397972]

end A397972

/-! ## A397972.P3168807242657348421

`∑[floor(5/3*n)]`
-/

namespace A397972.P3168807242657348421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(5 : ℚ) / 3 * (n : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397972.P3168807242657348421

namespace A397972

/-- `∑[floor(5/3*n)]` -/
def P3168807242657348421.Spec : Prop :=
  ∀ n, P3168807242657348421.a n = A397972 n

end A397972

/-! ## A397972.P3144278087919130625

`∑[a(n-3)+5]` with `a(0)=0, a(1)=1, a(2)=3`
-/

namespace A397972.P3144278087919130625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3] fun n f1 =>
  f1 (n - 3) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397972.P3144278087919130625

namespace A397972

/-- `∑[a(n-3)+5]` -/
def P3144278087919130625.Spec : Prop :=
  ∀ n, (P3144278087919130625.a n : ℤ) = A397972 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3144278087919130625.correct : P3144278087919130625.Spec := by
  sequence_tactic Tactics.keepers_merged [A397972] [A397972.P3144278087919130625.f1, A397972.P3144278087919130625.a, A397972.P716944389194268233.a] []

end A397972

/-! ## A397972.P11053555555392556094

`∑[lcm(n, n)]+floor(n²/3)`
-/

namespace A397972.P11053555555392556094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ⌊(n ^ 2 : ℚ) / 3⌋

end

end A397972.P11053555555392556094

namespace A397972

/-- `∑[lcm(n, n)]+floor(n²/3)` -/
def P11053555555392556094.Spec : Prop :=
  ∀ n, P11053555555392556094.a n = A397972 n

end A397972

/-! ## A397972.P16315194989773534373

`∑[∑[abs(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A397972.P16315194989773534373
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397972.P16315194989773534373

namespace A397972

/-- `∑[∑[abs(a(n-3))]]` -/
def P16315194989773534373.Spec : Prop :=
  ∀ n, (P16315194989773534373.a n : ℤ) = A397972 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16315194989773534373.correct : P16315194989773534373.Spec := by
  sequence_tactic Tactics.keepers_merged [A397972] [A397972.P16315194989773534373.f2, A397972.P16315194989773534373.f1, A397972.P16315194989773534373.a, A397972.P716944389194268233.a] []

end A397972

/-! ## A397972.P6369109628699877668

`∑[∑[a(n-3)!]]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A397972.P6369109628699877668
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 2] fun n f2 =>
  Nat.factorial (f2 (n - 3))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397972.P6369109628699877668

namespace A397972

/-- `∑[∑[a(n-3)!]]` -/
def P6369109628699877668.Spec : Prop :=
  ∀ n, (P6369109628699877668.a n : ℤ) = A397972 n

end A397972

/-! ## A397972.P3279623845009533968

`∑[∑[dr(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A397972.P3279623845009533968
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 2] fun n f2 =>
  SequenceMachineLib.digitalRoot (f2 (n - 3) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397972.P3279623845009533968

namespace A397972

/-- `∑[∑[dr(a(n-3))]]` -/
def P3279623845009533968.Spec : Prop :=
  ∀ n, (P3279623845009533968.a n : ℤ) = A397972 n

end A397972

/-! ## A397972.P17880247779256321786

`∑[∑[floor(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A397972.P17880247779256321786
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397972.P17880247779256321786

namespace A397972

/-- `∑[∑[floor(a(n-3))]]` -/
def P17880247779256321786.Spec : Prop :=
  ∀ n, (P17880247779256321786.a n : ℤ) = A397972 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17880247779256321786.correct : P17880247779256321786.Spec := by
  sequence_tactic Tactics.keepers_merged [A397972] [A397972.P17880247779256321786.f2, A397972.P17880247779256321786.f1, A397972.P17880247779256321786.a, A397972.P716944389194268233.a] []

end A397972

/-! ## A397972.P7960040814434893181

`∑[∑[ceil(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2`

`ceil` is left out, it is the identity on integers.
-/

namespace A397972.P7960040814434893181
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397972.P7960040814434893181

namespace A397972

/-- `∑[∑[ceil(a(n-3))]]` -/
def P7960040814434893181.Spec : Prop :=
  ∀ n, (P7960040814434893181.a n : ℤ) = A397972 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7960040814434893181.correct : P7960040814434893181.Spec := by
  sequence_tactic Tactics.keepers_merged [A397972] [A397972.P7960040814434893181.f2, A397972.P7960040814434893181.f1, A397972.P7960040814434893181.a, A397972.P716944389194268233.a] []

end A397972

/-! ## A397972.P10152313176959114490

`∑[∑[round(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2`

`round` is left out, it is the identity on integers.
-/

namespace A397972.P10152313176959114490
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397972.P10152313176959114490

namespace A397972

/-- `∑[∑[round(a(n-3))]]` -/
def P10152313176959114490.Spec : Prop :=
  ∀ n, (P10152313176959114490.a n : ℤ) = A397972 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10152313176959114490.correct : P10152313176959114490.Spec := by
  sequence_tactic Tactics.keepers_merged [A397972] [A397972.P10152313176959114490.f2, A397972.P10152313176959114490.f1, A397972.P10152313176959114490.a, A397972.P716944389194268233.a] []

end A397972

/-! ## A397972.P17579796949004785324

`floor(n²/3)+C(n+1, 2)`
-/

namespace A397972.P17579796949004785324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 2 : ℚ) / 3⌋ + (Nat.choose (n + 1) 2 : ℤ)

end

end A397972.P17579796949004785324

namespace A397972

/-- `floor(n²/3)+C(n+1, 2)` -/
def P17579796949004785324.Spec : Prop :=
  ∀ n, P17579796949004785324.a n = A397972 n

end A397972

/-! ## A397972.P4534317889985878394

`floor(a(n-1)+5*n/3)` with `a(0)=0`
-/

namespace A397972.P4534317889985878394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) + 5 * ((n : ℚ) / 3)⌋

end

end A397972.P4534317889985878394

namespace A397972

/-- `floor(a(n-1)+5*n/3)` -/
def P4534317889985878394.Spec : Prop :=
  ∀ n, P4534317889985878394.a n = A397972 n

end A397972

/-! ## A397972.P12887604389760097277

`∑[∑[3-a(n-a(n-1))]]` with `a(0)=0, a(1)=1`
-/

namespace A397972.P12887604389760097277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  3 - f2 ((n : ℤ) - f2 (n - 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397972.P12887604389760097277

namespace A397972

/-- `∑[∑[3-a(n-a(n-1))]]` -/
def P12887604389760097277.Spec : Prop :=
  ∀ n, P12887604389760097277.a n = A397972 n

end A397972

/-! ## A397972.P11323793094110962345

`floor(2*n-(n/3-a(n-1)))` with `a(0)=0`
-/

namespace A397972.P11323793094110962345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(2 * n : ℚ) - ((n : ℚ) / 3 - (a (n - 1) : ℚ))⌋

end

end A397972.P11323793094110962345

namespace A397972

/-- `floor(2*n-(n/3-a(n-1)))` -/
def P11323793094110962345.Spec : Prop :=
  ∀ n, P11323793094110962345.a n = A397972 n

end A397972

/-! ## A397972.P2524695148099865771

`floor(a(n-1)-n/3+n+n)` with `a(0)=0`
-/

namespace A397972.P2524695148099865771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) - (n : ℚ) / 3 + (n : ℚ) + (n : ℚ)⌋

end

end A397972.P2524695148099865771

namespace A397972

/-- `floor(a(n-1)-n/3+n+n)` -/
def P2524695148099865771.Spec : Prop :=
  ∀ n, P2524695148099865771.a n = A397972 n

end A397972

/-! ## A397972.P27829622898772595

`floor(n-(n/3-a(n-1)-n))` with `a(0)=0`
-/

namespace A397972.P27829622898772595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(n : ℚ) - ((n : ℚ) / 3 - (a (n - 1) : ℚ) - (n : ℚ))⌋

end

end A397972.P27829622898772595

namespace A397972

/-- `floor(n-(n/3-a(n-1)-n))` -/
def P27829622898772595.Spec : Prop :=
  ∀ n, P27829622898772595.a n = A397972 n

end A397972

/-! ## A397972.P503113970304848980

`A398058(n)-n²`
-/

namespace A397972.P503113970304848980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398058 n - (n ^ 2 : ℤ)

end

end A397972.P503113970304848980

namespace A397972

/-- `A398058(n)-n²` -/
def P503113970304848980.Spec : Prop :=
  ∀ n, P503113970304848980.a n = A397972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P503113970304848980.correct : P503113970304848980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397972] [A397972.P503113970304848980.a, A397972.P716944389194268233.a] [A398058, A398058.P73160130068751543.a]

end A397972

/-! ## A397972.P16464175962709163950

`A000212(n)+∑[n]`
-/

namespace A397972.P16464175962709163950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000212 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397972.P16464175962709163950

namespace A397972

/-- `A000212(n)+∑[n]` -/
def P16464175962709163950.Spec : Prop :=
  ∀ n, P16464175962709163950.a n = A397972 n

end A397972

/-! ## A397972.P5927658616949995888

`(A222170(n)+n)/2`
-/

namespace A397972.P5927658616949995888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222170 n + (n : ℤ) : ℚ) / 2

end

end A397972.P5927658616949995888

namespace A397972

/-- `(A222170(n)+n)/2` -/
def P5927658616949995888.Spec : Prop :=
  ∀ n, P5927658616949995888.a n = (A397972 n : ℚ)

end A397972

/-!
# A397973: Upper (1,1/3) midsequence of midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397973, the canonical program `A397973.P2204164977154397390` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397973 has offset 0).

The definition of A397973 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397973.P10912374515570043875

`ogf((2x+x^2+x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A397973.P10912374515570043875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, 1, 1] [1, -2, 1, -1, 2, -1] n

end

end A397973.P10912374515570043875

namespace A397973

/-- `ogf((2x+x^2+x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P10912374515570043875.Spec : Prop :=
  ∀ n, P10912374515570043875.a n = A397973 n

/-- Found by the tactic `generating_function`. -/
theorem P10912374515570043875.correct : P10912374515570043875.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397973, Nat.add_sub_cancel, A397973.P10912374515570043875.a, A397973.P2204164977154397390.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397973

/-! ## A397973.P2204164977154397390

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=9, a(4)=16`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397973

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P2204164977154397390.Spec : Prop :=
  ∀ n, P2204164977154397390.a n = A397973 n

theorem P2204164977154397390.correct : P2204164977154397390.Spec := by
  intro n
  simp only [A397973]

end A397973

/-! ## A397973.P11011772062860030618

`∑[comp[∑[4^(n%2)]]]`
-/

namespace A397973.P11011772062860030618
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ (n % 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397973.P11011772062860030618

namespace A397973

/-- `∑[comp[∑[4^(n%2)]]]` -/
def P11011772062860030618.Spec : Prop :=
  ∀ n, (P11011772062860030618.a n : ℤ) = A397973 n

end A397973

/-! ## A397973.P2081691179070894820

`ceil(∑[n]+n²/3)`
-/

namespace A397973.P2081691179070894820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (n ^ 2 : ℚ) / 3⌉

end

end A397973.P2081691179070894820

namespace A397973

/-- `ceil(∑[n]+n²/3)` -/
def P2081691179070894820.Spec : Prop :=
  ∀ n, P2081691179070894820.a n = A397973 n

end A397973

/-! ## A397973.P15128315680879970941

`∑[comp[∑[gcd(2, n+1)²]]]`
-/

namespace A397973.P15128315680879970941
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397973.P15128315680879970941

namespace A397973

/-- `∑[comp[∑[gcd(2, n+1)²]]]` -/
def P15128315680879970941.Spec : Prop :=
  ∀ n, (P15128315680879970941.a n : ℤ) = A397973 n

end A397973

/-! ## A397973.P903387284931222494

`∑[comp[∑[((n+1)%3)²]]]`
-/

namespace A397973.P903387284931222494
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((n + 1) % 3) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397973.P903387284931222494

namespace A397973

/-- `∑[comp[∑[((n+1)%3)²]]]` -/
def P903387284931222494.Spec : Prop :=
  ∀ n, (P903387284931222494.a n : ℤ) = A397973 n

end A397973

/-! ## A397973.P7839666244435459353

`∑[a(n-3)+5]` with `a(0)=0, a(1)=2, a(2)=3, a(3)=4`
-/

namespace A397973.P7839666244435459353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 3, 4] fun n f1 =>
  f1 (n - 3) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397973.P7839666244435459353

namespace A397973

/-- `∑[a(n-3)+5]` -/
def P7839666244435459353.Spec : Prop :=
  ∀ n, (P7839666244435459353.a n : ℤ) = A397973 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7839666244435459353.correct : P7839666244435459353.Spec := by
  sequence_tactic Tactics.keepers_merged [A397973] [A397973.P7839666244435459353.f1, A397973.P7839666244435459353.a, A397973.P2204164977154397390.a] []

end A397973

/-! ## A397973.P10849547935147930798

`∑[∑[or(1, a(n-3))]]` with `a(0)=0, a(1)=2, a(2)=1`
-/

namespace A397973.P10849547935147930798
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 1] fun n f2 =>
  Nat.lor 1 (f2 (n - 3))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397973.P10849547935147930798

namespace A397973

/-- `∑[∑[or(1, a(n-3))]]` -/
def P10849547935147930798.Spec : Prop :=
  ∀ n, (P10849547935147930798.a n : ℤ) = A397973 n

end A397973

/-! ## A397973.P11771522461868627242

`∑[comp[∑[(3-a(n-1))²]]]` with `a(0)=1`
-/

namespace A397973.P11771522461868627242
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f3 =>
  (3 - f3 (n - 1)) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397973.P11771522461868627242

namespace A397973

/-- `∑[comp[∑[(3-a(n-1))²]]]` -/
def P11771522461868627242.Spec : Prop :=
  ∀ n, (P11771522461868627242.a n : ℤ) = A397973 n

end A397973

/-! ## A397973.P16505919637095138720

`∑[∑[floor(a(n-3))]]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=1, a(4)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A397973.P16505919637095138720
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 1, 1, 3] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397973.P16505919637095138720

namespace A397973

/-- `∑[∑[floor(a(n-3))]]` -/
def P16505919637095138720.Spec : Prop :=
  ∀ n, (P16505919637095138720.a n : ℤ) = A397973 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16505919637095138720.correct : P16505919637095138720.Spec := by
  sequence_tactic Tactics.keepers_merged [A397973] [A397973.P16505919637095138720.f2, A397973.P16505919637095138720.f1, A397973.P16505919637095138720.a, A397973.P2204164977154397390.a] []

end A397973

/-! ## A397973.P9189455163263547548

`∑[∑[gcd(n+2, n-1)]-2]+1`
-/

namespace A397973.P9189455163263547548
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A397973.P9189455163263547548

namespace A397973

/-- `∑[∑[gcd(n+2, n-1)]-2]+1` -/
def P9189455163263547548.Spec : Prop :=
  ∀ n, P9189455163263547548.a n = A397973 n

end A397973

/-! ## A397973.P11661007710438886673

`∑[∑[a(n-3)^a(n-1)]]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=1, a(4)=3`
-/

namespace A397973.P11661007710438886673
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 1, 1, 3] fun n f2 =>
  f2 (n - 3) ^ f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397973.P11661007710438886673

namespace A397973

/-- `∑[∑[a(n-3)^a(n-1)]]` -/
def P11661007710438886673.Spec : Prop :=
  ∀ n, (P11661007710438886673.a n : ℤ) = A397973 n

end A397973

/-! ## A397973.P2855262479574573488

`A398059(n)-n²`
-/

namespace A397973.P2855262479574573488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398059 n - (n ^ 2 : ℤ)

end

end A397973.P2855262479574573488

namespace A397973

/-- `A398059(n)-n²` -/
def P2855262479574573488.Spec : Prop :=
  ∀ n, P2855262479574573488.a n = A397973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2855262479574573488.correct : P2855262479574573488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397973] [A397973.P2855262479574573488.a, A397973.P2204164977154397390.a] [A398059, A398059.P16397645256083524581.a]

end A397973

/-! ## A397973.P7590775951407349648

`A008810(n)+∑[n]`
-/

namespace A397973.P7590775951407349648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008810 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397973.P7590775951407349648

namespace A397973

/-- `A008810(n)+∑[n]` -/
def P7590775951407349648.Spec : Prop :=
  ∀ n, P7590775951407349648.a n = A397973 n

end A397973

/-! ## A397973.P18351173638484160022

`∑[A047205(n+1)]-n`
-/

namespace A397973.P18351173638484160022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047205 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A397973.P18351173638484160022

namespace A397973

/-- `∑[A047205(n+1)]-n` -/
def P18351173638484160022.Spec : Prop :=
  ∀ n, P18351173638484160022.a n = A397973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18351173638484160022.correct : P18351173638484160022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397973] [A397973.P18351173638484160022.f1, A397973.P18351173638484160022.a, A397973.P2204164977154397390.a] [A047205, A047205.P15681585372041631801.a]

end A397973

/-! ## A397973.P16407091732482722590

`A194275(n+1)-Δ[n²]`
-/

namespace A397973.P16407091732482722590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194275 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A397973.P16407091732482722590

namespace A397973

/-- `A194275(n+1)-Δ[n²]` -/
def P16407091732482722590.Spec : Prop :=
  ∀ n, P16407091732482722590.a n = A397973 n

end A397973

/-! ## A397973.P14585718405097865479

`(n+1)²-A186357(n+1)`
-/

namespace A397973.P14585718405097865479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A186357 (n + 1)

end

end A397973.P14585718405097865479

namespace A397973

/-- `(n+1)²-A186357(n+1)` -/
def P14585718405097865479.Spec : Prop :=
  ∀ n, P14585718405097865479.a n = A397973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14585718405097865479.correct : P14585718405097865479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397973] [A397973.P14585718405097865479.a, A397973.P2204164977154397390.a] [A186357, A186357.P10570453035024582876.a]

end A397973

/-! ## A397973.P1701866769669780700

`n²+n-A301654(n+1)`
-/

namespace A397973.P1701866769669780700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + n : ℤ) - A301654 (n + 1)

end

end A397973.P1701866769669780700

namespace A397973

/-- `n²+n-A301654(n+1)` -/
def P1701866769669780700.Spec : Prop :=
  ∀ n, P1701866769669780700.a n = A397973 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1701866769669780700.correct : P1701866769669780700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397973] [A397973.P1701866769669780700.a, A397973.P2204164977154397390.a] [A301654, A301654.P9720281239243748431.a]

end A397973

/-! ## A397973.P3077483769884760876

`A071619(n)+A001840(n)`
-/

namespace A397973.P3077483769884760876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071619 n + A001840 n

end

end A397973.P3077483769884760876

namespace A397973

/-- `A071619(n)+A001840(n)` -/
def P3077483769884760876.Spec : Prop :=
  ∀ n, P3077483769884760876.a n = A397973 n

end A397973

/-! ## A397973.P10090421431697099257

`A397972(n)+A011655(n)`
-/

namespace A397973.P10090421431697099257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397972 n + A011655 n

end

end A397973.P10090421431697099257

namespace A397973

/-- `A397972(n)+A011655(n)` -/
def P10090421431697099257.Spec : Prop :=
  ∀ n, P10090421431697099257.a n = A397973 n

end A397973

/-!
# A397974: Lower (1,2/3) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397974, the canonical program `A397974.P13932353562097098142` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397974 has offset 0).

The definition of A397974 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397974.P1084942128447978008

`floor(n*(7*n+3)/6)`
-/

namespace A397974.P1084942128447978008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (7 * n + 3) : ℚ) / 6⌋

end

end A397974.P1084942128447978008

namespace A397974

/-- `floor(n*(7*n+3)/6)` -/
def P1084942128447978008.Spec : Prop :=
  ∀ n, P1084942128447978008.a n = A397974 n

end A397974

/-! ## A397974.P5944976278661283775

`ogf((x+3x^2+3x^3)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A397974.P5944976278661283775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 3] [1, -2, 1, -1, 2, -1] n

end

end A397974.P5944976278661283775

namespace A397974

/-- `ogf((x+3x^2+3x^3)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P5944976278661283775.Spec : Prop :=
  ∀ n, P5944976278661283775.a n = A397974 n

/-- Found by the tactic `generating_function`. -/
theorem P5944976278661283775.correct : P5944976278661283775.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397974, Nat.add_sub_cancel, A397974.P5944976278661283775.a, A397974.P13932353562097098142.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397974

/-! ## A397974.P13932353562097098142

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=12, a(4)=20`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397974

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P13932353562097098142.Spec : Prop :=
  ∀ n, P13932353562097098142.a n = A397974 n

theorem P13932353562097098142.correct : P13932353562097098142.Spec := by
  intro n
  simp only [A397974]

end A397974

/-! ## A397974.P14156713376443513450

`∑[∑[sqrt(dr(∑[n]²))]]`
-/

namespace A397974.P14156713376443513450
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.digitalRoot (((∑ j ∈ Finset.range (n + 1), f3 j) ^ 2 : ℕ) : ℤ) : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P14156713376443513450

namespace A397974

/-- `∑[∑[sqrt(dr(∑[n]²))]]` -/
def P14156713376443513450.Spec : Prop :=
  ∀ n, P14156713376443513450.a n = (A397974 n : ℝ)

end A397974

/-! ## A397974.P17629699165622914945

`∑[∑[gcd(3, ∑[n])]-3]`
-/

namespace A397974.P17629699165622914945
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P17629699165622914945

namespace A397974

/-- `∑[∑[gcd(3, ∑[n])]-3]` -/
def P17629699165622914945.Spec : Prop :=
  ∀ n, P17629699165622914945.a n = A397974 n

end A397974

/-! ## A397974.P5694043609422524264

`∑[∑[root(dr(∑[n]²), 2)]]`
-/

namespace A397974.P5694043609422524264
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (((∑ j ∈ Finset.range (n + 1), f3 j) ^ 2 : ℕ) : ℤ) : ℝ) ^ (1 / (2 : ℝ))

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P5694043609422524264

namespace A397974

/-- `∑[∑[root(dr(∑[n]²), 2)]]` -/
def P5694043609422524264.Spec : Prop :=
  ∀ n, P5694043609422524264.a n = (A397974 n : ℝ)

end A397974

/-! ## A397974.P18370553229610851709

`∑[a(n-3)+7]` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A397974.P18370553229610851709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4] fun n f1 =>
  f1 (n - 3) + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P18370553229610851709

namespace A397974

/-- `∑[a(n-3)+7]` -/
def P18370553229610851709.Spec : Prop :=
  ∀ n, (P18370553229610851709.a n : ℤ) = A397974 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18370553229610851709.correct : P18370553229610851709.Spec := by
  sequence_tactic Tactics.keepers_merged [A397974] [A397974.P18370553229610851709.f1, A397974.P18370553229610851709.a, A397974.P13932353562097098142.a] []

end A397974

/-! ## A397974.P13703042796307143758

`∑[∑[abs(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=3`
-/

namespace A397974.P13703042796307143758
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 3] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P13703042796307143758

namespace A397974

/-- `∑[∑[abs(a(n-3))]]` -/
def P13703042796307143758.Spec : Prop :=
  ∀ n, (P13703042796307143758.a n : ℤ) = A397974 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13703042796307143758.correct : P13703042796307143758.Spec := by
  sequence_tactic Tactics.keepers_merged [A397974] [A397974.P13703042796307143758.f2, A397974.P13703042796307143758.f1, A397974.P13703042796307143758.a, A397974.P13932353562097098142.a] []

end A397974

/-! ## A397974.P6715095815340892336

`∑[∑[dr(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=3`
-/

namespace A397974.P6715095815340892336
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 3] fun n f2 =>
  SequenceMachineLib.digitalRoot (f2 (n - 3) : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P6715095815340892336

namespace A397974

/-- `∑[∑[dr(a(n-3))]]` -/
def P6715095815340892336.Spec : Prop :=
  ∀ n, (P6715095815340892336.a n : ℤ) = A397974 n

end A397974

/-! ## A397974.P1854483759583183109

`∑[∑[floor(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A397974.P1854483759583183109
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 3] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P1854483759583183109

namespace A397974

/-- `∑[∑[floor(a(n-3))]]` -/
def P1854483759583183109.Spec : Prop :=
  ∀ n, (P1854483759583183109.a n : ℤ) = A397974 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1854483759583183109.correct : P1854483759583183109.Spec := by
  sequence_tactic Tactics.keepers_merged [A397974] [A397974.P1854483759583183109.f2, A397974.P1854483759583183109.f1, A397974.P1854483759583183109.a, A397974.P13932353562097098142.a] []

end A397974

/-! ## A397974.P3320143780825795743

`∑[∑[ceil(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=3`

`ceil` is left out, it is the identity on integers.
-/

namespace A397974.P3320143780825795743
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 3] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P3320143780825795743

namespace A397974

/-- `∑[∑[ceil(a(n-3))]]` -/
def P3320143780825795743.Spec : Prop :=
  ∀ n, (P3320143780825795743.a n : ℤ) = A397974 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3320143780825795743.correct : P3320143780825795743.Spec := by
  sequence_tactic Tactics.keepers_merged [A397974] [A397974.P3320143780825795743.f2, A397974.P3320143780825795743.f1, A397974.P3320143780825795743.a, A397974.P13932353562097098142.a] []

end A397974

/-! ## A397974.P6311461298699948206

`∑[∑[round(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=3`

`round` is left out, it is the identity on integers.
-/

namespace A397974.P6311461298699948206
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 3] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P6311461298699948206

namespace A397974

/-- `∑[∑[round(a(n-3))]]` -/
def P6311461298699948206.Spec : Prop :=
  ∀ n, (P6311461298699948206.a n : ℤ) = A397974 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6311461298699948206.correct : P6311461298699948206.Spec := by
  sequence_tactic Tactics.keepers_merged [A397974] [A397974.P6311461298699948206.f2, A397974.P6311461298699948206.f1, A397974.P6311461298699948206.a, A397974.P13932353562097098142.a] []

end A397974

/-! ## A397974.P7975554834993576299

`∑[A047347(n+1)]`
-/

namespace A397974.P7975554834993576299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047347 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P7975554834993576299

namespace A397974

/-- `∑[A047347(n+1)]` -/
def P7975554834993576299.Spec : Prop :=
  ∀ n, P7975554834993576299.a n = A397974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7975554834993576299.correct : P7975554834993576299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397974] [A397974.P7975554834993576299.f1, A397974.P7975554834993576299.a, A397974.P13932353562097098142.a] [A047347, A047347.P7840429224213069562.a]

end A397974

/-! ## A397974.P4024127653238784540

`∑[A047387(n+1)-1]`
-/

namespace A397974.P4024127653238784540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047387 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P4024127653238784540

namespace A397974

/-- `∑[A047387(n+1)-1]` -/
def P4024127653238784540.Spec : Prop :=
  ∀ n, P4024127653238784540.a n = A397974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4024127653238784540.correct : P4024127653238784540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397974] [A397974.P4024127653238784540.f1, A397974.P4024127653238784540.a, A397974.P13932353562097098142.a] [A047387, A047387.P11567559832869142688.a]

end A397974

/-! ## A397974.P4938207253376425623

`∑[A047284(n+1)-2]`
-/

namespace A397974.P4938207253376425623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047284 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P4938207253376425623

namespace A397974

/-- `∑[A047284(n+1)-2]` -/
def P4938207253376425623.Spec : Prop :=
  ∀ n, P4938207253376425623.a n = A397974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4938207253376425623.correct : P4938207253376425623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397974] [A397974.P4938207253376425623.f1, A397974.P4938207253376425623.a, A397974.P13932353562097098142.a] [A047284, A047284.P9390719853575627462.a]

end A397974

/-! ## A397974.P4736354602386915786

`A301654(n+1)+n²`
-/

namespace A397974.P4736354602386915786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301654 (n + 1) + (n ^ 2 : ℤ)

end

end A397974.P4736354602386915786

namespace A397974

/-- `A301654(n+1)+n²` -/
def P4736354602386915786.Spec : Prop :=
  ∀ n, P4736354602386915786.a n = A397974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4736354602386915786.correct : P4736354602386915786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397974] [A397974.P4736354602386915786.a, A397974.P13932353562097098142.a] [A301654, A301654.P9720281239243748431.a]

end A397974

/-! ## A397974.P667595324531054941

`∑[n+1-A168053(n)]`
-/

namespace A397974.P667595324531054941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A168053 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397974.P667595324531054941

namespace A397974

/-- `∑[n+1-A168053(n)]` -/
def P667595324531054941.Spec : Prop :=
  ∀ n, P667595324531054941.a n = A397974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P667595324531054941.correct : P667595324531054941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397974] [A397974.P667595324531054941.f1, A397974.P667595324531054941.a, A397974.P13932353562097098142.a] [A168053, A168053.P1091759261954838925.a]

end A397974

/-! ## A397974.P5561080182761901243

`A397972(n)+A000212(n)`
-/

namespace A397974.P5561080182761901243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397972 n + A000212 n

end

end A397974.P5561080182761901243

namespace A397974

/-- `A397972(n)+A000212(n)` -/
def P5561080182761901243.Spec : Prop :=
  ∀ n, P5561080182761901243.a n = A397974 n

end A397974

/-! ## A397974.P9163363988191957118

`A397980(n)+A002264(n)`
-/

namespace A397974.P9163363988191957118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397980 n + A002264 n

end

end A397974.P9163363988191957118

namespace A397974

/-- `A397980(n)+A002264(n)` -/
def P9163363988191957118.Spec : Prop :=
  ∀ n, P9163363988191957118.a n = A397974 n

end A397974

/-! ## A397974.P11895325292817732089

`A398204(n)+A032765(n)`
-/

namespace A397974.P11895325292817732089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398204 n + A032765 n

end

end A397974.P11895325292817732089

namespace A397974

/-- `A398204(n)+A032765(n)` -/
def P11895325292817732089.Spec : Prop :=
  ∀ n, P11895325292817732089.a n = A397974 n

end A397974

/-!
# A397975: Upper (1,2/3) midsequence triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397975, the canonical program `A397975.P7737740424573854809` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397975 has offset 0).

The definition of A397975 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397975.P14771595929483385822

`ceil(n*(7*n+3)/6)`
-/

namespace A397975.P14771595929483385822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (7 * n + 3) : ℚ) / 6⌉

end

end A397975.P14771595929483385822

namespace A397975

/-- `ceil(n*(7*n+3)/6)` -/
def P14771595929483385822.Spec : Prop :=
  ∀ n, P14771595929483385822.a n = A397975 n

end A397975

/-! ## A397975.P10236039747387340

`ogf((2x+2x^2+2x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A397975.P10236039747387340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -2, 1, -1, 2, -1] n

end

end A397975.P10236039747387340

namespace A397975

/-- `ogf((2x+2x^2+2x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P10236039747387340.Spec : Prop :=
  ∀ n, P10236039747387340.a n = A397975 n

/-- Found by the tactic `generating_function`. -/
theorem P10236039747387340.correct : P10236039747387340.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397975, Nat.add_sub_cancel, A397975.P10236039747387340.a, A397975.P7737740424573854809.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397975

/-! ## A397975.P7737740424573854809

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=12, a(4)=21`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397975

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P7737740424573854809.Spec : Prop :=
  ∀ n, P7737740424573854809.a n = A397975 n

theorem P7737740424573854809.correct : P7737740424573854809.Spec := by
  intro n
  simp only [A397975]

end A397975

/-! ## A397975.P2430242967913970584

`∑[comp[lcm(4, n+1)]+n]`
-/

namespace A397975.P2430242967913970584
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397975.P2430242967913970584

namespace A397975

/-- `∑[comp[lcm(4, n+1)]+n]` -/
def P2430242967913970584.Spec : Prop :=
  ∀ n, (P2430242967913970584.a n : ℤ) = A397975 n

end A397975

/-! ## A397975.P13754748463890789158

`∑[comp[∑[∑[-T(n-2,k)]]]+n]` with `a(0)=4`
-/

namespace A397975.P13754748463890789158
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f4 =>
  -SequenceMachineLib.triUp2 f4 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397975.P13754748463890789158

namespace A397975

/-- `∑[comp[∑[∑[-T(n-2,k)]]]+n]` -/
def P13754748463890789158.Spec : Prop :=
  ∀ n, (P13754748463890789158.a n : ℤ) = A397975 n

end A397975

/-! ## A397975.P12530702081045149055

`∑[a(n-3)+7]` with `a(0)=0, a(1)=2, a(2)=4, a(3)=6`
-/

namespace A397975.P12530702081045149055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 4, 6] fun n f1 =>
  f1 (n - 3) + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397975.P12530702081045149055

namespace A397975

/-- `∑[a(n-3)+7]` -/
def P12530702081045149055.Spec : Prop :=
  ∀ n, (P12530702081045149055.a n : ℤ) = A397975 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12530702081045149055.correct : P12530702081045149055.Spec := by
  sequence_tactic Tactics.keepers_merged [A397975] [A397975.P12530702081045149055.f1, A397975.P12530702081045149055.a, A397975.P7737740424573854809.a] []

end A397975

/-! ## A397975.P4085774369148967990

`∑[∑[floor(a(n-3))]]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=2, a(4)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A397975.P4085774369148967990
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 2, 2, 3] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397975.P4085774369148967990

namespace A397975

/-- `∑[∑[floor(a(n-3))]]` -/
def P4085774369148967990.Spec : Prop :=
  ∀ n, (P4085774369148967990.a n : ℤ) = A397975 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4085774369148967990.correct : P4085774369148967990.Spec := by
  sequence_tactic Tactics.keepers_merged [A397975] [A397975.P4085774369148967990.f2, A397975.P4085774369148967990.f1, A397975.P4085774369148967990.a, A397975.P7737740424573854809.a] []

end A397975

/-! ## A397975.P7149611735888345133

`floor(n²+C(n+3, 3)/(n+3))`
-/

namespace A397975.P7149611735888345133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 2 : ℚ) + (Nat.choose (n + 3) 3 : ℚ) / (n + 3 : ℚ)⌋

end

end A397975.P7149611735888345133

namespace A397975

/-- `floor(n²+C(n+3, 3)/(n+3))` -/
def P7149611735888345133.Spec : Prop :=
  ∀ n, P7149611735888345133.a n = A397975 n

end A397975

/-! ## A397975.P15649244232225929142

`A001840(n)+n²`
-/

namespace A397975.P15649244232225929142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 n + (n ^ 2 : ℤ)

end

end A397975.P15649244232225929142

namespace A397975

/-- `A001840(n)+n²` -/
def P15649244232225929142.Spec : Prop :=
  ∀ n, P15649244232225929142.a n = A397975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15649244232225929142.correct : P15649244232225929142.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397975] [A397975.P15649244232225929142.a, A397975.P7737740424573854809.a] [A001840, A001840.P3786168868741047916.a]

end A397975

/-! ## A397975.P6510898719708816654

`A071619(n)+∑[n]`
-/

namespace A397975.P6510898719708816654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071619 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397975.P6510898719708816654

namespace A397975

/-- `A071619(n)+∑[n]` -/
def P6510898719708816654.Spec : Prop :=
  ∀ n, P6510898719708816654.a n = A397975 n

end A397975

/-! ## A397975.P13861967219296016947

`∑[A047390(n+1)]-n`
-/

namespace A397975.P13861967219296016947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047390 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A397975.P13861967219296016947

namespace A397975

/-- `∑[A047390(n+1)]-n` -/
def P13861967219296016947.Spec : Prop :=
  ∀ n, P13861967219296016947.a n = A397975 n

end A397975

/-! ## A397975.P5319003791950006582

`A397973(n)+A000212(n)`
-/

namespace A397975.P5319003791950006582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397973 n + A000212 n

end

end A397975.P5319003791950006582

namespace A397975

/-- `A397973(n)+A000212(n)` -/
def P5319003791950006582.Spec : Prop :=
  ∀ n, P5319003791950006582.a n = A397975 n

end A397975

/-! ## A397975.P2102113363531397120

`A397972(n)+A008810(n)`
-/

namespace A397975.P2102113363531397120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397972 n + A008810 n

end

end A397975.P2102113363531397120

namespace A397975

/-- `A397972(n)+A008810(n)` -/
def P2102113363531397120.Spec : Prop :=
  ∀ n, P2102113363531397120.a n = A397975 n

end A397975

/-! ## A397975.P6154678387241591751

`A397974(n)+A011655(n)`
-/

namespace A397975.P6154678387241591751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397974 n + A011655 n

end

end A397975.P6154678387241591751

namespace A397975

/-- `A397974(n)+A011655(n)` -/
def P6154678387241591751.Spec : Prop :=
  ∀ n, P6154678387241591751.a n = A397975 n

end A397975

/-! ## A397975.P12355440520766793083

`A320259(n)+A161680(n)`
-/

namespace A397975.P12355440520766793083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320259 n + A161680 n

end

end A397975.P12355440520766793083

namespace A397975

/-- `A320259(n)+A161680(n)` -/
def P12355440520766793083.Spec : Prop :=
  ∀ n, P12355440520766793083.a n = A397975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12355440520766793083.correct : P12355440520766793083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397975] [A397975.P12355440520766793083.a, A397975.P7737740424573854809.a] [A161680, A161680.P17206074215489759881.a, A320259, A320259.P9146631690839511481.a]

end A397975

/-! ## A397975.P8342205156693242756

`A005449(n)-A000212(n)`
-/

namespace A397975.P8342205156693242756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 n - A000212 n

end

end A397975.P8342205156693242756

namespace A397975

/-- `A005449(n)-A000212(n)` -/
def P8342205156693242756.Spec : Prop :=
  ∀ n, P8342205156693242756.a n = A397975 n

end A397975

/-! ## A397975.P957191881162306262

`A005475(n)-A256320(n)`
-/

namespace A397975.P957191881162306262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005475 n - A256320 n

end

end A397975.P957191881162306262

namespace A397975

/-- `A005475(n)-A256320(n)` -/
def P957191881162306262.Spec : Prop :=
  ∀ n, P957191881162306262.a n = A397975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P957191881162306262.correct : P957191881162306262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397975] [A397975.P957191881162306262.a, A397975.P7737740424573854809.a] [A005475, A005475.P15184904620928258333.a, A256320, A256320.P56572884103579962.a]

end A397975

/-! ## A397975.P8963536321801745428

`A113422(n)-A161680(n)`
-/

namespace A397975.P8963536321801745428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113422 n - A161680 n

end

end A397975.P8963536321801745428

namespace A397975

/-- `A113422(n)-A161680(n)` -/
def P8963536321801745428.Spec : Prop :=
  ∀ n, P8963536321801745428.a n = A397975 n

end A397975

/-! ## A397975.P13948958211956700613

`A101986(n)-A212971(n)`
-/

namespace A397975.P13948958211956700613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101986 n - A212971 n

end

end A397975.P13948958211956700613

namespace A397975

/-- `A101986(n)-A212971(n)` -/
def P13948958211956700613.Spec : Prop :=
  ∀ n, P13948958211956700613.a n = A397975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13948958211956700613.correct : P13948958211956700613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397975] [A397975.P13948958211956700613.a, A397975.P7737740424573854809.a] [A101986, A101986.P13109186862732274564.a, A212971, A212971.P6573840531130706726.a, A045991, A045991.P16915764248010155243.a, A212974, A212974.P10823736606510417940.a]

end A397975

/-! ## A397975.P5144568943586516096

`A022267(n)-A330451(n)`
-/

namespace A397975.P5144568943586516096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022267 n - A330451 n

end

end A397975.P5144568943586516096

namespace A397975

/-- `A022267(n)-A330451(n)` -/
def P5144568943586516096.Spec : Prop :=
  ∀ n, P5144568943586516096.a n = A397975 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5144568943586516096.correct : P5144568943586516096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397975] [A397975.P5144568943586516096.a, A397975.P7737740424573854809.a] [A022267, A022267.P13664173545083149253.a, A330451, A330451.P4215825857966408815.a]

end A397975

/-!
# A397976: Lower (1,3/2) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397976, the canonical program `A397976.P16780566254008084014` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397976 has offset 0).

The definition of A397976 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397976.P3732132555379960008

`floor(n*(4*n+1)/2)`
-/

namespace A397976.P3732132555379960008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (4 * n + 1) : ℚ) / 2⌋

end

end A397976.P3732132555379960008

namespace A397976

/-- `floor(n*(4*n+1)/2)` -/
def P3732132555379960008.Spec : Prop :=
  ∀ n, P3732132555379960008.a n = A397976 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P3732132555379960008.correct : P3732132555379960008.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397976, Nat.add_sub_cancel, A397976.P3732132555379960008.a, A397976.P16780566254008084014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A397976

/-! ## A397976.P16780566254008084014

`ogf((2x+5x^2+x^3)/(1-2x+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397976

/-- `ogf((2x+5x^2+x^3)/(1-2x+2x^3-x^4))` -/
def P16780566254008084014.Spec : Prop :=
  ∀ n, P16780566254008084014.a n = A397976 n

theorem P16780566254008084014.correct : P16780566254008084014.Spec := by
  intro n
  simp only [A397976]

end A397976

/-! ## A397976.P721002621014880594

`∑[comp[or(2, n)]]+n²`
-/

namespace A397976.P721002621014880594
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A397976.P721002621014880594

namespace A397976

/-- `∑[comp[or(2, n)]]+n²` -/
def P721002621014880594.Spec : Prop :=
  ∀ n, (P721002621014880594.a n : ℤ) = A397976 n

end A397976

/-! ## A397976.P2817849042734919762

`∑[record[lcm(12, n)/12]+n]`
-/

namespace A397976.P2817849042734919762
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 12 n : ℚ) / 12

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397976.P2817849042734919762

namespace A397976

/-- `∑[record[lcm(12, n)/12]+n]` -/
def P2817849042734919762.Spec : Prop :=
  ∀ n, P2817849042734919762.a n = (A397976 n : ℚ)

end A397976

/-! ## A397976.P8717574411111708412

`∑[lt[n, or(2, n)]]+n²`
-/

namespace A397976.P8717574411111708412
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A397976.P8717574411111708412

namespace A397976

/-- `∑[lt[n, or(2, n)]]+n²` -/
def P8717574411111708412.Spec : Prop :=
  ∀ n, (P8717574411111708412.a n : ℤ) = A397976 n

end A397976

/-! ## A397976.P6919986795992824796

`∑[record[and(n, -3)]]+n²`
-/

namespace A397976.P6919986795992824796
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A397976.P6919986795992824796

namespace A397976

/-- `∑[record[and(n, -3)]]+n²` -/
def P6919986795992824796.Spec : Prop :=
  ∀ n, P6919986795992824796.a n = A397976 n

end A397976

/-! ## A397976.P1239977097264061529

`∑[a(n-2)+8]` with `a(0)=0, a(1)=2, a(2)=7`
-/

namespace A397976.P1239977097264061529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 7] fun n f1 =>
  f1 (n - 2) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397976.P1239977097264061529

namespace A397976

/-- `∑[a(n-2)+8]` -/
def P1239977097264061529.Spec : Prop :=
  ∀ n, (P1239977097264061529.a n : ℤ) = A397976 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1239977097264061529.correct : P1239977097264061529.Spec := by
  sequence_tactic Tactics.keepers_merged [A397976] [A397976.P1239977097264061529.f1, A397976.P1239977097264061529.a, A397976.P16780566254008084014.a] []

end A397976

/-! ## A397976.P6397715574959819300

`∑[∑[8-a(n-1)]]` with `a(0)=0, a(1)=2, a(2)=5`
-/

namespace A397976.P6397715574959819300
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5] fun n f2 =>
  8 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397976.P6397715574959819300

namespace A397976

/-- `∑[∑[8-a(n-1)]]` -/
def P6397715574959819300.Spec : Prop :=
  ∀ n, P6397715574959819300.a n = A397976 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6397715574959819300.correct : P6397715574959819300.Spec := by
  sequence_tactic Tactics.keepers_merged [A397976] [A397976.P6397715574959819300.f2, A397976.P6397715574959819300.f1, A397976.P6397715574959819300.a, A397976.P16780566254008084014.a] []

end A397976

/-! ## A397976.P7963985673798014934

`∑[2*n-and(1, n)]+n²`
-/

namespace A397976.P7963985673798014934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A397976.P7963985673798014934

namespace A397976

/-- `∑[2*n-and(1, n)]+n²` -/
def P7963985673798014934.Spec : Prop :=
  ∀ n, P7963985673798014934.a n = A397976 n

end A397976

/-! ## A397976.P10298662667393834262

`n²-∑[and(1, n)-2*n]`
-/

namespace A397976.P10298662667393834262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n : ℤ) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397976.P10298662667393834262

namespace A397976

/-- `n²-∑[and(1, n)-2*n]` -/
def P10298662667393834262.Spec : Prop :=
  ∀ n, P10298662667393834262.a n = A397976 n

end A397976

/-! ## A397976.P5342045720564770884

`∑[eq[n, and(n, n+2)]]+n²`
-/

namespace A397976.P5342045720564770884
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A397976.P5342045720564770884

namespace A397976

/-- `∑[eq[n, and(n, n+2)]]+n²` -/
def P5342045720564770884.Spec : Prop :=
  ∀ n, (P5342045720564770884.a n : ℤ) = A397976 n

end A397976

/-! ## A397976.P6588359988447619672

`8*n+a(n-2)-7` with `a(0)=0, a(1)=2`
-/

namespace A397976.P6588359988447619672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (8 * n : ℤ) + (a (n - 2) - 7)

end

end A397976.P6588359988447619672

namespace A397976

/-- `8*n+a(n-2)-7` -/
def P6588359988447619672.Spec : Prop :=
  ∀ n, P6588359988447619672.a n = A397976 n

/-- Found by the tactic `generating_function`. -/
theorem P6588359988447619672.correct : P6588359988447619672.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397976, Nat.add_sub_cancel, A397976.P6588359988447619672.a, A397976.P16780566254008084014.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397976

/-! ## A397976.P9385304286840067354

`8*n-(7-a(n-2))` with `a(0)=0, a(1)=2`
-/

namespace A397976.P9385304286840067354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (8 * n : ℤ) - (7 - a (n - 2))

end

end A397976.P9385304286840067354

namespace A397976

/-- `8*n-(7-a(n-2))` -/
def P9385304286840067354.Spec : Prop :=
  ∀ n, P9385304286840067354.a n = A397976 n

/-- Found by the tactic `generating_function`. -/
theorem P9385304286840067354.correct : P9385304286840067354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397976, Nat.add_sub_cancel, A397976.P9385304286840067354.a, A397976.P16780566254008084014.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397976

/-! ## A397976.P15124990615996446377

`C(2*n+1, 2)-ceil(n/2)`
-/

namespace A397976.P15124990615996446377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 1) 2 : ℤ) - ⌈(n : ℚ) / 2⌉

end

end A397976.P15124990615996446377

namespace A397976

/-- `C(2*n+1, 2)-ceil(n/2)` -/
def P15124990615996446377.Spec : Prop :=
  ∀ n, P15124990615996446377.a n = A397976 n

end A397976

/-! ## A397976.P15114596852259217212

`n*(2*n+1)-∑[n%2]`
-/

namespace A397976.P15114596852259217212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (2 * n + 1) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397976.P15114596852259217212

namespace A397976

/-- `n*(2*n+1)-∑[n%2]` -/
def P15114596852259217212.Spec : Prop :=
  ∀ n, P15114596852259217212.a n = A397976 n

/-- Found by the tactic `generating_function`. -/
theorem P15114596852259217212.correct : P15114596852259217212.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397976, Nat.add_sub_cancel, A397976.P15114596852259217212.f1, A397976.P15114596852259217212.a, A397976.P16780566254008084014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397976

/-! ## A397976.P8712483891689594057

`n*(2*n+1)-∑[and(1, n)]`
-/

namespace A397976.P8712483891689594057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (2 * n + 1) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397976.P8712483891689594057

namespace A397976

/-- `n*(2*n+1)-∑[and(1, n)]` -/
def P8712483891689594057.Spec : Prop :=
  ∀ n, P8712483891689594057.a n = A397976 n

end A397976

/-! ## A397976.P8181178186535774603

`∑[2*n+1-gcd(2, n+1)]+n²`
-/

namespace A397976.P8181178186535774603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - (Nat.gcd 2 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A397976.P8181178186535774603

namespace A397976

/-- `∑[2*n+1-gcd(2, n+1)]+n²` -/
def P8181178186535774603.Spec : Prop :=
  ∀ n, P8181178186535774603.a n = A397976 n

end A397976

/-! ## A397976.P10600962685961392422

`round(C(2*n+1, 2)-(2*n+1)/4)`
-/

namespace A397976.P10600962685961392422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (2 * n + 1) 2 : ℚ) - (2 * n + 1 : ℚ) / 4)

end

end A397976.P10600962685961392422

namespace A397976

/-- `round(C(2*n+1, 2)-(2*n+1)/4)` -/
def P10600962685961392422.Spec : Prop :=
  ∀ n, P10600962685961392422.a n = A397976 n

end A397976

/-! ## A397976.P18141587232591219654

`A139593(n)-n`
-/

namespace A397976.P18141587232591219654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139593 n - (n : ℤ)

end

end A397976.P18141587232591219654

namespace A397976

/-- `A139593(n)-n` -/
def P18141587232591219654.Spec : Prop :=
  ∀ n, P18141587232591219654.a n = A397976 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18141587232591219654.correct : P18141587232591219654.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397976, Nat.add_sub_cancel, A397976.P18141587232591219654.a, A397976.P16780566254008084014.a, A139593, A139593.P3967233417953035939.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 2, 5, 1] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397976

/-! ## A397976.P14222570222415641116

`A035608(n)+n²`
-/

namespace A397976.P14222570222415641116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035608 n + (n ^ 2 : ℤ)

end

end A397976.P14222570222415641116

namespace A397976

/-- `A035608(n)+n²` -/
def P14222570222415641116.Spec : Prop :=
  ∀ n, P14222570222415641116.a n = A397976 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14222570222415641116.correct : P14222570222415641116.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397976, Nat.add_sub_cancel, A397976.P14222570222415641116.a, A397976.P16780566254008084014.a, A035608, A035608.P12529111731240771770.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 2, 5, 1] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 3] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397976

/-!
# A397977: Upper (1,3/2) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397977, the canonical program `A397977.P4810330953495025307` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397977 has offset 0).

The definition of A397977 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397977.P4810330953495025307

`ogf((3x+3x^2+2x^3)/(1-2x+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397977

/-- `ogf((3x+3x^2+2x^3)/(1-2x+2x^3-x^4))` -/
def P4810330953495025307.Spec : Prop :=
  ∀ n, P4810330953495025307.a n = A397977 n

theorem P4810330953495025307.correct : P4810330953495025307.Spec := by
  intro n
  simp only [A397977]

end A397977

/-! ## A397977.P8002124037299490132

`ceil(((2*n)²+n)/2)`
-/

namespace A397977.P8002124037299490132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 * n) ^ 2 + n : ℚ) / 2⌉

end

end A397977.P8002124037299490132

namespace A397977

/-- `ceil(((2*n)²+n)/2)` -/
def P8002124037299490132.Spec : Prop :=
  ∀ n, P8002124037299490132.a n = A397977 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P8002124037299490132.correct : P8002124037299490132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397977, Nat.add_sub_cancel, A397977.P8002124037299490132.a, A397977.P4810330953495025307.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A397977

/-! ## A397977.P10889841787416809903

`∑[n%2]+2*n²`
-/

namespace A397977.P10889841787416809903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * n ^ 2

end

end A397977.P10889841787416809903

namespace A397977

/-- `∑[n%2]+2*n²` -/
def P10889841787416809903.Spec : Prop :=
  ∀ n, (P10889841787416809903.a n : ℤ) = A397977 n

/-- Found by the tactic `generating_function`. -/
theorem P10889841787416809903.correct : P10889841787416809903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397977, Nat.add_sub_cancel, A397977.P10889841787416809903.f1, A397977.P10889841787416809903.a, A397977.P4810330953495025307.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397977

/-! ## A397977.P2639002114951374679

`∑[and(1, n)]+2*n²`
-/

namespace A397977.P2639002114951374679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * n ^ 2

end

end A397977.P2639002114951374679

namespace A397977

/-- `∑[and(1, n)]+2*n²` -/
def P2639002114951374679.Spec : Prop :=
  ∀ n, (P2639002114951374679.a n : ℤ) = A397977 n

end A397977

/-! ## A397977.P7580279252479791116

`∑[record[lcm(3, n)-n]+n]`
-/

namespace A397977.P7580279252479791116
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 3 n : ℤ) - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397977.P7580279252479791116

namespace A397977

/-- `∑[record[lcm(3, n)-n]+n]` -/
def P7580279252479791116.Spec : Prop :=
  ∀ n, P7580279252479791116.a n = A397977 n

end A397977

/-! ## A397977.P2492391642724297559

`∑[8+a(n-2)]` with `a(0)=0, a(1)=3, a(2)=6`
-/

namespace A397977.P2492391642724297559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 6] fun n f1 =>
  8 + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397977.P2492391642724297559

namespace A397977

/-- `∑[8+a(n-2)]` -/
def P2492391642724297559.Spec : Prop :=
  ∀ n, (P2492391642724297559.a n : ℤ) = A397977 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2492391642724297559.correct : P2492391642724297559.Spec := by
  sequence_tactic Tactics.keepers_merged [A397977] [A397977.P2492391642724297559.f1, A397977.P2492391642724297559.a, A397977.P4810330953495025307.a] []

end A397977

/-! ## A397977.P15530778968882374145

`∑[∑[8-a(n-1)]]` with `a(0)=0, a(1)=3, a(2)=3`
-/

namespace A397977.P15530778968882374145
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 3] fun n f2 =>
  8 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397977.P15530778968882374145

namespace A397977

/-- `∑[∑[8-a(n-1)]]` -/
def P15530778968882374145.Spec : Prop :=
  ∀ n, P15530778968882374145.a n = A397977 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15530778968882374145.correct : P15530778968882374145.Spec := by
  sequence_tactic Tactics.keepers_merged [A397977] [A397977.P15530778968882374145.f2, A397977.P15530778968882374145.f1, A397977.P15530778968882374145.a, A397977.P4810330953495025307.a] []

end A397977

/-! ## A397977.P8322828648711985081

`8*n+a(n-2)-7` with `a(0)=0, a(1)=3`
-/

namespace A397977.P8322828648711985081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  (8 * n : ℤ) + (a (n - 2) - 7)

end

end A397977.P8322828648711985081

namespace A397977

/-- `8*n+a(n-2)-7` -/
def P8322828648711985081.Spec : Prop :=
  ∀ n, P8322828648711985081.a n = A397977 n

/-- Found by the tactic `generating_function`. -/
theorem P8322828648711985081.correct : P8322828648711985081.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397977, Nat.add_sub_cancel, A397977.P8322828648711985081.a, A397977.P4810330953495025307.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397977

/-! ## A397977.P248463454125637007

`8*n-(7-a(n-2))` with `a(0)=0, a(1)=3`
-/

namespace A397977.P248463454125637007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n a =>
  (8 * n : ℤ) - (7 - a (n - 2))

end

end A397977.P248463454125637007

namespace A397977

/-- `8*n-(7-a(n-2))` -/
def P248463454125637007.Spec : Prop :=
  ∀ n, P248463454125637007.a n = A397977 n

/-- Found by the tactic `generating_function`. -/
theorem P248463454125637007.correct : P248463454125637007.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397977, Nat.add_sub_cancel, A397977.P248463454125637007.a, A397977.P4810330953495025307.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397977

/-! ## A397977.P2190677201374528153

`C(2*n+1, 2)-floor(n/2)`
-/

namespace A397977.P2190677201374528153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 1) 2 : ℤ) - ⌊(n : ℚ) / 2⌋

end

end A397977.P2190677201374528153

namespace A397977

/-- `C(2*n+1, 2)-floor(n/2)` -/
def P2190677201374528153.Spec : Prop :=
  ∀ n, P2190677201374528153.a n = A397977 n

end A397977

/-! ## A397977.P17314650769818197044

`round(C(2*n+1, 2)-n/2)`
-/

namespace A397977.P17314650769818197044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (2 * n + 1) 2 : ℚ) - (n : ℚ) / 2)

end

end A397977.P17314650769818197044

namespace A397977

/-- `round(C(2*n+1, 2)-n/2)` -/
def P17314650769818197044.Spec : Prop :=
  ∀ n, P17314650769818197044.a n = A397977 n

end A397977

/-! ## A397977.P14236358074682900227

`floor((lcm(2, (2*n)²)+n+1)/2)`
-/

namespace A397977.P14236358074682900227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lcm 2 ((2 * n) ^ 2) + (n + 1) : ℚ) / 2⌋

end

end A397977.P14236358074682900227

namespace A397977

/-- `floor((lcm(2, (2*n)²)+n+1)/2)` -/
def P14236358074682900227.Spec : Prop :=
  ∀ n, P14236358074682900227.a n = A397977 n

end A397977

/-! ## A397977.P13506739564010733408

`floor((C(n+1, n)+(2*n)²)/2)`
-/

namespace A397977.P13506739564010733408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 1) n + (2 * n) ^ 2 : ℚ) / 2⌋

end

end A397977.P13506739564010733408

namespace A397977

/-- `floor((C(n+1, n)+(2*n)²)/2)` -/
def P13506739564010733408.Spec : Prop :=
  ∀ n, P13506739564010733408.a n = A397977 n

end A397977

/-! ## A397977.P3673910629283394766

`round(C(2*n+2*n+1, 2)/4)`
-/

namespace A397977.P3673910629283394766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (2 * n + (2 * n + 1)) 2 : ℚ) / 4)

end

end A397977.P3673910629283394766

namespace A397977

/-- `round(C(2*n+2*n+1, 2)/4)` -/
def P3673910629283394766.Spec : Prop :=
  ∀ n, P3673910629283394766.a n = A397977 n

end A397977

/-! ## A397977.P8600180240702857972

`floor(((2*n)²+n+1)/gcd(2, 2*n))`
-/

namespace A397977.P8600180240702857972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 + (n + 1) : ℚ) / (Nat.gcd 2 (2 * n) : ℚ)⌋

end

end A397977.P8600180240702857972

namespace A397977

/-- `floor(((2*n)²+n+1)/gcd(2, 2*n))` -/
def P8600180240702857972.Spec : Prop :=
  ∀ n, P8600180240702857972.a n = A397977 n

end A397977

/-! ## A397977.P816653820805653888

`round(lcm(2*n+2*n+1, 2*n)/4)`
-/

namespace A397977.P816653820805653888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lcm (2 * n + (2 * n + 1)) (2 * n) : ℚ) / 4)

end

end A397977.P816653820805653888

namespace A397977

/-- `round(lcm(2*n+2*n+1, 2*n)/4)` -/
def P816653820805653888.Spec : Prop :=
  ∀ n, P816653820805653888.a n = A397977 n

end A397977

/-! ## A397977.P15727131662755573281

`floor((and(2*n+1, 2*n)²+n+1)/2)`
-/

namespace A397977.P15727131662755573281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.land (2 * n + 1) (2 * n) ^ 2 + (n + 1) : ℚ) / 2⌋

end

end A397977.P15727131662755573281

namespace A397977

/-- `floor((and(2*n+1, 2*n)²+n+1)/2)` -/
def P15727131662755573281.Spec : Prop :=
  ∀ n, P15727131662755573281.a n = A397977 n

end A397977

/-! ## A397977.P18054928606854359653

`∑[gcd(n-1, ∑[2*n])]+(2*n+1)*(n-1)`
-/

namespace A397977.P18054928606854359653
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) - 1) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (2 * n + 1 : ℤ) * ((n : ℤ) - 1)

end

end A397977.P18054928606854359653

namespace A397977

/-- `∑[gcd(n-1, ∑[2*n])]+(2*n+1)*(n-1)` -/
def P18054928606854359653.Spec : Prop :=
  ∀ n, P18054928606854359653.a n = A397977 n

end A397977

/-! ## A397977.P3793495224143416715

`A139595(n)-2*n`
-/

namespace A397977.P3793495224143416715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139595 n - (2 * n : ℤ)

end

end A397977.P3793495224143416715

namespace A397977

/-- `A139595(n)-2*n` -/
def P3793495224143416715.Spec : Prop :=
  ∀ n, P3793495224143416715.a n = A397977 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3793495224143416715.correct : P3793495224143416715.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397977, Nat.add_sub_cancel, A397977.P3793495224143416715.a, A397977.P4810330953495025307.a, A139595, A139595.P1091652857520482394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 3, 3, 2] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 5, 3] [1, -2, 0, 2, -1] [1] [1, -2, 0, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397977

/-! ## A397977.P2795129152542597014

`A213502(n)-n^3`
-/

namespace A397977.P2795129152542597014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213502 n - (n ^ 3 : ℤ)

end

end A397977.P2795129152542597014

namespace A397977

/-- `A213502(n)-n^3` -/
def P2795129152542597014.Spec : Prop :=
  ∀ n, P2795129152542597014.a n = A397977 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2795129152542597014.correct : P2795129152542597014.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397977, Nat.add_sub_cancel, A397977.P2795129152542597014.a, A397977.P4810330953495025307.a, A213502, A213502.P3084684928232827676.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, 3, 3, 2] [1, -2, 0, 2, -1] [1, -3, 2, 2, -3, 1] [1, -5, 8, 0, -14, 14, 0, -8, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397977

/-!
# A397978: Lower (1/2,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397978, the canonical program `A397978.P337987089045620854` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397978 has offset 0).

The definition of A397978 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397978.P8225309690633847875

`floor(n*(5*n+1)/4)`
-/

namespace A397978.P8225309690633847875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (5 * n + 1) : ℚ) / 4⌋

end

end A397978.P8225309690633847875

namespace A397978

/-- `floor(n*(5*n+1)/4)` -/
def P8225309690633847875.Spec : Prop :=
  ∀ n, P8225309690633847875.a n = A397978 n

end A397978

/-! ## A397978.P8719577184100344926

`ogf((x+2x^2+x^3+x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))`
-/

namespace A397978.P8719577184100344926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 1, 1] [1, -3, 4, -4, 3, -1] n

end

end A397978.P8719577184100344926

namespace A397978

/-- `ogf((x+2x^2+x^3+x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))` -/
def P8719577184100344926.Spec : Prop :=
  ∀ n, P8719577184100344926.a n = A397978 n

/-- Found by the tactic `generating_function`. -/
theorem P8719577184100344926.correct : P8719577184100344926.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397978, Nat.add_sub_cancel, A397978.P8719577184100344926.a, A397978.P337987089045620854.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397978

/-! ## A397978.P337987089045620854

`3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=12, a(4)=21`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397978

/-- `3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` -/
def P337987089045620854.Spec : Prop :=
  ∀ n, P337987089045620854.a n = A397978 n

theorem P337987089045620854.correct : P337987089045620854.Spec := by
  intro n
  simp only [A397978]

end A397978

/-! ## A397978.P11732598812286537788

`∑[∑[char[or(2, n)]]]+n²`
-/

namespace A397978.P11732598812286537788
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A397978.P11732598812286537788

namespace A397978

/-- `∑[∑[char[or(2, n)]]]+n²` -/
def P11732598812286537788.Spec : Prop :=
  ∀ n, (P11732598812286537788.a n : ℤ) = A397978 n

end A397978

/-! ## A397978.P11430940391637724097

`∑[∑[and(2, n)/2]]+n²`
-/

namespace A397978.P11430940391637724097
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.land 2 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℚ)

end

end A397978.P11430940391637724097

namespace A397978

/-- `∑[∑[and(2, n)/2]]+n²` -/
def P11430940391637724097.Spec : Prop :=
  ∀ n, P11430940391637724097.a n = (A397978 n : ℚ)

end A397978

/-! ## A397978.P15465300993347417581

`∑[∑[floor(3*n/or(2, n))]]`
-/

namespace A397978.P15465300993347417581
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n : ℚ) / (Nat.lor 2 n : ℚ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397978.P15465300993347417581

namespace A397978

/-- `∑[∑[floor(3*n/or(2, n))]]` -/
def P15465300993347417581.Spec : Prop :=
  ∀ n, P15465300993347417581.a n = A397978 n

end A397978

/-! ## A397978.P16721064159805633613

`floor(C(n+1, 2)/2)+n²`
-/

namespace A397978.P16721064159805633613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 1) 2 : ℚ) / 2⌋ + (n ^ 2 : ℤ)

end

end A397978.P16721064159805633613

namespace A397978

/-- `floor(C(n+1, 2)/2)+n²` -/
def P16721064159805633613.Spec : Prop :=
  ∀ n, P16721064159805633613.a n = A397978 n

end A397978

/-! ## A397978.P9775410873385184030

`∑[∑[5-a(n-2)]]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=3`
-/

namespace A397978.P9775410873385184030
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 3] fun n f2 =>
  5 - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397978.P9775410873385184030

namespace A397978

/-- `∑[∑[5-a(n-2)]]` -/
def P9775410873385184030.Spec : Prop :=
  ∀ n, P9775410873385184030.a n = A397978 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9775410873385184030.correct : P9775410873385184030.Spec := by
  sequence_tactic Tactics.keepers_merged [A397978] [A397978.P9775410873385184030.f2, A397978.P9775410873385184030.f1, A397978.P9775410873385184030.a, A397978.P337987089045620854.a] []

end A397978

/-! ## A397978.P13211156720485540720

`A332495(n)-n`
-/

namespace A397978.P13211156720485540720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332495 n - (n : ℤ)

end

end A397978.P13211156720485540720

namespace A397978

/-- `A332495(n)-n` -/
def P13211156720485540720.Spec : Prop :=
  ∀ n, P13211156720485540720.a n = A397978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13211156720485540720.correct : P13211156720485540720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397978] [A397978.P13211156720485540720.a, A397978.P337987089045620854.a] [A332495, A332495.P7396450986801341155.a]

end A397978

/-! ## A397978.P3980604923969588032

`A398860(n)-n²`
-/

namespace A397978.P3980604923969588032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398860 n - (n ^ 2 : ℤ)

end

end A397978.P3980604923969588032

namespace A397978

/-- `A398860(n)-n²` -/
def P3980604923969588032.Spec : Prop :=
  ∀ n, P3980604923969588032.a n = A397978 n

end A397978

/-! ## A397978.P11924444313708520491

`A231559(n)+∑[n]`
-/

namespace A397978.P11924444313708520491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231559 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397978.P11924444313708520491

namespace A397978

/-- `A231559(n)+∑[n]` -/
def P11924444313708520491.Spec : Prop :=
  ∀ n, P11924444313708520491.a n = A397978 n

end A397978

/-! ## A397978.P10121277136804319606

`A397984(n)-∑[n]`
-/

namespace A397978.P10121277136804319606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397984 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397978.P10121277136804319606

namespace A397978

/-- `A397984(n)-∑[n]` -/
def P10121277136804319606.Spec : Prop :=
  ∀ n, P10121277136804319606.a n = A397978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10121277136804319606.correct : P10121277136804319606.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397978] [A397978.P10121277136804319606.f1, A397978.P10121277136804319606.a, A397978.P337987089045620854.a] [A397984, A397984.P7444801838713330577.a]

end A397978

/-! ## A397978.P10018580300382578477

`A398842(n)+2*n`
-/

namespace A397978.P10018580300382578477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398842 n + (2 * n : ℤ)

end

end A397978.P10018580300382578477

namespace A397978

/-- `A398842(n)+2*n` -/
def P10018580300382578477.Spec : Prop :=
  ∀ n, P10018580300382578477.a n = A397978 n

end A397978

/-! ## A397978.P13297775710125610554

`A301294(n)-(n+1)²`
-/

namespace A397978.P13297775710125610554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301294 n - ((n + 1) ^ 2 : ℤ)

end

end A397978.P13297775710125610554

namespace A397978

/-- `A301294(n)-(n+1)²` -/
def P13297775710125610554.Spec : Prop :=
  ∀ n, P13297775710125610554.a n = A397978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13297775710125610554.correct : P13297775710125610554.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397978] [A397978.P13297775710125610554.a, A397978.P337987089045620854.a] [A301294, A301294.P3934745825650091881.a]

end A397978

/-! ## A397978.P1976518070689880645

`∑[A301293(n)]-(n+1)²`
-/

namespace A397978.P1976518070689880645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301293 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A397978.P1976518070689880645

namespace A397978

/-- `∑[A301293(n)]-(n+1)²` -/
def P1976518070689880645.Spec : Prop :=
  ∀ n, P1976518070689880645.a n = A397978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1976518070689880645.correct : P1976518070689880645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397978] [A397978.P1976518070689880645.f1, A397978.P1976518070689880645.a, A397978.P337987089045620854.a] [A301293, A301293.P16402300677055153941.a]

end A397978

/-! ## A397978.P3647343242422137074

`A077043(n)+A038707(n)`
-/

namespace A397978.P3647343242422137074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077043 n + A038707 n

end

end A397978.P3647343242422137074

namespace A397978

/-- `A077043(n)+A038707(n)` -/
def P3647343242422137074.Spec : Prop :=
  ∀ n, P3647343242422137074.a n = A397978 n

end A397978

/-! ## A397978.P14276039355810523344

`A084684(n)+A082645(n)`
-/

namespace A397978.P14276039355810523344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084684 n + A082645 n

end

end A397978.P14276039355810523344

namespace A397978

/-- `A084684(n)+A082645(n)` -/
def P14276039355810523344.Spec : Prop :=
  ∀ n, P14276039355810523344.a n = A397978 n

end A397978

/-! ## A397978.P15218480419455462452

`A281026(n)+A161680(n)`
-/

namespace A397978.P15218480419455462452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281026 n + A161680 n

end

end A397978.P15218480419455462452

namespace A397978

/-- `A281026(n)+A161680(n)` -/
def P15218480419455462452.Spec : Prop :=
  ∀ n, P15218480419455462452.a n = A397978 n

end A397978

/-! ## A397978.P5465658848572481828

`A397986(n)+A071619(n)`
-/

namespace A397978.P5465658848572481828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397986 n + A071619 n

end

end A397978.P5465658848572481828

namespace A397978

/-- `A397986(n)+A071619(n)` -/
def P5465658848572481828.Spec : Prop :=
  ∀ n, P5465658848572481828.a n = A397978 n

end A397978

/-!
# A397979: Upper (1/2,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397979, the canonical program `A397979.P1436968017955477644` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397979 has offset 0).

The definition of A397979 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397979.P4331599565865036808

`ogf((2x+2x^3+x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))`
-/

namespace A397979.P4331599565865036808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 0, 2, 1] [1, -3, 4, -4, 3, -1] n

end

end A397979.P4331599565865036808

namespace A397979

/-- `ogf((2x+2x^3+x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))` -/
def P4331599565865036808.Spec : Prop :=
  ∀ n, P4331599565865036808.a n = A397979 n

/-- Found by the tactic `generating_function`. -/
theorem P4331599565865036808.correct : P4331599565865036808.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397979, Nat.add_sub_cancel, A397979.P4331599565865036808.a, A397979.P1436968017955477644.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397979

/-! ## A397979.P1436968017955477644

`3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=12, a(4)=21`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397979

/-- `3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` -/
def P1436968017955477644.Spec : Prop :=
  ∀ n, P1436968017955477644.a n = A397979 n

theorem P1436968017955477644.correct : P1436968017955477644.Spec := by
  intro n
  simp only [A397979]

end A397979

/-! ## A397979.P2815352320394328606

`ceil(∑[n/2]+n²)`
-/

namespace A397979.P2815352320394328606
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℚ)⌉

end

end A397979.P2815352320394328606

namespace A397979

/-- `ceil(∑[n/2]+n²)` -/
def P2815352320394328606.Spec : Prop :=
  ∀ n, P2815352320394328606.a n = A397979 n

end A397979

/-! ## A397979.P13315968885828004536

`ceil(C(n+1, 2)/2)+n²`
-/

namespace A397979.P13315968885828004536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (n + 1) 2 : ℚ) / 2⌉ + (n ^ 2 : ℤ)

end

end A397979.P13315968885828004536

namespace A397979

/-- `ceil(C(n+1, 2)/2)+n²` -/
def P13315968885828004536.Spec : Prop :=
  ∀ n, P13315968885828004536.a n = A397979 n

end A397979

/-! ## A397979.P7359142003716708680

`∑[∑[5-a(n-2)]]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=2`
-/

namespace A397979.P7359142003716708680
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 2, 2] fun n f2 =>
  5 - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397979.P7359142003716708680

namespace A397979

/-- `∑[∑[5-a(n-2)]]` -/
def P7359142003716708680.Spec : Prop :=
  ∀ n, P7359142003716708680.a n = A397979 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7359142003716708680.correct : P7359142003716708680.Spec := by
  sequence_tactic Tactics.keepers_merged [A397979] [A397979.P7359142003716708680.f2, A397979.P7359142003716708680.f1, A397979.P7359142003716708680.a, A397979.P1436968017955477644.a] []

end A397979

/-! ## A397979.P16595021321872768117

`n+ceil((5*C(n, 2)+n)/2)`
-/

namespace A397979.P16595021321872768117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ⌈(5 * Nat.choose n 2 + n : ℚ) / 2⌉

end

end A397979.P16595021321872768117

namespace A397979

/-- `n+ceil((5*C(n, 2)+n)/2)` -/
def P16595021321872768117.Spec : Prop :=
  ∀ n, P16595021321872768117.a n = A397979 n

end A397979

/-! ## A397979.P16527856286730043871

`floor((C(n+1, 2)+1)/2)+n²`
-/

namespace A397979.P16527856286730043871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 1) 2 + 1 : ℚ) / 2⌋ + (n ^ 2 : ℤ)

end

end A397979.P16527856286730043871

namespace A397979

/-- `floor((C(n+1, 2)+1)/2)+n²` -/
def P16527856286730043871.Spec : Prop :=
  ∀ n, P16527856286730043871.a n = A397979 n

end A397979

/-! ## A397979.P222464710330355409

`floor((∑[n+1]+C(2*n, 2))/2)`
-/

namespace A397979.P222464710330355409
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (2 * n) 2 : ℕ) : ℚ) / 2⌋

end

end A397979.P222464710330355409

namespace A397979

/-- `floor((∑[n+1]+C(2*n, 2))/2)` -/
def P222464710330355409.Spec : Prop :=
  ∀ n, P222464710330355409.a n = A397979 n

end A397979

/-! ## A397979.P13684532000142885203

`A398861(n)-n²`
-/

namespace A397979.P13684532000142885203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398861 n - (n ^ 2 : ℤ)

end

end A397979.P13684532000142885203

namespace A397979

/-- `A398861(n)-n²` -/
def P13684532000142885203.Spec : Prop :=
  ∀ n, P13684532000142885203.a n = A397979 n

end A397979

/-! ## A397979.P16821884430687642217

`A340648(n)+∑[n]`
-/

namespace A397979.P16821884430687642217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340648 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397979.P16821884430687642217

namespace A397979

/-- `A340648(n)+∑[n]` -/
def P16821884430687642217.Spec : Prop :=
  ∀ n, P16821884430687642217.a n = A397979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16821884430687642217.correct : P16821884430687642217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397979] [A397979.P16821884430687642217.f1, A397979.P16821884430687642217.a, A397979.P1436968017955477644.a] [A340648, A340648.P3677366552477947862.a]

end A397979

/-! ## A397979.P10787882244543194669

`A397985(n)-∑[n]`
-/

namespace A397979.P10787882244543194669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397985 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397979.P10787882244543194669

namespace A397979

/-- `A397985(n)-∑[n]` -/
def P10787882244543194669.Spec : Prop :=
  ∀ n, P10787882244543194669.a n = A397979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10787882244543194669.correct : P10787882244543194669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397979] [A397979.P10787882244543194669.f1, A397979.P10787882244543194669.a, A397979.P1436968017955477644.a] [A397985, A397985.P8730540323721886037.a]

end A397979

/-! ## A397979.P3327005633888646032

`A398843(n)+2*n`
-/

namespace A397979.P3327005633888646032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398843 n + (2 * n : ℤ)

end

end A397979.P3327005633888646032

namespace A397979

/-- `A398843(n)+2*n` -/
def P3327005633888646032.Spec : Prop :=
  ∀ n, P3327005633888646032.a n = A397979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3327005633888646032.correct : P3327005633888646032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397979] [A397979.P3327005633888646032.a, A397979.P1436968017955477644.a] [A398843, A398843.P9440608218935463149.a]

end A397979

/-! ## A397979.P5996407023436138895

`∑[A004525(n)]+n²`
-/

namespace A397979.P5996407023436138895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A397979.P5996407023436138895

namespace A397979

/-- `∑[A004525(n)]+n²` -/
def P5996407023436138895.Spec : Prop :=
  ∀ n, P5996407023436138895.a n = A397979 n

end A397979

/-! ## A397979.P14706834714415015742

`A054925(n+1)+n²`
-/

namespace A397979.P14706834714415015742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054925 (n + 1) + (n ^ 2 : ℤ)

end

end A397979.P14706834714415015742

namespace A397979

/-- `A054925(n+1)+n²` -/
def P14706834714415015742.Spec : Prop :=
  ∀ n, P14706834714415015742.a n = A397979 n

end A397979

/-! ## A397979.P9399412948407922227

`A301292(n)-(n+1)²`
-/

namespace A397979.P9399412948407922227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301292 n - ((n + 1) ^ 2 : ℤ)

end

end A397979.P9399412948407922227

namespace A397979

/-- `A301292(n)-(n+1)²` -/
def P9399412948407922227.Spec : Prop :=
  ∀ n, P9399412948407922227.a n = A397979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9399412948407922227.correct : P9399412948407922227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397979] [A397979.P9399412948407922227.a, A397979.P1436968017955477644.a] [A301292, A301292.P14712436172727006513.a]

end A397979

/-! ## A397979.P6193808705920575187

`∑[A301291(n)]-(n+1)²`
-/

namespace A397979.P6193808705920575187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301291 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A397979.P6193808705920575187

namespace A397979

/-- `∑[A301291(n)]-(n+1)²` -/
def P6193808705920575187.Spec : Prop :=
  ∀ n, P6193808705920575187.a n = A397979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6193808705920575187.correct : P6193808705920575187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397979] [A397979.P6193808705920575187.f1, A397979.P6193808705920575187.a, A397979.P1436968017955477644.a] [A301291, A301291.P14013868135471218190.a]

end A397979

/-! ## A397979.P1081278707775854451

`A110655(n)+A032527(n)`
-/

namespace A397979.P1081278707775854451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 n + A032527 n

end

end A397979.P1081278707775854451

namespace A397979

/-- `A110655(n)+A032527(n)` -/
def P1081278707775854451.Spec : Prop :=
  ∀ n, P1081278707775854451.a n = A397979 n

end A397979

/-! ## A397979.P14247829423364699317

`A173562(n)+A008811(n)`
-/

namespace A397979.P14247829423364699317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173562 n + A008811 n

end

end A397979.P14247829423364699317

namespace A397979

/-- `A173562(n)+A008811(n)` -/
def P14247829423364699317.Spec : Prop :=
  ∀ n, P14247829423364699317.a n = A397979 n

end A397979

/-! ## A397979.P11185654242820656948

`A330707(n)+A104563(n)`
-/

namespace A397979.P11185654242820656948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330707 n + A104563 n

end

end A397979.P11185654242820656948

namespace A397979

/-- `A330707(n)+A104563(n)` -/
def P11185654242820656948.Spec : Prop :=
  ∀ n, P11185654242820656948.a n = A397979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11185654242820656948.correct : P11185654242820656948.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397979] [A397979.P11185654242820656948.a, A397979.P1436968017955477644.a] [A104563, A104563.P2588928169929013683.a, A330707, A330707.P14518426581680011043.a]

end A397979

/-! ## A397979.P12489478691381528281

`A001105(n)-A231559(n)`
-/

namespace A397979.P12489478691381528281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 n - A231559 n

end

end A397979.P12489478691381528281

namespace A397979

/-- `A001105(n)-A231559(n)` -/
def P12489478691381528281.Spec : Prop :=
  ∀ n, P12489478691381528281.a n = A397979 n

end A397979

/-!
# A397980: Lower (1/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397980, the canonical program `A397980.P11192333638417042657` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397980 has offset 0).

The definition of A397980 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397980.P13453258234371511506

`floor(n*(7*n+1)/6)`
-/

namespace A397980.P13453258234371511506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (7 * n + 1) : ℚ) / 6⌋

end

end A397980.P13453258234371511506

namespace A397980

/-- `floor(n*(7*n+1)/6)` -/
def P13453258234371511506.Spec : Prop :=
  ∀ n, P13453258234371511506.a n = A397980 n

end A397980

/-! ## A397980.P11786796413362287755

`ogf((x+3x^2+2x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A397980.P11786796413362287755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 2, 1] [1, -2, 1, -1, 2, -1] n

end

end A397980.P11786796413362287755

namespace A397980

/-- `ogf((x+3x^2+2x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P11786796413362287755.Spec : Prop :=
  ∀ n, P11786796413362287755.a n = A397980 n

/-- Found by the tactic `generating_function`. -/
theorem P11786796413362287755.correct : P11786796413362287755.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397980, Nat.add_sub_cancel, A397980.P11786796413362287755.a, A397980.P11192333638417042657.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397980

/-! ## A397980.P11192333638417042657

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=11, a(4)=19`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397980

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P11192333638417042657.Spec : Prop :=
  ∀ n, P11192333638417042657.a n = A397980 n

theorem P11192333638417042657.correct : P11192333638417042657.Spec := by
  intro n
  simp only [A397980]

end A397980

/-! ## A397980.P1209546452656030244

`∑[a(n-3)+7]` with `a(0)=0, a(1)=1, a(2)=4, a(3)=6`
-/

namespace A397980.P1209546452656030244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4, 6] fun n f1 =>
  f1 (n - 3) + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397980.P1209546452656030244

namespace A397980

/-- `∑[a(n-3)+7]` -/
def P1209546452656030244.Spec : Prop :=
  ∀ n, (P1209546452656030244.a n : ℤ) = A397980 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1209546452656030244.correct : P1209546452656030244.Spec := by
  sequence_tactic Tactics.keepers_merged [A397980] [A397980.P1209546452656030244.f1, A397980.P1209546452656030244.a, A397980.P11192333638417042657.a] []

end A397980

/-! ## A397980.P10483737118687366575

`floor(C(n+1, 2)/3)+n²`
-/

namespace A397980.P10483737118687366575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 1) 2 : ℚ) / 3⌋ + (n ^ 2 : ℤ)

end

end A397980.P10483737118687366575

namespace A397980

/-- `floor(C(n+1, 2)/3)+n²` -/
def P10483737118687366575.Spec : Prop :=
  ∀ n, P10483737118687366575.a n = A397980 n

end A397980

/-! ## A397980.P12037403037689395521

`round(C(n+1, 2)/3)+n²`
-/

namespace A397980.P12037403037689395521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (n + 1) 2 : ℚ) / 3) + (n ^ 2 : ℤ)

end

end A397980.P12037403037689395521

namespace A397980

/-- `round(C(n+1, 2)/3)+n²` -/
def P12037403037689395521.Spec : Prop :=
  ∀ n, P12037403037689395521.a n = A397980 n

end A397980

/-! ## A397980.P11206987577811115319

`∑[∑[floor(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=2, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A397980.P11206987577811115319
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 2, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397980.P11206987577811115319

namespace A397980

/-- `∑[∑[floor(a(n-3))]]` -/
def P11206987577811115319.Spec : Prop :=
  ∀ n, (P11206987577811115319.a n : ℤ) = A397980 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11206987577811115319.correct : P11206987577811115319.Spec := by
  sequence_tactic Tactics.keepers_merged [A397980] [A397980.P11206987577811115319.f2, A397980.P11206987577811115319.f1, A397980.P11206987577811115319.a, A397980.P11192333638417042657.a] []

end A397980

/-! ## A397980.P6390157061079302871

`A398858(n)-n²`
-/

namespace A397980.P6390157061079302871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398858 n - (n ^ 2 : ℤ)

end

end A397980.P6390157061079302871

namespace A397980

/-- `A398858(n)-n²` -/
def P6390157061079302871.Spec : Prop :=
  ∀ n, P6390157061079302871.a n = A397980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6390157061079302871.correct : P6390157061079302871.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397980] [A397980.P6390157061079302871.a, A397980.P11192333638417042657.a] [A398858, A398858.P16912354617135748286.a]

end A397980

/-! ## A397980.P17974710395844304768

`A398202(n)-∑[n]`
-/

namespace A397980.P17974710395844304768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398202 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397980.P17974710395844304768

namespace A397980

/-- `A398202(n)-∑[n]` -/
def P17974710395844304768.Spec : Prop :=
  ∀ n, P17974710395844304768.a n = A397980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17974710395844304768.correct : P17974710395844304768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397980] [A397980.P17974710395844304768.f1, A397980.P17974710395844304768.a, A397980.P11192333638417042657.a] [A398202, A398202.P5570466732706551257.a]

end A397980

/-! ## A397980.P5010344650800773610

`A130518(n+1)+n²`
-/

namespace A397980.P5010344650800773610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (n + 1) + (n ^ 2 : ℤ)

end

end A397980.P5010344650800773610

namespace A397980

/-- `A130518(n+1)+n²` -/
def P5010344650800773610.Spec : Prop :=
  ∀ n, P5010344650800773610.a n = A397980 n

end A397980

/-! ## A397980.P12803614667056837395

`∑[A047386(n+1)]-n`
-/

namespace A397980.P12803614667056837395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047386 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A397980.P12803614667056837395

namespace A397980

/-- `∑[A047386(n+1)]-n` -/
def P12803614667056837395.Spec : Prop :=
  ∀ n, P12803614667056837395.a n = A397980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12803614667056837395.correct : P12803614667056837395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397980] [A397980.P12803614667056837395.f1, A397980.P12803614667056837395.a, A397980.P11192333638417042657.a] [A047386, A047386.P2577178386288031813.a]

end A397980

/-! ## A397980.P13315667962189139542

`∑[A298786(n)-(n+1)]`
-/

namespace A397980.P13315667962189139542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298786 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397980.P13315667962189139542

namespace A397980

/-- `∑[A298786(n)-(n+1)]` -/
def P13315667962189139542.Spec : Prop :=
  ∀ n, P13315667962189139542.a n = A397980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13315667962189139542.correct : P13315667962189139542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397980] [A397980.P13315667962189139542.f1, A397980.P13315667962189139542.a, A397980.P11192333638417042657.a] [A298786, A298786.P14431482331037710348.a]

end A397980

/-! ## A397980.P215288167187325169

`A298787(n)-∑[n+1]`
-/

namespace A397980.P215288167187325169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298787 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397980.P215288167187325169

namespace A397980

/-- `A298787(n)-∑[n+1]` -/
def P215288167187325169.Spec : Prop :=
  ∀ n, P215288167187325169.a n = A397980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P215288167187325169.correct : P215288167187325169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397980] [A397980.P215288167187325169.f1, A397980.P215288167187325169.a, A397980.P11192333638417042657.a] [A298787, A298787.P6170136641178690964.a]

end A397980

/-! ## A397980.P8186805907776627741

`A397988(n)+A000982(n)`
-/

namespace A397980.P8186805907776627741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397988 n + A000982 n

end

end A397980.P8186805907776627741

namespace A397980

/-- `A397988(n)+A000982(n)` -/
def P8186805907776627741.Spec : Prop :=
  ∀ n, P8186805907776627741.a n = A397980 n

end A397980

/-! ## A397980.P6281860043458974871

`A389142(n)+A071619(n)`
-/

namespace A397980.P6281860043458974871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389142 n + A071619 n

end

end A397980.P6281860043458974871

namespace A397980

/-- `A389142(n)+A071619(n)` -/
def P6281860043458974871.Spec : Prop :=
  ∀ n, P6281860043458974871.a n = A397980 n

end A397980

/-! ## A397980.P2670693100718117781

`A393678(n)+A374702(n)`
-/

namespace A397980.P2670693100718117781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393678 n + A374702 n

end

end A397980.P2670693100718117781

namespace A397980

/-- `A393678(n)+A374702(n)` -/
def P2670693100718117781.Spec : Prop :=
  ∀ n, P2670693100718117781.a n = A397980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2670693100718117781.correct : P2670693100718117781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397980] [A397980.P2670693100718117781.a, A397980.P11192333638417042657.a] [A374702, A374702.P8244700033430720558.a, A393678, A393678.P16894942421807432163.a]

end A397980

/-! ## A397980.P3146281384983264296

`A005891(n)-A212978(n)`
-/

namespace A397980.P3146281384983264296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005891 n - A212978 n

end

end A397980.P3146281384983264296

namespace A397980

/-- `A005891(n)-A212978(n)` -/
def P3146281384983264296.Spec : Prop :=
  ∀ n, P3146281384983264296.a n = A397980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3146281384983264296.correct : P3146281384983264296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397980] [A397980.P3146281384983264296.a, A397980.P11192333638417042657.a] [A005891, A005891.P7384459603047225477.a, A212978, A212978.P17583256328494453819.a]

end A397980

/-! ## A397980.P15573357127465537937

`A008748(n)-A258837(n)`
-/

namespace A397980.P15573357127465537937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008748 n - A258837 n

end

end A397980.P15573357127465537937

namespace A397980

/-- `A008748(n)-A258837(n)` -/
def P15573357127465537937.Spec : Prop :=
  ∀ n, P15573357127465537937.a n = A397980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15573357127465537937.correct : P15573357127465537937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397980] [A397980.P15573357127465537937.a, A397980.P11192333638417042657.a] [A008748, A008748.P11032146120003319318.a, A258837, A258837.P16350684666179390251.a]

end A397980

/-! ## A397980.P1422388318951949174

`A147875(n)-A211480(n)`
-/

namespace A397980.P1422388318951949174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147875 n - A211480 n

end

end A397980.P1422388318951949174

namespace A397980

/-- `A147875(n)-A211480(n)` -/
def P1422388318951949174.Spec : Prop :=
  ∀ n, P1422388318951949174.a n = A397980 n

end A397980

/-! ## A397980.P8165247901553355384

`A256320(n)-A130518(n)`
-/

namespace A397980.P8165247901553355384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256320 n - A130518 n

end

end A397980.P8165247901553355384

namespace A397980

/-- `A256320(n)-A130518(n)` -/
def P8165247901553355384.Spec : Prop :=
  ∀ n, P8165247901553355384.a n = A397980 n

end A397980

/-!
# A397981: Upper (1/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397981, the canonical program `A397981.P14393984382924941802` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397981 has offset 0).

The definition of A397981 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397981.P2326685717369338455

`ceil(n*(7*n+1)/6)`
-/

namespace A397981.P2326685717369338455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (7 * n + 1) : ℚ) / 6⌉

end

end A397981.P2326685717369338455

namespace A397981

/-- `ceil(n*(7*n+1)/6)` -/
def P2326685717369338455.Spec : Prop :=
  ∀ n, P2326685717369338455.a n = A397981 n

end A397981

/-! ## A397981.P13228050797806030772

`ogf((2x+x^2+3x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A397981.P13228050797806030772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, 3, 1] [1, -2, 1, -1, 2, -1] n

end

end A397981.P13228050797806030772

namespace A397981

/-- `ogf((2x+x^2+3x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P13228050797806030772.Spec : Prop :=
  ∀ n, P13228050797806030772.a n = A397981 n

/-- Found by the tactic `generating_function`. -/
theorem P13228050797806030772.correct : P13228050797806030772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397981, Nat.add_sub_cancel, A397981.P13228050797806030772.a, A397981.P14393984382924941802.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397981

/-! ## A397981.P14393984382924941802

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=11, a(4)=20`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397981

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P14393984382924941802.Spec : Prop :=
  ∀ n, P14393984382924941802.a n = A397981 n

theorem P14393984382924941802.correct : P14393984382924941802.Spec := by
  intro n
  simp only [A397981]

end A397981

/-! ## A397981.P7666901799187638445

`∑[a(n-3)+7]` with `a(0)=0, a(1)=2, a(2)=3, a(3)=6`
-/

namespace A397981.P7666901799187638445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 3, 6] fun n f1 =>
  f1 (n - 3) + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397981.P7666901799187638445

namespace A397981

/-- `∑[a(n-3)+7]` -/
def P7666901799187638445.Spec : Prop :=
  ∀ n, (P7666901799187638445.a n : ℤ) = A397981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7666901799187638445.correct : P7666901799187638445.Spec := by
  sequence_tactic Tactics.keepers_merged [A397981] [A397981.P7666901799187638445.f1, A397981.P7666901799187638445.a, A397981.P14393984382924941802.a] []

end A397981

/-! ## A397981.P5771194434759252148

`ceil(C(n+1, 2)/3)+n²`
-/

namespace A397981.P5771194434759252148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (n + 1) 2 : ℚ) / 3⌉ + (n ^ 2 : ℤ)

end

end A397981.P5771194434759252148

namespace A397981

/-- `ceil(C(n+1, 2)/3)+n²` -/
def P5771194434759252148.Spec : Prop :=
  ∀ n, P5771194434759252148.a n = A397981 n

end A397981

/-! ## A397981.P2759768258000872615

`∑[∑[floor(a(n-3))]]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=3, a(4)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A397981.P2759768258000872615
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 1, 3, 3] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397981.P2759768258000872615

namespace A397981

/-- `∑[∑[floor(a(n-3))]]` -/
def P2759768258000872615.Spec : Prop :=
  ∀ n, (P2759768258000872615.a n : ℤ) = A397981 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2759768258000872615.correct : P2759768258000872615.Spec := by
  sequence_tactic Tactics.keepers_merged [A397981] [A397981.P2759768258000872615.f2, A397981.P2759768258000872615.f1, A397981.P2759768258000872615.a, A397981.P14393984382924941802.a] []

end A397981

/-! ## A397981.P3617256539393224371

`A398859(n)-n²`
-/

namespace A397981.P3617256539393224371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398859 n - (n ^ 2 : ℤ)

end

end A397981.P3617256539393224371

namespace A397981

/-- `A398859(n)-n²` -/
def P3617256539393224371.Spec : Prop :=
  ∀ n, P3617256539393224371.a n = A397981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3617256539393224371.correct : P3617256539393224371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397981] [A397981.P3617256539393224371.a, A397981.P14393984382924941802.a] [A398859, A398859.P10386935408754022732.a]

end A397981

/-! ## A397981.P1708174047145809307

`A398203(n)-∑[n]`
-/

namespace A397981.P1708174047145809307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398203 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397981.P1708174047145809307

namespace A397981

/-- `A398203(n)-∑[n]` -/
def P1708174047145809307.Spec : Prop :=
  ∀ n, P1708174047145809307.a n = A397981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1708174047145809307.correct : P1708174047145809307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397981] [A397981.P1708174047145809307.f1, A397981.P1708174047145809307.a, A397981.P14393984382924941802.a] [A398203, A398203.P13519331803441787108.a]

end A397981

/-! ## A397981.P18436040737916221759

`∑[A047342(n+1)]-n`
-/

namespace A397981.P18436040737916221759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A397981.P18436040737916221759

namespace A397981

/-- `∑[A047342(n+1)]-n` -/
def P18436040737916221759.Spec : Prop :=
  ∀ n, P18436040737916221759.a n = A397981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18436040737916221759.correct : P18436040737916221759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397981] [A397981.P18436040737916221759.f1, A397981.P18436040737916221759.a, A397981.P14393984382924941802.a] [A047342, A047342.P2366620083164869497.a]

end A397981

/-! ## A397981.P11793346351849852928

`∑[A298784(n)-(n+1)]`
-/

namespace A397981.P11793346351849852928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298784 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397981.P11793346351849852928

namespace A397981

/-- `∑[A298784(n)-(n+1)]` -/
def P11793346351849852928.Spec : Prop :=
  ∀ n, P11793346351849852928.a n = A397981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11793346351849852928.correct : P11793346351849852928.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397981] [A397981.P11793346351849852928.f1, A397981.P11793346351849852928.a, A397981.P14393984382924941802.a] [A298784, A298784.P6278140967888580230.a]

end A397981

/-! ## A397981.P6784135242620819388

`A298785(n)-∑[n+1]`
-/

namespace A397981.P6784135242620819388
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298785 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397981.P6784135242620819388

namespace A397981

/-- `A298785(n)-∑[n+1]` -/
def P6784135242620819388.Spec : Prop :=
  ∀ n, P6784135242620819388.a n = A397981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6784135242620819388.correct : P6784135242620819388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397981] [A397981.P6784135242620819388.f1, A397981.P6784135242620819388.a, A397981.P14393984382924941802.a] [A298785, A298785.P5971004465829544622.a]

end A397981

/-! ## A397981.P18399364592641300366

`A389317(n)+A130518(n)`
-/

namespace A397981.P18399364592641300366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389317 n + A130518 n

end

end A397981.P18399364592641300366

namespace A397981

/-- `A389317(n)+A130518(n)` -/
def P18399364592641300366.Spec : Prop :=
  ∀ n, P18399364592641300366.a n = A397981 n

end A397981

/-! ## A397981.P17848681016478026429

`A014105(n)-A194275(n)`
-/

namespace A397981.P17848681016478026429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014105 n - A194275 n

end

end A397981.P17848681016478026429

namespace A397981

/-- `A014105(n)-A194275(n)` -/
def P17848681016478026429.Spec : Prop :=
  ∀ n, P17848681016478026429.a n = A397981 n

end A397981

/-! ## A397981.P5282828045445322431

`A104249(n)-A208994(n)`
-/

namespace A397981.P5282828045445322431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104249 n - A208994 n

end

end A397981.P5282828045445322431

namespace A397981

/-- `A104249(n)-A208994(n)` -/
def P5282828045445322431.Spec : Prop :=
  ∀ n, P5282828045445322431.a n = A397981 n

end A397981

/-! ## A397981.P2868424623178022747

`A001105(n)-A398204(n)`
-/

namespace A397981.P2868424623178022747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001105 n - A398204 n

end

end A397981.P2868424623178022747

namespace A397981

/-- `A001105(n)-A398204(n)` -/
def P2868424623178022747.Spec : Prop :=
  ∀ n, P2868424623178022747.a n = A397981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2868424623178022747.correct : P2868424623178022747.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397981] [A397981.P2868424623178022747.a, A397981.P14393984382924941802.a] [A001105, A001105.P6098599260439307493.a, A398204, A398204.P14484470933449480928.a]

end A397981

/-! ## A397981.P7187270562912159311

`A005475(n)-A397982(n)`
-/

namespace A397981.P7187270562912159311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005475 n - A397982 n

end

end A397981.P7187270562912159311

namespace A397981

/-- `A005475(n)-A397982(n)` -/
def P7187270562912159311.Spec : Prop :=
  ∀ n, P7187270562912159311.a n = A397981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7187270562912159311.correct : P7187270562912159311.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397981] [A397981.P7187270562912159311.a, A397981.P14393984382924941802.a] [A005475, A005475.P15184904620928258333.a, A397982, A397982.P9815716747188698397.a]

end A397981

/-! ## A397981.P1149659498349369245

`A033428(n)-A398856(n)`
-/

namespace A397981.P1149659498349369245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033428 n - A398856 n

end

end A397981.P1149659498349369245

namespace A397981

/-- `A033428(n)-A398856(n)` -/
def P1149659498349369245.Spec : Prop :=
  ∀ n, P1149659498349369245.a n = A397981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1149659498349369245.correct : P1149659498349369245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397981] [A397981.P1149659498349369245.a, A397981.P14393984382924941802.a] [A033428, A033428.P10473664201403486648.a, A398856, A398856.P13260625199673236660.a]

end A397981

/-! ## A397981.P5109732125279732722

`A398855(n)-A161680(n)`
-/

namespace A397981.P5109732125279732722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398855 n - A161680 n

end

end A397981.P5109732125279732722

namespace A397981

/-- `A398855(n)-A161680(n)` -/
def P5109732125279732722.Spec : Prop :=
  ∀ n, P5109732125279732722.a n = A397981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5109732125279732722.correct : P5109732125279732722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397981] [A397981.P5109732125279732722.a, A397981.P14393984382924941802.a] [A161680, A161680.P17206074215489759881.a, A398855, A398855.P4235946344407734571.a]

end A397981

/-! ## A397981.P13123516919295782241

`A397973(n)+A128422(n+1)`
-/

namespace A397981.P13123516919295782241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397973 n + A128422 (n + 1)

end

end A397981.P13123516919295782241

namespace A397981

/-- `A397973(n)+A128422(n+1)` -/
def P13123516919295782241.Spec : Prop :=
  ∀ n, P13123516919295782241.a n = A397981 n

end A397981

/-! ## A397981.P3864972832430207071

`A045943(n)-A071408(n+1)`
-/

namespace A397981.P3864972832430207071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045943 n - A071408 (n + 1)

end

end A397981.P3864972832430207071

namespace A397981

/-- `A045943(n)-A071408(n+1)` -/
def P3864972832430207071.Spec : Prop :=
  ∀ n, P3864972832430207071.a n = A397981 n

end A397981

/-!
# A397982: Lower (2/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397982, the canonical program `A397982.P9815716747188698397` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397982 has offset 0).

The definition of A397982 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397982.P13434019822026011607

`floor(n*(4*n+1)/3)`
-/

namespace A397982.P13434019822026011607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (4 * n + 1) : ℚ) / 3⌋

end

end A397982.P13434019822026011607

namespace A397982

/-- `floor(n*(4*n+1)/3)` -/
def P13434019822026011607.Spec : Prop :=
  ∀ n, P13434019822026011607.a n = A397982 n

end A397982

/-! ## A397982.P6684104791745860463

`ogf((x+4x^2+2x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A397982.P6684104791745860463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 2, 1] [1, -2, 1, -1, 2, -1] n

end

end A397982.P6684104791745860463

namespace A397982

/-- `ogf((x+4x^2+2x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P6684104791745860463.Spec : Prop :=
  ∀ n, P6684104791745860463.a n = A397982 n

/-- Found by the tactic `generating_function`. -/
theorem P6684104791745860463.correct : P6684104791745860463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397982, Nat.add_sub_cancel, A397982.P6684104791745860463.a, A397982.P9815716747188698397.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397982

/-! ## A397982.P9815716747188698397

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=13, a(4)=22`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397982

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P9815716747188698397.Spec : Prop :=
  ∀ n, P9815716747188698397.a n = A397982 n

theorem P9815716747188698397.correct : P9815716747188698397.Spec := by
  intro n
  simp only [A397982]

end A397982

/-! ## A397982.P17360672716019607818

`∑[∑[and(2, n%3)]]+n²`
-/

namespace A397982.P17360672716019607818
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (n % 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A397982.P17360672716019607818

namespace A397982

/-- `∑[∑[and(2, n%3)]]+n²` -/
def P17360672716019607818.Spec : Prop :=
  ∀ n, (P17360672716019607818.a n : ℤ) = A397982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17360672716019607818.correct : P17360672716019607818.Spec := by
  sequence_tactic Tactics.keepers_merged [A397982] [A397982.P17360672716019607818.f2, A397982.P17360672716019607818.f1, A397982.P17360672716019607818.a, A397982.P9815716747188698397.a] []

end A397982

/-! ## A397982.P1835111182367403493

`∑[a(n-3)+8]` with `a(0)=0, a(1)=1, a(2)=5, a(3)=7`
-/

namespace A397982.P1835111182367403493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 5, 7] fun n f1 =>
  f1 (n - 3) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397982.P1835111182367403493

namespace A397982

/-- `∑[a(n-3)+8]` -/
def P1835111182367403493.Spec : Prop :=
  ∀ n, (P1835111182367403493.a n : ℤ) = A397982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1835111182367403493.correct : P1835111182367403493.Spec := by
  sequence_tactic Tactics.keepers_merged [A397982] [A397982.P1835111182367403493.f1, A397982.P1835111182367403493.a, A397982.P9815716747188698397.a] []

end A397982

/-! ## A397982.P8371667100917408919

`∑[∑[floor(a(n-3))]]` with `a(0)=0, a(1)=1, a(2)=4, a(3)=2, a(4)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A397982.P8371667100917408919
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4, 2, 2] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397982.P8371667100917408919

namespace A397982

/-- `∑[∑[floor(a(n-3))]]` -/
def P8371667100917408919.Spec : Prop :=
  ∀ n, (P8371667100917408919.a n : ℤ) = A397982 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8371667100917408919.correct : P8371667100917408919.Spec := by
  sequence_tactic Tactics.keepers_merged [A397982] [A397982.P8371667100917408919.f2, A397982.P8371667100917408919.f1, A397982.P8371667100917408919.a, A397982.P9815716747188698397.a] []

end A397982

/-! ## A397982.P8512491430768262180

`round((lcm(2*n+1, 2*n)-(n+1))/3)`
-/

namespace A397982.P8512491430768262180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((Nat.lcm (2 * n + 1) (2 * n) : ℤ) - (n + 1 : ℤ) : ℚ) / 3)

end

end A397982.P8512491430768262180

namespace A397982

/-- `round((lcm(2*n+1, 2*n)-(n+1))/3)` -/
def P8512491430768262180.Spec : Prop :=
  ∀ n, P8512491430768262180.a n = A397982 n

end A397982

/-! ## A397982.P13386242774015539643

`A398204(n)+∑[n]`
-/

namespace A397982.P13386242774015539643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398204 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397982.P13386242774015539643

namespace A397982

/-- `A398204(n)+∑[n]` -/
def P13386242774015539643.Spec : Prop :=
  ∀ n, P13386242774015539643.a n = A397982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13386242774015539643.correct : P13386242774015539643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397982] [A397982.P13386242774015539643.f1, A397982.P13386242774015539643.a, A397982.P9815716747188698397.a] [A398204, A398204.P14484470933449480928.a]

end A397982

/-! ## A397982.P9191653149011166528

`A298025(n)-(n+1)²`
-/

namespace A397982.P9191653149011166528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298025 n - ((n + 1) ^ 2 : ℤ)

end

end A397982.P9191653149011166528

namespace A397982

/-- `A298025(n)-(n+1)²` -/
def P9191653149011166528.Spec : Prop :=
  ∀ n, P9191653149011166528.a n = A397982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9191653149011166528.correct : P9191653149011166528.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397982] [A397982.P9191653149011166528.a, A397982.P9815716747188698397.a] [A298025, A298025.P10579118014990008517.a]

end A397982

/-! ## A397982.P8708497884249538815

`∑[A047395(n+1)]-n`
-/

namespace A397982.P8708497884249538815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047395 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A397982.P8708497884249538815

namespace A397982

/-- `∑[A047395(n+1)]-n` -/
def P8708497884249538815.Spec : Prop :=
  ∀ n, P8708497884249538815.a n = A397982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8708497884249538815.correct : P8708497884249538815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397982] [A397982.P8708497884249538815.f1, A397982.P8708497884249538815.a, A397982.P9815716747188698397.a] [A047395, A047395.P2627764212287270210.a]

end A397982

/-! ## A397982.P1365225770067637639

`∑[A298024(n)]-(n+1)²`
-/

namespace A397982.P1365225770067637639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298024 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A397982.P1365225770067637639

namespace A397982

/-- `∑[A298024(n)]-(n+1)²` -/
def P1365225770067637639.Spec : Prop :=
  ∀ n, P1365225770067637639.a n = A397982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1365225770067637639.correct : P1365225770067637639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397982] [A397982.P1365225770067637639.f1, A397982.P1365225770067637639.a, A397982.P9815716747188698397.a] [A298024, A298024.P3777845383164226265.a]

end A397982

/-! ## A397982.P1327995265185049873

`A194275(n)+A161680(n)`
-/

namespace A397982.P1327995265185049873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194275 n + A161680 n

end

end A397982.P1327995265185049873

namespace A397982

/-- `A194275(n)+A161680(n)` -/
def P1327995265185049873.Spec : Prop :=
  ∀ n, P1327995265185049873.a n = A397982 n

end A397982

/-! ## A397982.P7680943535117910431

`A008577(n)-A092200(n)`
-/

namespace A397982.P7680943535117910431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008577 n - A092200 n

end

end A397982.P7680943535117910431

namespace A397982

/-- `A008577(n)-A092200(n)` -/
def P7680943535117910431.Spec : Prop :=
  ∀ n, P7680943535117910431.a n = A397982 n

end A397982

/-! ## A397982.P8994322667329374289

`A033951(n)-A301695(n)`
-/

namespace A397982.P8994322667329374289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033951 n - A301695 n

end

end A397982.P8994322667329374289

namespace A397982

/-- `A033951(n)-A301695(n)` -/
def P8994322667329374289.Spec : Prop :=
  ∀ n, P8994322667329374289.a n = A397982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8994322667329374289.correct : P8994322667329374289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397982] [A397982.P8994322667329374289.a, A397982.P9815716747188698397.a] [A033951, A033951.P3925852296356009015.a, A301695, A301695.P9093549460686791775.a]

end A397982

/-! ## A397982.P18350683392814713063

`A056109(n)-A298785(n)`
-/

namespace A397982.P18350683392814713063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056109 n - A298785 n

end

end A397982.P18350683392814713063

namespace A397982

/-- `A056109(n)-A298785(n)` -/
def P18350683392814713063.Spec : Prop :=
  ∀ n, P18350683392814713063.a n = A397982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18350683392814713063.correct : P18350683392814713063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397982] [A397982.P18350683392814713063.a, A397982.P9815716747188698397.a] [A056109, A056109.P1021656474208167212.a, A298785, A298785.P5971004465829544622.a]

end A397982

/-! ## A397982.P14519300199739640080

`A005475(n)-A397981(n)`
-/

namespace A397982.P14519300199739640080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005475 n - A397981 n

end

end A397982.P14519300199739640080

namespace A397982

/-- `A005475(n)-A397981(n)` -/
def P14519300199739640080.Spec : Prop :=
  ∀ n, P14519300199739640080.a n = A397982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14519300199739640080.correct : P14519300199739640080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397982] [A397982.P14519300199739640080.a, A397982.P9815716747188698397.a] [A005475, A005475.P15184904620928258333.a, A397981, A397981.P14393984382924941802.a]

end A397982

/-! ## A397982.P15281137074812452475

`A022265(n)-A398859(n)`
-/

namespace A397982.P15281137074812452475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022265 n - A398859 n

end

end A397982.P15281137074812452475

namespace A397982

/-- `A022265(n)-A398859(n)` -/
def P15281137074812452475.Spec : Prop :=
  ∀ n, P15281137074812452475.a n = A397982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15281137074812452475.correct : P15281137074812452475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397982] [A397982.P15281137074812452475.a, A397982.P9815716747188698397.a] [A022265, A022265.P16574911985288338222.a, A398859, A398859.P10386935408754022732.a]

end A397982

/-! ## A397982.P9922286402193310074

`A033428(n)-A398855(n)`
-/

namespace A397982.P9922286402193310074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033428 n - A398855 n

end

end A397982.P9922286402193310074

namespace A397982

/-- `A033428(n)-A398855(n)` -/
def P9922286402193310074.Spec : Prop :=
  ∀ n, P9922286402193310074.a n = A397982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9922286402193310074.correct : P9922286402193310074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397982] [A397982.P9922286402193310074.a, A397982.P9815716747188698397.a] [A033428, A033428.P10473664201403486648.a, A398855, A398855.P4235946344407734571.a]

end A397982

/-! ## A397982.P2527643028257740447

`A049451(n)-A398203(n)`
-/

namespace A397982.P2527643028257740447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049451 n - A398203 n

end

end A397982.P2527643028257740447

namespace A397982

/-- `A049451(n)-A398203(n)` -/
def P2527643028257740447.Spec : Prop :=
  ∀ n, P2527643028257740447.a n = A397982 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2527643028257740447.correct : P2527643028257740447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397982] [A397982.P2527643028257740447.a, A397982.P9815716747188698397.a] [A049451, A049451.P10593396330720355076.a, A398203, A398203.P13519331803441787108.a]

end A397982

/-! ## A397982.P11157836965720055444

`A208994(n)-A258837(n)`
-/

namespace A397982.P11157836965720055444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208994 n - A258837 n

end

end A397982.P11157836965720055444

namespace A397982

/-- `A208994(n)-A258837(n)` -/
def P11157836965720055444.Spec : Prop :=
  ∀ n, P11157836965720055444.a n = A397982 n

end A397982

/-!
# A397983: Upper (2/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397983, the canonical program `A397983.P11012610200060332783` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397983 has offset 0).

The definition of A397983 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397983.P2960877899705315903

`ceil(n*(4*n+1)/3)`
-/

namespace A397983.P2960877899705315903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (4 * n + 1) : ℚ) / 3⌉

end

end A397983.P2960877899705315903

namespace A397983

/-- `ceil(n*(4*n+1)/3)` -/
def P2960877899705315903.Spec : Prop :=
  ∀ n, P2960877899705315903.a n = A397983 n

end A397983

/-! ## A397983.P7956929040371959780

`ogf((2x+2x^2+3x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A397983.P7956929040371959780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2, 3, 1] [1, -2, 1, -1, 2, -1] n

end

end A397983.P7956929040371959780

namespace A397983

/-- `ogf((2x+2x^2+3x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P7956929040371959780.Spec : Prop :=
  ∀ n, P7956929040371959780.a n = A397983 n

/-- Found by the tactic `generating_function`. -/
theorem P7956929040371959780.correct : P7956929040371959780.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397983, Nat.add_sub_cancel, A397983.P7956929040371959780.a, A397983.P11012610200060332783.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397983

/-! ## A397983.P11012610200060332783

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=13, a(4)=23`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397983

/-- `2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P11012610200060332783.Spec : Prop :=
  ∀ n, P11012610200060332783.a n = A397983 n

theorem P11012610200060332783.correct : P11012610200060332783.Spec := by
  intro n
  simp only [A397983]

end A397983

/-! ## A397983.P9140826298246808302

`round(C(4*n+1, 2)/6)`
-/

namespace A397983.P9140826298246808302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (4 * n + 1) 2 : ℚ) / 6)

end

end A397983.P9140826298246808302

namespace A397983

/-- `round(C(4*n+1, 2)/6)` -/
def P9140826298246808302.Spec : Prop :=
  ∀ n, P9140826298246808302.a n = A397983 n

end A397983

/-! ## A397983.P6840683355103115827

`floor(record[xor(1, n)²]/3)-n`
-/

namespace A397983.P6840683355103115827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 3⌋ - (n : ℤ)

end

end A397983.P6840683355103115827

namespace A397983

/-- `floor(record[xor(1, n)²]/3)-n` -/
def P6840683355103115827.Spec : Prop :=
  ∀ n, P6840683355103115827.a n = A397983 n

end A397983

/-! ## A397983.P18231816586421169198

`∑[a(n-3)+8]` with `a(0)=0, a(1)=2, a(2)=4, a(3)=7`
-/

namespace A397983.P18231816586421169198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 4, 7] fun n f1 =>
  f1 (n - 3) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397983.P18231816586421169198

namespace A397983

/-- `∑[a(n-3)+8]` -/
def P18231816586421169198.Spec : Prop :=
  ∀ n, (P18231816586421169198.a n : ℤ) = A397983 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18231816586421169198.correct : P18231816586421169198.Spec := by
  sequence_tactic Tactics.keepers_merged [A397983] [A397983.P18231816586421169198.f1, A397983.P18231816586421169198.a, A397983.P11012610200060332783.a] []

end A397983

/-! ## A397983.P10949093033558131535

`∑[∑[floor(a(n-3))]]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=3, a(4)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A397983.P10949093033558131535
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 2, 3, 3] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397983.P10949093033558131535

namespace A397983

/-- `∑[∑[floor(a(n-3))]]` -/
def P10949093033558131535.Spec : Prop :=
  ∀ n, (P10949093033558131535.a n : ℤ) = A397983 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10949093033558131535.correct : P10949093033558131535.Spec := by
  sequence_tactic Tactics.keepers_merged [A397983] [A397983.P10949093033558131535.f2, A397983.P10949093033558131535.f1, A397983.P10949093033558131535.a, A397983.P11012610200060332783.a] []

end A397983

/-! ## A397983.P9138442677918211035

`round(lcm(n, 2*n+2*n+1)/3)`
-/

namespace A397983.P9138442677918211035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lcm n (2 * n + (2 * n + 1)) : ℚ) / 3)

end

end A397983.P9138442677918211035

namespace A397983

/-- `round(lcm(n, 2*n+2*n+1)/3)` -/
def P9138442677918211035.Spec : Prop :=
  ∀ n, P9138442677918211035.a n = A397983 n

end A397983

/-! ## A397983.P688381091741735743

`floor(∑[2*C(2*n+1, 2)]/(n+2))`
-/

namespace A397983.P688381091741735743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (2 * n + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (n + 2 : ℚ)⌋

end

end A397983.P688381091741735743

namespace A397983

/-- `floor(∑[2*C(2*n+1, 2)]/(n+2))` -/
def P688381091741735743.Spec : Prop :=
  ∀ n, P688381091741735743.a n = A397983 n

end A397983

/-! ## A397983.P16210957671258306869

`floor(∑[lcm(2*n+1, 2*n)]/(n+2))`
-/

namespace A397983.P16210957671258306869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * n + 1) (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (n + 2 : ℚ)⌋

end

end A397983.P16210957671258306869

namespace A397983

/-- `floor(∑[lcm(2*n+1, 2*n)]/(n+2))` -/
def P16210957671258306869.Spec : Prop :=
  ∀ n, P16210957671258306869.a n = A397983 n

end A397983

/-! ## A397983.P2393229683123476808

`floor(∑[(2*n+1)*and(2*n+1, 2*n)]/(n+2))`
-/

namespace A397983.P2393229683123476808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * Nat.land (2 * n + 1) (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (n + 2 : ℚ)⌋

end

end A397983.P2393229683123476808

namespace A397983

/-- `floor(∑[(2*n+1)*and(2*n+1, 2*n)]/(n+2))` -/
def P2393229683123476808.Spec : Prop :=
  ∀ n, P2393229683123476808.a n = A397983 n

end A397983

/-! ## A397983.P15934716649573698110

`A211480(n)-n`
-/

namespace A397983.P15934716649573698110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211480 n - (n : ℤ)

end

end A397983.P15934716649573698110

namespace A397983

/-- `A211480(n)-n` -/
def P15934716649573698110.Spec : Prop :=
  ∀ n, P15934716649573698110.a n = A397983 n

end A397983

/-! ## A397983.P7934608513207196956

`∑[A008576(n)-1]`
-/

namespace A397983.P7934608513207196956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008576 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397983.P7934608513207196956

namespace A397983

/-- `∑[A008576(n)-1]` -/
def P7934608513207196956.Spec : Prop :=
  ∀ n, P7934608513207196956.a n = A397983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7934608513207196956.correct : P7934608513207196956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397983] [A397983.P7934608513207196956.f1, A397983.P7934608513207196956.a, A397983.P11012610200060332783.a] [A008576, A008576.P14557774928279059610.a]

end A397983

/-! ## A397983.P2411682214143876792

`A398205(n)+∑[n]`
-/

namespace A397983.P2411682214143876792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398205 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397983.P2411682214143876792

namespace A397983

/-- `A398205(n)+∑[n]` -/
def P2411682214143876792.Spec : Prop :=
  ∀ n, P2411682214143876792.a n = A397983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2411682214143876792.correct : P2411682214143876792.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397983] [A397983.P2411682214143876792.f1, A397983.P2411682214143876792.a, A397983.P11012610200060332783.a] [A398205, A398205.P11638134174617533476.a]

end A397983

/-! ## A397983.P13338530481215120345

`A008577(n)-(n+1)`
-/

namespace A397983.P13338530481215120345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008577 n - (n + 1 : ℤ)

end

end A397983.P13338530481215120345

namespace A397983

/-- `A008577(n)-(n+1)` -/
def P13338530481215120345.Spec : Prop :=
  ∀ n, P13338530481215120345.a n = A397983 n

end A397983

/-! ## A397983.P5210718124790421395

`A212978(n)-Δ[n²]`
-/

namespace A397983.P5210718124790421395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212978 n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A397983.P5210718124790421395

namespace A397983

/-- `A212978(n)-Δ[n²]` -/
def P5210718124790421395.Spec : Prop :=
  ∀ n, P5210718124790421395.a n = A397983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5210718124790421395.correct : P5210718124790421395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397983] [A397983.P5210718124790421395.f1, A397983.P5210718124790421395.a, A397983.P11012610200060332783.a] [A212978, A212978.P17583256328494453819.a]

end A397983

/-! ## A397983.P17096872114595896724

`A365418(n)-(n+1)²`
-/

namespace A397983.P17096872114595896724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365418 n - ((n + 1) ^ 2 : ℤ)

end

end A397983.P17096872114595896724

namespace A397983

/-- `A365418(n)-(n+1)²` -/
def P17096872114595896724.Spec : Prop :=
  ∀ n, P17096872114595896724.a n = A397983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17096872114595896724.correct : P17096872114595896724.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397983] [A397983.P17096872114595896724.a, A397983.P11012610200060332783.a] [A365418, A365418.P13244080310047598181.a]

end A397983

/-! ## A397983.P9531461799362091267

`∑[A047622(n+1)]-n`
-/

namespace A397983.P9531461799362091267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047622 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A397983.P9531461799362091267

namespace A397983

/-- `∑[A047622(n+1)]-n` -/
def P9531461799362091267.Spec : Prop :=
  ∀ n, P9531461799362091267.a n = A397983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9531461799362091267.correct : P9531461799362091267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397983] [A397983.P9531461799362091267.f1, A397983.P9531461799362091267.a, A397983.P11012610200060332783.a] [A047622, A047622.P15642780561433980389.a]

end A397983

/-! ## A397983.P13369099054675440807

`∑[A301298(n)]-(n+1)²`
-/

namespace A397983.P13369099054675440807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A397983.P13369099054675440807

namespace A397983

/-- `∑[A301298(n)]-(n+1)²` -/
def P13369099054675440807.Spec : Prop :=
  ∀ n, P13369099054675440807.a n = A397983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13369099054675440807.correct : P13369099054675440807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397983] [A397983.P13369099054675440807.f1, A397983.P13369099054675440807.a, A397983.P11012610200060332783.a] [A301298, A301298.P17841740048100400826.a]

end A397983

/-! ## A397983.P7984143439627554301

`A147623(n)+A002264(n)`
-/

namespace A397983.P7984143439627554301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147623 n + A002264 n

end

end A397983.P7984143439627554301

namespace A397983

/-- `A147623(n)+A002264(n)` -/
def P7984143439627554301.Spec : Prop :=
  ∀ n, P7984143439627554301.a n = A397983 n

end A397983

/-!
# A397984: Lower (3/2,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397984, the canonical program `A397984.P7444801838713330577` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397984 has offset 0).

The definition of A397984 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397984.P7198772956908664086

`floor(n*(7*n+3)/4)`
-/

namespace A397984.P7198772956908664086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (7 * n + 3) : ℚ) / 4⌋

end

end A397984.P7198772956908664086

namespace A397984

/-- `floor(n*(7*n+3)/4)` -/
def P7198772956908664086.Spec : Prop :=
  ∀ n, P7198772956908664086.a n = A397984 n

end A397984

/-! ## A397984.P3247925809832409332

`ogf((2x+2x^2+2x^3+x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))`
-/

namespace A397984.P3247925809832409332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2, 2, 1] [1, -3, 4, -4, 3, -1] n

end

end A397984.P3247925809832409332

namespace A397984

/-- `ogf((2x+2x^2+2x^3+x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))` -/
def P3247925809832409332.Spec : Prop :=
  ∀ n, P3247925809832409332.a n = A397984 n

/-- Found by the tactic `generating_function`. -/
theorem P3247925809832409332.correct : P3247925809832409332.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397984, Nat.add_sub_cancel, A397984.P3247925809832409332.a, A397984.P7444801838713330577.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397984

/-! ## A397984.P7444801838713330577

`3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=8, a(3)=18, a(4)=31`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397984

/-- `3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` -/
def P7444801838713330577.Spec : Prop :=
  ∀ n, P7444801838713330577.a n = A397984 n

theorem P7444801838713330577.correct : P7444801838713330577.Spec := by
  intro n
  simp only [A397984]

end A397984

/-! ## A397984.P3288491192074579865

`∑[∑[and(2, n)!]-1]+n²`
-/

namespace A397984.P3288491192074579865
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.land 2 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A397984.P3288491192074579865

namespace A397984

/-- `∑[∑[and(2, n)!]-1]+n²` -/
def P3288491192074579865.Spec : Prop :=
  ∀ n, P3288491192074579865.a n = A397984 n

end A397984

/-! ## A397984.P14947739608952479492

`∑[∑[7-a(n-2)]]` with `a(0)=0, a(1)=2, a(2)=4, a(3)=4`
-/

namespace A397984.P14947739608952479492
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4, 4] fun n f2 =>
  7 - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397984.P14947739608952479492

namespace A397984

/-- `∑[∑[7-a(n-2)]]` -/
def P14947739608952479492.Spec : Prop :=
  ∀ n, P14947739608952479492.a n = A397984 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14947739608952479492.correct : P14947739608952479492.Spec := by
  sequence_tactic Tactics.keepers_merged [A397984] [A397984.P14947739608952479492.f2, A397984.P14947739608952479492.f1, A397984.P14947739608952479492.a, A397984.P7444801838713330577.a] []

end A397984

/-! ## A397984.P7931510014459771057

`∑[gcd(n, n)]+floor(∑[n/2]+n²)`
-/

namespace A397984.P7931510014459771057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ⌊∑ j ∈ Finset.range (n + 1), f2 j + (n ^ 2 : ℚ)⌋

end

end A397984.P7931510014459771057

namespace A397984

/-- `∑[gcd(n, n)]+floor(∑[n/2]+n²)` -/
def P7931510014459771057.Spec : Prop :=
  ∀ n, P7931510014459771057.a n = A397984 n

end A397984

/-! ## A397984.P13415366042216440011

`A398852(n)+n`
-/

namespace A397984.P13415366042216440011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398852 n + (n : ℤ)

end

end A397984.P13415366042216440011

namespace A397984

/-- `A398852(n)+n` -/
def P13415366042216440011.Spec : Prop :=
  ∀ n, P13415366042216440011.a n = A397984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13415366042216440011.correct : P13415366042216440011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397984] [A397984.P13415366042216440011.a, A397984.P7444801838713330577.a] [A398852, A398852.P6501527431990106096.a]

end A397984

/-! ## A397984.P7513404671617367954

`A281026(n)+n²`
-/

namespace A397984.P7513404671617367954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281026 n + (n ^ 2 : ℤ)

end

end A397984.P7513404671617367954

namespace A397984

/-- `A281026(n)+n²` -/
def P7513404671617367954.Spec : Prop :=
  ∀ n, P7513404671617367954.a n = A397984 n

end A397984

/-! ## A397984.P8828103886526845872

`A397978(n)+∑[n]`
-/

namespace A397984.P8828103886526845872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397978 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397984.P8828103886526845872

namespace A397984

/-- `A397978(n)+∑[n]` -/
def P8828103886526845872.Spec : Prop :=
  ∀ n, P8828103886526845872.a n = A397984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8828103886526845872.correct : P8828103886526845872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397984] [A397984.P8828103886526845872.f1, A397984.P8828103886526845872.a, A397984.P7444801838713330577.a] [A397978, A397978.P337987089045620854.a]

end A397984

/-! ## A397984.P15480482707291748498

`A398727(n)-n^3`
-/

namespace A397984.P15480482707291748498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398727 n - (n ^ 3 : ℤ)

end

end A397984.P15480482707291748498

namespace A397984

/-- `A398727(n)-n^3` -/
def P15480482707291748498.Spec : Prop :=
  ∀ n, P15480482707291748498.a n = A397984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15480482707291748498.correct : P15480482707291748498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397984] [A397984.P15480482707291748498.a, A397984.P7444801838713330577.a] [A398727, A398727.P4140299455966748439.a]

end A397984

/-! ## A397984.P13474104388514348429

`A301711(n)-(n+1)²`
-/

namespace A397984.P13474104388514348429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301711 n - ((n + 1) ^ 2 : ℤ)

end

end A397984.P13474104388514348429

namespace A397984

/-- `A301711(n)-(n+1)²` -/
def P13474104388514348429.Spec : Prop :=
  ∀ n, P13474104388514348429.a n = A397984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13474104388514348429.correct : P13474104388514348429.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397984] [A397984.P13474104388514348429.a, A397984.P7444801838713330577.a] [A301711, A301711.P2240658532403509623.a]

end A397984

/-! ## A397984.P12033771105559405700

`∑[A301293(n)-(n+1)]`
-/

namespace A397984.P12033771105559405700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301293 n - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397984.P12033771105559405700

namespace A397984

/-- `∑[A301293(n)-(n+1)]` -/
def P12033771105559405700.Spec : Prop :=
  ∀ n, P12033771105559405700.a n = A397984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12033771105559405700.correct : P12033771105559405700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397984] [A397984.P12033771105559405700.f1, A397984.P12033771105559405700.a, A397984.P7444801838713330577.a] [A301293, A301293.P16402300677055153941.a]

end A397984

/-! ## A397984.P14444650840673141318

`A301294(n)-∑[n+1]`
-/

namespace A397984.P14444650840673141318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301294 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397984.P14444650840673141318

namespace A397984

/-- `A301294(n)-∑[n+1]` -/
def P14444650840673141318.Spec : Prop :=
  ∀ n, P14444650840673141318.a n = A397984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14444650840673141318.correct : P14444650840673141318.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397984] [A397984.P14444650840673141318.f1, A397984.P14444650840673141318.a, A397984.P7444801838713330577.a] [A301294, A301294.P3934745825650091881.a]

end A397984

/-! ## A397984.P7717419164821633852

`A231559(n)+n²+n`
-/

namespace A397984.P7717419164821633852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231559 n + (n ^ 2 + n : ℤ)

end

end A397984.P7717419164821633852

namespace A397984

/-- `A231559(n)+n²+n` -/
def P7717419164821633852.Spec : Prop :=
  ∀ n, P7717419164821633852.a n = A397984 n

end A397984

/-! ## A397984.P7086171660958396813

`∑[A047273(n+1)]+n²`
-/

namespace A397984.P7086171660958396813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047273 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A397984.P7086171660958396813

namespace A397984

/-- `∑[A047273(n+1)]+n²` -/
def P7086171660958396813.Spec : Prop :=
  ∀ n, P7086171660958396813.a n = A397984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7086171660958396813.correct : P7086171660958396813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397984] [A397984.P7086171660958396813.f1, A397984.P7086171660958396813.a, A397984.P7444801838713330577.a] [A047273, A047273.P5050912492785340480.a]

end A397984

/-! ## A397984.P6662930753390315450

`A398842(n)+A055998(n)`
-/

namespace A397984.P6662930753390315450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398842 n + A055998 n

end

end A397984.P6662930753390315450

namespace A397984

/-- `A398842(n)+A055998(n)` -/
def P6662930753390315450.Spec : Prop :=
  ∀ n, P6662930753390315450.a n = A397984 n

end A397984

/-! ## A397984.P11602068442659416979

`A332495(n)+A161680(n)`
-/

namespace A397984.P11602068442659416979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332495 n + A161680 n

end

end A397984.P11602068442659416979

namespace A397984

/-- `A332495(n)+A161680(n)` -/
def P11602068442659416979.Spec : Prop :=
  ∀ n, P11602068442659416979.a n = A397984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11602068442659416979.correct : P11602068442659416979.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397984] [A397984.P11602068442659416979.a, A397984.P7444801838713330577.a] [A161680, A161680.P17206074215489759881.a, A332495, A332495.P7396450986801341155.a]

end A397984

/-! ## A397984.P9432130481971793054

`A397986(n)+A397975(n)`
-/

namespace A397984.P9432130481971793054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397986 n + A397975 n

end

end A397984.P9432130481971793054

namespace A397984

/-- `A397986(n)+A397975(n)` -/
def P9432130481971793054.Spec : Prop :=
  ∀ n, P9432130481971793054.a n = A397984 n

end A397984

/-! ## A397984.P5856557868673294070

`A033951(n)-A301292(n)`
-/

namespace A397984.P5856557868673294070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033951 n - A301292 n

end

end A397984.P5856557868673294070

namespace A397984

/-- `A033951(n)-A301292(n)` -/
def P5856557868673294070.Spec : Prop :=
  ∀ n, P5856557868673294070.a n = A397984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5856557868673294070.correct : P5856557868673294070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397984] [A397984.P5856557868673294070.a, A397984.P7444801838713330577.a] [A033951, A033951.P3925852296356009015.a, A301292, A301292.P14712436172727006513.a]

end A397984

/-! ## A397984.P1850450875354330282

`A005475(n)-A340648(n)`
-/

namespace A397984.P1850450875354330282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005475 n - A340648 n

end

end A397984.P1850450875354330282

namespace A397984

/-- `A005475(n)-A340648(n)` -/
def P1850450875354330282.Spec : Prop :=
  ∀ n, P1850450875354330282.a n = A397984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1850450875354330282.correct : P1850450875354330282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397984] [A397984.P1850450875354330282.a, A397984.P7444801838713330577.a] [A005475, A005475.P15184904620928258333.a, A340648, A340648.P3677366552477947862.a]

end A397984

/-!
# A397985: Upper (3/2,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397985, the canonical program `A397985.P8730540323721886037` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397985 has offset 0).

The definition of A397985 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397985.P10679311625914857600

`ceil(n*(7*n+3)/4)`
-/

namespace A397985.P10679311625914857600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (7 * n + 3) : ℚ) / 4⌉

end

end A397985.P10679311625914857600

namespace A397985

/-- `ceil(n*(7*n+3)/4)` -/
def P10679311625914857600.Spec : Prop :=
  ∀ n, P10679311625914857600.a n = A397985 n

end A397985

/-! ## A397985.P21752989750735884

`ogf((3x+3x^3+x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))`
-/

namespace A397985.P21752989750735884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 0, 3, 1] [1, -3, 4, -4, 3, -1] n

end

end A397985.P21752989750735884

namespace A397985

/-- `ogf((3x+3x^3+x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))` -/
def P21752989750735884.Spec : Prop :=
  ∀ n, P21752989750735884.a n = A397985 n

/-- Found by the tactic `generating_function`. -/
theorem P21752989750735884.correct : P21752989750735884.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397985, Nat.add_sub_cancel, A397985.P21752989750735884.a, A397985.P8730540323721886037.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A397985

/-! ## A397985.P8730540323721886037

`3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=3, a(2)=9, a(3)=18, a(4)=31`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397985

/-- `3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` -/
def P8730540323721886037.Spec : Prop :=
  ∀ n, P8730540323721886037.a n = A397985 n

theorem P8730540323721886037.correct : P8730540323721886037.Spec := by
  intro n
  simp only [A397985]

end A397985

/-! ## A397985.P812375056805615808

`∑[∑[7-a(n-2)]]` with `a(0)=0, a(1)=3, a(2)=3, a(3)=3`
-/

namespace A397985.P812375056805615808
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 3, 3] fun n f2 =>
  7 - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397985.P812375056805615808

namespace A397985

/-- `∑[∑[7-a(n-2)]]` -/
def P812375056805615808.Spec : Prop :=
  ∀ n, P812375056805615808.a n = A397985 n

/-- Found by the tactic `keepers_merged`. -/
theorem P812375056805615808.correct : P812375056805615808.Spec := by
  sequence_tactic Tactics.keepers_merged [A397985] [A397985.P812375056805615808.f2, A397985.P812375056805615808.f1, A397985.P812375056805615808.a, A397985.P8730540323721886037.a] []

end A397985

/-! ## A397985.P6626845500058848327

`C(2*n+1, 2)-floor(∑[n]/2)`
-/

namespace A397985.P6626845500058848327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 1) 2 : ℤ) - ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌋

end

end A397985.P6626845500058848327

namespace A397985

/-- `C(2*n+1, 2)-floor(∑[n]/2)` -/
def P6626845500058848327.Spec : Prop :=
  ∀ n, P6626845500058848327.a n = A397985 n

end A397985

/-! ## A397985.P8436773266880697461

`A398853(n)+n`
-/

namespace A397985.P8436773266880697461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398853 n + (n : ℤ)

end

end A397985.P8436773266880697461

namespace A397985

/-- `A398853(n)+n` -/
def P8436773266880697461.Spec : Prop :=
  ∀ n, P8436773266880697461.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8436773266880697461.correct : P8436773266880697461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P8436773266880697461.a, A397985.P8730540323721886037.a] [A398853, A398853.P9826183201726399414.a]

end A397985

/-! ## A397985.P12397470307003549576

`A397979(n)+∑[n]`
-/

namespace A397985.P12397470307003549576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397979 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397985.P12397470307003549576

namespace A397985

/-- `A397979(n)+∑[n]` -/
def P12397470307003549576.Spec : Prop :=
  ∀ n, P12397470307003549576.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12397470307003549576.correct : P12397470307003549576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P12397470307003549576.f1, A397985.P12397470307003549576.a, A397985.P8730540323721886037.a] [A397979, A397979.P1436968017955477644.a]

end A397985

/-! ## A397985.P18079211992444201529

`A398728(n)-n^3`
-/

namespace A397985.P18079211992444201529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398728 n - (n ^ 3 : ℤ)

end

end A397985.P18079211992444201529

namespace A397985

/-- `A398728(n)-n^3` -/
def P18079211992444201529.Spec : Prop :=
  ∀ n, P18079211992444201529.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18079211992444201529.correct : P18079211992444201529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P18079211992444201529.a, A397985.P8730540323721886037.a] [A398728, A398728.P18424042664954230036.a]

end A397985

/-! ## A397985.P14535360972775842885

`A301709(n)-(n+1)²`
-/

namespace A397985.P14535360972775842885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301709 n - ((n + 1) ^ 2 : ℤ)

end

end A397985.P14535360972775842885

namespace A397985

/-- `A301709(n)-(n+1)²` -/
def P14535360972775842885.Spec : Prop :=
  ∀ n, P14535360972775842885.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14535360972775842885.correct : P14535360972775842885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P14535360972775842885.a, A397985.P8730540323721886037.a] [A301709, A301709.P4657111931688524109.a]

end A397985

/-! ## A397985.P3918074631189025344

`∑[A301291(n)-(1+n)]`
-/

namespace A397985.P3918074631189025344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301291 n - (1 + n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397985.P3918074631189025344

namespace A397985

/-- `∑[A301291(n)-(1+n)]` -/
def P3918074631189025344.Spec : Prop :=
  ∀ n, P3918074631189025344.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3918074631189025344.correct : P3918074631189025344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P3918074631189025344.f1, A397985.P3918074631189025344.a, A397985.P8730540323721886037.a] [A301291, A301291.P14013868135471218190.a]

end A397985

/-! ## A397985.P2684164233439443194

`A301292(n)-∑[n+1]`
-/

namespace A397985.P2684164233439443194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301292 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397985.P2684164233439443194

namespace A397985

/-- `A301292(n)-∑[n+1]` -/
def P2684164233439443194.Spec : Prop :=
  ∀ n, P2684164233439443194.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2684164233439443194.correct : P2684164233439443194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P2684164233439443194.f1, A397985.P2684164233439443194.a, A397985.P8730540323721886037.a] [A301292, A301292.P14712436172727006513.a]

end A397985

/-! ## A397985.P5772374514317339212

`A340648(n)+n²+n`
-/

namespace A397985.P5772374514317339212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340648 n + (n ^ 2 + n : ℤ)

end

end A397985.P5772374514317339212

namespace A397985

/-- `A340648(n)+n²+n` -/
def P5772374514317339212.Spec : Prop :=
  ∀ n, P5772374514317339212.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5772374514317339212.correct : P5772374514317339212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P5772374514317339212.a, A397985.P8730540323721886037.a] [A340648, A340648.P3677366552477947862.a]

end A397985

/-! ## A397985.P14787176106751340598

`∑[A047229(n+1)]+n²`
-/

namespace A397985.P14787176106751340598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047229 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A397985.P14787176106751340598

namespace A397985

/-- `∑[A047229(n+1)]+n²` -/
def P14787176106751340598.Spec : Prop :=
  ∀ n, P14787176106751340598.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14787176106751340598.correct : P14787176106751340598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P14787176106751340598.f1, A397985.P14787176106751340598.a, A397985.P8730540323721886037.a] [A047229, A047229.P14164567933214653390.a]

end A397985

/-! ## A397985.P6909192652687234135

`A398843(n)+A055998(n)`
-/

namespace A397985.P6909192652687234135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398843 n + A055998 n

end

end A397985.P6909192652687234135

namespace A397985

/-- `A398843(n)+A055998(n)` -/
def P6909192652687234135.Spec : Prop :=
  ∀ n, P6909192652687234135.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6909192652687234135.correct : P6909192652687234135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P6909192652687234135.a, A397985.P8730540323721886037.a] [A055998, A055998.P11381458021141887221.a, A398843, A398843.P9440608218935463149.a]

end A397985

/-! ## A397985.P13925162805279810922

`A005475(n)-A231559(n)`
-/

namespace A397985.P13925162805279810922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005475 n - A231559 n

end

end A397985.P13925162805279810922

namespace A397985

/-- `A005475(n)-A231559(n)` -/
def P13925162805279810922.Spec : Prop :=
  ∀ n, P13925162805279810922.a n = A397985 n

end A397985

/-! ## A397985.P13679828930558197025

`A033951(n)-A301294(n)`
-/

namespace A397985.P13679828930558197025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033951 n - A301294 n

end

end A397985.P13679828930558197025

namespace A397985

/-- `A033951(n)-A301294(n)` -/
def P13679828930558197025.Spec : Prop :=
  ∀ n, P13679828930558197025.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13679828930558197025.correct : P13679828930558197025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P13679828930558197025.a, A397985.P8730540323721886037.a] [A033951, A033951.P3925852296356009015.a, A301294, A301294.P3934745825650091881.a]

end A397985

/-! ## A397985.P6130795852167941463

`A045944(n)-A332495(n)`
-/

namespace A397985.P6130795852167941463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045944 n - A332495 n

end

end A397985.P6130795852167941463

namespace A397985

/-- `A045944(n)-A332495(n)` -/
def P6130795852167941463.Spec : Prop :=
  ∀ n, P6130795852167941463.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6130795852167941463.correct : P6130795852167941463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P6130795852167941463.a, A397985.P8730540323721886037.a] [A045944, A045944.P1947840734344051753.a, A332495, A332495.P7396450986801341155.a]

end A397985

/-! ## A397985.P16226712591742126177

`A081267(n)-A301711(n)`
-/

namespace A397985.P16226712591742126177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081267 n - A301711 n

end

end A397985.P16226712591742126177

namespace A397985

/-- `A081267(n)-A301711(n)` -/
def P16226712591742126177.Spec : Prop :=
  ∀ n, P16226712591742126177.a n = A397985 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16226712591742126177.correct : P16226712591742126177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397985] [A397985.P16226712591742126177.a, A397985.P8730540323721886037.a] [A081267, A081267.P9406323780234199555.a, A301711, A301711.P2240658532403509623.a]

end A397985

/-! ## A397985.P3006040491151402546

`A007742(n)-A398860(n)`
-/

namespace A397985.P3006040491151402546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007742 n - A398860 n

end

end A397985.P3006040491151402546

namespace A397985

/-- `A007742(n)-A398860(n)` -/
def P3006040491151402546.Spec : Prop :=
  ∀ n, P3006040491151402546.a n = A397985 n

end A397985

/-! ## A397985.P9967490323888093038

`A022267(n)-A398840(n)`
-/

namespace A397985.P9967490323888093038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022267 n - A398840 n

end

end A397985.P9967490323888093038

namespace A397985

/-- `A022267(n)-A398840(n)` -/
def P9967490323888093038.Spec : Prop :=
  ∀ n, P9967490323888093038.a n = A397985 n

end A397985

/-!
# A397986: Lower (1/2,1/3) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397986, the canonical program `A397986.P1150084781746270266` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397986 has offset 0).

The definition of A397986 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397986.P1566236976182835088

`floor(n*(7*n+3)/12)`
-/

namespace A397986.P1566236976182835088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (7 * n + 3) : ℚ) / 12⌋

end

end A397986.P1566236976182835088

namespace A397986

/-- `floor(n*(7*n+3)/12)` -/
def P1566236976182835088.Spec : Prop :=
  ∀ n, P1566236976182835088.a n = A397986 n

end A397986

/-! ## A397986.P1150084781746270266

`ogf((2x^2+2x^3+2x^4+x^5)/(1-2x+2x^2-3x^3+3x^4-2x^5+2x^6-x^7))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397986

/-- `ogf((2x^2+2x^3+2x^4+x^5)/(1-2x+2x^2-3x^3+3x^4-2x^5+2x^6-x^7))` -/
def P1150084781746270266.Spec : Prop :=
  ∀ n, P1150084781746270266.a n = A397986 n

theorem P1150084781746270266.correct : P1150084781746270266.Spec := by
  intro n
  simp only [A397986]

end A397986

/-! ## A397986.P16137836119510926122

`floor(∑[a(n-1)+7]/6)` with `a(0)=0, a(1)=5`
-/

namespace A397986.P16137836119510926122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 5] fun n f1 =>
  f1 (n - 1) + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 6⌋

end

end A397986.P16137836119510926122

namespace A397986

/-- `floor(∑[a(n-1)+7]/6)` -/
def P16137836119510926122.Spec : Prop :=
  ∀ n, P16137836119510926122.a n = A397986 n

end A397986

/-! ## A397986.P2961500555119717935

`A000212(n)+floor(∑[n]/2)`
-/

namespace A397986.P2961500555119717935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000212 n + ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌋

end

end A397986.P2961500555119717935

namespace A397986

/-- `A000212(n)+floor(∑[n]/2)` -/
def P2961500555119717935.Spec : Prop :=
  ∀ n, P2961500555119717935.a n = A397986 n

end A397986

/-! ## A397986.P7433119422981751450

`ceil((A186029(n)+1)/6)-1`
-/

namespace A397986.P7433119422981751450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A186029 n + 1 : ℚ) / 6⌉ - 1

end

end A397986.P7433119422981751450

namespace A397986

/-- `ceil((A186029(n)+1)/6)-1` -/
def P7433119422981751450.Spec : Prop :=
  ∀ n, P7433119422981751450.a n = A397986 n

end A397986

/-! ## A397986.P17752342924885680267

`floor(7/2*∑[n]-n)-A397975(n)`
-/

namespace A397986.P17752342924885680267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(7 : ℚ) / 2 * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) - (n : ℚ)⌋ - A397975 n

end

end A397986.P17752342924885680267

namespace A397986

/-- `floor(7/2*∑[n]-n)-A397975(n)` -/
def P17752342924885680267.Spec : Prop :=
  ∀ n, P17752342924885680267.a n = A397986 n

end A397986

/-! ## A397986.P6220793792252201713

`A397972(n)-∑[floor(n/4)+ceil(n/4)]`
-/

namespace A397986.P6220793792252201713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋ + ⌈(n : ℚ) / 4⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397972 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397986.P6220793792252201713

namespace A397986

/-- `A397972(n)-∑[floor(n/4)+ceil(n/4)]` -/
def P6220793792252201713.Spec : Prop :=
  ∀ n, P6220793792252201713.a n = A397986 n

end A397986

/-! ## A397986.P13581172253821103508

`A082645(n)+A014591(n)`
-/

namespace A397986.P13581172253821103508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082645 n + A014591 n

end

end A397986.P13581172253821103508

namespace A397986

/-- `A082645(n)+A014591(n)` -/
def P13581172253821103508.Spec : Prop :=
  ∀ n, P13581172253821103508.a n = A397986 n

end A397986

/-! ## A397986.P13333857493156113093

`A069905(n)+A038707(n)`
-/

namespace A397986.P13333857493156113093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069905 n + A038707 n

end

end A397986.P13333857493156113093

namespace A397986

/-- `A069905(n)+A038707(n)` -/
def P13333857493156113093.Spec : Prop :=
  ∀ n, P13333857493156113093.a n = A397986 n

end A397986

/-! ## A397986.P13053220886161948549

`A281026(n)-A001840(n)`
-/

namespace A397986.P13053220886161948549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281026 n - A001840 n

end

end A397986.P13053220886161948549

namespace A397986

/-- `A281026(n)-A001840(n)` -/
def P13053220886161948549.Spec : Prop :=
  ∀ n, P13053220886161948549.a n = A397986 n

end A397986

/-! ## A397986.P14539548733694296592

`A397978(n)-A071619(n)`
-/

namespace A397986.P14539548733694296592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397978 n - A071619 n

end

end A397986.P14539548733694296592

namespace A397986

/-- `A397978(n)-A071619(n)` -/
def P14539548733694296592.Spec : Prop :=
  ∀ n, P14539548733694296592.a n = A397986 n

end A397986

/-! ## A397986.P14197190095017909369

`A398860(n)-A113422(n)`
-/

namespace A397986.P14197190095017909369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398860 n - A113422 n

end

end A397986.P14197190095017909369

namespace A397986

/-- `A398860(n)-A113422(n)` -/
def P14197190095017909369.Spec : Prop :=
  ∀ n, P14197190095017909369.a n = A397986 n

end A397986

/-! ## A397986.P2663408778186545003

`A256320(n)-A340648(n)`
-/

namespace A397986.P2663408778186545003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256320 n - A340648 n

end

end A397986.P2663408778186545003

namespace A397986

/-- `A256320(n)-A340648(n)` -/
def P2663408778186545003.Spec : Prop :=
  ∀ n, P2663408778186545003.a n = A397986 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2663408778186545003.correct : P2663408778186545003.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397986, Nat.add_sub_cancel, A397986.P2663408778186545003.a, A397986.P1150084781746270266.a, A256320, A256320.P56572884103579962.a, A340648, A340648.P3677366552477947862.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 2, 2, 2, 1] [1, -2, 2, -3, 3, -2, 2, -1] [1] [1, -2, 2, -3, 3, -2, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397986

/-! ## A397986.P15964744926317832053

`A332495(n)-A320259(n)`
-/

namespace A397986.P15964744926317832053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332495 n - A320259 n

end

end A397986.P15964744926317832053

namespace A397986

/-- `A332495(n)-A320259(n)` -/
def P15964744926317832053.Spec : Prop :=
  ∀ n, P15964744926317832053.a n = A397986 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15964744926317832053.correct : P15964744926317832053.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397986, Nat.add_sub_cancel, A397986.P15964744926317832053.a, A397986.P1150084781746270266.a, A320259, A320259.P9146631690839511481.a, A332495, A332495.P7396450986801341155.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 2, 2, 2, 1] [1, -2, 2, -3, 3, -2, 2, -1] [1] [1, -2, 2, -3, 3, -2, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397986

/-! ## A397986.P591262154919880421

`A330451(n)-A398841(n)`
-/

namespace A397986.P591262154919880421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330451 n - A398841 n

end

end A397986.P591262154919880421

namespace A397986

/-- `A330451(n)-A398841(n)` -/
def P591262154919880421.Spec : Prop :=
  ∀ n, P591262154919880421.a n = A397986 n

end A397986

/-! ## A397986.P12830720303754071748

`A398058(n)-A397979(n)`
-/

namespace A397986.P12830720303754071748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398058 n - A397979 n

end

end A397986.P12830720303754071748

namespace A397986

/-- `A398058(n)-A397979(n)` -/
def P12830720303754071748.Spec : Prop :=
  ∀ n, P12830720303754071748.a n = A397986 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12830720303754071748.correct : P12830720303754071748.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397986, Nat.add_sub_cancel, A397986.P12830720303754071748.a, A397986.P1150084781746270266.a, A397979, A397979.P1436968017955477644.a, A398058, A398058.P73160130068751543.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 2, 2, 2, 1] [1, -2, 2, -3, 3, -2, 2, -1] [1] [1, -2, 2, -3, 3, -2, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397986

/-! ## A397986.P16260333838518454807

`A231559(n)+A397972(n)-n²`
-/

namespace A397986.P16260333838518454807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231559 n + (A397972 n - (n ^ 2 : ℤ))

end

end A397986.P16260333838518454807

namespace A397986

/-- `A231559(n)+A397972(n)-n²` -/
def P16260333838518454807.Spec : Prop :=
  ∀ n, P16260333838518454807.a n = A397986 n

end A397986

/-! ## A397986.P3373070624613937276

`n²+A397972(n)-A397979(n)`
-/

namespace A397986.P3373070624613937276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (A397972 n - A397979 n)

end

end A397986.P3373070624613937276

namespace A397986

/-- `n²+A397972(n)-A397979(n)` -/
def P3373070624613937276.Spec : Prop :=
  ∀ n, P3373070624613937276.a n = A397986 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3373070624613937276.correct : P3373070624613937276.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397986, Nat.add_sub_cancel, A397986.P3373070624613937276.a, A397986.P1150084781746270266.a, A397972, A397972.P716944389194268233.a, A397979, A397979.P1436968017955477644.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 2, 2, 2, 1] [1, -2, 2, -3, 3, -2, 2, -1] [1] [1, -2, 2, -3, 3, -2, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397986

/-! ## A397986.P17662487457165433440

`A397972(n)+A231559(n)-A000290(n)`
-/

namespace A397986.P17662487457165433440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397972 n + A231559 n - A000290 n

end

end A397986.P17662487457165433440

namespace A397986

/-- `A397972(n)+A231559(n)-A000290(n)` -/
def P17662487457165433440.Spec : Prop :=
  ∀ n, P17662487457165433440.a n = A397986 n

end A397986

/-! ## A397986.P5750764555533239760

`A397972(n)+A000290(n)-A397979(n)`
-/

namespace A397986.P5750764555533239760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397972 n + A000290 n - A397979 n

end

end A397986.P5750764555533239760

namespace A397986

/-- `A397972(n)+A000290(n)-A397979(n)` -/
def P5750764555533239760.Spec : Prop :=
  ∀ n, P5750764555533239760.a n = A397986 n

end A397986

/-!
# A397987: Upper (1/2,1/3) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397987, the canonical program `A397987.P2444541635780282240` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397987 has offset 0).

The definition of A397987 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397987.P2444541635780282240

`ogf((x+x^2+x^3+x^4-x^5+x^6+2x^8+x^10)/(1-2x+x^2-x^3+2x^4-x^5+x^6-2x^7+x^8-x^9+2x^10-x^11))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397987

/-- `ogf((x+x^2+x^3+x^4-x^5+x^6+2x^8+x^10)/(1-2x+x^2-x^3+2x^4-x^5+x^6-2x^7+x^8-x^9+2x^10-x^11))` -/
def P2444541635780282240.Spec : Prop :=
  ∀ n, P2444541635780282240.a n = A397987 n

theorem P2444541635780282240.correct : P2444541635780282240.Spec := by
  intro n
  simp only [A397987]

end A397987

/-! ## A397987.P8556232856134825525

`floor(∑[a(n-1)+7]/6)` with `a(0)=4, a(1)=5`
-/

namespace A397987.P8556232856134825525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 5] fun n f1 =>
  f1 (n - 1) + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 6⌋

end

end A397987.P8556232856134825525

namespace A397987

/-- `floor(∑[a(n-1)+7]/6)` -/
def P8556232856134825525.Spec : Prop :=
  ∀ n, P8556232856134825525.a n = A397987 n

end A397987

/-! ## A397987.P18174309344183956401

`ceil(floor(∑[(n+1)/3]+n²)/2)`
-/

namespace A397987.P18174309344183956401
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌊∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℚ)⌋ : ℚ) / 2⌉

end

end A397987.P18174309344183956401

namespace A397987

/-- `ceil(floor(∑[(n+1)/3]+n²)/2)` -/
def P18174309344183956401.Spec : Prop :=
  ∀ n, P18174309344183956401.a n = A397987 n

end A397987

/-! ## A397987.P1602935446579446029

`round(A397975(n)/2)`
-/

namespace A397987.P1602935446579446029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A397975 n : ℚ) / 2)

end

end A397987.P1602935446579446029

namespace A397987

/-- `round(A397975(n)/2)` -/
def P1602935446579446029.Spec : Prop :=
  ∀ n, P1602935446579446029.a n = A397987 n

end A397987

/-! ## A397987.P9396054024482556765

`round(A389615(n)/6)`
-/

namespace A397987.P9396054024482556765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A389615 n : ℚ) / 6)

end

end A397987.P9396054024482556765

namespace A397987

/-- `round(A389615(n)/6)` -/
def P9396054024482556765.Spec : Prop :=
  ∀ n, P9396054024482556765.a n = A397987 n

end A397987

/-! ## A397987.P15129086970436326585

`floor((4+A186029(n))/6)`
-/

namespace A397987.P15129086970436326585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 + A186029 n : ℚ) / 6⌋

end

end A397987.P15129086970436326585

namespace A397987

/-- `floor((4+A186029(n))/6)` -/
def P15129086970436326585.Spec : Prop :=
  ∀ n, P15129086970436326585.a n = A397987 n

end A397987

/-! ## A397987.P4709032378957536374

`A110654(A397975(n))`
-/

namespace A397987.P4709032378957536374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A397975 n).toNat

end

end A397987.P4709032378957536374

namespace A397987

/-- `A110654(A397975(n))` -/
def P4709032378957536374.Spec : Prop :=
  ∀ n, P4709032378957536374.a n = A397987 n

end A397987

/-!
# A397988: Lower (1/3,1/2) midsequence of triangular numbers (A000217) and squares (A000290).

The programs for A397988, the canonical program `A397988.P6500741524793332240` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397988 has offset 0).

The definition of A397988 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397988.P6500741524793332240

`ogf((3x^2+3x^3+2x^4)/(1-x-x^2+x^4+x^5-x^6))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397988

/-- `ogf((3x^2+3x^3+2x^4)/(1-x-x^2+x^4+x^5-x^6))` -/
def P6500741524793332240.Spec : Prop :=
  ∀ n, P6500741524793332240.a n = A397988 n

theorem P6500741524793332240.correct : P6500741524793332240.Spec := by
  intro n
  simp only [A397988]

end A397988

/-! ## A397988.P7362438760081188843

`floor(((2*n)²+n)/6)`
-/

namespace A397988.P7362438760081188843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 + n : ℚ) / 6⌋

end

end A397988.P7362438760081188843

namespace A397988

/-- `floor(((2*n)²+n)/6)` -/
def P7362438760081188843.Spec : Prop :=
  ∀ n, P7362438760081188843.a n = A397988 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P7362438760081188843.correct : P7362438760081188843.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397988, Nat.add_sub_cancel, A397988.P7362438760081188843.a, A397988.P6500741524793332240.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 6 * k ∨ m = 6 * k + 1 ∨ m = 6 * k + 2 ∨ m = 6 * k + 3 ∨ m = 6 * k + 4 ∨ m = 6 * k + 5 := ⟨m / 6, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A397988

/-! ## A397988.P16576173298706247642

`∑[and(n, -2)]+floor(∑[n]/3)`
-/

namespace A397988.P16576173298706247642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ⌊((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 3⌋

end

end A397988.P16576173298706247642

namespace A397988

/-- `∑[and(n, -2)]+floor(∑[n]/3)` -/
def P16576173298706247642.Spec : Prop :=
  ∀ n, P16576173298706247642.a n = A397988 n

end A397988

/-! ## A397988.P12041323256403813758

`floor(∑[a(n-2)+8]/3)` with `a(0)=0, a(1)=1`
-/

namespace A397988.P12041323256403813758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 2) + 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3⌋

end

end A397988.P12041323256403813758

namespace A397988

/-- `floor(∑[a(n-2)+8]/3)` -/
def P12041323256403813758.Spec : Prop :=
  ∀ n, P12041323256403813758.a n = A397988 n

end A397988

/-! ## A397988.P5447383347643998591

`∑[floor(∑[8-a(n-1)]/3)]` with `a(0)=1, a(1)=1`
-/

namespace A397988.P5447383347643998591
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  8 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397988.P5447383347643998591

namespace A397988

/-- `∑[floor(∑[8-a(n-1)]/3)]` -/
def P5447383347643998591.Spec : Prop :=
  ∀ n, P5447383347643998591.a n = A397988 n

end A397988

/-! ## A397988.P16085299246465652709

`floor(C(2*n, 2)/3)+floor(n/2)`
-/

namespace A397988.P16085299246465652709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (2 * n) 2 : ℚ) / 3⌋ + ⌊(n : ℚ) / 2⌋

end

end A397988.P16085299246465652709

namespace A397988

/-- `floor(C(2*n, 2)/3)+floor(n/2)` -/
def P16085299246465652709.Spec : Prop :=
  ∀ n, P16085299246465652709.a n = A397988 n

end A397988

/-! ## A397988.P10579671615322843584

`∑[ceil((n-1)/3)-1+or(1, n)]`
-/

namespace A397988.P10579671615322843584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) - 1 : ℚ) / 3⌉ - 1 + (Nat.lor 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397988.P10579671615322843584

namespace A397988

/-- `∑[ceil((n-1)/3)-1+or(1, n)]` -/
def P10579671615322843584.Spec : Prop :=
  ∀ n, P10579671615322843584.a n = A397988 n

end A397988

/-! ## A397988.P13010800349774742160

`∑[floor((4*(n+1)-3)/3)-n%2]`
-/

namespace A397988.P13010800349774742160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((4 * (n + 1) : ℤ) - 3 : ℚ) / 3⌋ - ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397988.P13010800349774742160

namespace A397988

/-- `∑[floor((4*(n+1)-3)/3)-n%2]` -/
def P13010800349774742160.Spec : Prop :=
  ∀ n, P13010800349774742160.a n = A397988 n

end A397988

/-! ## A397988.P9423719229633303031

`round(A139591(n)/3)`
-/

namespace A397988.P9423719229633303031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A139591 n : ℚ) / 3)

end

end A397988.P9423719229633303031

namespace A397988

/-- `round(A139591(n)/3)` -/
def P9423719229633303031.Spec : Prop :=
  ∀ n, P9423719229633303031.a n = A397988 n

end A397988

/-! ## A397988.P11826488863810339855

`∑[A398929(1+n)-2]`
-/

namespace A397988.P11826488863810339855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398929 (1 + n) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397988.P11826488863810339855

namespace A397988

/-- `∑[A398929(1+n)-2]` -/
def P11826488863810339855.Spec : Prop :=
  ∀ n, P11826488863810339855.a n = A397988 n

end A397988

/-! ## A397988.P13395302619060027928

`A398933(n+1)-2*(n+1)`
-/

namespace A397988.P13395302619060027928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398933 (n + 1) - (2 * (n + 1) : ℤ)

end

end A397988.P13395302619060027928

namespace A397988

/-- `A398933(n+1)-2*(n+1)` -/
def P13395302619060027928.Spec : Prop :=
  ∀ n, P13395302619060027928.a n = A397988 n

end A397988

/-! ## A397988.P12173936025537884590

`A331952(n)+A060022(n)`
-/

namespace A397988.P12173936025537884590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331952 n + A060022 n

end

end A397988.P12173936025537884590

namespace A397988

/-- `A331952(n)+A060022(n)` -/
def P12173936025537884590.Spec : Prop :=
  ∀ n, P12173936025537884590.a n = A397988 n

end A397988

/-! ## A397988.P7955024022736155652

`A156040(n)-A080956(n)`
-/

namespace A397988.P7955024022736155652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156040 n - A080956 n

end

end A397988.P7955024022736155652

namespace A397988

/-- `A156040(n)-A080956(n)` -/
def P7955024022736155652.Spec : Prop :=
  ∀ n, P7955024022736155652.a n = A397988 n

end A397988

/-! ## A397988.P17017247625077665323

`A139593(n)-A211480(n)`
-/

namespace A397988.P17017247625077665323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139593 n - A211480 n

end

end A397988.P17017247625077665323

namespace A397988

/-- `A139593(n)-A211480(n)` -/
def P17017247625077665323.Spec : Prop :=
  ∀ n, P17017247625077665323.a n = A397988 n

end A397988

/-! ## A397988.P12106759593846674488

`A393678(n)-A001840(n)`
-/

namespace A397988.P12106759593846674488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393678 n - A001840 n

end

end A397988.P12106759593846674488

namespace A397988

/-- `A393678(n)-A001840(n)` -/
def P12106759593846674488.Spec : Prop :=
  ∀ n, P12106759593846674488.a n = A397988 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12106759593846674488.correct : P12106759593846674488.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397988, Nat.add_sub_cancel, A397988.P12106759593846674488.a, A397988.P6500741524793332240.a, A001840, A001840.P3786168868741047916.a, A393678, A393678.P16894942421807432163.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 3, 3, 2] [1, -1, -1, 0, 1, 1, -1] [1] [1, -1, -1, 0, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1] [1, -2, 1, -1, 2, -1] [1, 1] [1, -1, -1, 0, 1, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A397988

/-! ## A397988.P12869859032507656963

`A397980(n)-A000982(n)`
-/

namespace A397988.P12869859032507656963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397980 n - A000982 n

end

end A397988.P12869859032507656963

namespace A397988

/-- `A397980(n)-A000982(n)` -/
def P12869859032507656963.Spec : Prop :=
  ∀ n, P12869859032507656963.a n = A397988 n

end A397988

/-! ## A397988.P11537187851706201127

`A398854(n)-A014848(n)`
-/

namespace A397988.P11537187851706201127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398854 n - A014848 n

end

end A397988.P11537187851706201127

namespace A397988

/-- `A398854(n)-A014848(n)` -/
def P11537187851706201127.Spec : Prop :=
  ∀ n, P11537187851706201127.a n = A397988 n

end A397988

/-! ## A397988.P8681534797339680705

`A032528(n)-A398205(n)`
-/

namespace A397988.P8681534797339680705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032528 n - A398205 n

end

end A397988.P8681534797339680705

namespace A397988

/-- `A032528(n)-A398205(n)` -/
def P8681534797339680705.Spec : Prop :=
  ∀ n, P8681534797339680705.a n = A397988 n

end A397988

/-! ## A397988.P11152645743856544646

`A032526(n)-A398857(n)`
-/

namespace A397988.P11152645743856544646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032526 n - A398857 n

end

end A397988.P11152645743856544646

namespace A397988

/-- `A032526(n)-A398857(n)` -/
def P11152645743856544646.Spec : Prop :=
  ∀ n, P11152645743856544646.a n = A397988 n

end A397988

/-! ## A397988.P599954185858132271

`A213395(n)-A265382(n)`
-/

namespace A397988.P599954185858132271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213395 n - A265382 n

end

end A397988.P599954185858132271

namespace A397988

/-- `A213395(n)-A265382(n)` -/
def P599954185858132271.Spec : Prop :=
  ∀ n, P599954185858132271.a n = A397988 n

end A397988

/-!
# A397989: Upper (1/3,1/2) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397989, the canonical program `A397989.P6481869229831735829` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397989 has offset 0).

The definition of A397989 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397989.P4470682781006299386

`ceil(n*(4*n+1)/6)`
-/

namespace A397989.P4470682781006299386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (4 * n + 1) : ℚ) / 6⌉

end

end A397989.P4470682781006299386

namespace A397989

/-- `ceil(n*(4*n+1)/6)` -/
def P4470682781006299386.Spec : Prop :=
  ∀ n, P4470682781006299386.a n = A397989 n

end A397989

/-! ## A397989.P4996299114790627750

`ogf((x+x^2+2x^3+x^4+x^5+x^6+x^7)/(1-2x+x^2-x^6+2x^7-x^8))`
-/

namespace A397989.P4996299114790627750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1, 1, 1] [1, -2, 1, 0, 0, 0, -1, 2, -1] n

end

end A397989.P4996299114790627750

namespace A397989

/-- `ogf((x+x^2+2x^3+x^4+x^5+x^6+x^7)/(1-2x+x^2-x^6+2x^7-x^8))` -/
def P4996299114790627750.Spec : Prop :=
  ∀ n, P4996299114790627750.a n = A397989 n

/-- Found by the tactic `generating_function`. -/
theorem P4996299114790627750.correct : P4996299114790627750.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397989, Nat.add_sub_cancel, A397989.P4996299114790627750.a, A397989.P6481869229831735829.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397989

/-! ## A397989.P6481869229831735829

`2*a(n-1)-a(n-2)+a(n-6)-2*a(n-7)+a(n-8)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=7, a(4)=12, a(5)=18, a(6)=25, a(7)=34`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397989

/-- `2*a(n-1)-a(n-2)+a(n-6)-2*a(n-7)+a(n-8)` -/
def P6481869229831735829.Spec : Prop :=
  ∀ n, P6481869229831735829.a n = A397989 n

theorem P6481869229831735829.correct : P6481869229831735829.Spec := by
  intro n
  simp only [A397989]

end A397989

/-! ## A397989.P11192734907456919574

`floor(∑[a(n-1)+8]/6)` with `a(0)=4, a(1)=5`
-/

namespace A397989.P11192734907456919574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 5] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 6⌋

end

end A397989.P11192734907456919574

namespace A397989

/-- `floor(∑[a(n-1)+8]/6)` -/
def P11192734907456919574.Spec : Prop :=
  ∀ n, P11192734907456919574.a n = A397989 n

end A397989

/-! ## A397989.P4288585099241828682

`round(A397983(n)/2)`
-/

namespace A397989.P4288585099241828682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A397983 n : ℚ) / 2)

end

end A397989.P4288585099241828682

namespace A397989

/-- `round(A397983(n)/2)` -/
def P4288585099241828682.Spec : Prop :=
  ∀ n, P4288585099241828682.a n = A397989 n

end A397989

/-! ## A397989.P17979396907882022604

`round(A054567(n+1)/6)`
-/

namespace A397989.P17979396907882022604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A054567 (n + 1) : ℚ) / 6)

end

end A397989.P17979396907882022604

namespace A397989

/-- `round(A054567(n+1)/6)` -/
def P17979396907882022604.Spec : Prop :=
  ∀ n, P17979396907882022604.a n = A397989 n

end A397989

/-! ## A397989.P17501812068391251595

`∑[A047587(n+1)]-n`
-/

namespace A397989.P17501812068391251595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047587 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A397989.P17501812068391251595

namespace A397989

/-- `∑[A047587(n+1)]-n` -/
def P17501812068391251595.Spec : Prop :=
  ∀ n, P17501812068391251595.a n = A397989 n

end A397989

/-! ## A397989.P8137484698721967158

`n²-A011865(2*n)`
-/

namespace A397989.P8137484698721967158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A011865 (2 * n)

end

end A397989.P8137484698721967158

namespace A397989

/-- `n²-A011865(2*n)` -/
def P8137484698721967158.Spec : Prop :=
  ∀ n, P8137484698721967158.a n = A397989 n

end A397989

/-! ## A397989.P11445373456450547148

`A130519(2*n)+A056827(n+2)`
-/

namespace A397989.P11445373456450547148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130519 (2 * n) + A056827 (n + 2)

end

end A397989.P11445373456450547148

namespace A397989

/-- `A130519(2*n)+A056827(n+2)` -/
def P11445373456450547148.Spec : Prop :=
  ∀ n, P11445373456450547148.a n = A397989 n

end A397989

/-! ## A397989.P10473044083965974089

`A130518(2*n+1)-A342696(2*n)`
-/

namespace A397989.P10473044083965974089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (2 * n + 1) - A342696 (2 * n)

end

end A397989.P10473044083965974089

namespace A397989

/-- `A130518(2*n+1)-A342696(2*n)` -/
def P10473044083965974089.Spec : Prop :=
  ∀ n, P10473044083965974089.a n = A397989 n

end A397989

/-! ## A397989.P13604272045560875887

`∑[comp[8+T(n-1,k)]]` with `a(0)=3`
-/

namespace A397989.P13604272045560875887
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f2 =>
  8 + SequenceMachineLib.triUp f2 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397989.P13604272045560875887

namespace A397989

/-- `∑[comp[8+T(n-1,k)]]` -/
def P13604272045560875887.Spec : Prop :=
  ∀ n, (P13604272045560875887.a n : ℤ) = A397989 n

end A397989

/-!
# A397990: Upper (1,1/4) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

The programs for A397990, the canonical program `A397990.P7415381113754661748` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397990 has offset 0).

The definition of A397990 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A397990.P3207864870661634199

`ceil(n*(3*n+2)/4)`
-/

namespace A397990.P3207864870661634199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (3 * n + 2) : ℚ) / 4⌉

end

end A397990.P3207864870661634199

namespace A397990

/-- `ceil(n*(3*n+2)/4)` -/
def P3207864870661634199.Spec : Prop :=
  ∀ n, P3207864870661634199.a n = A397990 n

end A397990

/-! ## A397990.P3762457873983167342

`ogf((2x+x^3)/(1-2x+2x^3-x^4))`
-/

namespace A397990.P3762457873983167342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 0, 1] [1, -2, 0, 2, -1] n

end

end A397990.P3762457873983167342

namespace A397990

/-- `ogf((2x+x^3)/(1-2x+2x^3-x^4))` -/
def P3762457873983167342.Spec : Prop :=
  ∀ n, P3762457873983167342.a n = A397990 n

/-- Found by the tactic `generating_function`. -/
theorem P3762457873983167342.correct : P3762457873983167342.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A397990, Nat.add_sub_cancel, A397990.P3762457873983167342.a, A397990.P7415381113754661748.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A397990

/-! ## A397990.P7415381113754661748

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=0, a(1)=2, a(2)=4, a(3)=9`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397990

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P7415381113754661748.Spec : Prop :=
  ∀ n, P7415381113754661748.a n = A397990 n

theorem P7415381113754661748.correct : P7415381113754661748.Spec := by
  intro n
  simp only [A397990]

end A397990

/-! ## A397990.P15442528338595493966

`∑[∑[3*n%2]]-n`
-/

namespace A397990.P15442528338595493966
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n % 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A397990.P15442528338595493966

namespace A397990

/-- `∑[∑[3*n%2]]-n` -/
def P15442528338595493966.Spec : Prop :=
  ∀ n, P15442528338595493966.a n = A397990 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15442528338595493966.correct : P15442528338595493966.Spec := by
  sequence_tactic Tactics.keepers_merged [A397990] [A397990.P15442528338595493966.f2, A397990.P15442528338595493966.f1, A397990.P15442528338595493966.a, A397990.P7415381113754661748.a] []

end A397990

/-! ## A397990.P16147489401140004180

`∑[3+a(n-2)]` with `a(0)=0, a(1)=2, a(2)=2`
-/

namespace A397990.P16147489401140004180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 2] fun n f1 =>
  3 + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397990.P16147489401140004180

namespace A397990

/-- `∑[3+a(n-2)]` -/
def P16147489401140004180.Spec : Prop :=
  ∀ n, (P16147489401140004180.a n : ℤ) = A397990 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16147489401140004180.correct : P16147489401140004180.Spec := by
  sequence_tactic Tactics.keepers_merged [A397990] [A397990.P16147489401140004180.f1, A397990.P16147489401140004180.a, A397990.P7415381113754661748.a] []

end A397990

/-! ## A397990.P15130473116226319906

`∑[∑[3-a(n-1)]]` with `a(0)=0, a(1)=2, a(2)=0`
-/

namespace A397990.P15130473116226319906
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 0] fun n f2 =>
  3 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397990.P15130473116226319906

namespace A397990

/-- `∑[∑[3-a(n-1)]]` -/
def P15130473116226319906.Spec : Prop :=
  ∀ n, P15130473116226319906.a n = A397990 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15130473116226319906.correct : P15130473116226319906.Spec := by
  sequence_tactic Tactics.keepers_merged [A397990] [A397990.P15130473116226319906.f2, A397990.P15130473116226319906.f1, A397990.P15130473116226319906.a, A397990.P7415381113754661748.a] []

end A397990

/-! ## A397990.P12772152870041643833

`3*n+a(n-2)-2` with `a(0)=0, a(1)=2`
-/

namespace A397990.P12772152870041643833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (3 * n : ℤ) + (a (n - 2) - 2)

end

end A397990.P12772152870041643833

namespace A397990

/-- `3*n+a(n-2)-2` -/
def P12772152870041643833.Spec : Prop :=
  ∀ n, P12772152870041643833.a n = A397990 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12772152870041643833.correct : P12772152870041643833.Spec := by
  sequence_tactic Tactics.keepers_merged [A397990] [A397990.P12772152870041643833.a, A397990.P7415381113754661748.a] []

end A397990

/-! ## A397990.P5491712706007296735

`3*n-(2-a(n-2))` with `a(0)=0, a(1)=2`
-/

namespace A397990.P5491712706007296735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (3 * n : ℤ) - (2 - a (n - 2))

end

end A397990.P5491712706007296735

namespace A397990

/-- `3*n-(2-a(n-2))` -/
def P5491712706007296735.Spec : Prop :=
  ∀ n, P5491712706007296735.a n = A397990 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5491712706007296735.correct : P5491712706007296735.Spec := by
  sequence_tactic Tactics.keepers_merged [A397990] [A397990.P5491712706007296735.a, A397990.P7415381113754661748.a] []

end A397990

/-! ## A397990.P15611108883887813281

`n-2+a(n-2)+n+n` with `a(0)=0, a(1)=2`
-/

namespace A397990.P15611108883887813281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (n : ℤ) - 2 + (a (n - 2) + (n : ℤ) + (n : ℤ))

end

end A397990.P15611108883887813281

namespace A397990

/-- `n-2+a(n-2)+n+n` -/
def P15611108883887813281.Spec : Prop :=
  ∀ n, P15611108883887813281.a n = A397990 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15611108883887813281.correct : P15611108883887813281.Spec := by
  sequence_tactic Tactics.keepers_merged [A397990] [A397990.P15611108883887813281.a, A397990.P7415381113754661748.a] []

end A397990

/-! ## A397990.P9684769753318881002

`n-(2-a(n-2)-n-n)` with `a(0)=0, a(1)=2`
-/

namespace A397990.P9684769753318881002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  (n : ℤ) - (2 - a (n - 2) - (n : ℤ) - (n : ℤ))

end

end A397990.P9684769753318881002

namespace A397990

/-- `n-(2-a(n-2)-n-n)` -/
def P9684769753318881002.Spec : Prop :=
  ∀ n, P9684769753318881002.a n = A397990 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9684769753318881002.correct : P9684769753318881002.Spec := by
  sequence_tactic Tactics.keepers_merged [A397990] [A397990.P9684769753318881002.a, A397990.P7415381113754661748.a] []

end A397990

/-! ## A397990.P203668771034369041

`A004652(n)+∑[n]`
-/

namespace A397990.P203668771034369041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397990.P203668771034369041

namespace A397990

/-- `A004652(n)+∑[n]` -/
def P203668771034369041.Spec : Prop :=
  ∀ n, P203668771034369041.a n = A397990 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P203668771034369041.correct : P203668771034369041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397990] [A397990.P203668771034369041.f1, A397990.P203668771034369041.a, A397990.P7415381113754661748.a] [A004652, A004652.P6529953097953943564.a]

end A397990

/-! ## A397990.P1584224546942769866

`A194073(n+1)-(n+1)`
-/

namespace A397990.P1584224546942769866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194073 (n + 1) - (n + 1 : ℤ)

end

end A397990.P1584224546942769866

namespace A397990

/-- `A194073(n+1)-(n+1)` -/
def P1584224546942769866.Spec : Prop :=
  ∀ n, P1584224546942769866.a n = A397990 n

end A397990

/-! ## A397990.P9300423046623540297

`3*A002620(n+1)-n`
-/

namespace A397990.P9300423046623540297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002620 (n + 1) - (n : ℤ)

end

end A397990.P9300423046623540297

namespace A397990

/-- `3*A002620(n+1)-n` -/
def P9300423046623540297.Spec : Prop :=
  ∀ n, P9300423046623540297.a n = A397990 n

end A397990

/-! ## A397990.P13604851991234480525

`A270257(n+1)/4-n`
-/

namespace A397990.P13604851991234480525
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A270257 (n + 1) : ℚ) / 4 - (n : ℚ)

end

end A397990.P13604851991234480525

namespace A397990

/-- `A270257(n+1)/4-n` -/
def P13604851991234480525.Spec : Prop :=
  ∀ n, P13604851991234480525.a n = (A397990 n : ℚ)

end A397990

/-! ## A397990.P6318210623010413047

`(n+1)²-A184676(n+1)`
-/

namespace A397990.P6318210623010413047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A184676 (n + 1)

end

end A397990.P6318210623010413047

namespace A397990

/-- `(n+1)²-A184676(n+1)` -/
def P6318210623010413047.Spec : Prop :=
  ∀ n, P6318210623010413047.a n = A397990 n

end A397990

/-! ## A397990.P18246924519910424466

`n²+n-A198442(n+1)`
-/

namespace A397990.P18246924519910424466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + n : ℤ) - A198442 (n + 1)

end

end A397990.P18246924519910424466

namespace A397990

/-- `n²+n-A198442(n+1)` -/
def P18246924519910424466.Spec : Prop :=
  ∀ n, P18246924519910424466.a n = A397990 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18246924519910424466.correct : P18246924519910424466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A397990] [A397990.P18246924519910424466.a, A397990.P7415381113754661748.a] [A198442, A198442.P1653336753655397072.a]

end A397990

/-! ## A397990.P217596693085253598

`A006578(n)+A000035(n)`
-/

namespace A397990.P217596693085253598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006578 n + A000035 n

end

end A397990.P217596693085253598

namespace A397990

/-- `A006578(n)+A000035(n)` -/
def P217596693085253598.Spec : Prop :=
  ∀ n, P217596693085253598.a n = A397990 n

end A397990

/-! ## A397990.P13011402274467142927

`A093353(n)+A008794(n)`
-/

namespace A397990.P13011402274467142927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093353 n + A008794 n

end

end A397990.P13011402274467142927

namespace A397990

/-- `A093353(n)+A008794(n)` -/
def P13011402274467142927.Spec : Prop :=
  ∀ n, P13011402274467142927.a n = A397990 n

end A397990

/-! ## A397990.P11185251263517729014

`A110654(n)+A077043(n)`
-/

namespace A397990.P11185251263517729014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 n + A077043 n

end

end A397990.P11185251263517729014

namespace A397990

/-- `A110654(n)+A077043(n)` -/
def P11185251263517729014.Spec : Prop :=
  ∀ n, P11185251263517729014.a n = A397990 n

end A397990

/-! ## A397990.P10947214834624332269

`A242477(n)+A030451(n)`
-/

namespace A397990.P10947214834624332269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242477 n + A030451 n

end

end A397990.P10947214834624332269

namespace A397990

/-- `A242477(n)+A030451(n)` -/
def P10947214834624332269.Spec : Prop :=
  ∀ n, P10947214834624332269.a n = A397990 n

end A397990

/-!
# A397991: Array read by ascending antidiagonals: A(n,k) = floor(1+k*n/(k-1)) with k >= 2.

The programs for A397991, the canonical program `A397991.P10536708789882532052` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397991 has offset 0).

The definition of A397991 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397991.P10536708789882532052

`floor(A127738(n+1)/(col(n)+1))`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A397991

/-- `floor(A127738(n+1)/(col(n)+1))` -/
def P10536708789882532052.Spec : Prop :=
  ∀ n, P10536708789882532052.a n = A397991 n

theorem P10536708789882532052.correct : P10536708789882532052.Spec := by
  intro n
  simp only [A397991]

end A397991

/-! ## A397991.P8988039770080397076

`A010766(1+n)+row(n)-col(n)`
-/

namespace A397991.P8988039770080397076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (1 + n) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A397991.P8988039770080397076

namespace A397991

/-- `A010766(1+n)+row(n)-col(n)` -/
def P8988039770080397076.Spec : Prop :=
  ∀ n, P8988039770080397076.a n = A397991 n

end A397991

/-! ## A397991.P15211246458697379173

`A025581(n)+floor((row(n)+1)/(col(n)+1))`
-/

namespace A397991.P15211246458697379173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + ⌊(SequenceMachineLib.triRow n + 1 : ℚ) / (SequenceMachineLib.triCol n + 1 : ℚ)⌋

end

end A397991.P15211246458697379173

namespace A397991

/-- `A025581(n)+floor((row(n)+1)/(col(n)+1))` -/
def P15211246458697379173.Spec : Prop :=
  ∀ n, P15211246458697379173.a n = A397991 n

end A397991

/-! ## A397991.P15064542465091219109

`A010766(n+1)+A025581(n)`
-/

namespace A397991.P15064542465091219109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (n + 1) + A025581 n

end

end A397991.P15064542465091219109

namespace A397991

/-- `A010766(n+1)+A025581(n)` -/
def P15064542465091219109.Spec : Prop :=
  ∀ n, P15064542465091219109.a n = A397991 n

end A397991

/-! ## A397991.P10064586692530106953

`A025581(n)+abs(A174557(n+1))`
-/

namespace A397991.P10064586692530106953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + |A174557 (n + 1)|

end

end A397991.P10064586692530106953

namespace A397991

/-- `A025581(n)+abs(A174557(n+1))` -/
def P10064586692530106953.Spec : Prop :=
  ∀ n, P10064586692530106953.a n = A397991 n

end A397991

/-! ## A397991.P6963418792133660364

`A010766(n+1)+col(A061579(n))`
-/

namespace A397991.P6963418792133660364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (n + 1) + (SequenceMachineLib.triCol (A061579 n).toNat : ℤ)

end

end A397991.P6963418792133660364

namespace A397991

/-- `A010766(n+1)+col(A061579(n))` -/
def P6963418792133660364.Spec : Prop :=
  ∀ n, P6963418792133660364.a n = A397991 n

end A397991

/-! ## A397991.P16511131210934649860

`A025581(n)+A050206(n+2)-1`
-/

namespace A397991.P16511131210934649860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + (A050206 (n + 2) - 1)

end

end A397991.P16511131210934649860

namespace A397991

/-- `A025581(n)+A050206(n+2)-1` -/
def P16511131210934649860.Spec : Prop :=
  ∀ n, P16511131210934649860.a n = A397991 n

end A397991

/-! ## A397991.P14557211443676675205

`col(A061579(n))+abs(A174557(n+1))`
-/

namespace A397991.P14557211443676675205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol (A061579 n).toNat : ℤ) + |A174557 (n + 1)|

end

end A397991.P14557211443676675205

namespace A397991

/-- `col(A061579(n))+abs(A174557(n+1))` -/
def P14557211443676675205.Spec : Prop :=
  ∀ n, P14557211443676675205.a n = A397991 n

end A397991

/-! ## A397991.P5273467312089416122

`col(A061579(n))+sqrt(A360610(n+1))`
-/

namespace A397991.P5273467312089416122
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol (A061579 n).toNat : ℝ) + Real.sqrt (A360610 (n + 1) : ℝ)

end

end A397991.P5273467312089416122

namespace A397991

/-- `col(A061579(n))+sqrt(A360610(n+1))` -/
def P5273467312089416122.Spec : Prop :=
  ∀ n, P5273467312089416122.a n = (A397991 n : ℝ)

end A397991

/-! ## A397991.P6223137384995926651

`A010766(n+1)+A004736(n+1)-1`
-/

namespace A397991.P6223137384995926651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010766 (n + 1) + (A004736 (n + 1) - 1)

end

end A397991.P6223137384995926651

namespace A397991

/-- `A010766(n+1)+A004736(n+1)-1` -/
def P6223137384995926651.Spec : Prop :=
  ∀ n, P6223137384995926651.a n = A397991 n

end A397991

/-! ## A397991.P15500087865060503972

`A025581(A128489(n+1))+A025581(n)`
-/

namespace A397991.P15500087865060503972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A128489 (n + 1)).toNat + A025581 n

end

end A397991.P15500087865060503972

namespace A397991

/-- `A025581(A128489(n+1))+A025581(n)` -/
def P15500087865060503972.Spec : Prop :=
  ∀ n, P15500087865060503972.a n = A397991 n

end A397991

/-!
# A397992: Antidiagonal sums of the array A397991.

The programs for A397992, the canonical program `A397992.P908718672811135047` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A397992 has offset 0).

The definition of A397992 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A397992.P908718672811135047

`∑[∏{e}[1+n, #+1]+n]`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A397992

/-- `∑[∏{e}[1+n, #+1]+n]` -/
def P908718672811135047.Spec : Prop :=
  ∀ n, (P908718672811135047.a n : ℤ) = A397992 n

theorem P908718672811135047.correct : P908718672811135047.Spec := by
  intro n
  simp only [A397992]

end A397992

/-! ## A397992.P14138780827059012158

`∑[∑{d}[n+1, gcd(n, #)]+n]`
-/

namespace A397992.P14138780827059012158
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Nat.gcd n d + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397992.P14138780827059012158

namespace A397992

/-- `∑[∑{d}[n+1, gcd(n, #)]+n]` -/
def P14138780827059012158.Spec : Prop :=
  ∀ n, (P14138780827059012158.a n : ℤ) = A397992 n

end A397992

/-! ## A397992.P9132347519904233494

`∑[∑{d}[n+1, ceil(1/#)]+n]`
-/

namespace A397992.P9132347519904233494
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), ⌈1 / (d : ℚ)⌉ + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397992.P9132347519904233494

namespace A397992

/-- `∑[∑{d}[n+1, ceil(1/#)]+n]` -/
def P9132347519904233494.Spec : Prop :=
  ∀ n, P9132347519904233494.a n = A397992 n

end A397992

/-! ## A397992.P1101948686052463221

`∑[∑{d}[n+1, #^C(#, n+1)]]`
-/

namespace A397992.P1101948686052463221
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d ^ Nat.choose d (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397992.P1101948686052463221

namespace A397992

/-- `∑[∑{d}[n+1, #^C(#, n+1)]]` -/
def P1101948686052463221.Spec : Prop :=
  ∀ n, (P1101948686052463221.a n : ℤ) = A397992 n

end A397992

/-! ## A397992.P13125873714741805985

`∑[∑{d}[n+1, C(#, C(#, n+1))]]`
-/

namespace A397992.P13125873714741805985
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Nat.choose d (Nat.choose d (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397992.P13125873714741805985

namespace A397992

/-- `∑[∑{d}[n+1, C(#, C(#, n+1))]]` -/
def P13125873714741805985.Spec : Prop :=
  ∀ n, (P13125873714741805985.a n : ℤ) = A397992 n

end A397992

/-! ## A397992.P1189416899645331987

`∏{e}[1+n, #+1]+a(n-1)+n` with `a(0)=1`
-/

namespace A397992.P1189416899645331987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) + a (n - 1) + n

end

end A397992.P1189416899645331987

namespace A397992

/-- `∏{e}[1+n, #+1]+a(n-1)+n` -/
def P1189416899645331987.Spec : Prop :=
  ∀ n, (P1189416899645331987.a n : ℤ) = A397992 n

end A397992

/-! ## A397992.P5546130806413410039

`∑[A158907(n+1)]`
-/

namespace A397992.P5546130806413410039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158907 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397992.P5546130806413410039

namespace A397992

/-- `∑[A158907(n+1)]` -/
def P5546130806413410039.Spec : Prop :=
  ∀ n, P5546130806413410039.a n = A397992 n

end A397992

/-! ## A397992.P10587384032038713849

`∑[n+Δ[A006218(n)]]`
-/

namespace A397992.P10587384032038713849
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397992.P10587384032038713849

namespace A397992

/-- `∑[n+Δ[A006218(n)]]` -/
def P10587384032038713849.Spec : Prop :=
  ∀ n, P10587384032038713849.a n = A397992 n

end A397992

/-! ## A397992.P3564875884598961537

`∑[Δ[A054519(n)]+n]`
-/

namespace A397992.P3564875884598961537
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397992.P3564875884598961537

namespace A397992

/-- `∑[Δ[A054519(n)]+n]` -/
def P3564875884598961537.Spec : Prop :=
  ∀ n, P3564875884598961537.a n = A397992 n

end A397992

/-! ## A397992.P15490532337822216291

`∑[A062249(n+1)-1]`
-/

namespace A397992.P15490532337822216291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062249 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397992.P15490532337822216291

namespace A397992

/-- `∑[A062249(n+1)-1]` -/
def P15490532337822216291.Spec : Prop :=
  ∀ n, P15490532337822216291.a n = A397992 n

end A397992

/-! ## A397992.P2017697287804275880

`∑[A000005(n+1)+n]`
-/

namespace A397992.P2017697287804275880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397992.P2017697287804275880

namespace A397992

/-- `∑[A000005(n+1)+n]` -/
def P2017697287804275880.Spec : Prop :=
  ∀ n, P2017697287804275880.a n = A397992 n

end A397992

/-! ## A397992.P7091164352841397506

`A006218(n+1)+∑[n]`
-/

namespace A397992.P7091164352841397506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A397992.P7091164352841397506

namespace A397992

/-- `A006218(n+1)+∑[n]` -/
def P7091164352841397506.Spec : Prop :=
  ∀ n, P7091164352841397506.a n = A397992 n

end A397992

/-! ## A397992.P840591108488156238

`∑[A134871(n+1)]+n`
-/

namespace A397992.P840591108488156238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134871 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A397992.P840591108488156238

namespace A397992

/-- `∑[A134871(n+1)]+n` -/
def P840591108488156238.Spec : Prop :=
  ∀ n, P840591108488156238.a n = A397992 n

end A397992

/-! ## A397992.P4169148279352117754

`(n+1)²-A161664(n+1)`
-/

namespace A397992.P4169148279352117754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A161664 (n + 1)

end

end A397992.P4169148279352117754

namespace A397992

/-- `(n+1)²-A161664(n+1)` -/
def P4169148279352117754.Spec : Prop :=
  ∀ n, P4169148279352117754.a n = A397992 n

end A397992

/-! ## A397992.P16002186913792117089

`A077597(n)+A000124(n)`
-/

namespace A397992.P16002186913792117089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077597 n + A000124 n

end

end A397992.P16002186913792117089

namespace A397992

/-- `A077597(n)+A000124(n)` -/
def P16002186913792117089.Spec : Prop :=
  ∀ n, P16002186913792117089.a n = A397992 n

end A397992

/-! ## A397992.P17803399189840021098

`A161886(n+1)+A161680(n)`
-/

namespace A397992.P17803399189840021098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161886 (n + 1) + A161680 n

end

end A397992.P17803399189840021098

namespace A397992

/-- `A161886(n+1)+A161680(n)` -/
def P17803399189840021098.Spec : Prop :=
  ∀ n, P17803399189840021098.a n = A397992 n

end A397992

/-! ## A397992.P15730823279580363334

`A156745(n+1)-A080956(n)`
-/

namespace A397992.P15730823279580363334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156745 (n + 1) - A080956 n

end

end A397992.P15730823279580363334

namespace A397992

/-- `A156745(n+1)-A080956(n)` -/
def P15730823279580363334.Spec : Prop :=
  ∀ n, P15730823279580363334.a n = A397992 n

end A397992

/-! ## A397992.P13525120009044065112

`A002541(n+1)+A000217(n+1)`
-/

namespace A397992.P13525120009044065112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002541 (n + 1) + A000217 (n + 1)

end

end A397992.P13525120009044065112

namespace A397992

/-- `A002541(n+1)+A000217(n+1)` -/
def P13525120009044065112.Spec : Prop :=
  ∀ n, P13525120009044065112.a n = A397992 n

end A397992

/-! ## A397992.P81522186172034266

`A366968(n+1)+A074148(n+1)`
-/

namespace A397992.P81522186172034266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366968 (n + 1) + A074148 (n + 1)

end

end A397992.P81522186172034266

namespace A397992

/-- `A366968(n+1)+A074148(n+1)` -/
def P81522186172034266.Spec : Prop :=
  ∀ n, P81522186172034266.a n = A397992 n

end A397992

/-! ## A397992.P1751382745968834194

`A091369(n+1)-A063088(n+1)`
-/

namespace A397992.P1751382745968834194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091369 (n + 1) - A063088 (n + 1)

end

end A397992.P1751382745968834194

namespace A397992

/-- `A091369(n+1)-A063088(n+1)` -/
def P1751382745968834194.Spec : Prop :=
  ∀ n, P1751382745968834194.a n = A397992 n

end A397992

/-!
# A397993: E.g.f. A(x) satisfies A(-log(1-2*x)/2) = 3*A(x) - 2*x.

The programs for A397993, there is no canonical definition to state claims against.
-/

/-! ## A397993.P16416838878030699595

`A004166(A338194(n))-2`
-/

namespace A397993.P16416838878030699595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004166 (A338194 n).toNat - 2

end

end A397993.P16416838878030699595

/-!
# A397994: E.g.f. A(x) satisfies A(-log(1-3*x)/3) = 4*A(x) - 3*x.

The programs for A397994, there is no canonical definition to state claims against.
-/

/-! ## A397994.P18216618730224425472

`A250469(∏[∏[A384928(3*n)]])`
-/

namespace A397994.P18216618730224425472
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384928 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250469 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A397994.P18216618730224425472

/-!
# A397996: E.g.f. A(x) satisfies A((exp(2*x) - 1)/2) = 3*A(x) - 2*x.

The programs for A397996, there is no canonical definition to state claims against.
-/

/-! ## A397996.P3547102025084292920

`A136120(A111446(n!))`
-/

namespace A397996.P3547102025084292920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136120 (A111446 (Nat.factorial n)).toNat

end

end A397996.P3547102025084292920

/-!
# A397997: E.g.f. A(x) satisfies A((exp(3*x) - 1)/3) = 4*A(x) - 3*x.

The programs for A397997, there is no canonical definition to state claims against.
-/

/-! ## A397997.P1485245151725366881

`A184349(A199524(n+1))`
-/

namespace A397997.P1485245151725366881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184349 (A199524 (n + 1)).toNat

end

end A397997.P1485245151725366881

/-!
# A397998: E.g.f. A(x) satisfies A((exp(4*x) - 1)/4) = 5*A(x) - 4*x.

The programs for A397998, there is no canonical definition to state claims against.
-/

/-! ## A397998.P15329972256611805166

`A042965(A000364(n))+A001168(n)`
-/

namespace A397998.P15329972256611805166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (A000364 n).toNat + A001168 n

end

end A397998.P15329972256611805166

/-!
# A397999: E.g.f. A(x) satisfies A'(x) = 1 + A(-log(1-2*x)/2), with A(0) = 0.

The programs for A397999, there is no canonical definition to state claims against.
-/

/-! ## A397999.P13291628239046582257

`A051953(A360730(n))+1`
-/

namespace A397999.P13291628239046582257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051953 (A360730 n).toNat + 1

end

end A397999.P13291628239046582257

