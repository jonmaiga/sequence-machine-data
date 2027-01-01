import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C046
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B009.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold
import Tactics.common_recurrence
import Tactics.generating_function
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A401501: Triangle read by rows: T(n, k) is the number of partitions of the set {1, 2,..., 2*n-k} into n-k nonempty lists, such that the smallest element of each list is not in the initial position. The lists themselves are unordered.

The programs for A401501, the canonical program `A401501.P17358560477405179724` is in `Seq.B001.C015`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A401501 has offset 0).

The definition of A401501 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A401501.P17358560477405179724

`A401502(C(row(n)+1, 2)+row(n)-col(n))`

The canonical program, it is in `Seq.B001.C015`.
-/

namespace A401501

/-- `A401502(C(row(n)+1, 2)+row(n)-col(n))` -/
def P17358560477405179724.Spec : Prop :=
  ∀ n, P17358560477405179724.a n = A401501 n

theorem P17358560477405179724.correct : P17358560477405179724.Spec := by
  intro n
  simp only [A401501]

end A401501

/-!
# A401502: Triangle read by rows: T(n, k) is the number of partitions of the set {1, 2, ..., n+k} into k nonempty lists, such that the smallest element of each list is not in the initial position. The lists themselves are unordered.

The programs for A401502, the canonical program `A401502.P13268597667660539485` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A401502 has offset 0).

The definition of A401502 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A401502.P13268597667660539485

`(row(n)+col(n)-1)*(T(n-1,k-1)+2*T(n-1,k)-(row(n)+col(n)-2)*T(n-2,k))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A401502

/-- `(row(n)+col(n)-1)*(T(n-1,k-1)+2*T(n-1,k)-(row(n)+col(n)-2)*T(n-2,k))` -/
def P13268597667660539485.Spec : Prop :=
  ∀ n, P13268597667660539485.a n = A401502 n

theorem P13268597667660539485.correct : P13268597667660539485.Spec := by
  intro n
  simp only [A401502]

end A401502

/-! ## A401502.P15310113458868603503

`A401501(C(row(n)+1, 2)+row(n)-col(n))`
-/

namespace A401502.P15310113458868603503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401501 ((Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A401502.P15310113458868603503

namespace A401502

/-- `A401501(C(row(n)+1, 2)+row(n)-col(n))` -/
def P15310113458868603503.Spec : Prop :=
  ∀ n, P15310113458868603503.a n = A401502 n

end A401502

/-!
# A401503: Triangle of coefficients of the Genocchi-Seidel polynomials, read by rows.

The programs for A401503, there is no canonical definition to state claims against.
-/

/-! ## A401503.P15920744362262152019

`A297703(A061579(n))`
-/

namespace A401503.P15920744362262152019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297703 (A061579 n).toNat

end

end A401503.P15920744362262152019

/-!
# A401504: Triangle of coefficients of the companion Genocchi-Seidel polynomials, read by rows.

The programs for A401504, there is no canonical definition to state claims against.
-/

/-! ## A401504.P13678044957432613192

`A014781(A004202(n+1))`
-/

namespace A401504.P13678044957432613192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014781 (A004202 (n + 1)).toNat

end

end A401504.P13678044957432613192

/-!
# A401505: a(n) = log_2(A307848(n)).

The programs for A401505, the canonical program `A401505.P12185595390029850357` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A401505 has offset 1).

The definition of A401505 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A401505.P12185595390029850357

`log2(A307848(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A401505

/-- `log2(A307848(n+1))` -/
def P12185595390029850357.Spec : Prop :=
  ∀ n, P12185595390029850357.a n = (A401505 (n + 1) : ℝ)

end A401505

/-!
# A401506: Number of partitions of n in which the mapping from parts to their multiplicities is a permutation without fixed points.

The programs for A401506, there is no canonical definition to state claims against.
-/

/-! ## A401506.P10289582097539765274

`A287331(A266354(n))`
-/

namespace A401506.P10289582097539765274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287331 (A266354 n).toNat

end

end A401506.P10289582097539765274

/-! ## A401506.P1308774154339626635

`A382487(A296256(n))`
-/

namespace A401506.P1308774154339626635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382487 (A296256 n).toNat

end

end A401506.P1308774154339626635

/-! ## A401506.P710681945817045286

`A106139(A004306(n+1))`
-/

namespace A401506.P710681945817045286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106139 (A004306 (n + 1)).toNat

end

end A401506.P710681945817045286

/-! ## A401506.P1823840719171420865

`A324868(A049332(n+1))`
-/

namespace A401506.P1823840719171420865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324868 (A049332 (n + 1)).toNat

end

end A401506.P1823840719171420865

/-! ## A401506.P3946017319100040665

`A378619(A132753(n+1))`
-/

namespace A401506.P3946017319100040665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378619 (A132753 (n + 1)).toNat

end

end A401506.P3946017319100040665

/-!
# A401507: Numbers k in A025487 such that the equation of x + y = z, can be satisfied by x, y, and z all having the same prime signature as k.

The programs for A401507, there is no canonical definition to state claims against.
-/

/-! ## A401507.P15788599970800014861

`filter[A007916(n+1), A322585(#)]`
-/

namespace A401507.P15788599970800014861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A401507.P15788599970800014861

/-! ## A401507.P16962126705374225630

`filter[A298748(n+1), A322585(#)]`
-/

namespace A401507.P16962126705374225630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298748 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A401507.P16962126705374225630

/-! ## A401507.P5183300156384648617

`filter[A304450(n+1), A322585(#)]`
-/

namespace A401507.P5183300156384648617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304450 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A401507.P5183300156384648617

/-! ## A401507.P2978886155011651762

`filter[A305634(n+1), A322585(#)]`
-/

namespace A401507.P2978886155011651762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305634 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A401507.P2978886155011651762

/-! ## A401507.P15630755315548755220

`filter[A357579(n+1), A322585(#)]`
-/

namespace A401507.P15630755315548755220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357579 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A401507.P15630755315548755220

/-!
# A401508: Least prime p such that 2^((p-1)/n) == 1 (mod p).

The programs for A401508, there is no canonical definition to state claims against.
-/

/-! ## A401508.P91551807385007920

`A112686(A014160(n))`
-/

namespace A401508.P91551807385007920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112686 (A014160 n).toNat

end

end A401508.P91551807385007920

/-!
# A401509: Numbers whose largest exponentially odd unitary divisor is a cube.

The programs for A401509, there is no canonical definition to state claims against.
-/

/-! ## A401509.P9426085544148928853

`filter[A227370(2*n+1), A112526(#)]`
-/

namespace A401509.P9426085544148928853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227370 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A401509.P9426085544148928853

/-! ## A401509.P10545496846812828254

`filter[A132016(n+1), A112526(#)]`
-/

namespace A401509.P10545496846812828254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132016 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A401509.P10545496846812828254

/-! ## A401509.P887876951198977626

`filter[A172152(n+1), A112526(#)]`
-/

namespace A401509.P887876951198977626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A401509.P887876951198977626

/-! ## A401509.P13676099573203182832

`filter[A172152(n+1), A380440(#)]`
-/

namespace A401509.P13676099573203182832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172152 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380440 (f1 j).toNat = 1) n)

end

end A401509.P13676099573203182832

/-! ## A401509.P1570358243102852689

`eq[A286852(n), A383209(n+1)]`
-/

namespace A401509.P1570358243102852689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286852 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383209 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A401509.P1570358243102852689

/-!
# A401512: Denominators of continued fraction convergents to A226771.

The programs for A401512, there is no canonical definition to state claims against.
-/

/-! ## A401512.P3978445639094017423

`a(n-2)+a(n-1)*∑[n+1]` with `a(0)=1, a(1)=3`
-/

namespace A401512.P3978445639094017423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + a (n - 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A401512.P3978445639094017423

/-!
# A401519: Expansion of g.f. Phi^4*F^4, where Phi = g.f. for A028930 and F = g.f. for A028959.

The programs for A401519, there is no canonical definition to state claims against.
-/

/-! ## A401519.P12218554693524951894

`A182195(A249513(n))`
-/

namespace A401519.P12218554693524951894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182195 (A249513 n).toNat

end

end A401519.P12218554693524951894

/-!
# A401530: Numbers k such that psi(k) = phi(k) + omega(k)^9.

The programs for A401530, there is no canonical definition to state claims against.
-/

/-! ## A401530.P17137210036509464784

`A402100(A381225(n))`
-/

namespace A401530.P17137210036509464784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402100 (A381225 n).toNat

end

end A401530.P17137210036509464784

/-! ## A401530.P14250553548876886839

`A000265(A402100(n+1))`
-/

namespace A401530.P14250553548876886839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A402100 (n + 1)).toNat

end

end A401530.P14250553548876886839

/-! ## A401530.P4102574261923345467

`filter[A230544(n+1), A327866(#)]`
-/

namespace A401530.P4102574261923345467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230544 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327866 (f1 j).toNat = 1) n)

end

end A401530.P4102574261923345467

/-! ## A401530.P11365992358571096340

`filter[A230544(n+1), A373977(#)]`
-/

namespace A401530.P11365992358571096340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230544 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373977 (f1 j).toNat = 1) n)

end

end A401530.P11365992358571096340

/-! ## A401530.P1552507540975407165

`∩[A062385(n+1), A230544(n+1)]`
-/

namespace A401530.P1552507540975407165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230544 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A401530.P1552507540975407165

/-!
# A401531: Number of n-bit binary significands X for which RN_n(X * RN_n(1/X)) != 1 where RN_n is the rounding to n significant binary bits using round to nearest, ties to even, with an unbounded exponent range.

The programs for A401531, there is no canonical definition to state claims against.
-/

/-! ## A401531.P2364325672032459455

`A094365(A193147(n))`
-/

namespace A401531.P2364325672032459455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094365 (A193147 n).toNat

end

end A401531.P2364325672032459455

/-! ## A401531.P16248624586505825988

`A316896(A098763(n))`
-/

namespace A401531.P16248624586505825988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316896 (A098763 n).toNat

end

end A401531.P16248624586505825988

/-! ## A401531.P7246977224824475330

`A370842(A173758(n+1))`
-/

namespace A401531.P7246977224824475330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370842 (A173758 (n + 1)).toNat

end

end A401531.P7246977224824475330

/-! ## A401531.P1362535845539990715

`A358503(A056690(n+2))`
-/

namespace A401531.P1362535845539990715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358503 (A056690 (n + 2)).toNat

end

end A401531.P1362535845539990715

/-!
# A401532: Triangle read by rows: T(n,k) is the number of partitions of {1,...,n} in which elements 1 through k belong to blocks of odd cardinality and elements k+1 through n belong to blocks of even cardinality (0 <= k <= n).

The programs for A401532, there is no canonical definition to state claims against.
-/

/-! ## A401532.P4996222233023932483

`A319573(A327366(n+1))`
-/

namespace A401532.P4996222233023932483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319573 (A327366 (n + 1)).toNat

end

end A401532.P4996222233023932483

/-! ## A401532.P4074359908995822611

`A005136(A138093(n+1))`
-/

namespace A401532.P4074359908995822611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005136 (A138093 (n + 1)).toNat

end

end A401532.P4074359908995822611

/-!
# A401539: Semiprime residuals: a(n) = q (mod p), where p <= q are the prime factors of the n-th semiprime S_n = p*q.

The programs for A401539, the canonical program `A401539.P656428641672002179` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A401539 has offset 1).

The definition of A401539 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001358, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A401539.P656428641672002179

`A069859(A001358(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A401539

/-- `A069859(A001358(n+1))` -/
def P656428641672002179.Spec : Prop :=
  ∀ n, P656428641672002179.a n = A401539 (n + 1)

theorem P656428641672002179.correct : P656428641672002179.Spec := by
  intro n
  simp only [A401539, Nat.add_sub_cancel]

end A401539

/-! ## A401539.P6625268143966319437

`A068318(n+1)%A084126(n+1)`
-/

namespace A401539.P6625268143966319437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A068318 (n + 1)) (A084126 (n + 1))

end

end A401539.P6625268143966319437

namespace A401539

/-- `A068318(n+1)%A084126(n+1)` -/
def P6625268143966319437.Spec : Prop :=
  ∀ n, P6625268143966319437.a n = A401539 (n + 1)

end A401539

/-! ## A401539.P17472845089329201336

`A084127(n+1)%A084126(n+1)`
-/

namespace A401539.P17472845089329201336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A084127 (n + 1)) (A084126 (n + 1))

end

end A401539.P17472845089329201336

namespace A401539

/-- `A084127(n+1)%A084126(n+1)` -/
def P17472845089329201336.Spec : Prop :=
  ∀ n, P17472845089329201336.a n = A401539 (n + 1)

end A401539

/-! ## A401539.P5164677669266827748

`A106550(n+1)%A084126(n+1)`
-/

namespace A401539.P5164677669266827748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106550 (n + 1)) (A084126 (n + 1))

end

end A401539.P5164677669266827748

namespace A401539

/-- `A106550(n+1)%A084126(n+1)` -/
def P5164677669266827748.Spec : Prop :=
  ∀ n, P5164677669266827748.a n = A401539 (n + 1)

end A401539

/-! ## A401539.P16552992574180142048

`A106554(n+1)%A084126(n+1)`
-/

namespace A401539.P16552992574180142048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106554 (n + 1)) (A084126 (n + 1))

end

end A401539.P16552992574180142048

namespace A401539

/-- `A106554(n+1)%A084126(n+1)` -/
def P16552992574180142048.Spec : Prop :=
  ∀ n, P16552992574180142048.a n = A401539 (n + 1)

end A401539

/-! ## A401539.P4720638921507336115

`A109313(n+1)%A084126(n+1)`
-/

namespace A401539.P4720638921507336115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A109313 (n + 1)) (A084126 (n + 1))

end

end A401539.P4720638921507336115

namespace A401539

/-- `A109313(n+1)%A084126(n+1)` -/
def P4720638921507336115.Spec : Prop :=
  ∀ n, P4720638921507336115.a n = A401539 (n + 1)

end A401539

/-! ## A401539.P8695549815478581368

`A257533(n+1)%A084126(n+1)`
-/

namespace A401539.P8695549815478581368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257533 (n + 1)) (A084126 (n + 1))

end

end A401539.P8695549815478581368

namespace A401539

/-- `A257533(n+1)%A084126(n+1)` -/
def P8695549815478581368.Spec : Prop :=
  ∀ n, P8695549815478581368.a n = A401539 (n + 1)

end A401539

/-! ## A401539.P8282959122636472912

`A101257(A176540(n+2))`
-/

namespace A401539.P8282959122636472912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101257 (A176540 (n + 2)).toNat

end

end A401539.P8282959122636472912

namespace A401539

/-- `A101257(A176540(n+2))` -/
def P8282959122636472912.Spec : Prop :=
  ∀ n, P8282959122636472912.a n = A401539 (n + 1)

end A401539

/-! ## A401539.P14400347405105637763

`A161849(A176193(n+1))`
-/

namespace A401539.P14400347405105637763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161849 (A176193 (n + 1)).toNat

end

end A401539.P14400347405105637763

namespace A401539

/-- `A161849(A176193(n+1))` -/
def P14400347405105637763.Spec : Prop :=
  ∀ n, P14400347405105637763.a n = A401539 (n + 1)

end A401539

/-!
# A401540: Numbers of the form sigma(m) + 1 where m is a practical number (A005153) such that sigma(m) + 2 is prime.

The programs for A401540, there is no canonical definition to state claims against.
-/

/-! ## A401540.P9753864350887143327

`∩[A006093(n+1), A030058(n+1)]`
-/

namespace A401540.P9753864350887143327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030058 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A401540.P9753864350887143327

/-! ## A401540.P2983442886669178179

`∩[A030058(n+1), A066755(n+1)]`
-/

namespace A401540.P2983442886669178179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030058 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066755 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A401540.P2983442886669178179

/-! ## A401540.P11947574839206861056

`∩[A030058(n+1), A068482(n+1)]`
-/

namespace A401540.P11947574839206861056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030058 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068482 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A401540.P11947574839206861056

/-! ## A401540.P1851444146982176996

`∩[A030058(n+1), A068499(n+1)]`
-/

namespace A401540.P1851444146982176996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030058 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A401540.P1851444146982176996

/-!
# A401544: Numbers k such that the alternating group A_k does not contain an element of order k.

The programs for A401544, the canonical program `A401544.P3111510912022119941` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A401544 has offset 1).

The definition of A401544 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A401544.P3111510912022119941

`ogf((2-2x^2-4x^3)/(1-2x))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A401544

/-- `ogf((2-2x^2-4x^3)/(1-2x))` -/
def P3111510912022119941.Spec : Prop :=
  ∀ n, P3111510912022119941.a n = A401544 (n + 1)

theorem P3111510912022119941.correct : P3111510912022119941.Spec := by
  intro n
  simp only [A401544, Nat.add_sub_cancel]

end A401544

/-! ## A401544.P5629211041755842318

`2*a(n-1)` with `a(0)=2, a(1)=4, a(2)=6, a(3)=8`
-/

namespace A401544.P5629211041755842318
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 6, 8] fun n a =>
  2 * a (n - 1)

end

end A401544.P5629211041755842318

namespace A401544

/-- `2*a(n-1)` -/
def P5629211041755842318.Spec : Prop :=
  ∀ n, (P5629211041755842318.a n : ℤ) = A401544 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5629211041755842318.correct : P5629211041755842318.Spec := by
  sequence_tactic Tactics.generating_function [A401544] [A401544.P5629211041755842318.a, A401544.P3111510912022119941.a] [] {numerator := [2, 0, -2, -4], denominator := [1, -2], expansion := "canonical", seeds := 4, shifts := [1], features := []}

end A401544

/-! ## A401544.P9098150618560077702

`a(n-1)+a(n-1)` with `a(0)=2, a(1)=4, a(2)=6, a(3)=8`
-/

namespace A401544.P9098150618560077702
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 6, 8] fun n a =>
  a (n - 1) + a (n - 1)

end

end A401544.P9098150618560077702

namespace A401544

/-- `a(n-1)+a(n-1)` -/
def P9098150618560077702.Spec : Prop :=
  ∀ n, (P9098150618560077702.a n : ℤ) = A401544 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9098150618560077702.correct : P9098150618560077702.Spec := by
  sequence_tactic Tactics.generating_function [A401544] [A401544.P9098150618560077702.a, A401544.P3111510912022119941.a] [] {numerator := [2, 0, -2, -4], denominator := [1, -2], expansion := "canonical", seeds := 4, shifts := [1], features := []}

end A401544

/-! ## A401544.P16497980560072881397

`record[A077569(n+2)]`
-/

namespace A401544.P16497980560072881397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077569 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A401544.P16497980560072881397

namespace A401544

/-- `record[A077569(n+2)]` -/
def P16497980560072881397.Spec : Prop :=
  ∀ n, P16497980560072881397.a n = A401544 (n + 1)

end A401544

/-! ## A401544.P1121688550864822057

`2*(A153010(n)+1)`
-/

namespace A401544.P1121688550864822057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A153010 n + 1)

end

end A401544.P1121688550864822057

namespace A401544

/-- `2*(A153010(n)+1)` -/
def P1121688550864822057.Spec : Prop :=
  ∀ n, P1121688550864822057.a n = A401544 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P1121688550864822057.correct : P1121688550864822057.Spec := by
  sequence_tactic Tactics.common_recurrence [A401544] [A401544.P1121688550864822057.a, A401544.P3111510912022119941.a] [A153010, A153010.P14765464145660243126.a] {expansion := "canonical", numerator := [2, 0, -2, -4], denominator := [1, -2], common := [1, -5, 8, -4], part := [1, -5, 8, -4], cofactor := [1, -3, 2], base := 6, partial_sum := 0, terms := [[[0, 1, -1, -1, 2], [1, -3, 2], [1, -2], 0, 0, []]]}

end A401544

/-! ## A401544.P2076866919908717794

`A052515(n)+2*(n+1)`
-/

namespace A401544.P2076866919908717794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052515 n + (2 * (n + 1) : ℤ)

end

end A401544.P2076866919908717794

namespace A401544

/-- `A052515(n)+2*(n+1)` -/
def P2076866919908717794.Spec : Prop :=
  ∀ n, P2076866919908717794.a n = A401544 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P2076866919908717794.correct : P2076866919908717794.Spec := by
  sequence_tactic Tactics.common_recurrence [A401544] [A401544.P2076866919908717794.a, A401544.P3111510912022119941.a] [A052515, A052515.P4753939322245331581.a] {expansion := "canonical", numerator := [2, 0, -2, -4], denominator := [1, -2], common := [1, -6, 13, -12, 4], part := [1, -6, 13, -12, 4], cofactor := [1, -4, 5, -2], base := 7, partial_sum := 0, terms := [[[0, 0, 0, 0, 6, -4], [1, -4, 5, -2], [1, -2], 0, 0, []]]}

end A401544

/-! ## A401544.P7509141783079394967

`A181821(A175787(n+1))`
-/

namespace A401544.P7509141783079394967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (A175787 (n + 1)).toNat

end

end A401544.P7509141783079394967

namespace A401544

/-- `A181821(A175787(n+1))` -/
def P7509141783079394967.Spec : Prop :=
  ∀ n, P7509141783079394967.a n = A401544 (n + 1)

end A401544

/-! ## A401544.P10532484439493784859

`A186949(n)+A167891(n)`
-/

namespace A401544.P10532484439493784859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186949 n + A167891 n

end

end A401544.P10532484439493784859

namespace A401544

/-- `A186949(n)+A167891(n)` -/
def P10532484439493784859.Spec : Prop :=
  ∀ n, P10532484439493784859.a n = A401544 (n + 1)

end A401544

/-! ## A401544.P13413119465783209654

`and(A133140(n), A157823(n))`
-/

namespace A401544.P13413119465783209654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A133140 n) (A157823 n)

end

end A401544.P13413119465783209654

namespace A401544

/-- `and(A133140(n), A157823(n))` -/
def P13413119465783209654.Spec : Prop :=
  ∀ n, P13413119465783209654.a n = A401544 (n + 1)

end A401544

/-! ## A401544.P13953815313204593965

`max(A000079(n), A151688(n))`
-/

namespace A401544.P13953815313204593965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A000079 n) (A151688 n)

end

end A401544.P13953815313204593965

namespace A401544

/-- `max(A000079(n), A151688(n))` -/
def P13953815313204593965.Spec : Prop :=
  ∀ n, P13953815313204593965.a n = A401544 (n + 1)

end A401544

/-! ## A401544.P4805588803357426027

`A127904(n)+A088041(n+1)`
-/

namespace A401544.P4805588803357426027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127904 n + A088041 (n + 1)

end

end A401544.P4805588803357426027

namespace A401544

/-- `A127904(n)+A088041(n+1)` -/
def P4805588803357426027.Spec : Prop :=
  ∀ n, P4805588803357426027.a n = A401544 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4805588803357426027.correct : P4805588803357426027.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A401544] [A401544.P4805588803357426027.a, A401544.P3111510912022119941.a] [A088041, A088041.P9187235725178888381.a, A127904, A127904.P13798271488026204075.a]

end A401544

/-! ## A401544.P8335732093606661065

`A317108(n+1)+A052515(n)`
-/

namespace A401544.P8335732093606661065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317108 (n + 1) + A052515 n

end

end A401544.P8335732093606661065

namespace A401544

/-- `A317108(n+1)+A052515(n)` -/
def P8335732093606661065.Spec : Prop :=
  ∀ n, P8335732093606661065.a n = A401544 (n + 1)

end A401544

/-! ## A401544.P4386774815201459894

`A317440(n+1)+A052515(n)`
-/

namespace A401544.P4386774815201459894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317440 (n + 1) + A052515 n

end

end A401544.P4386774815201459894

namespace A401544

/-- `A317440(n+1)+A052515(n)` -/
def P4386774815201459894.Spec : Prop :=
  ∀ n, P4386774815201459894.a n = A401544 (n + 1)

end A401544

/-! ## A401544.P5720863338911159040

`A240951(n+1)+A130713(n)`
-/

namespace A401544.P5720863338911159040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240951 (n + 1) + A130713 n

end

end A401544.P5720863338911159040

namespace A401544

/-- `A240951(n+1)+A130713(n)` -/
def P5720863338911159040.Spec : Prop :=
  ∀ n, P5720863338911159040.a n = A401544 (n + 1)

end A401544

/-! ## A401544.P1328946933456307189

`∩[A057048(n), A320674(n+1)]`
-/

namespace A401544.P1328946933456307189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057048 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320674 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A401544.P1328946933456307189

namespace A401544

/-- `∩[A057048(n), A320674(n+1)]` -/
def P1328946933456307189.Spec : Prop :=
  ∀ n, (P1328946933456307189.a n : ℤ) = A401544 (n + 1)

end A401544

/-! ## A401544.P16929926694947366493

`∪[A067507(n+1), A171494(n)]`
-/

namespace A401544.P16929926694947366493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067507 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171494 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A401544.P16929926694947366493

namespace A401544

/-- `∪[A067507(n+1), A171494(n)]` -/
def P16929926694947366493.Spec : Prop :=
  ∀ n, (P16929926694947366493.a n : ℤ) = A401544 (n + 1)

end A401544

/-! ## A401544.P8377925553256059947

`∩[A100778(n+1), A164090(n+1)]`
-/

namespace A401544.P8377925553256059947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100778 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A401544.P8377925553256059947

namespace A401544

/-- `∩[A100778(n+1), A164090(n+1)]` -/
def P8377925553256059947.Spec : Prop :=
  ∀ n, (P8377925553256059947.a n : ℤ) = A401544 (n + 1)

end A401544

/-! ## A401544.P3631751601879209990

`∩[A100778(n+1), A320674(n+1)]`
-/

namespace A401544.P3631751601879209990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100778 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320674 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A401544.P3631751601879209990

namespace A401544

/-- `∩[A100778(n+1), A320674(n+1)]` -/
def P3631751601879209990.Spec : Prop :=
  ∀ n, (P3631751601879209990.a n : ℤ) = A401544 (n + 1)

end A401544

/-! ## A401544.P4966717066904445997

`∩[A164090(n+1), A317306(n+1)]`
-/

namespace A401544.P4966717066904445997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A401544.P4966717066904445997

namespace A401544

/-- `∩[A164090(n+1), A317306(n+1)]` -/
def P4966717066904445997.Spec : Prop :=
  ∀ n, (P4966717066904445997.a n : ℤ) = A401544 (n + 1)

end A401544

/-! ## A401544.P2192837337535018502

`∩[A164090(n+1), A326037(n+1)]`
-/

namespace A401544.P2192837337535018502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326037 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A401544.P2192837337535018502

namespace A401544

/-- `∩[A164090(n+1), A326037(n+1)]` -/
def P2192837337535018502.Spec : Prop :=
  ∀ n, (P2192837337535018502.a n : ℤ) = A401544 (n + 1)

end A401544

/-!
# A401546: First differences of A018900.

The programs for A401546, the canonical program `A401546.P12281128147999140787` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A401546 has offset 1).

The definition of A401546 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A401546.P12281128147999140787

`A018900(n+2)-A018900(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A401546

/-- `A018900(n+2)-A018900(n+1)` -/
def P12281128147999140787.Spec : Prop :=
  ∀ n, P12281128147999140787.a n = A401546 (n + 1)

theorem P12281128147999140787.correct : P12281128147999140787.Spec := by
  intro n
  simp only [A401546, Nat.add_sub_cancel]

end A401546

/-! ## A401546.P17224491566694960430

`Δ[row(n)]+2^col(n)`
-/

namespace A401546.P17224491566694960430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (2 ^ SequenceMachineLib.triCol n : ℤ)

end

end A401546.P17224491566694960430

namespace A401546

/-- `Δ[row(n)]+2^col(n)` -/
def P17224491566694960430.Spec : Prop :=
  ∀ n, P17224491566694960430.a n = A401546 (n + 1)

end A401546

/-! ## A401546.P16567779446490345499

`C(col(n), row(n))+2^col(n)`
-/

namespace A401546.P16567779446490345499
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n) + 2 ^ SequenceMachineLib.triCol n

end

end A401546.P16567779446490345499

namespace A401546

/-- `C(col(n), row(n))+2^col(n)` -/
def P16567779446490345499.Spec : Prop :=
  ∀ n, (P16567779446490345499.a n : ℤ) = A401546 (n + 1)

end A401546

/-! ## A401546.P504783293157823587

`Δ[A099628(n+1)]`
-/

namespace A401546.P504783293157823587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099628 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A401546.P504783293157823587

namespace A401546

/-- `Δ[A099628(n+1)]` -/
def P504783293157823587.Spec : Prop :=
  ∀ n, P504783293157823587.a n = A401546 (n + 1)

end A401546

/-! ## A401546.P6793944855636004703

`A059268(n)+A023531(n)`
-/

namespace A401546.P6793944855636004703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n + A023531 n

end

end A401546.P6793944855636004703

namespace A401546

/-- `A059268(n)+A023531(n)` -/
def P6793944855636004703.Spec : Prop :=
  ∀ n, P6793944855636004703.a n = A401546 (n + 1)

end A401546

/-! ## A401546.P10210296782715914519

`A099628(n+2)-A099628(n+1)`
-/

namespace A401546.P10210296782715914519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099628 (n + 2) - A099628 (n + 1)

end

end A401546.P10210296782715914519

namespace A401546

/-- `A099628(n+2)-A099628(n+1)` -/
def P10210296782715914519.Spec : Prop :=
  ∀ n, P10210296782715914519.a n = A401546 (n + 1)

end A401546

/-! ## A401546.P5750321330298594087

`Δ[A018900(n+1)]`
-/

namespace A401546.P5750321330298594087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A401546.P5750321330298594087

namespace A401546

/-- `Δ[A018900(n+1)]` -/
def P5750321330298594087.Spec : Prop :=
  ∀ n, P5750321330298594087.a n = A401546 (n + 1)

/-- Found by the tactic `unfold`. -/
theorem P5750321330298594087.correct : P5750321330298594087.Spec := by
  sequence_tactic Tactics.unfold [A401546] [A401546.P5750321330298594087.f1, A401546.P5750321330298594087.a, A401546.P12281128147999140787.a] []

end A401546

/-! ## A401546.P17663567236202524820

`Δ[A084468(n+1)]/2`
-/

namespace A401546.P17663567236202524820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084468 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A401546.P17663567236202524820

namespace A401546

/-- `Δ[A084468(n+1)]/2` -/
def P17663567236202524820.Spec : Prop :=
  ∀ n, P17663567236202524820.a n = (A401546 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17663567236202524820.correct : P17663567236202524820.Spec := by
  sequence_tactic Tactics.unfold_references [A401546] [A401546.P17663567236202524820.f1, A401546.P17663567236202524820.a, A401546.P12281128147999140787.a] [A018900, A018900.P2868698677378612256.a, A084468, A084468.P3280344016003290935.a, A002024, A002024.P11700297927830783882.a, A002262, A002262.P17823619022233514403.a] {features := ["zpow"]}

end A401546

/-! ## A401546.P14986353575090626572

`(A013609(n+1)+A013609(n))/A110813(n)`
-/

namespace A401546.P14986353575090626572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013609 (n + 1) + A013609 n : ℚ) / (A110813 n : ℚ)

end

end A401546.P14986353575090626572

namespace A401546

/-- `(A013609(n+1)+A013609(n))/A110813(n)` -/
def P14986353575090626572.Spec : Prop :=
  ∀ n, P14986353575090626572.a n = (A401546 (n + 1) : ℚ)

end A401546

/-! ## A401546.P8060484673402021467

`Δ[A340161(n+1)]`
-/

namespace A401546.P8060484673402021467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340161 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A401546.P8060484673402021467

namespace A401546

/-- `Δ[A340161(n+1)]` -/
def P8060484673402021467.Spec : Prop :=
  ∀ n, P8060484673402021467.a n = A401546 (n + 1)

end A401546

/-! ## A401546.P3806098360051822257

`A340161(n+2)-A340161(n+1)`
-/

namespace A401546.P3806098360051822257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340161 (n + 2) - A340161 (n + 1)

end

end A401546.P3806098360051822257

namespace A401546

/-- `A340161(n+2)-A340161(n+1)` -/
def P3806098360051822257.Spec : Prop :=
  ∀ n, P3806098360051822257.a n = A401546 (n + 1)

end A401546

/-! ## A401546.P13214733112894158898

`A023531(n)+A397284(n)/A397286(n)`
-/

namespace A401546.P13214733112894158898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023531 n : ℚ) + (A397284 n : ℚ) / (A397286 n : ℚ)

end

end A401546.P13214733112894158898

namespace A401546

/-- `A023531(n)+A397284(n)/A397286(n)` -/
def P13214733112894158898.Spec : Prop :=
  ∀ n, P13214733112894158898.a n = (A401546 (n + 1) : ℚ)

end A401546

/-! ## A401546.P4490014378149455167

`Δ[A066884(∑[n+2])]`
-/

namespace A401546.P4490014378149455167
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066884 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A401546.P4490014378149455167

namespace A401546

/-- `Δ[A066884(∑[n+2])]` -/
def P4490014378149455167.Spec : Prop :=
  ∀ n, P4490014378149455167.a n = A401546 (n + 1)

end A401546

/-! ## A401546.P2465311865838734141

`A131436(A059268(n+1))+A059268(n)`
-/

namespace A401546.P2465311865838734141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131436 (A059268 (n + 1)).toNat + A059268 n

end

end A401546.P2465311865838734141

namespace A401546

/-- `A131436(A059268(n+1))+A059268(n)` -/
def P2465311865838734141.Spec : Prop :=
  ∀ n, P2465311865838734141.a n = A401546 (n + 1)

end A401546

/-! ## A401546.P793468833873636695

`A131436(A130321(n))+A059268(n)`
-/

namespace A401546.P793468833873636695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131436 (A130321 n).toNat + A059268 n

end

end A401546.P793468833873636695

namespace A401546

/-- `A131436(A130321(n))+A059268(n)` -/
def P793468833873636695.Spec : Prop :=
  ∀ n, P793468833873636695.a n = A401546 (n + 1)

end A401546

/-! ## A401546.P7340932432483948898

`A271497(A130459(n+1))`
-/

namespace A401546.P7340932432483948898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271497 (A130459 (n + 1)).toNat

end

end A401546.P7340932432483948898

namespace A401546

/-- `A271497(A130459(n+1))` -/
def P7340932432483948898.Spec : Prop :=
  ∀ n, P7340932432483948898.a n = A401546 (n + 1)

end A401546

/-! ## A401546.P14673623181806861156

`Δ[record[A038558(n+1)]]`
-/

namespace A401546.P14673623181806861156
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038558 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A401546.P14673623181806861156

namespace A401546

/-- `Δ[record[A038558(n+1)]]` -/
def P14673623181806861156.Spec : Prop :=
  ∀ n, P14673623181806861156.a n = A401546 (n + 1)

end A401546

/-!
# A401550: Number of inscribable simplicial polyhedra with n nodes.

The programs for A401550, there is no canonical definition to state claims against.
-/

/-! ## A401550.P1037550286878733113

`A000109(n+3)-A007037(n+3)`
-/

namespace A401550.P1037550286878733113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000109 (n + 3) - A007037 (n + 3)

end

end A401550.P1037550286878733113

/-!
# A401551: Number of combinatorial types of triangulations of the sphere with n vertices for which the volume of polyhedra of that type inscribed in the unit sphere has a local maximum at a strictly convex configuration.

The programs for A401551, there is no canonical definition to state claims against.
-/

/-! ## A401551.P16062241147858953245

`A360744(A319436(n+1))`
-/

namespace A401551.P16062241147858953245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360744 (A319436 (n + 1)).toNat

end

end A401551.P16062241147858953245

/-! ## A401551.P12640475430582997390

`A047580(A191701(n+2))`
-/

namespace A401551.P12640475430582997390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047580 (A191701 (n + 2)).toNat

end

end A401551.P12640475430582997390

/-! ## A401551.P9256455008789165756

`A171400(n)+A054163(n)`
-/

namespace A401551.P9256455008789165756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171400 n + A054163 n

end

end A401551.P9256455008789165756

/-! ## A401551.P5421627429239350233

`A320785(n)+A054164(n)`
-/

namespace A401551.P5421627429239350233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320785 n + A054164 n

end

end A401551.P5421627429239350233

/-! ## A401551.P16365504795379026095

`A193147(n)-A088512(n)`
-/

namespace A401551.P16365504795379026095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193147 n - A088512 n

end

end A401551.P16365504795379026095

/-!
# A401552: Run lengths of A400000.

The programs for A401552, there is no canonical definition to state claims against.
-/

/-! ## A401552.P838047489938210053

`runs[A400000(n+1)]`
-/

namespace A401552.P838047489938210053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400000 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A401552.P838047489938210053

/-! ## A401552.P180454710528788809

`runs[A402421(n+1)]`
-/

namespace A401552.P180454710528788809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402421 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A401552.P180454710528788809

/-! ## A401552.P16771881786501130651

`runs[A401750(∑[n+1])]`
-/

namespace A401552.P16771881786501130651
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401750 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A401552.P16771881786501130651

/-! ## A401552.P1045783530124803692

`gcd(A116358(n+1), A261312(n+1))`
-/

namespace A401552.P1045783530124803692
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A116358 (n + 1)) (A261312 (n + 1))

end

end A401552.P1045783530124803692

/-! ## A401552.P17173978036295366353

`gcd(A255857(n), A261312(n+1))`
-/

namespace A401552.P17173978036295366353
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A255857 n) (A261312 (n + 1))

end

end A401552.P17173978036295366353

/-!
# A401556: King Wen number of the I Ching hexagram whose six lines, read from bottom to top with a solid line as 1 and a broken line as 0, are the binary digits of n.

The programs for A401556, there is no canonical definition to state claims against.
-/

/-! ## A401556.P10143028414624390238

`fo[A395430(n+1)]+1`
-/

namespace A401556.P10143028414624390238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395430 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A401556.P10143028414624390238

/-!
# A401557: Number of numbers k < n not dividing n such that gcd(n,k) is a square.

The programs for A401557, the canonical program `A401557.P5861098883693538901` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A401557 has offset 1).

The definition of A401557 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A401557.P5861098883693538901

`A206369(n+1)-A046951(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A401557

/-- `A206369(n+1)-A046951(n+1)` -/
def P5861098883693538901.Spec : Prop :=
  ∀ n, P5861098883693538901.a n = A401557 (n + 1)

theorem P5861098883693538901.correct : P5861098883693538901.Spec := by
  intro n
  simp only [A401557, Nat.add_sub_cancel]

end A401557

/-! ## A401557.P31221537167773816

`A049820(n+1)-A401559(n+1)`
-/

namespace A401557.P31221537167773816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) - A401559 (n + 1)

end

end A401557.P31221537167773816

namespace A401557

/-- `A049820(n+1)-A401559(n+1)` -/
def P31221537167773816.Spec : Prop :=
  ∀ n, P31221537167773816.a n = A401557 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P31221537167773816.correct : P31221537167773816.Spec := by
  sequence_tactic Tactics.unfold_references [A401557] [A401557.P31221537167773816.a, A401557.P5861098883693538901.a] [A046951, A046951.P12586408086602964063.a, A049820, A049820.P9428372222244335888.a, A206369, A206369.P2534442500048428716.a, A401559, A401559.P14615829458522767769.a, A000005, A000005.P16091521709108585461.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A056595, A056595.P14242287842452137538.a, A061020, A061020.P12638060660583157143.f1, A061020.P12638060660583157143.a, A344439, A344439.P15144765631107196480.a, A007913, A007913.P8131970495124731496.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a] {features := ["choose"]}

end A401557

/-! ## A401557.P11037437978482864470

`A338228(n+1)-A344439(n+1)`
-/

namespace A401557.P11037437978482864470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338228 (n + 1) - A344439 (n + 1)

end

end A401557.P11037437978482864470

namespace A401557

/-- `A338228(n+1)-A344439(n+1)` -/
def P11037437978482864470.Spec : Prop :=
  ∀ n, P11037437978482864470.a n = A401557 (n + 1)

end A401557

/-! ## A401557.P10540656421821519021

`∑{d}[n+1, A008836(#)*A049820((n+1)/#)]`
-/

namespace A401557.P10540656421821519021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008836 d * A049820 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A401557.P10540656421821519021

namespace A401557

/-- `∑{d}[n+1, A008836(#)*A049820((n+1)/#)]` -/
def P10540656421821519021.Spec : Prop :=
  ∀ n, P10540656421821519021.a n = A401557 (n + 1)

end A401557

/-! ## A401557.P15484536599507767968

`∑{d}[n+1, A158522(#)*A369337((n+1)/#)]`
-/

namespace A401557.P15484536599507767968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A158522 d * A369337 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A401557.P15484536599507767968

namespace A401557

/-- `∑{d}[n+1, A158522(#)*A369337((n+1)/#)]` -/
def P15484536599507767968.Spec : Prop :=
  ∀ n, P15484536599507767968.a n = A401557 (n + 1)

end A401557

/-! ## A401557.P13397748168214951014

`A206369(n+1)+A056595(n+1)-A000005(n+1)`
-/

namespace A401557.P13397748168214951014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206369 (n + 1) + A056595 (n + 1) - A000005 (n + 1)

end

end A401557.P13397748168214951014

namespace A401557

/-- `A206369(n+1)+A056595(n+1)-A000005(n+1)` -/
def P13397748168214951014.Spec : Prop :=
  ∀ n, P13397748168214951014.a n = A401557 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13397748168214951014.correct : P13397748168214951014.Spec := by
  sequence_tactic Tactics.unfold_references [A401557] [A401557.P13397748168214951014.a, A401557.P5861098883693538901.a] [A000005, A000005.P16091521709108585461.a, A046951, A046951.P12586408086602964063.a, A056595, A056595.P14242287842452137538.a, A206369, A206369.P2534442500048428716.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A061020, A061020.P12638060660583157143.f1, A061020.P12638060660583157143.a, A007913, A007913.P8131970495124731496.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A048158, A048158.P1757030368331788429.a] {features := ["choose"]}

end A401557

/-!
# A401558: Sum of the numbers k < n not dividing n such that gcd(n,k) is a square.

The programs for A401558, the canonical program `A401558.P9680019003810664296` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A401558 has offset 1).

The definition of A401558 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A035316, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A401558.P9680019003810664296

`A390808(n+1)-A035316(n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A401558

/-- `A390808(n+1)-A035316(n+1)` -/
def P9680019003810664296.Spec : Prop :=
  ∀ n, P9680019003810664296.a n = A401558 (n + 1)

theorem P9680019003810664296.correct : P9680019003810664296.Spec := by
  intro n
  simp only [A401558, Nat.add_sub_cancel]

end A401558

/-! ## A401558.P18413927037547400244

`A024816(n+1)-A401859(n+1)`
-/

namespace A401558.P18413927037547400244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024816 (n + 1) - A401859 (n + 1)

end

end A401558.P18413927037547400244

namespace A401558

/-- `A024816(n+1)-A401859(n+1)` -/
def P18413927037547400244.Spec : Prop :=
  ∀ n, P18413927037547400244.a n = A401558 (n + 1)

end A401558

/-! ## A401558.P17906802825389576853

`∑{d}[n+1, A024816(#)*A061019((n+1)/#)]`
-/

namespace A401558.P17906802825389576853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A024816 d * A061019 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A401558.P17906802825389576853

namespace A401558

/-- `∑{d}[n+1, A024816(#)*A061019((n+1)/#)]` -/
def P17906802825389576853.Spec : Prop :=
  ∀ n, P17906802825389576853.a n = A401558 (n + 1)

end A401558

/-!
# A401559: Number of numbers k < n not dividing n such that gcd(n,k) is not a square.

The programs for A401559, the canonical program `A401559.P14615829458522767769` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A401559 has offset 1).

The definition of A401559 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A401559.P14615829458522767769

`A344439(n+1)-A056595(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A401559

/-- `A344439(n+1)-A056595(n+1)` -/
def P14615829458522767769.Spec : Prop :=
  ∀ n, P14615829458522767769.a n = A401559 (n + 1)

theorem P14615829458522767769.correct : P14615829458522767769.Spec := by
  intro n
  simp only [A401559, Nat.add_sub_cancel]

end A401559

/-! ## A401559.P11757185801473711023

`A049820(n+1)-A401557(n+1)`
-/

namespace A401559.P11757185801473711023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) - A401557 (n + 1)

end

end A401559.P11757185801473711023

namespace A401559

/-- `A049820(n+1)-A401557(n+1)` -/
def P11757185801473711023.Spec : Prop :=
  ∀ n, P11757185801473711023.a n = A401559 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11757185801473711023.correct : P11757185801473711023.Spec := by
  sequence_tactic Tactics.unfold_references [A401559] [A401559.P11757185801473711023.a, A401559.P14615829458522767769.a] [A049820, A049820.P9428372222244335888.a, A056595, A056595.P14242287842452137538.a, A344439, A344439.P15144765631107196480.a, A401557, A401557.P5861098883693538901.a, A000005, A000005.P16091521709108585461.a, A046951, A046951.P12586408086602964063.a, A206369, A206369.P2534442500048428716.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A061020, A061020.P12638060660583157143.f1, A061020.P12638060660583157143.a, A007913, A007913.P8131970495124731496.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A051731, A051731.P11318043630102858095.a] {features := ["choose"]}

end A401559

/-! ## A401559.P18082849802794452228

`∑{d}[n+1, A049240(#)*A109606((n+1)/#)]`
-/

namespace A401559.P18082849802794452228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A049240 d * A109606 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A401559.P18082849802794452228

namespace A401559

/-- `∑{d}[n+1, A049240(#)*A109606((n+1)/#)]` -/
def P18082849802794452228.Spec : Prop :=
  ∀ n, P18082849802794452228.a n = A401559 (n + 1)

end A401559

/-! ## A401559.P107365446226188232

`A049820(n+1)+A046951(n+1)-A206369(n+1)`
-/

namespace A401559.P107365446226188232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) + A046951 (n + 1) - A206369 (n + 1)

end

end A401559.P107365446226188232

namespace A401559

/-- `A049820(n+1)+A046951(n+1)-A206369(n+1)` -/
def P107365446226188232.Spec : Prop :=
  ∀ n, P107365446226188232.a n = A401559 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P107365446226188232.correct : P107365446226188232.Spec := by
  sequence_tactic Tactics.unfold_references [A401559] [A401559.P107365446226188232.a, A401559.P14615829458522767769.a] [A046951, A046951.P12586408086602964063.a, A049820, A049820.P9428372222244335888.a, A056595, A056595.P14242287842452137538.a, A206369, A206369.P2534442500048428716.a, A344439, A344439.P15144765631107196480.a, A000005, A000005.P16091521709108585461.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A061020, A061020.P12638060660583157143.f1, A061020.P12638060660583157143.a, A007913, A007913.P8131970495124731496.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a] {features := ["choose"]}

end A401559

/-!
# A401560: Sum of the numbers k in [1..n] such that gcd(n,k) is not a square.

The programs for A401560, the canonical program `A401560.P18417939159196193437` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A401560 has offset 1).

The definition of A401560 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A401560.P4872628851456027903

`A285309(n+1)+A401859(n+1)`
-/

namespace A401560.P4872628851456027903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285309 (n + 1) + A401859 (n + 1)

end

end A401560.P4872628851456027903

namespace A401560

/-- `A285309(n+1)+A401859(n+1)` -/
def P4872628851456027903.Spec : Prop :=
  ∀ n, P4872628851456027903.a n = A401560 (n + 1)

end A401560

/-! ## A401560.P18417939159196193437

`(n+2-A010052(n+1)-A206369(n+1))*(n+1)/2`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A401560

/-- `(n+2-A010052(n+1)-A206369(n+1))*(n+1)/2` -/
def P18417939159196193437.Spec : Prop :=
  ∀ n, P18417939159196193437.a n = (A401560 (n + 1) : ℚ)

end A401560

/-! ## A401560.P98033864178287231

`∑[n+1]-A390808(n+1)`
-/

namespace A401560.P98033864178287231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A390808 (n + 1)

end

end A401560.P98033864178287231

namespace A401560

/-- `∑[n+1]-A390808(n+1)` -/
def P98033864178287231.Spec : Prop :=
  ∀ n, P98033864178287231.a n = A401560 (n + 1)

end A401560

/-!
# A401566: Number of connected symmetric quartic graphs on n nodes.

The programs for A401566, there is no canonical definition to state claims against.
-/

/-! ## A401566.P13986492579351558095

`∑{d}[n+1, A008683((n+1)/#)*A087101(#)]`
-/

namespace A401566.P13986492579351558095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat * A087101 d

end

end A401566.P13986492579351558095

/-! ## A401566.P4693676575395497193

`A087101(n+1)-A401567(n+1)`
-/

namespace A401566.P4693676575395497193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087101 (n + 1) - A401567 (n + 1)

end

end A401566.P4693676575395497193

/-! ## A401566.P10785349246790363861

`A268238(A225725(n))`
-/

namespace A401566.P10785349246790363861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268238 (A225725 n).toNat

end

end A401566.P10785349246790363861

/-!
# A401567: Number of disconnected symmetric quartic graphs on n nodes.

The programs for A401567, there is no canonical definition to state claims against.
-/

/-! ## A401567.P16181975051994222939

`A087101(n+1)-A401566(n+1)`
-/

namespace A401567.P16181975051994222939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087101 (n + 1) - A401566 (n + 1)

end

end A401567.P16181975051994222939

/-!
# A401568: Number of quintic symmetric graphs on 2n vertices.

The programs for A401568, there is no canonical definition to state claims against.
-/

/-! ## A401568.P1487281919662988334

`∑{d}[n+1, A400580(#)]`
-/

namespace A401568.P1487281919662988334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A400580 d

end

end A401568.P1487281919662988334

/-! ## A401568.P6127389245091093174

`A400580(n+1)+A401569(n+1)`
-/

namespace A401568.P6127389245091093174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400580 (n + 1) + A401569 (n + 1)

end

end A401568.P6127389245091093174

/-!
# A401569: Number of disconnected quintic symmetric graphs on 2n vertices.

The programs for A401569, there is no canonical definition to state claims against.
-/

/-! ## A401569.P12187302119367384249

`A401568(n+1)-A400580(n+1)`
-/

namespace A401569.P12187302119367384249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401568 (n + 1) - A400580 (n + 1)

end

end A401569.P12187302119367384249

/-! ## A401569.P9626673433200663001

`A148076(n)%A375624(n+1)`
-/

namespace A401569.P9626673433200663001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A148076 n) (A375624 (n + 1))

end

end A401569.P9626673433200663001

/-! ## A401569.P9249395563906733766

`A346030(n+1)%A375624(n+1)`
-/

namespace A401569.P9249395563906733766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A346030 (n + 1)) (A375624 (n + 1))

end

end A401569.P9249395563906733766

/-! ## A401569.P5143800904008817822

`∑{d}[n+1, A349621(#)*A358402((n+1)/#)]`
-/

namespace A401569.P5143800904008817822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A349621 d * A358402 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A401569.P5143800904008817822

/-! ## A401569.P3661272096514238284

`∑{d}[n+1, A011586(#-1)*A229140((n+1)/#)]`
-/

namespace A401569.P3661272096514238284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A011586 (d - 1) * A229140 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A401569.P3661272096514238284

/-!
# A401570: Numbers k such that (34^k + 33^k)/67 is prime.

The programs for A401570, there is no canonical definition to state claims against.
-/

/-! ## A401570.P10704988155641057511

`A237055(A099576(n))`
-/

namespace A401570.P10704988155641057511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237055 (A099576 n).toNat

end

end A401570.P10704988155641057511

/-!
# A401574: Numbers k such that reversal(k) = (3/2)*k + 3.

The programs for A401574, there is no canonical definition to state claims against.
-/

/-! ## A401574.P5685915502389694355

`A004086(A101703(n+1))`
-/

namespace A401574.P5685915502389694355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A101703 (n + 1)).toNat

end

end A401574.P5685915502389694355

/-!
# A401594: Square array read by antidiagonals upwards: T(n,k) is the n-th prime that does not contain the string "k", with n >= 1, k >= 0.

The programs for A401594, there is no canonical definition to state claims against.
-/

/-! ## A401594.P629904673968895550

`A400165(A125666(n+1))`
-/

namespace A401594.P629904673968895550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400165 (A125666 (n + 1)).toNat

end

end A401594.P629904673968895550

/-!
# A401599: Odd numbers k > 1 such that, for some g, iterating x -> (3*x+1)/2^g starting at k gives integers until 1 is reached.

The programs for A401599, there is no canonical definition to state claims against.
-/

/-! ## A401599.P17909544117267438082

`A313789(4^n)`
-/

namespace A401599.P17909544117267438082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A313789 (4 ^ n)

end

end A401599.P17909544117267438082

/-! ## A401599.P16408330062357767898

`A004754(A072197(n))`
-/

namespace A401599.P16408330062357767898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004754 (A072197 n).toNat

end

end A401599.P16408330062357767898

